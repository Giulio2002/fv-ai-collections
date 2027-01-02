import AaveV3EthereumVerify.Spec.Run

/-!
# The contract ABI (`AaveV3EthereumVerify.Spec.Abi`)

* `encodeArgs` and `encodeCall` give the one canonical encoding of arguments, results and calls.
  The specification uses them for all that the contracts send and return.
* `Args`, `ArrayAt` and `BytesAt` say what calldata means. They accept the encodings that a
  Solidity contract accepts, such as trailing bytes or tails in another order, and not only the
  canonical one. They leave out an offset that points back (`PointsBack` in `Spec/PoolInterface.lean`).
-/

namespace AaveV3EthereumVerify.Spec

open EthLib.Base (U256 Address toAddressMasked)
open EthLib.Execution.Evm
open AaveV3EthereumVerify.Evm

/-! ## Encoding -/

/-- The word of a `bool`. -/
def boolWord (b : Bool) : U256 := if b then 1 else 0

/-- The word of a natural number. -/
def natWord (n : Nat) : U256 := BitVec.ofNat 256 n

/-- `data` with zeros after it, up to a whole number of words. -/
def padded (data : ByteArray) : ByteArray := bufferBytes data 0 (32 * ((data.size + 31) / 32))

/-- ASCII text at the left of a word, with zeros after it: a Solidity `bytes32` literal. -/
def textWord (text : String) : U256 := loadWord text.toUTF8 0 32

/-- A value of the contract ABI. -/
inductive Abi where
  /-- A value of one word: a number, an address, a `bool`, an `enum`, a `bytes32` or a slot. -/
  | word (value : U256)
  /-- A `bytes` or a `string`. -/
  | bytes (data : ByteArray)
  /-- An array of any length, `T[]`. -/
  | list (items : List Abi)
  /-- A struct with some member that is not one word. A struct of words is given by its words. -/
  | struct (fields : List Abi)

mutual

/-- The encoding of a value by itself. -/
def Abi.encode : Abi → ByteArray
  | .word value => wordBytes value
  | .bytes data => wordBytes (natWord data.size) ++ padded data
  | .list items =>
      wordBytes (natWord items.length) ++ (Abi.heads (32 * items.length) items ++ Abi.tails items)
  | .struct fields => Abi.heads (32 * fields.length) fields ++ Abi.tails fields

/-- The heads of a sequence of values: a word stands for itself, and any other value for the
offset of its tail. `offset` is where the next tail starts. -/
def Abi.heads : Nat → List Abi → ByteArray
  | _, [] => .empty
  | offset, .word value :: rest => wordBytes value ++ Abi.heads offset rest
  | offset, item :: rest =>
      wordBytes (natWord offset) ++ Abi.heads (offset + item.encode.size) rest

/-- The tails of a sequence of values, in order. -/
def Abi.tails : List Abi → ByteArray
  | [] => .empty
  | .word _ :: rest => Abi.tails rest
  | item :: rest => item.encode ++ Abi.tails rest

end

/-- The encoding of the arguments or of the results of a function. -/
def encodeArgs (args : List Abi) : ByteArray := (Abi.struct args).encode

/-- The four bytes of a selector. -/
def selectorBytes (selector : Nat) : ByteArray :=
  ⟨(EthLib.Base.ByteOrder.toBE 4 selector).toArray⟩

/-- The calldata of a call: the selector, then the arguments. Custom errors look the same. -/
def encodeCall (selector : Nat) (args : List Abi) : ByteArray :=
  selectorBytes selector ++ encodeArgs args

/-- Several arguments of one word each. -/
def words (values : List U256) : List Abi := values.map .word

/-- The data of a Solidity `revert("text")` or `require(false, "text")`. -/
def errorString (text : String) : ByteArray := encodeCall 0x08c379a0 [.bytes text.toUTF8]

/-- The data of a Solidity panic. -/
def panic (code : Nat) : ByteArray := encodeCall 0x4e487b71 [.word (natWord code)]

/-! ## Decoding calldata -/

/-- The calldata has the selector `selector`. Calldata of less than 4 bytes has none. -/
structure HasSelector (data : ByteArray) (selector : Nat) : Prop where
  size : 4 ≤ data.size
  same : (calldataSelector data).toNat = selector

/-- The calldata has the selector `selector`, and `heads` are the head words of its arguments.

The heads must all be there. Bytes after them are allowed. -/
structure Args (data : ByteArray) (selector : Nat) (heads : List U256) : Prop where
  same : (calldataSelector data).toNat = selector
  size : 4 + 32 * heads.length ≤ data.size
  words : ∀ i (h : i < heads.length), calldataWord data i = heads[i]

/-- The calldata holds the array `values`, of one-word items, `offset` bytes after `base`. -/
structure ArrayAt (data : ByteArray) (base : Nat) (offset : U256) (values : List U256) :
    Prop where
  near : offset.toNat < 2 ^ 64
  short : values.length < 2 ^ 64
  fits : base + offset.toNat + 32 + 32 * values.length ≤ data.size
  count : (loadWord data (base + offset.toNat) 32).toNat = values.length
  each : ∀ i (h : i < values.length),
    loadWord data (base + offset.toNat + 32 + 32 * i) 32 = values[i]

/-- The calldata holds the bytes `value`, `offset` bytes after `base`. -/
structure BytesAt (data : ByteArray) (base : Nat) (offset : U256) (value : ByteArray) :
    Prop where
  near : offset.toNat < 2 ^ 64
  short : value.size < 2 ^ 64
  fits : base + offset.toNat + 32 + value.size ≤ data.size
  count : (loadWord data (base + offset.toNat) 32).toNat = value.size
  content : bufferBytes data (base + offset.toNat + 32) value.size = value

/-- The calldata holds the array `items` of byte strings, `offset` bytes after `base`.

The offset of each item counts from the first word after the length of the array. -/
structure BytesListAt (data : ByteArray) (base : Nat) (offset : U256) (items : List ByteArray) :
    Prop where
  near : offset.toNat < 2 ^ 64
  short : items.length < 2 ^ 64
  fits : base + offset.toNat + 32 + 32 * items.length ≤ data.size
  count : (loadWord data (base + offset.toNat) 32).toNat = items.length
  each : ∀ i (h : i < items.length),
    BytesAt data (base + offset.toNat + 32)
      (loadWord data (base + offset.toNat + 32 + 32 * i) 32) items[i]

/-! ## Decoding replies -/

/-- The first word of the reply to a call that succeeded, if the reply is that long. -/
def Reply.asWord (r : Reply) : Option U256 :=
  if r.ok ∧ 32 ≤ r.output.size then some (loadWord r.output 0 32) else none

/-- The address that a reply gives. A word that is no address is no answer. -/
def Reply.asAddress (r : Reply) : Option Address :=
  r.asWord.bind fun w => if w.toNat < 2 ^ 160 then some (toAddressMasked w) else none

/-- The truth value that a reply gives. A word other than 0 and 1 is no answer. -/
def Reply.asBool (r : Reply) : Option Bool :=
  r.asWord.bind fun w => if w = 1 then some true else if w = 0 then some false else none

/-- The first `count` words of the reply to a call that succeeded, if it is that long. -/
def Reply.asWords (r : Reply) (count : Nat) : Option (List U256) :=
  if r.ok ∧ 32 * count ≤ r.output.size then
    some ((List.range count).map fun i => loadWord r.output (32 * i) 32)
  else none

end AaveV3EthereumVerify.Spec
