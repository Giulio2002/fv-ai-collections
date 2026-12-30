import Eip4788BeaconRootVerify.Code.All
import EthLib.Execution.Evm.Instructions.Keccak

/-!
# Build-time bytecode authenticity check across ALL project contracts (DO NOT EDIT)
-/

namespace Eip4788BeaconRootVerify.Test

open EthLib.Execution.Evm

def hexOf (bytes : List UInt8) : String :=
  String.join (bytes.map fun b =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [d (b.toNat / 16), d (b.toNat % 16)])

def checkOne (label hexPath : String) (code : ByteArray) (expectedSize : Nat) (expectedHash : String) : IO Unit := do
  let hex ← IO.FS.readFile hexPath
  let expected := hex.trimAscii.toString.toLower
  let got := hexOf code.toList
  unless got == expected do
    throw (IO.userError s!"{label}: CODE differs from {hexPath}")
  unless code.size == expectedSize do
    throw (IO.userError s!"{label}: size mismatch expected {expectedSize}, got {code.size}")
  let h := hexOf (EthLib.Base.U256.toBeBytes (keccak code)).toList
  unless h == expectedHash do
    throw (IO.userError s!"{label}: keccak256 mismatch expected {expectedHash}, got {h}")
  IO.println s!"CODE OK [{label}]: {code.size} bytes, keccak256 0x{h}"

#eval show IO Unit from do
  checkOne "eip4788-beacon-root" "data/eip4788-beacon-root.runtime.hex" Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot.CODE 97 "f57acd40259872606d76197ef052f3d35588dadf919ee1f0e3cb9b62d3f4b02c"

end Eip4788BeaconRootVerify.Test
