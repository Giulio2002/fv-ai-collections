import Eip2935BlockHashVerify.Code.All
import EthLib.Execution.Evm.Instructions.Keccak

/-!
# Build-time bytecode authenticity check across ALL project contracts (DO NOT EDIT)
-/

namespace Eip2935BlockHashVerify.Test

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
  checkOne "eip2935-block-hash" "data/eip2935-block-hash.runtime.hex" Eip2935BlockHashVerify.Code.Eip2935BlockHash.CODE 83 "6e49e66782037c0555897870e29fa5e552daf4719552131a0abce779daec0a5d"

end Eip2935BlockHashVerify.Test
