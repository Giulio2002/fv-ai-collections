import Weth9Verify.Code.All
import EthLib.Execution.Evm.Instructions.Keccak

/-!
# Build-time bytecode authenticity check across ALL project contracts (DO NOT EDIT)
-/

namespace Weth9Verify.Test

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
  checkOne "weth9" "data/weth9.runtime.hex" Weth9Verify.Code.Weth9.CODE 3124 "d0a06b12ac47863b5c7be4185c2deaad1c61557033f56c7d4ea74429cbb25e23"

end Weth9Verify.Test
