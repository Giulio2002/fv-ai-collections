import AaveV3EthereumVerify.Code.All
import EthLib.Execution.Evm.Instructions.Keccak

/-!
# Build-time bytecode authenticity check across ALL project contracts (DO NOT EDIT)
-/

namespace AaveV3EthereumVerify.Test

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
  checkOne "aave_pool_eth" "data/aave_pool_eth.runtime.hex" AaveV3EthereumVerify.Code.AavePoolEth.CODE 2400 "96107dc4006b4c7fecd1827cfb275ffeef31e6194cd50466f85f8eb24ccf2679"
  checkOne "aave_pool_eth_impl" "data/aave_pool_eth_impl.runtime.hex" AaveV3EthereumVerify.Code.AavePoolEthImpl.CODE 21814 "e334f592d8ff872871487568216f48dfbe98822bbf8c9c2ec55242db3a07028e"

end AaveV3EthereumVerify.Test
