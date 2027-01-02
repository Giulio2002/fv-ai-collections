import AaveV3EthereumVerify.Proofs.Pool.Setup

/-!
# All that the code does: the flash loans (`AaveV3EthereumVerify.Proofs.Pool.Trees.FlashLoans`)

Written by `tools/write_trees.py` from what the executor finds. Each theorem `*_is` lets the kernel run the executor
on the bytecode and compare.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Proofs.Sym

/-- `flashLoan(address,address[],uint256[],uint256[],address,bytes,uint16)` -/
def flashLoanTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0xe0)) <|
  need (fits (cd 4) B160) <|
  refuse (.bin .gt (cd 0x24) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 0x24)) size) <|
  refuse (.bin .gt (.cdload (plus 4 (cd 0x24))) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 0x24) (.bin .shl (.lit 5) (.cdload (plus 4 (cd 0x24)))))) size) <|
  refuse (.bin .gt (cd 0x44) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 0x44)) size) <|
  refuse (.bin .gt (.cdload (plus 4 (cd 0x44))) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 0x44) (.bin .shl (.lit 5) (.cdload (plus 4 (cd 0x44)))))) size) <|
  refuse (.bin .gt (cd 0x64) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 0x64)) size) <|
  refuse (.bin .gt (.cdload (plus 4 (cd 0x64))) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 0x64) (.bin .shl (.lit 5) (.cdload (plus 4 (cd 0x64)))))) size) <|
  need (fits (cd 0x84) B160) <|
  refuse (.bin .gt (cd 0xa4) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 0xa4)) size) <|
  refuse (.bin .gt (.cdload (plus 4 (cd 0xa4))) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 0xa4) (.cdload (plus 4 (cd 0xa4))))) size) <|
  need (fits (cd 0xc4) 0xffff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .read (.sload (.lit 0x3a)) 1 <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x707cd716] 3 0 <|
  .branch (.var 3) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .call .staticcall (low B160 (.rload 0 (.lit 0))) [head 0xfa50f297, .word (low' caller B160)] 5 1 <|
    .branch (.var 5) (
      refuse (.bin .slt (.rsize 1) (.lit 0x20)) <|
      need (isBool (.rload 1 (.lit 0))) <|
      .goto 0 [(.lit 0), (.lit 0x240), (.cdload (plus 4 (cd 0x24))), (.lit 0), (.lit 0x220),
          (plus 0x504 (.bin .add (.bin .add (.bin .add (.bin .add (.bin .mul (.lit 0x20) (.cdload (plus 4 (cd
          0x64)))) (.bin .add (.bin .mul (.lit 0x20) (.cdload (plus 4 (cd 0x44)))) (.bin .mul (.lit 0x20) (.cdload
          (plus 4 (cd 0x24)))))) (.bin .mul (.lit 0x20) (.bin .div (plus 0x1f (.cdload (plus 4 (cd 0xa4)))) (.lit
          0x20)))) (.bin .and (plus 0x1f (.rsize 0)) (.lit
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0))) (.bin .and (plus 0x1f (.rsize 1))
          (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)))), (.lit 0x5326),
          (.lit 0x220), (.lit 0), (plus 0x2a4 (.bin .add (.bin .add (.bin .add (.bin .add (.bin .mul (.lit 0x20)
          (.cdload (plus 4 (cd 0x64)))) (.bin .add (.bin .mul (.lit 0x20) (.cdload (plus 4 (cd 0x44)))) (.bin .mul
          (.lit 0x20) (.cdload (plus 4 (cd 0x24)))))) (.bin .mul (.lit 0x20) (.bin .div (plus 0x1f (.cdload (plus 4
          (cd 0xa4)))) (.lit 0x20)))) (.bin .and (plus 0x1f (.rsize 0)) (.lit
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0))) (.bin .and (plus 0x1f (.rsize 1))
          (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)))), (.lit 0x80),
          (.hash2 (low' (cd 0x84) B160) (.lit 0x35)), (.lit 0x37), (.lit 0x36), (.lit 0x34), (.lit 0x2eb2),
          (.lit 0x2e7263ea), (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae), (.lit 0x80), (cd 0xc4),
          (.cdload (plus 4 (cd 0xa4))), (plus 0x24 (cd 0xa4)), (cd 0x84), (.cdload (plus 4 (cd 0x64))),
          (plus 0x24 (cd 0x64)), (.cdload (plus 4 (cd 0x44))), (plus 0x24 (cd 0x44)), (.cdload (plus 4 (cd 0x24))),
          (plus 0x24 (cd 0x24)), (cd 4), (.lit 0x40c), (.bin .shr (.lit 0xe0) (cd 0))]) <|
    passOn 1) <|
  passOn 0

/-- From the loop at `0x525c`. -/
def flashLoanLoop0 : Tree :=
  .branch (.bin .lt (.var 0) (.var 2)) (.goto 0 [(plus 1 (.var 0)), (plus 0x20 (.var 1)), (.var 2), (.lit 0),
      (.lit 0x220), (plus 0x20 (.var 5)), (.lit 0x5326), (.lit 0x220), (.lit 0), (.var 9), (.lit 0x80), (.var 11),
      (.lit 0x37), (.lit 0x36), (.lit 0x34), (.lit 0x2eb2), (.lit 0x2e7263ea),
      (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae), (.lit 0x80), (.var 19), (.var 20), (.var 21), (.var 22),
      (.var 23), (.var 24), (.var 25), (.var 26), (.var 27), (.var 28), (.var 29), (.lit 0x40c), (.var 31)]) <|
  .goto 1 [(.lit 0), (plus 0x20 (.var 33)), (.var 34), (.lit 0), (.var 33), (plus 0x20 (.var 5)), (.lit 0x5344),
      (.var 33), (.var 5), (.lit 0), (.var 9), (.lit 0x80), (.var 11), (.lit 0x37), (.lit 0x36), (.lit 0x34),
      (.lit 0x2eb2), (.lit 0x2e7263ea), (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae), (.lit 0x80), (.var 19),
      (.var 20), (.var 21), (.var 22), (.var 23), (.var 24), (.var 25), (.var 26), (.var 27), (.var 28), (.var 29),
      (.lit 0x40c), (.var 31)]

/-- From the loop at `0x529f`. -/
def flashLoanLoop1 : Tree :=
  .branch (.bin .lt (.var 0) (.var 2)) (.goto 1 [(plus 1 (.var 0)), (plus 0x20 (.var 1)), (.var 2), (.lit 0),
      (.var 4), (plus 0x20 (.var 5)), (.lit 0x5344), (.var 7), (.var 8), (.lit 0), (.var 10), (.lit 0x80),
      (.var 12), (.lit 0x37), (.lit 0x36), (.lit 0x34), (.lit 0x2eb2), (.lit 0x2e7263ea),
      (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae), (.lit 0x80), (.var 20), (.var 21), (.var 22), (.var 23),
      (.var 24), (.var 25), (.var 26), (.var 27), (.var 28), (.var 29), (.var 30), (.lit 0x40c), (.var 32)]) <|
  .goto 2 [(.lit 0), (plus 0x20 (.var 34)), (.var 35), (.lit 0), (.var 34), (plus 0x20 (.var 5)), (.lit 0x5363),
      (.var 34), (.var 5), (.lit 0), (.var 10), (.lit 0x80), (.var 12), (.lit 0x37), (.lit 0x36), (.lit 0x34),
      (.lit 0x2eb2), (.lit 0x2e7263ea), (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae), (.lit 0x80), (.var 20),
      (.var 21), (.var 22), (.var 23), (.var 24), (.var 25), (.var 26), (.var 27), (.var 28), (.var 29), (.var 30),
      (.lit 0x40c), (.var 32)]

/-- From the loop at `0x529f`. -/
def flashLoanLoop2 : Tree :=
  .branch (.bin .lt (.var 0) (.var 2)) (.goto 2 [(plus 1 (.var 0)), (plus 0x20 (.var 1)), (.var 2), (.lit 0),
      (.var 4), (plus 0x20 (.var 5)), (.lit 0x5363), (.var 7), (.var 8), (.lit 0), (.var 10), (.lit 0x80),
      (.var 12), (.lit 0x37), (.lit 0x36), (.lit 0x34), (.lit 0x2eb2), (.lit 0x2e7263ea),
      (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae), (.lit 0x80), (.var 20), (.var 21), (.var 22), (.var 23),
      (.var 24), (.var 25), (.var 26), (.var 27), (.var 28), (.var 29), (.var 30), (.lit 0x40c), (.var 32)]) <|
  .read (.codesize (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae)) 44 <|
  need (.var 44) <|
  .call .delegatecall (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae) [.src (.ret 3) (.lit 0) (.bin .sub (plus
      0x20 (.bin .add (.var 5) (.bin .and (plus 0x1f (.var 37)) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)))) (.var 43))] 46 4 <|
  .branch (.var 46) (.stop []) <|
  passOn 4

def flashLoanFn : Fn where
  selector := 0xab9c4b5d
  tree := flashLoanTree
  loops := [(⟨0x525c, [none, none, none, some 0, some 0x220, none, some 0x5326, some 0x220, some 0, none,
      some 0x80, none, some 0x37, some 0x36, some 0x34, some 0x2eb2, some 0x2e7263ea,
      some 0xc27a4d7ac0623b129919786d88714ef16132beae, some 0x80, none, none, none, none, none, none, none, none,
      none, none, none, some 0x40c, none]⟩, flashLoanLoop0),
    (⟨0x529f, [none, none, none, some 0, none, none, some 0x5344, none, none, some 0, none, some 0x80, none,
        some 0x37, some 0x36, some 0x34, some 0x2eb2, some 0x2e7263ea,
        some 0xc27a4d7ac0623b129919786d88714ef16132beae, some 0x80, none, none, none, none, none, none, none, none,
        none, none, none, some 0x40c, none]⟩, flashLoanLoop1),
    (⟨0x529f, [none, none, none, some 0, none, none, some 0x5363, none, none, some 0, none, some 0x80, none,
        some 0x37, some 0x36, some 0x34, some 0x2eb2, some 0x2e7263ea,
        some 0xc27a4d7ac0623b129919786d88714ef16132beae, some 0x80, none, none, none, none, none, none, none, none,
        none, none, none, some 0x40c, none]⟩, flashLoanLoop2)]

set_option maxRecDepth 100000 in
theorem flashLoan_is : flashLoanFn.Is := Fn.is_of_test (by decide +kernel)

/-- `flashLoanSimple(address,address,uint256,bytes,uint16)` -/
def flashLoanSimpleTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0xa0)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x24) B160) <|
  refuse (.bin .gt (cd 0x64) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 0x64)) size) <|
  refuse (.bin .gt (.cdload (plus 4 (cd 0x64))) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 0x64) (.cdload (plus 4 (cd 0x64))))) size) <|
  need (fits (cd 0x84) 0xffff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .read (.sload (.lit 0x3a)) 1 <|
  .read (.codesize (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae)) 2 <|
  need (.var 2) <|
  .call .delegatecall (.lit 0xc27a4d7ac0623b129919786d88714ef16132beae) [head 0xa1fe0e8d,
      .word (.hash2 (low' (cd 0x24) B160) (.lit 0x34)), .word (.lit 0x40), .word (low B160 (low B160 caller)),
      .word (low' (low B160 (cd 4)) B160), .word (low B160 (low B160 (cd 0x24))),
      .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x44), .word (.lit 0x100),
      .word (low 0xffff (low' (cd 0x84) 0xffff)), .word (low 0xffffffffffffffffffffffffffffffff (.var 1)),
      .word (.cdload (plus 4 (cd 0x64))), .src .calldata (plus 0x24 (cd 0x64)) (.cdload (plus 4 (cd 0x64))),
      .zeros (.bin .sub (.bin .and (plus 0x1f (.cdload (plus 4 (cd 0x64)))) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.cdload (plus 4 (cd 0x64))))] 4 0 <|
  .branch (.var 4) (.stop []) <|
  passOn 0

def flashLoanSimpleFn : Fn where
  selector := 0x42b0b77c
  tree := flashLoanSimpleTree

set_option maxRecDepth 100000 in
theorem flashLoanSimple_is : flashLoanSimpleFn.Is := Fn.is_of_test (by decide +kernel)

end AaveV3EthereumVerify.Proofs.Pool
