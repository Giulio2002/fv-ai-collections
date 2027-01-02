import AaveV3EthereumVerify.Proofs.Pool.Setup

/-!
# All that the code does: the settings of users, `multicall`, and functions for one role (`AaveV3EthereumVerify.Proofs.Pool.Trees.Settings`)

Written by `tools/write_trees.py` from what the executor finds. Each theorem `*_is` lets the kernel run the executor
on the bytecode and compare.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Proofs.Sym

/-- `setUserUseReserveAsCollateral(address,bool)` -/
def setUserUseReserveAsCollateralTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) B160) <|
  need (isBool (cd 0x24)) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .read (.sload (.hash2 caller (.lit 0x38))) 3 <|
    .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) 4 <|
    need (.var 4) <|
    .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) [head 0xd2309641, .word (.lit 0x34),
        .word (.lit 0x36), .word (.lit 0x37), .word (.hash2 (low B160 caller) (.lit 0x35)),
        .word (low B160 caller), .word (low B160 (cd 4)), .word (flag (cd 0x24)),
        .word (low B160 (.rload 0 (.lit 0))), .word (low 0xff (low 0xff (.var 3)))] 6 1 <|
    .branch (.var 6) (
      .tstore G (.lit 0) <|
      .stop []) <|
    passOn 1) <|
  passOn 0

def setUserUseReserveAsCollateralFn : Fn where
  selector := 0x5a3b74b9
  tree := setUserUseReserveAsCollateralTree

set_option maxRecDepth 100000 in
theorem setUserUseReserveAsCollateral_is : setUserUseReserveAsCollateralFn.Is := Fn.is_of_test (by decide +kernel)

/-- `setUserUseReserveAsCollateralOnBehalfOf(address,bool,address)` -/
def setUserUseReserveAsCollateralOnBehalfOfTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x60)) <|
  need (fits (cd 4) B160) <|
  need (isBool (cd 0x24)) <|
  need (fits (cd 0x44) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .read (.sload (.hash2 caller (.hash2 (low' (cd 0x44) B160) (.lit 0x3c)))) 1 <|
  .branch (low 0xff (.var 1)) (
    .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 3 0 <|
    .branch (.var 3) (
      refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
      need (fits (.rload 0 (.lit 0)) B160) <|
      .read (.sload (.hash2 (low' (cd 0x44) B160) (.lit 0x38))) 4 <|
      .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) 5 <|
      need (.var 5) <|
      .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) [head 0xd2309641, .word (.lit 0x34),
          .word (.lit 0x36), .word (.lit 0x37), .word (.hash2 (low B160 (low B160 (cd 0x44))) (.lit 0x35)),
          .word (low B160 (cd 0x44)), .word (low B160 (cd 4)), .word (flag (cd 0x24)),
          .word (low B160 (.rload 0 (.lit 0))), .word (low 0xff (low 0xff (.var 4)))] 7 1 <|
      .branch (.var 7) (
        .tstore G (.lit 0) <|
        .stop []) <|
      passOn 1) <|
    passOn 0) <|
  error 0xabd80224

def setUserUseReserveAsCollateralOnBehalfOfFn : Fn where
  selector := 0x972b35fa
  tree := setUserUseReserveAsCollateralOnBehalfOfTree

set_option maxRecDepth 100000 in
theorem setUserUseReserveAsCollateralOnBehalfOf_is : setUserUseReserveAsCollateralOnBehalfOfFn.Is :=
  Fn.is_of_test (by decide +kernel)

/-- `setUserEMode(uint8)` -/
def setUserEModeTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) 3 <|
    need (.var 3) <|
    .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) [head 0x1eb87a9c, .word (.lit 0x34),
        .word (.lit 0x36), .word (.lit 0x37), .word (.lit 0x38), .word (.hash2 (low B160 caller) (.lit 0x35)),
        .word (low B160 caller), .word (low B160 (.rload 0 (.lit 0))), .word (low 0xff (cd 4))] 5 1 <|
    .branch (.var 5) (
      .tstore G (.lit 0) <|
      .stop []) <|
    passOn 1) <|
  passOn 0

def setUserEModeFn : Fn where
  selector := 0x28530a47
  tree := setUserEModeTree

set_option maxRecDepth 100000 in
theorem setUserEMode_is : setUserEModeFn.Is := Fn.is_of_test (by decide +kernel)

/-- `setUserEModeOnBehalfOf(uint8,address)` -/
def setUserEModeOnBehalfOfTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) 0xff) <|
  need (fits (cd 0x24) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .read (.sload (.hash2 caller (.hash2 (low' (cd 0x24) B160) (.lit 0x3c)))) 1 <|
  .branch (low 0xff (.var 1)) (
    .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 3 0 <|
    .branch (.var 3) (
      refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
      need (fits (.rload 0 (.lit 0)) B160) <|
      .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) 4 <|
      need (.var 4) <|
      .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) [head 0x1eb87a9c, .word (.lit 0x34),
          .word (.lit 0x36), .word (.lit 0x37), .word (.lit 0x38),
          .word (.hash2 (low B160 (low B160 (cd 0x24))) (.lit 0x35)), .word (low B160 (cd 0x24)),
          .word (low B160 (.rload 0 (.lit 0))), .word (low 0xff (cd 4))] 6 1 <|
      .branch (.var 6) (
        .tstore G (.lit 0) <|
        .stop []) <|
      passOn 1) <|
    passOn 0) <|
  error 0xabd80224

def setUserEModeOnBehalfOfFn : Fn where
  selector := 0x4ba06814
  tree := setUserEModeOnBehalfOfTree

set_option maxRecDepth 100000 in
theorem setUserEModeOnBehalfOf_is : setUserEModeOnBehalfOfFn.Is := Fn.is_of_test (by decide +kernel)

/-- `approvePositionManager(address,bool)` -/
def approvePositionManagerTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) B160) <|
  need (isBool (cd 0x24)) <|
  .read (.sload (.hash2 (low' (cd 4) B160) (.hash2 caller (.lit 0x3c)))) 0 <|
  .branch (.bin .sub (flag (low' (.var 0) 0xff)) (flag (cd 0x24))) (
    .read (.sload (.hash2 (low' (cd 4) B160) (.hash2 caller (.lit 0x3c)))) 1 <|
    .sstore (.hash2 (low' (cd 4) B160) (.hash2 caller (.lit 0x3c))) (.bin .or (flag (cd 0x24)) (.bin .and (.lit
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var 1))) <|
    .branch (cd 0x24) (
      .log [(.lit 0x540e692f36c2fa13e7583c4deeffd91ce6bc04f91e7d84f295d9d858372875fc), caller,
          (low' (cd 4) B160)] [] <|
      .stop []) <|
    .log [(.lit 0x8c92c3870d10c79e9673fecea8f4ff261f8e6b661067d9ca63fd777882bff15), caller, (low' (cd 4) B160)] [] <|
    .stop []) <|
  .stop []

def approvePositionManagerFn : Fn where
  selector := 0xb8caa7c5
  tree := approvePositionManagerTree

set_option maxRecDepth 100000 in
theorem approvePositionManager_is : approvePositionManagerFn.Is := Fn.is_of_test (by decide +kernel)

/-- `renouncePositionManagerRole(address)` -/
def renouncePositionManagerRoleTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (.hash2 caller (.hash2 (low' (cd 4) B160) (.lit 0x3c)))) 0 <|
  .branch (.bin .sub (.lit 0) (flag (low 0xff (.var 0)))) (
    .read (.sload (.hash2 caller (.hash2 (low' (cd 4) B160) (.lit 0x3c)))) 1 <|
    .sstore (.hash2 caller (.hash2 (low' (cd 4) B160) (.lit 0x3c))) (.bin .and (.lit
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var 1)) <|
    .log [(.lit 0x8c92c3870d10c79e9673fecea8f4ff261f8e6b661067d9ca63fd777882bff15), (low' (cd 4) B160), caller] [] <|
    .stop []) <|
  .stop []

def renouncePositionManagerRoleFn : Fn where
  selector := 0xfea149a6
  tree := renouncePositionManagerRoleTree

set_option maxRecDepth 100000 in
theorem renouncePositionManagerRole_is : renouncePositionManagerRoleFn.Is := Fn.is_of_test (by decide +kernel)

/-- `multicall(bytes[])` -/
def multicallTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  refuse (.bin .gt (cd 4) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 4)) size) <|
  refuse (.bin .gt (.cdload (plus 4 (cd 4))) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 4) (.bin .shl (.lit 5) (.cdload (plus 4 (cd 4)))))) size) <|
  .branch (.cdload (plus 4 (cd 4))) (.goto 0 [(.lit 0xc0), (.cdload (plus 4 (cd 4))), (.lit 0xa0), (.lit 0x80),
      (.lit 0x60), (.cdload (plus 4 (cd 4))), (plus 0x24 (cd 4)), (.lit 0x90f), (.bin .shr (.lit 0xe0) (cd 0))]) <|
  .goto 1 [(.lit 0), (.lit 0x80), (.lit 0xa0), (.cdload (plus 4 (cd 4))), (plus 0x24 (cd 4)), (.lit 0x90f),
      (.bin .shr (.lit 0xe0) (cd 0))]

/-- From the loop at `0x2f33`. -/
def multicallLoop0 : Tree :=
  .branch (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (.var 1)) (.goto 0 [(plus 0x20
      (.var 0)), (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (.var 1)), (.lit 0xa0),
      (.lit 0x80), (.lit 0x60), (.var 5), (.var 6), (.lit 0x90f), (.var 8)]) <|
  .goto 1 [(.lit 0), (.lit 0x80), (.lit 0xa0), (.var 5), (.var 6), (.lit 0x90f), (.var 8)]

/-- From the loop at `0x2f4d`. -/
def multicallLoop1 : Tree :=
  .branch (.bin .lt (.var 0) (.var 3)) (
    need (.bin .slt (.cdload (.bin .add (.var 4) (.bin .mul (.lit 0x20) (.var 0)))) (plus
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1 (.bin .sub size (.var 4)))) <|
    refuse (.bin .gt (.cdload (.bin .add (.var 4) (.cdload (.bin .add (.var 4) (.bin .mul (.lit 0x20) (.var 0))))))
        (.lit 0xffffffffffffffff)) <|
    refuse (.bin .sgt (plus 0x20 (.bin .add (.var 4) (.cdload (.bin .add (.var 4) (.bin .mul (.lit 0x20) (.var
        0)))))) (.bin .sub size (.cdload (.bin .add (.var 4) (.cdload (.bin .add (.var 4) (.bin .mul (.lit 0x20)
        (.var 0)))))))) <|
    .call .delegatecall (low B160 this) [.src (.ret 4) (.lit 0) (.bin .sub (plus 0x20 (.bin .add (.bin .add (.bin
        .add (.var 8) (.cdload (.bin .add (.var 4) (.cdload (.bin .add (.var 4) (.bin .mul (.lit 0x20) (.var
        0))))))) (.var 9)) (.var 11))) (.var 12))] 14 5 <|
    .branch (.bin .eq (.rsize 5) (.lit 0)) (
      .branch (.var 14) (
        .branch (.var 15) (
          .branch (.bin .lt (.var 0) (.var 16)) (.goto 1 [(plus 1 (.var 0)), (.lit 0x80), (.lit 0xa0), (.var 3),
              (.var 4), (.lit 0x90f), (.var 6)]) <|
          .revert [head 0x4e487b71, .word (.lit 0x32)]) <|
        .read (.codesize (low' this B160)) 16 <|
        .branch (.var 16) (
          .branch (.bin .lt (.var 0) (.var 17)) (.goto 1 [(plus 1 (.var 0)), (.lit 0x80), (.lit 0xa0), (.var 3),
              (.var 4), (.lit 0x90f), (.var 6)]) <|
          .revert [head 0x4e487b71, .word (.lit 0x32)]) <|
        .revert [.src (.ret 6) (.lit 0) (.bin .sub (plus 0x24 (.var 17)) (.var 18))]) <|
      .branch (.var 15) (.revert [.src (.ret 6) (.lit 0) (.var 16)]) <|
      .revert [.src (.ret 6) (.lit 0) (.bin .sub (plus 4 (.var 16)) (.var 17))]) <|
    .branch (.var 14) (
      .branch (.rsize 5) (
        .branch (.bin .lt (.var 0) (.var 16)) (.goto 1 [(plus 1 (.var 0)), (.lit 0x80), (.lit 0xa0), (.var 3),
            (.var 4), (.lit 0x90f), (.var 6)]) <|
        .revert [head 0x4e487b71, .word (.lit 0x32)]) <|
      .read (.codesize (low' this B160)) 16 <|
      .branch (.var 16) (
        .branch (.bin .lt (.var 0) (.var 17)) (.goto 1 [(plus 1 (.var 0)), (.lit 0x80), (.lit 0xa0), (.var 3),
            (.var 4), (.lit 0x90f), (.var 6)]) <|
        .revert [head 0x4e487b71, .word (.lit 0x32)]) <|
      .revert [.src (.ret 6) (.lit 0) (.bin .sub (plus 0x24 (.var 17)) (.var 18))]) <|
    .branch (.rsize 5) (passOn 5) <|
    .revert [.src (.ret 6) (.lit 0) (.bin .sub (plus 4 (.var 16)) (.var 17))]) <|
  .goto 2 [(.lit 0), (.lit 0xc0), (.var 9), (plus 0x40 (.var 8)),
      (plus 0x40 (.bin .add (.var 8) (.bin .shl (.lit 5) (.var 9)))), (.lit 0), (.var 8), (.lit 0xa0),
      (.lit 0x420), (.var 6)]

/-- From the loop at `0x4921`. -/
def multicallLoop2 : Tree :=
  .branch (.bin .lt (.var 0) (.var 2)) (.goto 2 [(plus 1 (.var 0)), (plus 0x20 (.var 1)), (.var 2),
      (plus 0x20 (.var 3)), (plus 0x20 (.bin .add (.var 4) (.bin .and (plus 0x1f (.var 12)) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)))), (.lit 0), (.var 6), (.lit 0xa0),
      (.lit 0x420), (.var 9)]) <|
  .stop [.src (.ret 2) (.lit 0) (.bin .sub (.var 4) (.var 11))]

def multicallFn : Fn where
  selector := 0xac9650d8
  tree := multicallTree
  loops := [(⟨0x2f33, [none, none, some 0xa0, some 0x80, some 0x60, none, none, some 0x90f, none]⟩, multicallLoop0),
    (⟨0x2f4d, [none, some 0x80, some 0xa0, none, none, some 0x90f, none]⟩, multicallLoop1),
    (⟨0x4921, [none, none, none, none, none, some 0, none, some 0xa0, some 0x420, none]⟩, multicallLoop2)]

set_option maxRecDepth 100000 in
theorem multicall_is : multicallFn.Is := Fn.is_of_test (by decide +kernel)

/-- `mintToTreasury(address[])` -/
def mintToTreasuryTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  refuse (.bin .gt (cd 4) (.lit 0xffffffffffffffff)) <|
  need (.bin .slt (plus 0x23 (cd 4)) size) <|
  refuse (.bin .gt (.cdload (plus 4 (cd 4))) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .gt (plus 0x24 (.bin .add (cd 4) (.bin .shl (.lit 5) (.cdload (plus 4 (cd 4)))))) size) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .goto 0 [(.lit 0), (.lit 0xe4), (plus 0x24 (cd 4)), (.lit 0), (.lit 0x84), (.cdload (plus 4 (cd 4))),
      (plus 0x24 (cd 4)), (.lit 0x34), (.lit 0x1de1), (.lit 0x48c2ca8c),
      (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b), (.cdload (plus 4 (cd 4))), (plus 0x24 (cd 4)),
      (.lit 0x40c), (.bin .shr (.lit 0xe0) (cd 0))]

/-- From the loop at `0x5149`. -/
def mintToTreasuryLoop0 : Tree :=
  .branch (.bin .lt (.var 0) (.var 5)) (
    need (fits (.cdload (.var 2)) B160) <|
    .goto 0 [(plus 1 (.var 0)), (plus 0x20 (.var 1)), (plus 0x20 (.var 2)), (.lit 0), (.lit 0x84), (.var 5),
        (.var 6), (.lit 0x34), (.lit 0x1de1), (.lit 0x48c2ca8c), (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b),
        (.var 11), (.var 12), (.lit 0x40c), (.var 14)]) <|
  .read (.codesize (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b)) 17 <|
  need (.var 17) <|
  .call .delegatecall (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b) [.src (.ret 2) (.lit 0) (.bin .sub (.var 1)
      (.var 16))] 19 3 <|
  .branch (.var 19) (
    .tstore G (.lit 0) <|
    .stop []) <|
  passOn 3

def mintToTreasuryFn : Fn where
  selector := 0x9cd19996
  tree := mintToTreasuryTree
  loops := [(⟨0x5149, [none, none, none, some 0, some 0x84, none, none, some 0x34, some 0x1de1, some 0x48c2ca8c,
      some 0xd70593841c57cbaa04957cc3eace95708e48853b, none, none, some 0x40c, none]⟩, mintToTreasuryLoop0)]

set_option maxRecDepth 100000 in
theorem mintToTreasury_is : mintToTreasuryFn.Is := Fn.is_of_test (by decide +kernel)

/-- `initialize(address)` -/
def initializeTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (.lit 1)) 0 <|
  .branch (low 0xff (.var 0)) (
    .read (.sload (.lit 1)) 1 <|
    .branch (low 0xff (.var 1)) (
      .branch (.bin .eq (low B160 (cd 4)) (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)) (.stop []) <|
      error 0x3b175b87) <|
    .read (.sload (.lit 1)) 2 <|
    .sstore (.lit 1) (.bin .or (.lit 1) (.bin .and (.lit
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var 2))) <|
    .sstore (.lit 0) (.lit 0xc) <|
    .branch (.bin .eq (low B160 (cd 4)) (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)) (
      .read (.sload (.lit 1)) 3 <|
      .sstore (.lit 1) (.bin .and (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var
          3)) <|
      .stop []) <|
    error 0x3b175b87) <|
  .read (.codesize this) 1 <|
  .branch (.var 1) (
    .read (.sload (.lit 0)) 2 <|
    .branch (.bin .gt (.lit 0xc) (.var 2)) (
      .read (.sload (.lit 1)) 3 <|
      .branch (low 0xff (.var 3)) (
        .branch (.bin .eq (low B160 (cd 4)) (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)) (.stop []) <|
        error 0x3b175b87) <|
      .read (.sload (.lit 1)) 4 <|
      .sstore (.lit 1) (.bin .or (.lit 1) (.bin .and (.lit
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var 4))) <|
      .sstore (.lit 0) (.lit 0xc) <|
      .branch (.bin .eq (low B160 (cd 4)) (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)) (
        .read (.sload (.lit 1)) 5 <|
        .sstore (.lit 1) (.bin .and (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var
            5)) <|
        .stop []) <|
      error 0x3b175b87) <|
    .revert [head 0x8c379a0, .word (.lit 0x20), .word (.lit 0x2e),
        .word (.lit 0x436f6e747261637420696e7374616e63652068617320616c7265616479206265),
        .word (.lit 0x656e20696e697469616c697a6564000000000000000000000000000000000000)]) <|
  .read (.sload (.lit 1)) 2 <|
  .branch (low 0xff (.var 2)) (
    .branch (.bin .eq (low B160 (cd 4)) (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)) (.stop []) <|
    error 0x3b175b87) <|
  .read (.sload (.lit 1)) 3 <|
  .sstore (.lit 1) (.bin .or (.lit 1) (.bin .and (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var 3))) <|
  .sstore (.lit 0) (.lit 0xc) <|
  .branch (.bin .eq (low B160 (cd 4)) (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)) (
    .read (.sload (.lit 1)) 4 <|
    .sstore (.lit 1) (.bin .and (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00) (.var 4)) <|
    .stop []) <|
  error 0x3b175b87

def initializeFn : Fn where
  selector := 0xc4d66de8
  tree := initializeTree

set_option maxRecDepth 100000 in
theorem initialize_is : initializeFn.Is := Fn.is_of_test (by decide +kernel)

/-- `rescueTokens(address,address,uint256)` -/
def rescueTokensTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x60)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x24) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x707cd716] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .call .staticcall (low B160 (.rload 0 (.lit 0))) [head 0x7be53ca1, .word (low' caller B160)] 4 1 <|
    .branch (.var 4) (
      refuse (.bin .slt (.rsize 1) (.lit 0x20)) <|
      need (isBool (.rload 1 (.lit 0))) <|
      .branch (.rload 1 (.lit 0)) (
        .read (.codesize (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b)) 5 <|
        need (.var 5) <|
        .call .delegatecall (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b) [head 0x87b322b2,
            .word (low' (cd 4) B160), .word (low' (cd 0x24) B160), .word (cd 0x44)] 7 2 <|
        .branch (.var 7) (.stop []) <|
        passOn 2) <|
      error 0xcdd36a97) <|
    passOn 1) <|
  passOn 0

def rescueTokensFn : Fn where
  selector := 0xcea9d26f
  tree := rescueTokensTree

set_option maxRecDepth 100000 in
theorem rescueTokens_is : rescueTokensFn.Is := Fn.is_of_test (by decide +kernel)

/-- `eliminateReserveDeficit(address,uint256)` -/
def eliminateReserveDeficitTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x21f8a721,
      .word (.lit 0x554d4252454c4c41000000000000000000000000000000000000000000000000)] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .call .delegatecall (.lit 0x96d5686812e33ab509eccdb38c89d15607b2a413) [head 0x7e9e608c, .word (.lit 0x34),
          .word (.hash2 caller (.lit 0x35)), .word (low B160 caller), .word (low B160 (low B160 (cd 4))),
          .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x24)] 4 1 <|
      .branch (.var 4) (
        refuse (.bin .slt (.rsize 1) (.lit 0x20)) <|
        .tstore G (.lit 0) <|
        .stop [.word (.rload 1 (.lit 0))]) <|
      passOn 1) <|
    error 0xc45a7cdd) <|
  passOn 0

def eliminateReserveDeficitFn : Fn where
  selector := 0xa1d2f3c4
  tree := eliminateReserveDeficitTree

set_option maxRecDepth 100000 in
theorem eliminateReserveDeficit_is : eliminateReserveDeficitFn.Is := Fn.is_of_test (by decide +kernel)

end AaveV3EthereumVerify.Proofs.Pool
