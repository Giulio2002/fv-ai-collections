import AaveV3EthereumVerify.Proofs.Pool.Setup

/-!
# All that the code does: the views that compute, call out or have a loop (`AaveV3EthereumVerify.Proofs.Pool.Trees.Views`)

Written by `tools/write_trees.py` from what the executor finds. Each theorem `*_is` lets the kernel run the executor
on the bytecode and compare.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Proofs.Sym

/-- `getReserveData(address)` -/
def getReserveDataTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (.hash2 (low B160 (cd 4)) (.lit 0x34))) 0 <|
  .read (.sload (plus 1 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 1 <|
  .read (.sload (plus 2 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 2 <|
  .read (.sload (plus 3 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 3 <|
  .read (.sload (plus 4 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 4 <|
  .read (.sload (plus 6 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 5 <|
  .read (.sload (plus 8 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 6 <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x21f8a721,
      .word (.lit 0x4d4f434b5f535441424c455f4445425400000000000000000000000000000000)] 8 0 <|
  .branch (.var 8) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .stop [.word (.var 0), .word (low 0xffffffffffffffffffffffffffffffff (low' (.var 1)
        0xffffffffffffffffffffffffffffffff)),
        .word (low 0xffffffffffffffffffffffffffffffff (low 0xffffffffffffffffffffffffffffffff (.bin .div (.var 1)
        (.lit 0x100000000000000000000000000000000)))),
        .word (low 0xffffffffffffffffffffffffffffffff (low 0xffffffffffffffffffffffffffffffff (.var 2))),
        .word (low 0xffffffffffffffffffffffffffffffff (low 0xffffffffffffffffffffffffffffffff (.bin .div (.var 2)
        (.lit 0x100000000000000000000000000000000)))), .word (.lit 0),
        .word (low 0xffffffffff (low 0xffffffffff (.bin .div (.var 3) (.lit
        0x100000000000000000000000000000000)))),
        .word (low 0xffff (low 0xffff (.bin .div (.var 3) (.lit 0x1000000000000000000000000000000000000000000)))),
        .word (low B160 (low B160 (.var 4))), .word (low B160 (low B160 (.rload 0 (.lit 0)))),
        .word (low B160 (low B160 (.var 5))), .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb),
        .word (low 0xffffffffffffffffffffffffffffffff (low 0xffffffffffffffffffffffffffffffff (.var 6))),
        .word (.lit 0), .word (.lit 0)]) <|
  passOn 0

def getReserveDataFn : Fn where
  selector := 0x35ea6a75
  tree := getReserveDataTree

set_option maxRecDepth 100000 in
theorem getReserveData_is : getReserveDataFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getUserAccountData(address)` -/
def getUserAccountDataTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (.hash2 (low B160 (low B160 (cd 4))) (.lit 0x35))) 0 <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .read (.sload (.hash2 (low B160 (cd 4)) (.lit 0x38))) 3 <|
    .call .delegatecall (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b) [head 0x26ec273f, .word (.lit 0x34),
        .word (.lit 0x36), .word (.lit 0x37), .word (.var 0), .word (low B160 (low B160 (cd 4))),
        .word (low B160 (low B160 (.rload 0 (.lit 0)))), .word (low' (low 0xff (.var 3)) 0xff)] 5 1 <|
    .branch (.var 5) (
      refuse (.bin .slt (.rsize 1) (.lit 0xc0)) <|
      .stop [.word (.rload 1 (.lit 0)), .word (.rload 1 (.lit 0x20)), .word (.rload 1 (.lit 0x40)),
          .word (.rload 1 (.lit 0x60)), .word (.rload 1 (.lit 0x80)), .word (.rload 1 (.lit 0xa0))]) <|
    passOn 1) <|
  passOn 0

def getUserAccountDataFn : Fn where
  selector := 0xbf92857c
  tree := getUserAccountDataTree

set_option maxRecDepth 100000 in
theorem getUserAccountData_is : getUserAccountDataFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getReserveNormalizedVariableDebt(address)` -/
def getReserveNormalizedVariableDebtTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (plus 3 (.hash2 (low' (cd 4) B160) (.lit 0x34)))) 0 <|
  .branch (.bin .sub (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000))) (.env
      .timestamp)) (
    .read (.sload (plus 2 (.hash2 (low' (cd 4) B160) (.lit 0x34)))) 1 <|
    .branch (.bin .gt (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit
        0x100000000000000000000000000000000))) 0xffffffffff)) (.env .timestamp)) (.revert [head 0x4e487b71,
        .word (.lit 0x11)]) <|
    .branch (.bin .sub (.lit 0) (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit
        0x100000000000000000000000000000000))) 0xffffffffff))) (
      need (.bin .or (.un .iszero (.bin .gt (.bin .div (.bin .mul (low' (.bin .div (.var 1) (.lit
          0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp)
          (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff)))
          (.lit 0x1e13380)) (.bin .div (.lit 0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff)
          (.bin .div (.bin .div (.bin .mul (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000))
          0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var
          0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff))) (.lit 0x1e13380)) (.lit 6))))) (.un
          .iszero (.bin .div (.bin .div (.bin .mul (low' (.bin .div (.var 1) (.lit
          0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp)
          (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff)))
          (.lit 0x1e13380)) (.lit 6)))) <|
      need (.bin .or (.un .iszero (.bin .gt (.bin .div (.bin .mul (low' (.bin .div (.var 1) (.lit
          0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp)
          (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff)))
          (.lit 0x1e13380)) (.bin .div (.lit 0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff)
          (.bin .add (.bin .div (.bin .div (.bin .mul (low' (.bin .div (.var 1) (.lit
          0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp)
          (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff)))
          (.lit 0x1e13380)) (.lit 2)) (.bin .div (plus 0x19d971e4fe8401e74000000 (.bin .mul (.bin .div (.bin .mul
          (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff)
          (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit
          0x100000000000000000000000000000000))) 0xffffffffff))) (.lit 0x1e13380)) (.bin .div (.bin .div (.bin .mul
          (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff)
          (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit
          0x100000000000000000000000000000000))) 0xffffffffff))) (.lit 0x1e13380)) (.lit 6)))) (.lit
          0x33b2e3c9fd0803ce8000000)))))) (.un .iszero (.bin .add (.bin .div (.bin .div (.bin .mul (low' (.bin .div
          (.var 1) (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env
          .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000)))
          0xffffffffff))) (.lit 0x1e13380)) (.lit 2)) (.bin .div (plus 0x19d971e4fe8401e74000000 (.bin .mul (.bin
          .div (.bin .mul (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000))
          0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var
          0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff))) (.lit 0x1e13380)) (.bin .div (.bin .div
          (.bin .mul (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000))
          0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var
          0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff))) (.lit 0x1e13380)) (.lit 6)))) (.lit
          0x33b2e3c9fd0803ce8000000))))) <|
      need (.bin .or (.un .iszero (.bin .gt (plus 0x33b2e3c9fd0803ce8000000 (.bin .add (.bin .div (plus
          0x19d971e4fe8401e74000000 (.bin .mul (.bin .div (.bin .mul (low' (.bin .div (.var 1) (.lit
          0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp)
          (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff)))
          (.lit 0x1e13380)) (.bin .add (.bin .div (.bin .div (.bin .mul (low' (.bin .div (.var 1) (.lit
          0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp)
          (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff)))
          (.lit 0x1e13380)) (.lit 2)) (.bin .div (plus 0x19d971e4fe8401e74000000 (.bin .mul (.bin .div (.bin .mul
          (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff)
          (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit
          0x100000000000000000000000000000000))) 0xffffffffff))) (.lit 0x1e13380)) (.bin .div (.bin .div (.bin .mul
          (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff)
          (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit
          0x100000000000000000000000000000000))) 0xffffffffff))) (.lit 0x1e13380)) (.lit 6)))) (.lit
          0x33b2e3c9fd0803ce8000000))))) (.lit 0x33b2e3c9fd0803ce8000000)) (.bin .div (.bin .mul (low' (.bin .div
          (.var 1) (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env
          .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000)))
          0xffffffffff))) (.lit 0x1e13380)))) (.bin .div (.lit
          0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff) (low' (.var 1)
          0xffffffffffffffffffffffffffffffff)))) (.un .iszero (low' (.var 1) 0xffffffffffffffffffffffffffffffff))) <|
      .stop [.word (.bin .div (plus 0x19d971e4fe8401e74000000 (.bin .mul (plus 0x33b2e3c9fd0803ce8000000 (.bin .add
          (.bin .div (plus 0x19d971e4fe8401e74000000 (.bin .mul (.bin .div (.bin .mul (low' (.bin .div (.var 1)
          (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env
          .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000)))
          0xffffffffff))) (.lit 0x1e13380)) (.bin .add (.bin .div (.bin .div (.bin .mul (low' (.bin .div (.var 1)
          (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env
          .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000)))
          0xffffffffff))) (.lit 0x1e13380)) (.lit 2)) (.bin .div (plus 0x19d971e4fe8401e74000000 (.bin .mul (.bin
          .div (.bin .mul (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000))
          0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var
          0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff))) (.lit 0x1e13380)) (.bin .div (.bin .div
          (.bin .mul (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000))
          0xffffffffffffffffffffffffffffffff) (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var
          0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff))) (.lit 0x1e13380)) (.lit 6)))) (.lit
          0x33b2e3c9fd0803ce8000000))))) (.lit 0x33b2e3c9fd0803ce8000000)) (.bin .div (.bin .mul (low' (.bin .div
          (.var 1) (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff) (.bin .sub (.env
          .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000)))
          0xffffffffff))) (.lit 0x1e13380)))) (low' (.var 1) 0xffffffffffffffffffffffffffffffff))) (.lit
          0x33b2e3c9fd0803ce8000000))]) <|
    need (.bin .or (.un .iszero (.bin .gt (.lit 0x33b2e3c9fd0803ce8000000) (.bin .div (.lit
        0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff) (low' (.var 1)
        0xffffffffffffffffffffffffffffffff)))) (.un .iszero (low' (.var 1) 0xffffffffffffffffffffffffffffffff))) <|
    .stop [.word (.bin .div (plus 0x19d971e4fe8401e74000000 (.bin .mul (.lit 0x33b2e3c9fd0803ce8000000) (low' (.var
        1) 0xffffffffffffffffffffffffffffffff))) (.lit 0x33b2e3c9fd0803ce8000000))]) <|
  .read (.sload (plus 2 (.hash2 (low' (cd 4) B160) (.lit 0x34)))) 1 <|
  .stop [.word (low 0xffffffffffffffffffffffffffffffff (.var 1))]

def getReserveNormalizedVariableDebtFn : Fn where
  selector := 0x386497fd
  tree := getReserveNormalizedVariableDebtTree

set_option maxRecDepth 100000 in
theorem getReserveNormalizedVariableDebt_is : getReserveNormalizedVariableDebtFn.Is :=
  Fn.is_of_test (by decide +kernel)

/-- `getReserveNormalizedIncome(address)` -/
def getReserveNormalizedIncomeTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (plus 3 (.hash2 (low' (cd 4) B160) (.lit 0x34)))) 0 <|
  .branch (.bin .sub (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000))) (.env
      .timestamp)) (
    .read (.sload (plus 1 (.hash2 (low' (cd 4) B160) (.lit 0x34)))) 1 <|
    .branch (.bin .gt (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit
        0x100000000000000000000000000000000))) 0xffffffffff)) (.env .timestamp)) (.revert [head 0x4e487b71,
        .word (.lit 0x11)]) <|
    .branch (.bin .or (.bin .eq (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit
        0x100000000000000000000000000000000))) 0xffffffffff)) (.bin .div (.bin .mul (.bin .sub (.env .timestamp)
        (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000))) 0xffffffffff))
        (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff))
        (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff)))
        (.un .iszero (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000))
        0xffffffffffffffffffffffffffffffff))) (
      need (.bin .or (.un .iszero (.bin .gt (plus 0x33b2e3c9fd0803ce8000000 (.bin .div (.bin .mul (.bin .sub (.env
          .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit 0x100000000000000000000000000000000)))
          0xffffffffff)) (low' (.bin .div (.var 1) (.lit 0x100000000000000000000000000000000))
          0xffffffffffffffffffffffffffffffff)) (.lit 0x1e13380))) (.bin .div (.lit
          0xfffffffffffffffffffffffffffffffffffffffffe6268e1b017bfe18bffffff) (low' (.var 1)
          0xffffffffffffffffffffffffffffffff)))) (.un .iszero (low' (.var 1) 0xffffffffffffffffffffffffffffffff))) <|
      .stop [.word (.bin .div (plus 0x19d971e4fe8401e74000000 (.bin .mul (plus 0x33b2e3c9fd0803ce8000000 (.bin .div
          (.bin .mul (.bin .sub (.env .timestamp) (low' (low 0xffffffffff (.bin .div (.var 0) (.lit
          0x100000000000000000000000000000000))) 0xffffffffff)) (low' (.bin .div (.var 1) (.lit
          0x100000000000000000000000000000000)) 0xffffffffffffffffffffffffffffffff)) (.lit 0x1e13380))) (low' (.var
          1) 0xffffffffffffffffffffffffffffffff))) (.lit 0x33b2e3c9fd0803ce8000000))]) <|
    .revert [head 0x4e487b71, .word (.lit 0x11)]) <|
  .read (.sload (plus 1 (.hash2 (low' (cd 4) B160) (.lit 0x34)))) 1 <|
  .stop [.word (low 0xffffffffffffffffffffffffffffffff (.var 1))]

def getReserveNormalizedIncomeFn : Fn where
  selector := 0xd15e0053
  tree := getReserveNormalizedIncomeTree

set_option maxRecDepth 100000 in
theorem getReserveNormalizedIncome_is : getReserveNormalizedIncomeFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getEModeCategoryLabel(uint8)` -/
def getEModeCategoryLabelTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xff) <|
  .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 0 <|
  .branch (.bin .and (.var 0) (.lit 1)) (
    .branch (.bin .sub (.bin .and (.var 0) (.lit 1)) (.bin .lt (.bin .shr (.lit 1) (.var 0)) (.lit 0x20))) (
      .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 1 <|
      .branch (.bin .and (.var 1) (.lit 1)) (
        .branch (.bin .sub (.bin .and (.var 1) (.lit 1)) (.bin .lt (.bin .shr (.lit 1) (.var 1)) (.lit 0x20))) (
          .branch (.bin .shr (.lit 1) (.var 1)) (
            .branch (.bin .lt (.lit 0x1f) (.bin .shr (.lit 1) (.var 1))) (.goto 0 [(.lit 0xa0),
                (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
                (plus 0xa0 (.bin .shr (.lit 1) (.var 1))), (.bin .shr (.lit 1) (.var 0)),
                (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (.lit 0x80), (.lit 0x60), (cd 4), (.lit 0x53c),
                (.bin .shr (.lit 0xe0) (cd 0))]) <|
            .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 2 <|
            .stop [.word (.lit 0x20), .word (.bin .shr (.lit 1) (.var 0)),
                .src (.ret 0) (.lit 0) (.bin .shr (.lit 1) (.var 0)),
                .zeros (.bin .sub (.bin .and (plus 0x1f (.bin .shr (.lit 1) (.var 0))) (.lit
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.bin .shr (.lit 1) (.var
                0)))]) <|
          .stop [.word (.lit 0x20), .word (.bin .shr (.lit 1) (.var 0)),
              .src (.ret 0) (.lit 0) (.bin .shr (.lit 1) (.var 0)),
              .zeros (.bin .sub (.bin .and (plus 0x1f (.bin .shr (.lit 1) (.var 0))) (.lit
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.bin .shr (.lit 1) (.var 0)))]) <|
        .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
      .branch (.bin .sub (.bin .and (.var 1) (.lit 1)) (.bin .lt (low' (.bin .shr (.lit 1) (.var 1)) 0x7f) (.lit
          0x20))) (
        .branch (low' (.bin .shr (.lit 1) (.var 1)) 0x7f) (
          .branch (.bin .lt (.lit 0x1f) (low' (.bin .shr (.lit 1) (.var 1)) 0x7f)) (.goto 0 [(.lit 0xa0),
              (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
              (plus 0xa0 (low' (.bin .shr (.lit 1) (.var 1)) 0x7f)), (.bin .shr (.lit 1) (.var 0)),
              (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (.lit 0x80), (.lit 0x60), (cd 4), (.lit 0x53c),
              (.bin .shr (.lit 0xe0) (cd 0))]) <|
          .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 2 <|
          .stop [.word (.lit 0x20), .word (.bin .shr (.lit 1) (.var 0)),
              .src (.ret 0) (.lit 0) (.bin .shr (.lit 1) (.var 0)),
              .zeros (.bin .sub (.bin .and (plus 0x1f (.bin .shr (.lit 1) (.var 0))) (.lit
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.bin .shr (.lit 1) (.var 0)))]) <|
        .stop [.word (.lit 0x20), .word (.bin .shr (.lit 1) (.var 0)),
            .src (.ret 0) (.lit 0) (.bin .shr (.lit 1) (.var 0)),
            .zeros (.bin .sub (.bin .and (plus 0x1f (.bin .shr (.lit 1) (.var 0))) (.lit
            0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.bin .shr (.lit 1) (.var 0)))]) <|
      .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
    .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
  .branch (.bin .sub (.bin .and (.var 0) (.lit 1)) (.bin .lt (low' (.bin .shr (.lit 1) (.var 0)) 0x7f) (.lit 0x20))) (
    .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 1 <|
    .branch (.bin .and (.var 1) (.lit 1)) (
      .branch (.bin .sub (.bin .and (.var 1) (.lit 1)) (.bin .lt (.bin .shr (.lit 1) (.var 1)) (.lit 0x20))) (
        .branch (.bin .shr (.lit 1) (.var 1)) (
          .branch (.bin .lt (.lit 0x1f) (.bin .shr (.lit 1) (.var 1))) (.goto 0 [(.lit 0xa0),
              (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))), (plus 0xa0 (.bin .shr (.lit 1) (.var 1))),
              (low' (.bin .shr (.lit 1) (.var 0)) 0x7f), (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
              (.lit 0x80), (.lit 0x60), (cd 4), (.lit 0x53c), (.bin .shr (.lit 0xe0) (cd 0))]) <|
          .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 2 <|
          .stop [.word (.lit 0x20), .word (low' (.bin .shr (.lit 1) (.var 0)) 0x7f),
              .src (.ret 0) (.lit 0) (low' (.bin .shr (.lit 1) (.var 0)) 0x7f),
              .zeros (.bin .sub (.bin .and (plus 0x1f (low' (.bin .shr (.lit 1) (.var 0)) 0x7f)) (.lit
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (low' (.bin .shr (.lit 1) (.var
              0)) 0x7f))]) <|
        .stop [.word (.lit 0x20), .word (low' (.bin .shr (.lit 1) (.var 0)) 0x7f),
            .src (.ret 0) (.lit 0) (low' (.bin .shr (.lit 1) (.var 0)) 0x7f),
            .zeros (.bin .sub (.bin .and (plus 0x1f (low' (.bin .shr (.lit 1) (.var 0)) 0x7f)) (.lit
            0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (low' (.bin .shr (.lit 1) (.var
            0)) 0x7f))]) <|
      .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
    .branch (.bin .sub (.bin .and (.var 1) (.lit 1)) (.bin .lt (low' (.bin .shr (.lit 1) (.var 1)) 0x7f) (.lit
        0x20))) (
      .branch (low' (.bin .shr (.lit 1) (.var 1)) 0x7f) (
        .branch (.bin .lt (.lit 0x1f) (low' (.bin .shr (.lit 1) (.var 1)) 0x7f)) (.goto 0 [(.lit 0xa0),
            (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
            (plus 0xa0 (low' (.bin .shr (.lit 1) (.var 1)) 0x7f)), (low' (.bin .shr (.lit 1) (.var 0)) 0x7f),
            (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (.lit 0x80), (.lit 0x60), (cd 4), (.lit 0x53c),
            (.bin .shr (.lit 0xe0) (cd 0))]) <|
        .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 2 <|
        .stop [.word (.lit 0x20), .word (low' (.bin .shr (.lit 1) (.var 0)) 0x7f),
            .src (.ret 0) (.lit 0) (low' (.bin .shr (.lit 1) (.var 0)) 0x7f),
            .zeros (.bin .sub (.bin .and (plus 0x1f (low' (.bin .shr (.lit 1) (.var 0)) 0x7f)) (.lit
            0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (low' (.bin .shr (.lit 1) (.var
            0)) 0x7f))]) <|
      .stop [.word (.lit 0x20), .word (low' (.bin .shr (.lit 1) (.var 0)) 0x7f),
          .src (.ret 0) (.lit 0) (low' (.bin .shr (.lit 1) (.var 0)) 0x7f),
          .zeros (.bin .sub (.bin .and (plus 0x1f (low' (.bin .shr (.lit 1) (.var 0)) 0x7f)) (.lit
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (low' (.bin .shr (.lit 1) (.var 0))
          0x7f))]) <|
    .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
  .revert [head 0x4e487b71, .word (.lit 0x22)]

/-- From the loop at `0x1296`. -/
def getEModeCategoryLabelLoop0 : Tree :=
  .read (.sload (.var 1)) 11 <|
  .branch (.bin .gt (.var 2) (plus 0x20 (.var 0))) (.goto 0 [(plus 0x20 (.var 0)), (plus 1 (.var 1)), (.var 2),
      (.var 3), (.var 4), (.lit 0x80), (.lit 0x60), (.var 7), (.lit 0x53c), (.var 9)]) <|
  .stop [.src (.ret 3) (.lit 0) (.bin .sub (plus 0x40 (.bin .add (.var 12) (.bin .and (plus 0x1f (.var 13)) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)))) (.var 14))]

def getEModeCategoryLabelFn : Fn where
  selector := 0x2083e183
  tree := getEModeCategoryLabelTree
  loops := [(⟨0x1296, [none, none, none, none, none, some 0x80, some 0x60, none, some 0x53c, none]⟩,
      getEModeCategoryLabelLoop0)]

set_option maxRecDepth 100000 in
theorem getEModeCategoryLabel_is : getEModeCategoryLabelFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getEModeCategoryData(uint8)` -/
def getEModeCategoryDataTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xff) <|
  .read (.sload (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) 0 <|
  .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 1 <|
  .branch (.bin .and (.var 1) (.lit 1)) (
    .branch (.bin .sub (.bin .and (.var 1) (.lit 1)) (.bin .lt (.bin .shr (.lit 1) (.var 1)) (.lit 0x20))) (
      .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 2 <|
      .branch (.bin .and (.var 2) (.lit 1)) (
        .branch (.bin .sub (.bin .and (.var 2) (.lit 1)) (.bin .lt (.bin .shr (.lit 1) (.var 2)) (.lit 0x20))) (
          .branch (.bin .shr (.lit 1) (.var 2)) (
            .branch (.bin .lt (.lit 0x1f) (.bin .shr (.lit 1) (.var 2))) (.goto 0 [(.lit 0x1e0),
                (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
                (plus 0x1e0 (.bin .shr (.lit 1) (.var 2))), (.bin .shr (.lit 1) (.var 1)),
                (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (.lit 0x1c0), (.lit 0x1a0), (.lit 0x120),
                (.hash2 (low' (cd 4) 0xff) (.lit 0x37)), (.lit 0x80), (cd 4), (.lit 0x76f),
                (.bin .shr (.lit 0xe0) (cd 0))]) <|
            .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 3 <|
            .stop [.word (.lit 0x20), .word (low' (low' (.var 0) 0xffff) 0xffff),
                .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x10000))) 0xffff),
                .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x100000000))) 0xffff), .word (.lit 0),
                .word (.lit 0xa0), .word (.bin .shr (.lit 1) (.var 1)),
                .src (.ret 0) (.lit 0) (.bin .shr (.lit 1) (.var 1)),
                .zeros (.bin .sub (.bin .and (plus 0x1f (.bin .shr (.lit 1) (.var 1))) (.lit
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.bin .shr (.lit 1) (.var
                1)))]) <|
          .stop [.word (.lit 0x20), .word (low' (low' (.var 0) 0xffff) 0xffff),
              .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x10000))) 0xffff),
              .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x100000000))) 0xffff), .word (.lit 0),
              .word (.lit 0xa0), .word (.bin .shr (.lit 1) (.var 1)),
              .src (.ret 0) (.lit 0) (.bin .shr (.lit 1) (.var 1)),
              .zeros (.bin .sub (.bin .and (plus 0x1f (.bin .shr (.lit 1) (.var 1))) (.lit
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.bin .shr (.lit 1) (.var 1)))]) <|
        .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
      .branch (.bin .sub (.bin .and (.var 2) (.lit 1)) (.bin .lt (low' (.bin .shr (.lit 1) (.var 2)) 0x7f) (.lit
          0x20))) (
        .branch (low' (.bin .shr (.lit 1) (.var 2)) 0x7f) (
          .branch (.bin .lt (.lit 0x1f) (low' (.bin .shr (.lit 1) (.var 2)) 0x7f)) (.goto 0 [(.lit 0x1e0),
              (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
              (plus 0x1e0 (low' (.bin .shr (.lit 1) (.var 2)) 0x7f)), (.bin .shr (.lit 1) (.var 1)),
              (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (.lit 0x1c0), (.lit 0x1a0), (.lit 0x120),
              (.hash2 (low' (cd 4) 0xff) (.lit 0x37)), (.lit 0x80), (cd 4), (.lit 0x76f),
              (.bin .shr (.lit 0xe0) (cd 0))]) <|
          .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 3 <|
          .stop [.word (.lit 0x20), .word (low' (low' (.var 0) 0xffff) 0xffff),
              .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x10000))) 0xffff),
              .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x100000000))) 0xffff), .word (.lit 0),
              .word (.lit 0xa0), .word (.bin .shr (.lit 1) (.var 1)),
              .src (.ret 0) (.lit 0) (.bin .shr (.lit 1) (.var 1)),
              .zeros (.bin .sub (.bin .and (plus 0x1f (.bin .shr (.lit 1) (.var 1))) (.lit
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.bin .shr (.lit 1) (.var 1)))]) <|
        .stop [.word (.lit 0x20), .word (low' (low' (.var 0) 0xffff) 0xffff),
            .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x10000))) 0xffff),
            .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x100000000))) 0xffff), .word (.lit 0),
            .word (.lit 0xa0), .word (.bin .shr (.lit 1) (.var 1)),
            .src (.ret 0) (.lit 0) (.bin .shr (.lit 1) (.var 1)),
            .zeros (.bin .sub (.bin .and (plus 0x1f (.bin .shr (.lit 1) (.var 1))) (.lit
            0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (.bin .shr (.lit 1) (.var 1)))]) <|
      .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
    .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
  .branch (.bin .sub (.bin .and (.var 1) (.lit 1)) (.bin .lt (low' (.bin .shr (.lit 1) (.var 1)) 0x7f) (.lit 0x20))) (
    .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 2 <|
    .branch (.bin .and (.var 2) (.lit 1)) (
      .branch (.bin .sub (.bin .and (.var 2) (.lit 1)) (.bin .lt (.bin .shr (.lit 1) (.var 2)) (.lit 0x20))) (
        .branch (.bin .shr (.lit 1) (.var 2)) (
          .branch (.bin .lt (.lit 0x1f) (.bin .shr (.lit 1) (.var 2))) (.goto 0 [(.lit 0x1e0),
              (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
              (plus 0x1e0 (.bin .shr (.lit 1) (.var 2))), (low' (.bin .shr (.lit 1) (.var 1)) 0x7f),
              (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (.lit 0x1c0), (.lit 0x1a0), (.lit 0x120),
              (.hash2 (low' (cd 4) 0xff) (.lit 0x37)), (.lit 0x80), (cd 4), (.lit 0x76f),
              (.bin .shr (.lit 0xe0) (cd 0))]) <|
          .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 3 <|
          .stop [.word (.lit 0x20), .word (low' (low' (.var 0) 0xffff) 0xffff),
              .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x10000))) 0xffff),
              .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x100000000))) 0xffff), .word (.lit 0),
              .word (.lit 0xa0), .word (low' (.bin .shr (.lit 1) (.var 1)) 0x7f),
              .src (.ret 0) (.lit 0) (low' (.bin .shr (.lit 1) (.var 1)) 0x7f),
              .zeros (.bin .sub (.bin .and (plus 0x1f (low' (.bin .shr (.lit 1) (.var 1)) 0x7f)) (.lit
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (low' (.bin .shr (.lit 1) (.var
              1)) 0x7f))]) <|
        .stop [.word (.lit 0x20), .word (low' (low' (.var 0) 0xffff) 0xffff),
            .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x10000))) 0xffff),
            .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x100000000))) 0xffff), .word (.lit 0),
            .word (.lit 0xa0), .word (low' (.bin .shr (.lit 1) (.var 1)) 0x7f),
            .src (.ret 0) (.lit 0) (low' (.bin .shr (.lit 1) (.var 1)) 0x7f),
            .zeros (.bin .sub (.bin .and (plus 0x1f (low' (.bin .shr (.lit 1) (.var 1)) 0x7f)) (.lit
            0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (low' (.bin .shr (.lit 1) (.var
            1)) 0x7f))]) <|
      .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
    .branch (.bin .sub (.bin .and (.var 2) (.lit 1)) (.bin .lt (low' (.bin .shr (.lit 1) (.var 2)) 0x7f) (.lit
        0x20))) (
      .branch (low' (.bin .shr (.lit 1) (.var 2)) 0x7f) (
        .branch (.bin .lt (.lit 0x1f) (low' (.bin .shr (.lit 1) (.var 2)) 0x7f)) (.goto 0 [(.lit 0x1e0),
            (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
            (plus 0x1e0 (low' (.bin .shr (.lit 1) (.var 2)) 0x7f)), (low' (.bin .shr (.lit 1) (.var 1)) 0x7f),
            (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (.lit 0x1c0), (.lit 0x1a0), (.lit 0x120),
            (.hash2 (low' (cd 4) 0xff) (.lit 0x37)), (.lit 0x80), (cd 4), (.lit 0x76f),
            (.bin .shr (.lit 0xe0) (cd 0))]) <|
        .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 3 <|
        .stop [.word (.lit 0x20), .word (low' (low' (.var 0) 0xffff) 0xffff),
            .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x10000))) 0xffff),
            .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x100000000))) 0xffff), .word (.lit 0),
            .word (.lit 0xa0), .word (low' (.bin .shr (.lit 1) (.var 1)) 0x7f),
            .src (.ret 0) (.lit 0) (low' (.bin .shr (.lit 1) (.var 1)) 0x7f),
            .zeros (.bin .sub (.bin .and (plus 0x1f (low' (.bin .shr (.lit 1) (.var 1)) 0x7f)) (.lit
            0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (low' (.bin .shr (.lit 1) (.var
            1)) 0x7f))]) <|
      .stop [.word (.lit 0x20), .word (low' (low' (.var 0) 0xffff) 0xffff),
          .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x10000))) 0xffff),
          .word (low' (low 0xffff (.bin .div (.var 0) (.lit 0x100000000))) 0xffff), .word (.lit 0),
          .word (.lit 0xa0), .word (low' (.bin .shr (.lit 1) (.var 1)) 0x7f),
          .src (.ret 0) (.lit 0) (low' (.bin .shr (.lit 1) (.var 1)) 0x7f),
          .zeros (.bin .sub (.bin .and (plus 0x1f (low' (.bin .shr (.lit 1) (.var 1)) 0x7f)) (.lit
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)) (low' (.bin .shr (.lit 1) (.var 1))
          0x7f))]) <|
    .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
  .revert [head 0x4e487b71, .word (.lit 0x22)]

/-- From the loop at `0x2333`. -/
def getEModeCategoryDataLoop0 : Tree :=
  .read (.sload (.var 1)) 14 <|
  .branch (.bin .gt (.var 2) (plus 0x20 (.var 0))) (.goto 0 [(plus 0x20 (.var 0)), (plus 1 (.var 1)), (.var 2),
      (.var 3), (.var 4), (.lit 0x1c0), (.lit 0x1a0), (.lit 0x120), (.var 8), (.lit 0x80), (.var 10), (.lit 0x76f),
      (.var 12)]) <|
  .stop [.src (.ret 3) (.lit 0) (.bin .sub (plus 0xe0 (.bin .add (.var 15) (.bin .and (plus 0x1f (.var 21)) (.lit
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)))) (.var 22))]

def getEModeCategoryDataFn : Fn where
  selector := 0x6c6f6ae1
  tree := getEModeCategoryDataTree
  loops := [(⟨0x2333, [none, none, none, none, none, some 0x1c0, some 0x1a0, some 0x120, none, some 0x80, none,
      some 0x76f, none]⟩, getEModeCategoryDataLoop0)]

set_option maxRecDepth 100000 in
theorem getEModeCategoryData_is : getEModeCategoryDataFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getReservesList()` -/
def getReservesListTree : Tree :=
  .read (.sload (.lit 0x3b)) 0 <|
  .branch (low 0xffff (.bin .div (.var 0) (.lit 0x10000000000000000))) (.goto 0 [(.lit 0), (.lit 0x80), (.lit 0),
      (low 0xffff (.bin .div (.var 0) (.lit 0x10000000000000000))), (.lit 0x60), (.lit 0xb40),
      (.bin .shr (.lit 0xe0) (cd 0))]) <|
  .goto 0 [(.lit 0), (.lit 0x80), (.lit 0), (low 0xffff (.bin .div (.var 0) (.lit 0x10000000000000000))),
      (.lit 0x60), (.lit 0xb40), (.bin .shr (.lit 0xe0) (cd 0))]

/-- From the loop at `0x3603`. -/
def getReservesListLoop0 : Tree :=
  .branch (.bin .lt (.var 0) (.var 3)) (
    .read (.sload (.hash2 (.var 0) (.lit 0x36))) 8 <|
    .branch (low B160 (.var 8)) (
      .read (.sload (.hash2 (.var 0) (.lit 0x36))) 9 <|
      .branch (.bin .gt (.bin .sub (.var 0) (.var 2)) (.var 0)) (.revert [head 0x4e487b71, .word (.lit 0x11)]) <|
      .branch (.bin .lt (.bin .sub (.var 0) (.var 2)) (.var 10)) (.goto 0 [(plus 1 (.var 0)), (.lit 0x80),
          (.var 2), (.var 3), (.lit 0x60), (.lit 0xb40), (.var 6)]) <|
      .revert [head 0x4e487b71, .word (.lit 0x32)]) <|
    .branch (plus 1 (.var 2)) (.goto 0 [(plus 1 (.var 0)), (.lit 0x80), (plus 1 (.var 2)), (.var 3), (.lit 0x60),
        (.lit 0xb40), (.var 6)]) <|
    .revert [head 0x4e487b71, .word (.lit 0x11)]) <|
  .goto 1 [(.lit 0), (.var 9), (plus 0x40 (.var 8)), (.lit 0xa0), (.lit 0), (.var 8), (.lit 0x80), (.lit 0x420),
      (.var 6)]

/-- From the loop at `0x4a04`. -/
def getReservesListLoop1 : Tree :=
  .branch (.bin .lt (.var 0) (.var 1)) (.goto 1 [(plus 1 (.var 0)), (.var 1), (plus 0x20 (.var 2)),
      (plus 0x20 (.var 3)), (.lit 0), (.var 5), (.lit 0x80), (.lit 0x420), (.var 8)]) <|
  .stop [.src (.ret 2) (.lit 0) (.bin .sub (.var 2) (.var 10))]

def getReservesListFn : Fn where
  selector := 0xd1946dbc
  tree := getReservesListTree
  loops := [(⟨0x3603, [none, some 0x80, none, none, some 0x60, some 0xb40, none]⟩, getReservesListLoop0),
    (⟨0x4a04, [none, none, none, none, some 0, none, some 0x80, some 0x420, none]⟩, getReservesListLoop1)]

set_option maxRecDepth 100000 in
theorem getReservesList_is : getReservesListFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getEModeCategoryCollateralConfig(uint8)` -/
def getEModeCategoryCollateralConfigTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xff) <|
  .read (.sload (.hash2 (low 0xff (cd 4)) (.lit 0x37))) 0 <|
  .stop [.word (low 0xffff (low' (.var 0) 0xffff)),
      .word (low 0xffff (low 0xffff (.bin .div (.var 0) (.lit 0x10000)))),
      .word (low 0xffff (low 0xffff (.bin .div (.var 0) (.lit 0x100000000))))]

def getEModeCategoryCollateralConfigFn : Fn where
  selector := 0xb286f467
  tree := getEModeCategoryCollateralConfigTree

set_option maxRecDepth 100000 in
theorem getEModeCategoryCollateralConfig_is : getEModeCategoryCollateralConfigFn.Is :=
  Fn.is_of_test (by decide +kernel)

/-- `getLiquidationGracePeriod(address)` -/
def getLiquidationGracePeriodTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (plus 3 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 0 <|
  .stop [.word (low' (low 0xffffffffff (.bin .div (.var 0) (.lit
      0x10000000000000000000000000000000000000000000000))) 0xffffffffff)]

def getLiquidationGracePeriodFn : Fn where
  selector := 0x5c9a8b18
  tree := getLiquidationGracePeriodTree

set_option maxRecDepth 100000 in
theorem getLiquidationGracePeriod_is : getLiquidationGracePeriodFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getReserveAddressById(uint16)` -/
def getReserveAddressByIdTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xffff) <|
  .read (.sload (.hash2 (low 0xffff (cd 4)) (.lit 0x36))) 0 <|
  .stop [.word (low' (low B160 (.var 0)) B160)]

def getReserveAddressByIdFn : Fn where
  selector := 0x52751797
  tree := getReserveAddressByIdTree

set_option maxRecDepth 100000 in
theorem getReserveAddressById_is : getReserveAddressByIdFn.Is := Fn.is_of_test (by decide +kernel)

/-- `isApprovedPositionManager(address,address)` -/
def isApprovedPositionManagerTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x24) B160) <|
  .read (.sload (.hash2 (low B160 (cd 0x24)) (.hash2 (low B160 (cd 4)) (.lit 0x3c)))) 0 <|
  .stop [.word (flag (low 0xff (.var 0)))]

def isApprovedPositionManagerFn : Fn where
  selector := 0xf9c2bd87
  tree := isApprovedPositionManagerTree

set_option maxRecDepth 100000 in
theorem isApprovedPositionManager_is : isApprovedPositionManagerFn.Is := Fn.is_of_test (by decide +kernel)

/-- `getVirtualUnderlyingBalance(address)` -/
def getVirtualUnderlyingBalanceTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.sload (plus 8 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 0 <|
  .stop [.word (low' (low 0xffffffffffffffffffffffffffffffff (.bin .div (.var 0) (.lit
      0x100000000000000000000000000000000))) 0xffffffffffffffffffffffffffffffff)]

def getVirtualUnderlyingBalanceFn : Fn where
  selector := 0x6fb07f96
  tree := getVirtualUnderlyingBalanceTree

set_option maxRecDepth 100000 in
theorem getVirtualUnderlyingBalance_is : getVirtualUnderlyingBalanceFn.Is := Fn.is_of_test (by decide +kernel)

end AaveV3EthereumVerify.Proofs.Pool
