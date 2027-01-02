import AaveV3EthereumVerify.Proofs.Pool.Setup

/-!
# All that the code does: the functions for the pool configurator (`AaveV3EthereumVerify.Proofs.Pool.Trees.Configurator`)

Written by `tools/write_trees.py` from what the executor finds. Each theorem `*_is` lets the kernel run the executor
on the bytecode and compare.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Proofs.Sym

/-- `initReserve(address,address,address)` -/
def initReserveTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x60)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x24) B160) <|
  need (fits (cd 0x44) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .read (.sload (.lit 0x3b)) 3 <|
      .call .delegatecall (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b) [head 0x69fc1bdf, .word (.lit 0x34),
          .word (.lit 0x36), .word (low B160 (low B160 (cd 4))), .word (low B160 (low B160 (cd 0x24))),
          .word (low B160 (low B160 (cd 0x44))),
          .word (low 0xffff (low 0xffff (low 0xffff (.bin .div (.var 3) (.bin .exp (.lit 0x100) (.lit 8)))))),
          .word (.lit 0x80)] 5 1 <|
      .branch (.var 5) (
        refuse (.bin .slt (.rsize 1) (.lit 0x20)) <|
        need (isBool (.rload 1 (.lit 0))) <|
        .branch (.rload 1 (.lit 0)) (
          .read (.sload (.lit 0x3b)) 6 <|
          .branch (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0001 (low' (low 0xffff (.bin
              .div (.var 6) (.lit 0x10000000000000000))) 0xffff)) (
            .read (.sload (.lit 0x3b)) 7 <|
            .sstore (.lit 0x3b) (.bin .or (.bin .mul (low 0xffff (plus 1 (low' (low 0xffff (.bin .div (.var 6)
                (.lit 0x10000000000000000))) 0xffff))) (.bin .exp (.lit 0x100) (.lit 8))) (.bin .and (.un .not
                (.bin .mul (.lit 0xffff) (.bin .exp (.lit 0x100) (.lit 8)))) (.var 7))) <|
            .tstore G (.lit 0) <|
            .stop []) <|
          .revert [head 0x4e487b71, .word (.lit 0x11)]) <|
        .tstore G (.lit 0) <|
        .stop []) <|
      passOn 1) <|
    error 0x44ff885f) <|
  passOn 0

def initReserveFn : Fn where
  selector := 0x932f12c8
  tree := initReserveTree

set_option maxRecDepth 100000 in
theorem initReserve_is : initReserveFn.Is := Fn.is_of_test (by decide +kernel)

/-- `setConfiguration(address,(uint256))` -/
def setConfigurationTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) B160) <|
  refuse (.bin .slt (plus 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc size) (.lit 0x20)) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .branch (low' (cd 4) B160) (
        .read (.sload (plus 3 (.hash2 (low' (cd 4) B160) (.lit 0x34)))) 3 <|
        .branch (low 0xffff (.bin .div (.var 3) (.lit 0x1000000000000000000000000000000000000000000))) (
          .sstore (.hash2 (low' (cd 4) B160) (.lit 0x34)) (cd 0x24) <|
          .tstore G (.lit 0) <|
          .stop []) <|
        .read (.sload (.lit 0x4cb2b152c1b54ce671907a93c300fd5aa72383a9d4ec19a81e3333632ae92e00)) 4 <|
        .branch (.bin .eq (low' (.var 4) B160) (low B160 (cd 4))) (
          .sstore (.hash2 (low' (cd 4) B160) (.lit 0x34)) (cd 0x24) <|
          .tstore G (.lit 0) <|
          .stop []) <|
        error 0xb77e1e0f) <|
      error 0x3bf95ba7) <|
    error 0x44ff885f) <|
  passOn 0

def setConfigurationFn : Fn where
  selector := 0xf51e435b
  tree := setConfigurationTree

set_option maxRecDepth 100000 in
theorem setConfiguration_is : setConfigurationFn.Is := Fn.is_of_test (by decide +kernel)

/-- `updateFlashloanPremium(uint128)` -/
def updateFlashloanPremiumTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) 0xffffffffffffffffffffffffffffffff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .read (.sload (.lit 0x3a)) 3 <|
      .sstore (.lit 0x3a) (.bin .or (low' (cd 4) 0xffffffffffffffffffffffffffffffff) (.bin .and (.lit
          0xffffffffffffffffffffffffffffffff00000000000000000000000000000000) (.var 3))) <|
      .tstore G (.lit 0) <|
      .stop []) <|
    error 0x44ff885f) <|
  passOn 0

def updateFlashloanPremiumFn : Fn where
  selector := 0x9c1d5f00
  tree := updateFlashloanPremiumTree

set_option maxRecDepth 100000 in
theorem updateFlashloanPremium_is : updateFlashloanPremiumFn.Is := Fn.is_of_test (by decide +kernel)

/-- `configureEModeCategory(uint8,(uint16,uint16,uint16,bool,string))` -/
def configureEModeCategoryTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) 0xff) <|
  refuse (.bin .gt (cd 0x24) (.lit 0xffffffffffffffff)) <|
  refuse (.bin .slt (.bin .sub size (plus 4 (cd 0x24))) (.lit 0xa0)) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .branch (.bin .sub (.lit 0) (low 0xff (cd 4))) (
        need (fits (.cdload (plus 4 (cd 0x24))) 0xffff) <|
        .read (.sload (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) 3 <|
        .sstore (.hash2 (low' (cd 4) 0xff) (.lit 0x37)) (.bin .or (low 0xffff (.cdload (plus 4 (cd 0x24)))) (.bin
            .and (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000) (.var 3))) <|
        need (fits (.cdload (plus 0x24 (cd 0x24))) 0xffff) <|
        .read (.sload (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) 4 <|
        .sstore (.hash2 (low' (cd 4) 0xff) (.lit 0x37)) (.bin .or (.bin .and (.var 4) (.lit
            0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff)) (.bin .mul (.lit 0x10000) (low
            0xffff (.cdload (plus 0x24 (cd 0x24)))))) <|
        need (fits (.cdload (plus 0x44 (cd 0x24))) 0xffff) <|
        .read (.sload (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) 5 <|
        .sstore (.hash2 (low' (cd 4) 0xff) (.lit 0x37)) (.bin .or (.bin .and (.var 5) (.lit
            0xffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff)) (.bin .mul (.lit 0x100000000) (low
            0xffff (.cdload (plus 0x44 (cd 0x24)))))) <|
        need (isBool (.cdload (plus 0x64 (cd 0x24)))) <|
        .read (.sload (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) 6 <|
        .sstore (.hash2 (low' (cd 4) 0xff) (.lit 0x37)) (.bin .or (.bin .and (.var 6) (.lit
            0xffffffffffffffffff00ffffffffffffffffffffffffffffffffffffffffffff)) (.bin .mul (.lit
            0x100000000000000000000000000000000000000000000) (flag (.cdload (plus 0x64 (cd 0x24)))))) <|
        need (.bin .slt (.cdload (plus 0x84 (cd 0x24))) (plus
            0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1 (.bin .sub size (plus 4 (cd
            0x24))))) <|
        refuse (.bin .gt (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))) (.lit
            0xffffffffffffffff)) <|
        refuse (.bin .sgt (plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))) (.bin .sub size
            (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))))) <|
        .read (.sload (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 7 <|
        .branch (.bin .and (.var 7) (.lit 1)) (
          .branch (.bin .sub (.bin .and (.var 7) (.lit 1)) (.bin .lt (.bin .shr (.lit 1) (.var 7)) (.lit 0x20))) (
            .branch (.bin .gt (.bin .shr (.lit 1) (.var 7)) (.lit 0x1f)) (
              .branch (.bin .lt (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))) (.lit
                  0x20)) (.goto 0 [(.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
                  (.bin .add (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) (.bin .shr (.lit 5) (plus
                  0x1f (.bin .shr (.lit 1) (.var 7))))), (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
                  (.bin .shr (.lit 1) (.var 7)),
                  (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))), (.lit 0x4fca),
                  (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
                  (plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))),
                  (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))), (.lit 0x20be),
                  (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (plus 4 (cd 0x24)), (cd 4), (.lit 0x40c),
                  (.bin .shr (.lit 0xe0) (cd 0))]) <|
              .goto 0 [(.bin .add (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) (.bin .shr (.lit 5)
                  (plus 0x1f (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))))),
                  (.bin .add (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) (.bin .shr (.lit 5) (plus
                  0x1f (.bin .shr (.lit 1) (.var 7))))), (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
                  (.bin .shr (.lit 1) (.var 7)),
                  (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))), (.lit 0x4fca),
                  (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
                  (plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))),
                  (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))), (.lit 0x20be),
                  (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (plus 4 (cd 0x24)), (cd 4), (.lit 0x40c),
                  (.bin .shr (.lit 0xe0) (cd 0))]) <|
            .branch (.bin .eq (.bin .gt (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))
                (.lit 0x1f)) (.lit 1)) (.goto 1 [(.lit 0),
                (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
                (.bin .and (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))) (.lit
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)),
                (.bin .gt (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))) (.lit 0x1f)),
                (.lit 0), (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
                (plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))),
                (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))), (.lit 0x20be),
                (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (plus 4 (cd 0x24)), (cd 4), (.lit 0x40c),
                (.bin .shr (.lit 0xe0) (cd 0))]) <|
            .branch (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))) (
              .sstore (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) (.bin .or (.bin .shl (.lit 1) (.cdload (plus
                  4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))) (.bin .and (.un .not (.bin .shr (.bin
                  .shl (.lit 3) (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))) (.lit
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))) (.cdload (plus 0x24 (.bin
                  .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))))) <|
              .tstore G (.lit 0) <|
              .stop []) <|
            .sstore (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) (.bin .or (.bin .shl (.lit 1) (.cdload (plus 4
                (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))) (.bin .and (.un .not (.bin .shr (.bin .shl
                (.lit 3) (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))) (.lit
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))) (.lit 0))) <|
            .tstore G (.lit 0) <|
            .stop []) <|
          .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
        .branch (.bin .sub (.bin .and (.var 7) (.lit 1)) (.bin .lt (low' (.bin .shr (.lit 1) (.var 7)) 0x7f) (.lit
            0x20))) (
          .branch (.bin .gt (low' (.bin .shr (.lit 1) (.var 7)) 0x7f) (.lit 0x1f)) (
            .branch (.bin .lt (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))) (.lit 0x20))
                (.goto 0 [(.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
                (.bin .add (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) (.bin .shr (.lit 5) (plus 0x1f
                (low' (.bin .shr (.lit 1) (.var 7)) 0x7f)))), (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
                (low' (.bin .shr (.lit 1) (.var 7)) 0x7f),
                (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))), (.lit 0x4fca),
                (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
                (plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))),
                (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))), (.lit 0x20be),
                (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (plus 4 (cd 0x24)), (cd 4), (.lit 0x40c),
                (.bin .shr (.lit 0xe0) (cd 0))]) <|
            .goto 0 [(.bin .add (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) (.bin .shr (.lit 5) (plus
                0x1f (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))))),
                (.bin .add (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) (.bin .shr (.lit 5) (plus 0x1f
                (low' (.bin .shr (.lit 1) (.var 7)) 0x7f)))), (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
                (low' (.bin .shr (.lit 1) (.var 7)) 0x7f),
                (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))), (.lit 0x4fca),
                (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
                (plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))),
                (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))), (.lit 0x20be),
                (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (plus 4 (cd 0x24)), (cd 4), (.lit 0x40c),
                (.bin .shr (.lit 0xe0) (cd 0))]) <|
          .branch (.bin .eq (.bin .gt (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))
              (.lit 0x1f)) (.lit 1)) (.goto 1 [(.lit 0), (.hash1 (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))),
              (.bin .and (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))) (.lit
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)),
              (.bin .gt (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))) (.lit 0x1f)),
              (.lit 0), (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))),
              (plus 0x24 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))),
              (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))), (.lit 0x20be),
              (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))), (plus 4 (cd 0x24)), (cd 4), (.lit 0x40c),
              (.bin .shr (.lit 0xe0) (cd 0))]) <|
          .branch (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))) (
            .sstore (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) (.bin .or (.bin .shl (.lit 1) (.cdload (plus 4
                (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))) (.bin .and (.un .not (.bin .shr (.bin .shl
                (.lit 3) (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))) (.lit
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))) (.cdload (plus 0x24 (.bin
                .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24)))))))) <|
            .tstore G (.lit 0) <|
            .stop []) <|
          .sstore (plus 1 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) (.bin .or (.bin .shl (.lit 1) (.cdload (plus 4
              (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))) (.bin .and (.un .not (.bin .shr (.bin .shl
              (.lit 3) (.cdload (plus 4 (.bin .add (cd 0x24) (.cdload (plus 0x84 (cd 0x24))))))) (.lit
              0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))) (.lit 0))) <|
          .tstore G (.lit 0) <|
          .stop []) <|
        .revert [head 0x4e487b71, .word (.lit 0x22)]) <|
      error 0x92842113) <|
    error 0x44ff885f) <|
  passOn 0

/-- From the loop at `0x4f8c`. -/
def configureEModeCategoryLoop0 : Tree :=
  .branch (.bin .lt (.var 0) (.var 1)) (
    .sstore (.var 0) (.lit 0) <|
    .goto 0 [(plus 1 (.var 0)), (.var 1), (.var 2), (.var 3), (.var 4), (.lit 0x4fca), (.var 6), (.var 7),
        (.var 8), (.lit 0x20be), (.var 10), (.var 11), (.var 12), (.lit 0x40c), (.var 14)]) <|
  .branch (.bin .eq (.bin .gt (.var 8) (.lit 0x1f)) (.lit 1)) (.goto 1 [(.lit 0), (.hash1 (.var 6)),
      (.bin .and (.var 8) (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)),
      (.bin .gt (.var 8) (.lit 0x1f)), (.lit 0), (.var 6), (.var 7), (.var 8), (.lit 0x20be), (.var 10), (.var 11),
      (.var 12), (.lit 0x40c), (.var 14)]) <|
  .branch (.var 8) (
    .sstore (.var 6) (.bin .or (.bin .shl (.lit 1) (.var 8)) (.bin .and (.un .not (.bin .shr (.bin .shl (.lit 3)
        (.var 8)) (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))) (.cdload (.var 7)))) <|
    .tstore G (.lit 0) <|
    .stop []) <|
  .sstore (.var 6) (.bin .or (.bin .shl (.lit 1) (.var 8)) (.bin .and (.un .not (.bin .shr (.bin .shl (.lit 3)
      (.var 8)) (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))) (.lit 0))) <|
  .tstore G (.lit 0) <|
  .stop []

/-- From the loop at `0x500a`. -/
def configureEModeCategoryLoop1 : Tree :=
  .branch (.bin .lt (.var 0) (.var 2)) (
    .sstore (.var 1) (.cdload (.bin .add (.var 4) (.var 6))) <|
    .goto 1 [(plus 0x20 (.var 0)), (plus 1 (.var 1)), (.var 2), (.var 3), (plus 0x20 (.var 4)), (.var 5), (.var 6),
        (.var 7), (.lit 0x20be), (.var 9), (.var 10), (.var 11), (.lit 0x40c), (.var 13)]) <|
  .branch (.bin .lt (.var 2) (.var 7)) (
    .sstore (.var 1) (.bin .and (.cdload (.bin .add (.var 6) (.var 4))) (.un .not (.bin .shr (.bin .and (.bin .shl
        (.lit 3) (.var 7)) (.lit 0xf8)) (.lit
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)))) <|
    .sstore (.var 5) (plus 1 (.bin .shl (.lit 1) (.var 7))) <|
    .tstore G (.lit 0) <|
    .stop []) <|
  .sstore (.var 5) (plus 1 (.bin .shl (.lit 1) (.var 7))) <|
  .tstore G (.lit 0) <|
  .stop []

def configureEModeCategoryFn : Fn where
  selector := 0x6302e0e4
  tree := configureEModeCategoryTree
  loops := [(⟨0x4f8c, [none, none, none, none, none, some 0x4fca, none, none, none, some 0x20be, none, none, none,
      some 0x40c, none]⟩, configureEModeCategoryLoop0),
    (⟨0x500a, [none, none, none, none, none, none, none, none, some 0x20be, none, none, none, some 0x40c, none]⟩,
        configureEModeCategoryLoop1)]

set_option maxRecDepth 100000 in
theorem configureEModeCategory_is : configureEModeCategoryFn.Is := Fn.is_of_test (by decide +kernel)

/-- `configureEModeCategoryCollateralBitmap(uint8,uint128)` -/
def configureEModeCategoryCollateralBitmapTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) 0xff) <|
  need (fits (cd 0x24) 0xffffffffffffffffffffffffffffffff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .branch (.bin .sub (.lit 0) (low 0xff (cd 4))) (
        .read (.sload (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) 3 <|
        .sstore (.hash2 (low' (cd 4) 0xff) (.lit 0x37)) (.bin .or (.bin .mul (low' (cd 0x24)
            0xffffffffffffffffffffffffffffffff) (.lit 0x1000000000000)) (.bin .and (.lit
            0xffffffffffffffffffff00000000000000000000000000000000ffffffffffff) (.var 3))) <|
        .tstore G (.lit 0) <|
        .stop []) <|
      error 0x92842113) <|
    error 0x44ff885f) <|
  passOn 0

def configureEModeCategoryCollateralBitmapFn : Fn where
  selector := 0x92380ecb
  tree := configureEModeCategoryCollateralBitmapTree

set_option maxRecDepth 100000 in
theorem configureEModeCategoryCollateralBitmap_is : configureEModeCategoryCollateralBitmapFn.Is :=
  Fn.is_of_test (by decide +kernel)

/-- `configureEModeCategoryBorrowableBitmap(uint8,uint128)` -/
def configureEModeCategoryBorrowableBitmapTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) 0xff) <|
  need (fits (cd 0x24) 0xffffffffffffffffffffffffffffffff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .branch (.bin .sub (.lit 0) (low 0xff (cd 4))) (
        .read (.sload (plus 2 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 3 <|
        .sstore (plus 2 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) (.bin .or (low' (cd 0x24)
            0xffffffffffffffffffffffffffffffff) (.bin .and (.lit
            0xffffffffffffffffffffffffffffffff00000000000000000000000000000000) (.var 3))) <|
        .tstore G (.lit 0) <|
        .stop []) <|
      error 0x92842113) <|
    error 0x44ff885f) <|
  passOn 0

def configureEModeCategoryBorrowableBitmapFn : Fn where
  selector := 0xff72158a
  tree := configureEModeCategoryBorrowableBitmapTree

set_option maxRecDepth 100000 in
theorem configureEModeCategoryBorrowableBitmap_is : configureEModeCategoryBorrowableBitmapFn.Is :=
  Fn.is_of_test (by decide +kernel)

/-- `configureEModeCategoryLtvzeroBitmap(uint8,uint128)` -/
def configureEModeCategoryLtvzeroBitmapTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) 0xff) <|
  need (fits (cd 0x24) 0xffffffffffffffffffffffffffffffff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .branch (.bin .sub (.lit 0) (low 0xff (cd 4))) (
        .read (.sload (plus 2 (.hash2 (low' (cd 4) 0xff) (.lit 0x37)))) 3 <|
        .sstore (plus 2 (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) (.bin .or (low' (.var 3)
            0xffffffffffffffffffffffffffffffff) (.bin .mul (.lit 0x100000000000000000000000000000000) (low' (cd
            0x24) 0xffffffffffffffffffffffffffffffff))) <|
        .tstore G (.lit 0) <|
        .stop []) <|
      error 0x92842113) <|
    error 0x44ff885f) <|
  passOn 0

def configureEModeCategoryLtvzeroBitmapFn : Fn where
  selector := 0x10870f75
  tree := configureEModeCategoryLtvzeroBitmapTree

set_option maxRecDepth 100000 in
theorem configureEModeCategoryLtvzeroBitmap_is : configureEModeCategoryLtvzeroBitmapFn.Is :=
  Fn.is_of_test (by decide +kernel)

/-- `configureEModeCategoryIsolated(uint8,bool)` -/
def configureEModeCategoryIsolatedTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) 0xff) <|
  need (isBool (cd 0x24)) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .branch (.bin .sub (.lit 0) (low 0xff (cd 4))) (
        .read (.sload (.hash2 (low' (cd 4) 0xff) (.lit 0x37))) 3 <|
        .sstore (.hash2 (low' (cd 4) 0xff) (.lit 0x37)) (.bin .or (.bin .mul (flag (cd 0x24)) (.lit
            0x100000000000000000000000000000000000000000000)) (.bin .and (.lit
            0xffffffffffffffffff00ffffffffffffffffffffffffffffffffffffffffffff) (.var 3))) <|
        .tstore G (.lit 0) <|
        .stop []) <|
      error 0x92842113) <|
    error 0x44ff885f) <|
  passOn 0

def configureEModeCategoryIsolatedFn : Fn where
  selector := 0xad57f436
  tree := configureEModeCategoryIsolatedTree

set_option maxRecDepth 100000 in
theorem configureEModeCategoryIsolated_is : configureEModeCategoryIsolatedFn.Is := Fn.is_of_test (by decide +kernel)

/-- `syncIndexesState(address)` -/
def syncIndexesStateTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .read (.codesize (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b)) 3 <|
      need (.var 3) <|
      .call .delegatecall (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b) [head 0xd4934153,
          .word (.hash2 (low' (cd 4) B160) (.lit 0x34))] 5 1 <|
      .branch (.var 5) (
        .tstore G (.lit 0) <|
        .stop []) <|
      passOn 1) <|
    error 0x44ff885f) <|
  passOn 0

def syncIndexesStateFn : Fn where
  selector := 0xab2b51f6
  tree := syncIndexesStateTree

set_option maxRecDepth 100000 in
theorem syncIndexesState_is : syncIndexesStateFn.Is := Fn.is_of_test (by decide +kernel)

/-- `syncRatesState(address)` -/
def syncRatesStateTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x20)) <|
  need (fits (cd 4) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .read (.codesize (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b)) 3 <|
      need (.var 3) <|
      .call .delegatecall (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b) [head 0x41a8c05e,
          .word (.hash2 (low B160 (cd 4)) (.lit 0x34)), .word (low B160 (cd 4)),
          .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb)] 5 1 <|
      .branch (.var 5) (
        .tstore G (.lit 0) <|
        .stop []) <|
      passOn 1) <|
    error 0x44ff885f) <|
  passOn 0

def syncRatesStateFn : Fn where
  selector := 0x98c7da4e
  tree := syncRatesStateTree

set_option maxRecDepth 100000 in
theorem syncRatesState_is : syncRatesStateFn.Is := Fn.is_of_test (by decide +kernel)

/-- `setLiquidationGracePeriod(address,uint40)` -/
def setLiquidationGracePeriodTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x40)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x24) 0xffffffffff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0x631adfca] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .branch (.bin .eq (low B160 (.rload 0 (.lit 0))) (low B160 caller)) (
      .read (.sload (plus 3 (.hash2 (low' (cd 4) B160) (.lit 0x34)))) 3 <|
      .branch (low 0xffff (.bin .div (.var 3) (.lit 0x1000000000000000000000000000000000000000000))) (
        .read (.codesize (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b)) 4 <|
        need (.var 4) <|
        .call .delegatecall (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b) [head 0x6ae43813, .word (.lit 0x34),
            .word (low' (cd 4) B160), .word (low' (cd 0x24) 0xffffffffff)] 6 1 <|
        .branch (.var 6) (
          .tstore G (.lit 0) <|
          .stop []) <|
        passOn 1) <|
      .read (.sload (.lit 0x4cb2b152c1b54ce671907a93c300fd5aa72383a9d4ec19a81e3333632ae92e00)) 4 <|
      .branch (.bin .eq (low' (.var 4) B160) (low B160 (cd 4))) (
        .read (.codesize (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b)) 5 <|
        need (.var 5) <|
        .call .delegatecall (.lit 0xd70593841c57cbaa04957cc3eace95708e48853b) [head 0x6ae43813, .word (.lit 0x34),
            .word (low' (cd 4) B160), .word (low' (cd 0x24) 0xffffffffff)] 7 1 <|
        .branch (.var 7) (
          .tstore G (.lit 0) <|
          .stop []) <|
        passOn 1) <|
      error 0xb77e1e0f) <|
    error 0x44ff885f) <|
  passOn 0

def setLiquidationGracePeriodFn : Fn where
  selector := 0xb1a99e26
  tree := setLiquidationGracePeriodTree

set_option maxRecDepth 100000 in
theorem setLiquidationGracePeriod_is : setLiquidationGracePeriodFn.Is := Fn.is_of_test (by decide +kernel)

end AaveV3EthereumVerify.Proofs.Pool
