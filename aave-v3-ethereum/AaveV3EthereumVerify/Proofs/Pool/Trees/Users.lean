import AaveV3EthereumVerify.Proofs.Pool.Setup

/-!
# All that the code does: the functions that move funds of users (`AaveV3EthereumVerify.Proofs.Pool.Trees.Users`)

Written by `tools/write_trees.py` from what the executor finds. Each theorem `*_is` lets the kernel run the executor
on the bytecode and compare.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Proofs.Sym

/-- `supply(address,uint256,address,uint16)` -/
def supplyTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x80)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x44) B160) <|
  need (fits (cd 0x64) 0xffff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .read (.sload (.hash2 (low B160 (low B160 (cd 0x44))) (.lit 0x38))) 1 <|
  .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) 2 <|
  need (.var 2) <|
  .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) [head 0x66656e4e, .word (.lit 0x34),
      .word (.lit 0x37), .word (.hash2 (low B160 (low B160 (cd 0x44))) (.lit 0x35)),
      .word (low' (low B160 caller) B160), .word (low' (low B160 (cd 4)) B160),
      .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x24),
      .word (low' (low B160 (cd 0x44)) B160), .word (low' (low 0xffff (cd 0x64)) 0xffff),
      .word (low 0xff (low 0xff (low 0xff (.bin .div (.var 1) (.bin .exp (.lit 0x100) (.lit 0))))))] 4 0 <|
  .branch (.var 4) (
    .tstore G (.lit 0) <|
    .stop []) <|
  passOn 0

def supplyFn : Fn where
  selector := 0x617ba037
  tree := supplyTree

set_option maxRecDepth 100000 in
theorem supply_is : supplyFn.Is := Fn.is_of_test (by decide +kernel)

/-- `deposit(address,uint256,address,uint16)` -/
def depositTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x80)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x44) B160) <|
  need (fits (cd 0x64) 0xffff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .read (.sload (.hash2 (low B160 (low B160 (cd 0x44))) (.lit 0x38))) 1 <|
  .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) 2 <|
  need (.var 2) <|
  .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) [head 0x66656e4e, .word (.lit 0x34),
      .word (.lit 0x37), .word (.hash2 (low B160 (low B160 (cd 0x44))) (.lit 0x35)),
      .word (low' (low B160 caller) B160), .word (low' (low B160 (cd 4)) B160),
      .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x24),
      .word (low' (low B160 (cd 0x44)) B160), .word (low' (low 0xffff (cd 0x64)) 0xffff),
      .word (low 0xff (low 0xff (low 0xff (.bin .div (.var 1) (.bin .exp (.lit 0x100) (.lit 0))))))] 4 0 <|
  .branch (.var 4) (
    .tstore G (.lit 0) <|
    .stop []) <|
  passOn 0

def depositFn : Fn where
  selector := 0xe8eda9df
  tree := depositTree

set_option maxRecDepth 100000 in
theorem deposit_is : depositFn.Is := Fn.is_of_test (by decide +kernel)

/-- `supplyWithPermit(address,uint256,address,uint16,uint256,uint8,bytes32,bytes32)` -/
def supplyWithPermitTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x100)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x44) B160) <|
  need (fits (cd 0x64) 0xffff) <|
  need (fits (cd 0xa4) 0xff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .read (.codesize (low' (cd 4) B160)) 1 <|
  need (.var 1) <|
  .call .call (low' (cd 4) B160) [head 0xd505accf, .word (low B160 caller), .word (low B160 this), .word (cd 0x24),
      .word (cd 0x84), .word (low 0xff (cd 0xa4)), .word (cd 0xc4), .word (cd 0xe4)] 3 0 <|
  .branch (.var 3) (
    .read (.sload (.hash2 (low B160 (low B160 (cd 0x44))) (.lit 0x38))) 4 <|
    .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) 5 <|
    need (.var 5) <|
    .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) [head 0x66656e4e, .word (.lit 0x34),
        .word (.lit 0x37), .word (.hash2 (low B160 (low B160 (cd 0x44))) (.lit 0x35)),
        .word (low' (low B160 caller) B160), .word (low' (low B160 (cd 4)) B160),
        .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x24),
        .word (low' (low B160 (cd 0x44)) B160), .word (low' (low 0xffff (cd 0x64)) 0xffff),
        .word (low 0xff (low 0xff (low 0xff (.bin .div (.var 4) (.bin .exp (.lit 0x100) (.lit 0))))))] 7 1 <|
    .branch (.var 7) (
      .tstore G (.lit 0) <|
      .stop []) <|
    passOn 1) <|
  .read (.sload (.hash2 (low B160 (low B160 (cd 0x44))) (.lit 0x38))) 4 <|
  .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) 5 <|
  need (.var 5) <|
  .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) [head 0x66656e4e, .word (.lit 0x34),
      .word (.lit 0x37), .word (.hash2 (low B160 (low B160 (cd 0x44))) (.lit 0x35)),
      .word (low' (low B160 caller) B160), .word (low' (low B160 (cd 4)) B160),
      .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x24),
      .word (low' (low B160 (cd 0x44)) B160), .word (low' (low 0xffff (cd 0x64)) 0xffff),
      .word (low 0xff (low 0xff (low 0xff (.bin .div (.var 4) (.bin .exp (.lit 0x100) (.lit 0))))))] 7 1 <|
  .branch (.var 7) (
    .tstore G (.lit 0) <|
    .stop []) <|
  passOn 1

def supplyWithPermitFn : Fn where
  selector := 0x02c205f0
  tree := supplyWithPermitTree

set_option maxRecDepth 100000 in
theorem supplyWithPermit_is : supplyWithPermitFn.Is := Fn.is_of_test (by decide +kernel)

/-- `withdraw(address,uint256,address)` -/
def withdrawTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x60)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x44) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .read (.sload (.hash2 caller (.lit 0x38))) 3 <|
    .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) [head 0x186dea44, .word (.lit 0x34),
        .word (.lit 0x36), .word (.lit 0x37), .word (.hash2 (low B160 (low B160 caller)) (.lit 0x35)),
        .word (low B160 (low B160 caller)), .word (low B160 (low B160 (cd 4))),
        .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x24),
        .word (low B160 (low B160 (cd 0x44))), .word (low B160 (low B160 (.rload 0 (.lit 0)))),
        .word (low' (low 0xff (.var 3)) 0xff)] 5 1 <|
    .branch (.var 5) (
      refuse (.bin .slt (.rsize 1) (.lit 0x20)) <|
      .tstore G (.lit 0) <|
      .stop [.word (.rload 1 (.lit 0))]) <|
    passOn 1) <|
  passOn 0

def withdrawFn : Fn where
  selector := 0x69328dec
  tree := withdrawTree

set_option maxRecDepth 100000 in
theorem withdraw_is : withdrawFn.Is := Fn.is_of_test (by decide +kernel)

/-- `borrow(address,uint256,uint256,uint16,address)` -/
def borrowTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0xa0)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x64) 0xffff) <|
  need (fits (cd 0x84) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .branch (.bin .gt (cd 0x44) (.lit 2)) (.revert [head 0x4e487b71, .word (.lit 0x21)]) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .read (.sload (.hash2 (low' (cd 0x84) B160) (.lit 0x38))) 3 <|
    .read (.codesize (.lit 0x52da0ce88202d1542543598d1e1e27f0d344726a)) 4 <|
    need (.var 4) <|
    .call .delegatecall (.lit 0x52da0ce88202d1542543598d1e1e27f0d344726a) [head 0x1e6473f9, .word (.lit 0x34),
        .word (.lit 0x36), .word (.lit 0x37), .word (.hash2 (low B160 (low B160 (cd 0x84))) (.lit 0x35)),
        .word (low B160 (low B160 (cd 4))), .word (low' (low B160 caller) B160),
        .word (low' (low B160 (cd 0x84)) B160), .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb),
        .word (cd 0x24), .word (cd 0x44), .word (low 0xffff (low 0xffff (cd 0x64))), .word (.lit 1),
        .word (low B160 (low B160 (.rload 0 (.lit 0)))), .word (low' (low 0xff (.var 3)) 0xff)] 6 1 <|
    .branch (.var 6) (
      .tstore G (.lit 0) <|
      .stop []) <|
    passOn 1) <|
  passOn 0

def borrowFn : Fn where
  selector := 0xa415bcad
  tree := borrowTree

set_option maxRecDepth 100000 in
theorem borrow_is : borrowFn.Is := Fn.is_of_test (by decide +kernel)

/-- `repay(address,uint256,uint256,address)` -/
def repayTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x80)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x64) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .branch (.bin .gt (cd 0x44) (.lit 2)) (.revert [head 0x4e487b71, .word (.lit 0x21)]) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .read (.sload (.hash2 (low' (cd 0x64) B160) (.lit 0x38))) 3 <|
    .call .delegatecall (.lit 0x52da0ce88202d1542543598d1e1e27f0d344726a) [head 0x38ca4d8a, .word (.lit 0x34),
        .word (.lit 0x36), .word (.lit 0x37), .word (.hash2 (low B160 (low B160 (cd 0x64))) (.lit 0x35)),
        .word (low B160 (low B160 (cd 4))), .word (low B160 (low B160 caller)),
        .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x24), .word (cd 0x44),
        .word (low B160 (low B160 (cd 0x64))), .word (.lit 0), .word (low' (low B160 (.rload 0 (.lit 0))) B160),
        .word (low' (low 0xff (.var 3)) 0xff)] 5 1 <|
    .branch (.var 5) (
      refuse (.bin .slt (.rsize 1) (.lit 0x20)) <|
      .tstore G (.lit 0) <|
      .stop [.word (.rload 1 (.lit 0))]) <|
    passOn 1) <|
  passOn 0

def repayFn : Fn where
  selector := 0x573ade81
  tree := repayTree

set_option maxRecDepth 100000 in
theorem repay_is : repayFn.Is := Fn.is_of_test (by decide +kernel)

/-- `repayWithPermit(address,uint256,uint256,address,uint256,uint8,bytes32,bytes32)` -/
def repayWithPermitTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x100)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x64) B160) <|
  need (fits (cd 0xa4) 0xff) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .read (.codesize (low' (cd 4) B160)) 1 <|
  need (.var 1) <|
  .call .call (low' (cd 4) B160) [head 0xd505accf, .word (low B160 caller), .word (low B160 this), .word (cd 0x24),
      .word (cd 0x84), .word (low 0xff (cd 0xa4)), .word (cd 0xc4), .word (cd 0xe4)] 3 0 <|
  .branch (.var 3) (
    .branch (.bin .gt (cd 0x44) (.lit 2)) (.revert [head 0x4e487b71, .word (.lit 0x21)]) <|
    .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 5 1 <|
    .branch (.var 5) (
      refuse (.bin .slt (.rsize 1) (.lit 0x20)) <|
      need (fits (.rload 1 (.lit 0)) B160) <|
      .read (.sload (.hash2 (low' (cd 0x64) B160) (.lit 0x38))) 6 <|
      .call .delegatecall (.lit 0x52da0ce88202d1542543598d1e1e27f0d344726a) [head 0x38ca4d8a, .word (.lit 0x34),
          .word (.lit 0x36), .word (.lit 0x37), .word (.hash2 (low' (cd 0x64) B160) (.lit 0x35)),
          .word (low B160 (low B160 (cd 4))), .word (low B160 (low B160 caller)),
          .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x24), .word (cd 0x44),
          .word (low B160 (low B160 (cd 0x64))), .word (.lit 0), .word (low' (low B160 (.rload 1 (.lit 0))) B160),
          .word (low' (low 0xff (.var 6)) 0xff)] 8 2 <|
      .branch (.var 8) (
        refuse (.bin .slt (.rsize 2) (.lit 0x20)) <|
        .tstore G (.lit 0) <|
        .stop [.word (.rload 2 (.lit 0))]) <|
      passOn 2) <|
    passOn 1) <|
  .branch (.bin .gt (cd 0x44) (.lit 2)) (.revert [head 0x4e487b71, .word (.lit 0x21)]) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 5 1 <|
  .branch (.var 5) (
    refuse (.bin .slt (.rsize 1) (.lit 0x20)) <|
    need (fits (.rload 1 (.lit 0)) B160) <|
    .read (.sload (.hash2 (low' (cd 0x64) B160) (.lit 0x38))) 6 <|
    .call .delegatecall (.lit 0x52da0ce88202d1542543598d1e1e27f0d344726a) [head 0x38ca4d8a, .word (.lit 0x34),
        .word (.lit 0x36), .word (.lit 0x37), .word (.hash2 (low' (cd 0x64) B160) (.lit 0x35)),
        .word (low B160 (low B160 (cd 4))), .word (low B160 (low B160 caller)),
        .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x24), .word (cd 0x44),
        .word (low B160 (low B160 (cd 0x64))), .word (.lit 0), .word (low' (low B160 (.rload 1 (.lit 0))) B160),
        .word (low' (low 0xff (.var 6)) 0xff)] 8 2 <|
    .branch (.var 8) (
      refuse (.bin .slt (.rsize 2) (.lit 0x20)) <|
      .tstore G (.lit 0) <|
      .stop [.word (.rload 2 (.lit 0))]) <|
    passOn 2) <|
  passOn 1

def repayWithPermitFn : Fn where
  selector := 0xee3e210b
  tree := repayWithPermitTree

set_option maxRecDepth 100000 in
theorem repayWithPermit_is : repayWithPermitFn.Is := Fn.is_of_test (by decide +kernel)

/-- `repayWithATokens(address,uint256,uint256)` -/
def repayWithATokensTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0x60)) <|
  need (fits (cd 4) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .branch (.bin .gt (cd 0x44) (.lit 2)) (.revert [head 0x4e487b71, .word (.lit 0x21)]) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .read (.sload (.hash2 caller (.lit 0x38))) 3 <|
    .call .delegatecall (.lit 0x52da0ce88202d1542543598d1e1e27f0d344726a) [head 0x38ca4d8a, .word (.lit 0x34),
        .word (.lit 0x36), .word (.lit 0x37), .word (.hash2 (low B160 (low B160 caller)) (.lit 0x35)),
        .word (low B160 (low B160 (cd 4))), .word (low B160 (low B160 caller)),
        .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb), .word (cd 0x24), .word (cd 0x44),
        .word (low B160 (low B160 caller)), .word (.lit 1), .word (low' (low B160 (.rload 0 (.lit 0))) B160),
        .word (low' (low 0xff (.var 3)) 0xff)] 5 1 <|
    .branch (.var 5) (
      refuse (.bin .slt (.rsize 1) (.lit 0x20)) <|
      .tstore G (.lit 0) <|
      .stop [.word (.rload 1 (.lit 0))]) <|
    passOn 1) <|
  passOn 0

def repayWithATokensFn : Fn where
  selector := 0x2dad97d4
  tree := repayWithATokensTree

set_option maxRecDepth 100000 in
theorem repayWithATokens_is : repayWithATokensFn.Is := Fn.is_of_test (by decide +kernel)

/-- `liquidationCall(address,address,address,uint256,bool)` -/
def liquidationCallTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0xa0)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x24) B160) <|
  need (fits (cd 0x44) B160) <|
  need (isBool (cd 0x84)) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 2 0 <|
  .branch (.var 2) (
    refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
    need (fits (.rload 0 (.lit 0)) B160) <|
    .read (.sload (.hash2 (low B160 (cd 0x44)) (.lit 0x38))) 3 <|
    .read (.codesize (.lit 0x96d5686812e33ab509eccdb38c89d15607b2a413)) 4 <|
    need (.var 4) <|
    .call .delegatecall (.lit 0x96d5686812e33ab509eccdb38c89d15607b2a413) [head 0x83c1087d, .word (.lit 0x34),
        .word (.lit 0x36), .word (.lit 0x35), .word (.lit 0x37), .word (low B160 (low B160 caller)),
        .word (cd 0x64), .word (low B160 (low B160 (cd 4))), .word (low' (low B160 (cd 0x24)) B160),
        .word (low' (low B160 (cd 0x44)) B160), .word (flag (flag (cd 0x84))),
        .word (low' (low B160 (.rload 0 (.lit 0))) B160), .word (low' (low 0xff (.var 3)) 0xff),
        .word (.lit 0x9ec6f08190dea04a54f8afc53db96134e5e3fdfb)] 6 1 <|
    .branch (.var 6) (
      .tstore G (.lit 0) <|
      .stop []) <|
    passOn 1) <|
  passOn 0

def liquidationCallFn : Fn where
  selector := 0x00a718a9
  tree := liquidationCallTree

set_option maxRecDepth 100000 in
theorem liquidationCall_is : liquidationCallFn.Is := Fn.is_of_test (by decide +kernel)

/-- `finalizeTransfer(address,address,address,uint256,uint256)` -/
def finalizeTransferTree : Tree :=
  refuse (.bin .slt argBytes (.lit 0xa0)) <|
  need (fits (cd 4) B160) <|
  need (fits (cd 0x24) B160) <|
  need (fits (cd 0x44) B160) <|
  .read (.tload G) 0 <|
  .branch (.var 0) (error 0x3ee5aeb5) <|
  .tstore G (.lit 1) <|
  .read (.sload (plus 4 (.hash2 (low B160 (cd 4)) (.lit 0x34)))) 1 <|
  .branch (.bin .eq caller (low' (.var 1) B160)) (
    .call .staticcall (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) [head 0xfca513a8] 3 0 <|
    .branch (.var 3) (
      refuse (.bin .slt (.rsize 0) (.lit 0x20)) <|
      need (fits (.rload 0 (.lit 0)) B160) <|
      .read (.sload (.hash2 (low B160 (cd 0x24)) (.lit 0x38))) 4 <|
      .read (.codesize (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564)) 5 <|
      need (.var 5) <|
      .call .delegatecall (.lit 0x584c7d8c4cb05304fe5ac7fbc97f20a10fb07564) [head 0x8a5dadd1, .word (.lit 0x34),
          .word (.lit 0x36), .word (.lit 0x37), .word (.lit 0x35), .word (low B160 (low B160 (cd 4))),
          .word (low B160 (low B160 (cd 0x24))), .word (low B160 (low B160 (cd 0x44))), .word (cd 0x64),
          .word (cd 0x84), .word (low' (low B160 (.rload 0 (.lit 0))) B160),
          .word (low' (low 0xff (.var 4)) 0xff)] 7 1 <|
      .branch (.var 7) (
        .tstore G (.lit 0) <|
        .stop []) <|
      passOn 1) <|
    passOn 0) <|
  error 0x93b9ef1f

def finalizeTransferFn : Fn where
  selector := 0x12772993
  tree := finalizeTransferTree

set_option maxRecDepth 100000 in
theorem finalizeTransfer_is : finalizeTransferFn.Is := Fn.is_of_test (by decide +kernel)

end AaveV3EthereumVerify.Proofs.Pool
