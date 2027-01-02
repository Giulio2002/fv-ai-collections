import AaveV3EthereumVerify.Proofs.Sym.Same
import AaveV3EthereumVerify.Proofs.Sym.Loop
import AaveV3EthereumVerify.Code.AavePoolEth

/-!
# All that the code of the proxy does (`AaveV3EthereumVerify.Proofs.Proxy.Tree`)

`proxyTree` is what the executor finds, written down with names for its parts. `explore_proxy` lets the
kernel run the executor on the 2400 bytes of the proxy and compare the two.
-/

namespace AaveV3EthereumVerify.Proofs.Proxy

open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open AaveV3EthereumVerify.Proofs.Sym
open AaveV3EthereumVerify.Code.AavePoolEth

/-- The jump destinations of the code, as a bitmap. -/
def DESTS : Nat :=
  0x80010000004080000000000108000000000000040004000000010000008000000000000000020000800008000000402000040000000000080001000040008000080000004020000102010000420000000020200000000000020000000000000000000000000000000000000000000000000800000000804000000000000000000000000000000000402000000000000000020108000000101000000000000000000000000088002100000000000000200000000000804000000000010000000000200000002000000000090100000000000000000000000004202080021000000000000002000000000100000000000000000202400000000000000000a10000000000202010010800200000000010080084001080010014040000080000000000000000

/-- The code of the proxy. -/
def prog : Prog := ⟨CODE_NAT, CODE_SIZE, DESTS⟩

set_option maxRecDepth 100000 in
theorem prog_is : prog.Is CODE := Prog.is_ofNat CODE_eq (by decide +kernel)

/-! ## Words -/

/-- The selector. -/
def sel : W :=
  (.bin .shr (.lit 224) (.cdload (.lit 0)))

/-- The size of the calldata. -/
def size : W :=
  (.env .calldatasize)

/-- The caller is the admin. -/
def isAdmin : W :=
  (.bin .eq (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e) (.env .caller))

/-- The first argument. -/
def arg0 : W :=
  (.cdload (.lit 4))

/-- The second argument, an offset. -/
def arg1 : W :=
  (.cdload (.lit 36))

/-- The length at that offset. -/
def len : W :=
  (.cdload (.bin .add (.lit 4) arg1))

/-- The slot of the implementation. -/
def implSlot : W :=
  (.lit 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc)

/-! ## Parts of the tree -/

/-- The admin may not use the fallback. -/
def adminRevert : Tree :=
   (.revert [.part (.lit 0x8c379a000000000000000000000000000000000000000000000000000000000) 0 4,
      .word (.lit 32), .word (.lit 50), .word (.lit
      0x43616e6e6f742063616c6c2066616c6c6261636b2066756e6374696f6e206672), .word (.lit
      0x6f6d207468652070726f78792061646d696e0000000000000000000000000000)])

/-- The new implementation has no code. -/
def noCodeRevert : Tree :=
   (.revert [.part (.lit 0x8c379a000000000000000000000000000000000000000000000000000000000) 0 4,
      .word (.lit 32), .word (.lit 59), .word (.lit
      0x43616e6e6f742073657420612070726f787920696d706c656d656e746174696f), .word (.lit
      0x6e20746f2061206e6f6e2d636f6e747261637420616464726573730000000000)])

/-- Memory has no room for the argument. -/
def panicRevert : Tree :=
   (.revert [.part (.lit 0x4e487b7100000000000000000000000000000000000000000000000000000000) 0 4,
      .word (.lit 65)])

/-- The whole call goes to the implementation. -/
def delegated : Tree :=
  (.read (.sload implSlot) 0
    (.call .delegatecall (.var 0) [.src .calldata (.lit 0) size] 2 0
      (.branch (.var 2)
        (.stop [.src (.ret 0) (.lit 0) (.rsize 0)])
        (.revert [.src (.ret 0) (.lit 0) (.rsize 0)]))))

/-- What a call does that names no function of the proxy. -/
def fallback : Tree :=
  (.branch isAdmin adminRevert delegated)

/-- A revert without data. -/
def nothing : Tree :=
  (.revert [])

/-- `upgradeTo(address)`. -/
def upgradeToTree : Tree :=
  (.branch (.env .callvalue)
    nothing
     (.branch (.bin .slt (.bin .add (.lit
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc) size) (.lit 32))
      nothing
      (.branch (.bin .eq arg0 (.bin .and arg0 (.lit 0xffffffffffffffffffffffffffffffffffffffff)))
        (.branch isAdmin
          (.read (.codehash arg0) 0
             (.branch (.bin .eq (.lit
                0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470) (.var 0))
              noCodeRevert
              (.branch (.var 0)
                (.sstore implSlot arg0
                   (.log [(.lit 0xbc7cd75a20ee27fd9adebab32041f755214dbc6bffa90cc0225b39da2e5c2d3b),
                      (.bin .and arg0 (.lit 0xffffffffffffffffffffffffffffffffffffffff))] []
                    (.stop [])))
                noCodeRevert)))
          delegated)
        nothing)))

/-- `upgradeToAndCall(address,bytes)`. -/
def upgradeToAndCallTree : Tree :=
   (.branch (.bin .slt (.bin .add (.lit
      0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc) size) (.lit 64))
    nothing
    (.branch (.bin .eq arg0 (.bin .and arg0 (.lit 0xffffffffffffffffffffffffffffffffffffffff)))
      (.branch (.bin .gt arg1 (.lit 0xffffffffffffffff))
        nothing
        (.branch (.bin .slt (.bin .add (.lit 35) arg1) size)
          (.branch (.bin .gt len (.lit 0xffffffffffffffff))
            nothing
            (.branch (.bin .gt (.bin .add (.lit 36) (.bin .add arg1 len)) size)
              nothing
              (.branch isAdmin
                (.read (.codehash arg0) 0
                   (.branch (.bin .eq (.lit
                      0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470) (.var 0))
                    noCodeRevert
                    (.branch (.var 0)
                      (.sstore implSlot arg0
                         (.log [(.lit
                            0xbc7cd75a20ee27fd9adebab32041f755214dbc6bffa90cc0225b39da2e5c2d3b),
                            (.bin .and arg0 (.lit 0xffffffffffffffffffffffffffffffffffffffff))] []
                           (.call .delegatecall (.bin .and (.lit
                              0xffffffffffffffffffffffffffffffffffffffff) arg0) [.src .calldata
                              (.bin .add (.lit 36) arg1) len] 2 0
                            (.branch (.bin .eq (.rsize 0) (.lit 0))
                              (.branch (.var 2) (.stop []) nothing)
                              (.branch (.var 2) (.stop []) nothing)))))
                      noCodeRevert)))
                delegated)))
          nothing))
      nothing))

/-- What `initialize` does when there is no implementation yet. It stores the first one, and hands it the bytes.
Before that it copies them in the loop at `0x8f6`, and `loop` stands for all that comes from there on. -/
def firstTree (loop : Tree) : Tree :=
  (.read (.codehash arg0) 1
    (.branch (.bin .eq (.lit 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470) (.var 1))
      noCodeRevert
      (.branch (.var 1)
        (.sstore implSlot arg0 (.branch len loop (.stop [])))
        noCodeRevert)))

/-- `initialize(address,bytes)`. -/
def initializeTree (loop : Tree) : Tree :=
   (.branch (.bin .slt (.bin .add (.lit
      0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc) size) (.lit 64))
    nothing
    (.branch (.bin .eq arg0 (.bin .and arg0 (.lit 0xffffffffffffffffffffffffffffffffffffffff)))
      (.branch (.bin .gt arg1 (.lit 0xffffffffffffffff))
        nothing
        (.branch (.bin .slt (.bin .add (.lit 35) arg1) size)
          (.branch (.bin .gt len (.lit 0xffffffffffffffff))
            panicRevert
             (.branch (.bin .or (.bin .lt (.bin .add (.lit 128) (.bin .and (.bin .add (.lit 63)
                (.bin .and (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0)
                (.bin .add (.lit 31) len))) (.lit
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0))) (.lit 128))
                (.bin .gt (.bin .add (.lit 128) (.bin .and (.bin .add (.lit 63) (.bin .and (.lit
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0) (.bin .add (.lit
                31) len))) (.lit
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0))) (.lit
                0xffffffffffffffff)))
              panicRevert
              (.branch (.bin .gt (.bin .add (.lit 36) (.bin .add arg1 len)) size)
                nothing
                (.read (.sload implSlot) 0
                   (.branch (.bin .eq (.bin .and (.lit 0xffffffffffffffffffffffffffffffffffffffff)
                      (.var 0)) (.lit 0))
                    (firstTree loop)
                    nothing)))))
          nothing))
      nothing))

/-- All that the code of the proxy does. -/
def proxyTree (loop : Tree) : Tree :=
  (.branch (.bin .lt size (.lit 4))
    fallback
    (.branch (.bin .gt (.lit 0x5c60da1b) sel)
      (.branch (.bin .eq (.lit 0x3659cfe6) sel)
        upgradeToTree
        (.branch (.bin .eq (.lit 0x4f1ef286) sel) upgradeToAndCallTree fallback))
      (.branch (.bin .eq (.lit 0x5c60da1b) sel)
        (.branch (.env .callvalue)
          nothing
          (.branch isAdmin
            (.read (.sload implSlot) 0
              (.stop [.word (.bin .and (.var 0) (.lit 0xffffffffffffffffffffffffffffffffffffffff))]))
            delegated))
        (.branch (.bin .eq (.lit 0xd1f57894) sel)
          (initializeTree loop)
          (.branch (.bin .eq (.lit 0xf851a440) sel)
            (.branch (.env .callvalue)
              nothing
              (.branch isAdmin
                (.stop [.word (.lit 0x2f39d218133afab8f2b819b1066c7e434ad94e9e)])
                delegated))
            fallback)))))

/-- Calldata below `2 ^ 255` bytes, any reply (`size_reply_lt`), and any gas. -/
def anySize : Par := { pr := prog, L := ⟨2 ^ 255 - 1, 2 ^ 138, none⟩, A := 2 ^ 600, B := 2 ^ 600 }

set_option maxRecDepth 100000 in
/-- The executor finds this tree. It gives up in the first turn of the loop, at the `MLOAD` at `0x906`. -/
theorem explore_proxy : explore anySize (fun _ => false) 3000 {} = proxyTree (.stuck 0x906) :=
  Tree.eq_of_same (by decide +kernel)

/-! ## The loop of `initialize` -/

/-- The same limits, with unknown words where the executor cannot tell what it reads. -/
def openSize : Par := { anySize with loose := true }

/-- The head of the loop. The fixed words are two return addresses and two zeros. -/
def copyLoop : Place :=
  ⟨0x8f6, [none, none, some 0, none, none, some 0x3a5, none, some 0, none, none, some 0x62, none]⟩

set_option maxRecDepth 100000 in
/-- From the loop on, nothing is written to storage. -/
theorem closed_loop : Place.closed openSize [copyLoop] 3000 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The executor finds the same tree, when it stops at the loop. -/
theorem explore_open : (explore openSize (fun s => Nat.beq s.pc 0x8f6) 3000 {}).bind
    (Place.reached [copyLoop]) = proxyTree (.stop []) :=
  Tree.eq_of_same (by decide +kernel)

end AaveV3EthereumVerify.Proofs.Proxy
