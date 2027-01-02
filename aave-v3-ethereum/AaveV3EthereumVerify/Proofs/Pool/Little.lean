import AaveV3EthereumVerify.Proofs.Pool.Entry

/-!
# The same trees with little gas (`AaveV3EthereumVerify.Proofs.Pool.Little`)

For liveness the executor must find the written trees also under the limits `quick`: little gas, and calldata and
replies of at most 64 KiB. The files in `Little` let the kernel compare them, in three parts that build at the same
time.
-/

namespace AaveV3EthereumVerify.Proofs.Pool

open AaveV3EthereumVerify.Proofs.Sym

/-- The executor finds the written tree also with little gas, for calldata and replies of at most 64 KiB. -/
def Fn.Quick (f : Fn) : Prop := explore quick (fun _ => false) STEPS { facts := known f.selector } = f.tree

def Fn.quickTest (f : Fn) : Bool :=
  (explore quick (fun _ => false) STEPS { facts := known f.selector }).same f.tree

theorem Fn.quick_of_test {f : Fn} (h : f.quickTest = true) : f.Quick := by
  unfold Fn.quickTest at h
  unfold Fn.Quick
  exact Tree.eq_of_same h

/-- The functions without a loop. -/
def Fn.straight (f : Fn) : Bool := f.loops.isEmpty

/-- All straight functions of a list pass. -/
def quickAll (l : List Fn) : Bool := l.all fun f => !f.straight || f.quickTest

end AaveV3EthereumVerify.Proofs.Pool
