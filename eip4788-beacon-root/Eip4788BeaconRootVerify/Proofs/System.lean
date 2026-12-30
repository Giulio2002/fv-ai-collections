import Eip4788BeaconRootVerify.Spec.System
import Eip4788BeaconRootVerify.Proofs.Dispatch
import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot
import Eip4788BeaconRootVerify.Proofs.System.Witness
import Eip4788BeaconRootVerify.Proofs.System.Retention
import Eip4788BeaconRootVerify.Proofs.System.CodeHashes
import Eip4788BeaconRootVerify.Proofs.System.OtherCalls
import Eip4788BeaconRootVerify.Proofs.System.Transactions
import Eip4788BeaconRootVerify.Proofs.System.WholeBlock
import Eip4788BeaconRootVerify.Proofs.System.MidTransaction
import Eip4788BeaconRootVerify.Proofs.System.NestedLookup
import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.NoCalls
import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Floors
import Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.Leads

/-!
# Project-Wide Composed System Proofs (`Eip4788BeaconRootVerify.Proofs.System`)

Compose the individual contract bytecode proofs of `eip4788-beacon-root` under EthLib's
`MessageRunner` / `SpecOn` / `runFrame` to prove end-to-end cross-contract invariants
(or concrete cross-contract counterexample refutations).
-/

namespace Eip4788BeaconRootVerify.Proofs.System

open Eip4788BeaconRootVerify.Spec.System

theorem all_pinned_code_sizes :
    Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot.CODE.size = Eip4788BeaconRootVerify.Code.Eip4788BeaconRoot.CODE_SIZE :=
  Eip4788BeaconRootVerify.Proofs.Eip4788BeaconRoot.pinned_code_size

end Eip4788BeaconRootVerify.Proofs.System
