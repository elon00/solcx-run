import LeanVerify.Invariants
namespace LeanVerify
theorem solcx_run_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : solcx_runMint st amt val = none := by
  simp [solcx_runMint, hLock]

theorem solcx_run_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * solcx_runUnitCostWei) : solcx_runMint st amt val = none := by
  unfold solcx_runMint
  simp [Nat.not_le_of_lt hUnder]

theorem solcx_run_zero_owner_rejected (st : ContractState) :
    solcx_runAcceptOwner st 0 = none := by
  simp [solcx_runAcceptOwner]
end LeanVerify
