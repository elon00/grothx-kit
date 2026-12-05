import LeanVerify.Invariants
namespace LeanVerify
theorem grothx_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : grothx_kitMint st amt val = none := by
  simp [grothx_kitMint, hLock]

theorem grothx_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * grothx_kitUnitCostWei) : grothx_kitMint st amt val = none := by
  unfold grothx_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem grothx_kit_zero_owner_rejected (st : ContractState) :
    grothx_kitAcceptOwner st 0 = none := by
  simp [grothx_kitAcceptOwner]
end LeanVerify
