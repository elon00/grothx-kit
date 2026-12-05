import LeanVerify.Security
namespace LeanVerify
theorem grothx_kit_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : grothx_kitMint st amt val = some st') :
    st'.totalSupply <= grothx_kitMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold grothx_kitMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem grothx_kit_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : grothx_kitMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold grothx_kitMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
