import LeanVerify.Transitions
namespace LeanVerify
def grothx_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= grothx_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
