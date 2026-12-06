import LeanVerify.Transitions
namespace LeanVerify
def solcx_runSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= solcx_runMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
