import LeanVerify.Correctness
namespace LeanVerify
def solcx_runInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (solcx_runMint solcx_runInit 2 (2 * solcx_runUnitCostWei)).isSome = true := by decide
example : solcx_runMint { solcx_runInit with locked := 2 } 1 solcx_runUnitCostWei = none := by decide
example : solcx_runAcceptOwner solcx_runInit 0 = none := by decide
end LeanVerify
