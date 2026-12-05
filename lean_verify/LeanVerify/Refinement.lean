import LeanVerify.Correctness
namespace LeanVerify
def grothx_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (grothx_kitMint grothx_kitInit 2 (2 * grothx_kitUnitCostWei)).isSome = true := by decide
example : grothx_kitMint { grothx_kitInit with locked := 2 } 1 grothx_kitUnitCostWei = none := by decide
example : grothx_kitAcceptOwner grothx_kitInit 0 = none := by decide
end LeanVerify
