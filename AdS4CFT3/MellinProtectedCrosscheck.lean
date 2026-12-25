import AdS4CFT3.MellinSemishortLoop
/-! # Independent [0200] crossing check of protected one-loop spectra
This crossed-channel polynomial was not used to extract either (A,+) or
(A,2). Check its actual integral against both previously measured towers. -/
namespace AdS4CFT3.MellinProtectedCrosscheck
open Real MellinCrossedChannels MellinSemishortLoop
open MellinProtectedLoop (scale)
noncomputable section
def l (j:ℕ):ℚ:=let x:ℚ:=j;12*(x+1)^2*(x+2)^2/((2*x+1)*(2*x+3)^2*(2*x+5))
def m (j:ℕ):ℚ:=let x:ℚ:=j;2*(x+2)*(x+3)/((2*x+3)*(2*x+7))
def combination (j:ℕ):ℝ:=(l j:ℝ)*OPE (j-1)+(m j:ℝ)*MellinProtectedTower.OPE j+(3/4)*OPE (j+1)
def pair (j:ℕ)(a b:ℕ→ℚ):ℚ:=l j*a (j-1)+m j*b j+(3/4)*a (j+1)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
theorem audited (j:ℕ)(hj:j=6 ∨ j=8):
    pair j oddA MellinProtectedTower.A=rA (j+2) a₂ b₂ ∧
    pair j oddB MellinProtectedTower.B=rB (j+2) b₂:=by
  rcases hj with rfl|rfl <;>decide +kernel
/-- The independently integrated physical [0200] right side equals
the mixture inferred exclusively from [0040], [0120], at ℓ=6 and ℓ=8. -/
theorem two_channels (j:ℕ)(hj:j=6 ∨ j=8):combination j=raw (j+2) evenCut:=by
  have h:=audited j hj;have le:6≤j:=by omega
  rw [combination,all_spins _ (by omega),all_spins _ (by omega),MellinProtectedTower.all_spins j (by omega),
    halfRow a₂ b₂ (by omega) evenCut (fun _ hx=>even hx),←h.1,←h.2]
  unfold pair;push_cast;ring
#print axioms two_channels
end
end AdS4CFT3.MellinProtectedCrosscheck
