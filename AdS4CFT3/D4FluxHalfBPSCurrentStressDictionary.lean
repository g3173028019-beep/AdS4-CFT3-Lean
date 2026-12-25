import AdS4CFT3.D4FluxDilatationStressGeometry
import AdS4CFT3.D4FluxTopologicalCurrentDictionary
import AdS4CFT3.D4FluxHalfBPSFermiSea

/-! # Joint current/stress measurement of finite-rank half-BPS monopole states

For the one-polarization chiral sector at level k, the actual filled
radial spectrum gives Δ=kM/2 at magnetic charge M=Σmᵢ. The KK fiber
weight is kM, but the unit-period topological current couples to M.
The compact charge and dilation measurements therefore give the precise
*linear* relation C_TOO†=−3k C_{J_top OO†}/4. It remains meaningful
at M=0 and is independent of the unknown scalar two-point normalization.
This equality concerns the two separated scalar-pair tensor coefficients,
not C_T, a two-point central charge, and not a generic unprotected OPE.
The chiral-primary identification and Ward inputs are kept explicit. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSCurrentStressDictionary
open D4FluxHalfBPSFermiSea (GNO boxes fill delta RCharge)
open D4FluxFiniteSphereCurrentWard (twoPoint threeAmplitude)
abbrev Jflux:=D4FluxWardSphereParametrization.integrated
abbrev Tflux:=D4FluxDilatationStressGeometry.integrated
theorem unit (k:ℕ) [NeZero k] (M:ℕ):
    D4FluxTopologicalCurrentDictionary.unitCharge k ((k:ℤ)*M)=M := by
  have K:(k:ℤ)≠0:=by exact_mod_cast NeZero.ne k
  exact Int.mul_ediv_cancel_left _ K
theorem shortening {N:ℕ} (k:ℕ) (m:GNO N):
    (delta k (fill m):ℝ)=(k:ℝ)*boxes m/2 := by
  have E:=congrArg (fun z:ℚ=>(z:ℝ)) (D4FluxHalfBPSFermiSea.BPS k m)
  simpa [RCharge] using E
def ChargeWard (R r Δ j C M:ℝ):Prop:=threeAmplitude R Δ j*Jflux R r=M*twoPoint R Δ C
def DilationWard (R r Δ t C:ℝ):Prop:=D4FluxFiniteSphereDilatation.amplitude R Δ t*Tflux R r= -Δ*twoPoint R Δ C
theorem independent (R r Δ j a C M:ℝ) (P:0<r) (L:r<R):
    ChargeWard R r Δ j C M ∧DilationWard R r Δ a C ↔
      j=M*C/(4*Real.pi) ∧a= -3*Δ*C/(8*Real.pi) := by
  unfold ChargeWard DilationWard Jflux Tflux
  rw [D4FluxWardSphereParametrization.chart_flux R r (P.trans L) P L.ne,
    D4FluxFiniteSphereCurrentWard.normalization R r Δ j M C P L,
    D4FluxDilatationStressGeometry.dictionary R r Δ a C P L]
theorem finite_rank {N:ℕ} (k:ℕ) [NeZero k] (m:GNO N) (R r j a C:ℝ) (P:0<r) (L:r<R):
    let Δ:ℝ:=delta k (fill m)
    (ChargeWard R r Δ j C (D4FluxTopologicalCurrentDictionary.unitCharge k (RCharge k m):ℝ) ∧DilationWard R r Δ a C) ↔
      j=(boxes m:ℝ)*C/(4*Real.pi) ∧a= -3*(k:ℝ)*j/4 := by
  dsimp only
  rw [independent _ _ _ _ _ _ _ P L,shortening,RCharge,Nat.cast_mul,unit]
  push_cast
  constructor
  · rintro ⟨h,g⟩;refine ⟨h,?_⟩;rw [g,h];ring
  · rintro ⟨h,g⟩;refine ⟨h,?_⟩;rw [g,h];ring
theorem orientation (Δ j a C M:ℝ) (R r:ℝ) (P:0<r) (L:r<R)
    (H:ChargeWard R r Δ j C M) (D:DilationWard R r Δ a C) (Cpos:0<C) (Mpos:0<M) (Dpos:0<Δ):
    0<j ∧a<0 := by
  rcases (independent _ _ _ _ _ _ _ P L).mp ⟨H,D⟩ with ⟨rfl,rfl⟩
  constructor
  · positivity
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Dpos) Cpos) (by positivity)
end AdS4CFT3.D4FluxHalfBPSCurrentStressDictionary
#print axioms AdS4CFT3.D4FluxHalfBPSCurrentStressDictionary.finite_rank
