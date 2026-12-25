import AdS4CFT3.D4FluxActualOneFormCartanLensRank
import AdS4CFT3.D4FluxActualMetricVectorWeakTower

/-! # Genuine fine-Cartan coexact one-form lens sector and both local vector branches

The true original physical Haar one-form Cartan lens sector
is a submodule of the previously verified original quotient
angular mass layer. Each of its fields has that very same
weak angular eigenvalue. The exact invertible original
standard local mixed Einstein/Maxwell row and field split
then applies to every such angular mode, with the original
light/heavy masses and standard AdS boundary dimensions.
No nonlinear 11D or interacting quantum operator identity
is inferred from angular ranks.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormCartanMixedMass
open D4FluxActualOneFormCartanLensRank (cartanOneLens actual_one_cartan_lens_rank)
open D4FluxActualOneFormCartanExplicitRank (oneStableMultiplicity)
open D4FluxActualCoexactLensCompletion (weakLensEigen lens_spectrum_test)
open D4FluxActualMetricVectorFluxMixing
open D4FluxActualHaarFormHilbertRestriction (H)
variable {E:Type*} [AddCommGroup E] [Module ℝ E]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem actual_refined_vector_angular_mode (n k:ℕ) (m:ℤ) (q:Fin 4→ℤ) {w:H 1}
    (W:w∈cartanOneLens n k m q):weakLensEigen 0 k m (angular n) w:=
  lens_spectrum_test n 0 k m W.2

theorem actual_refined_mixed_vector_branches (K:E→ₗ[ℝ]E) (B V:E)
    (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ) (q:Fin 4→ℤ) {w:H 1}
    (W:w∈cartanOneLens n k m q):
    weakLensEigen 0 k m (angular n) w∧
    ((einstein K n B V=0∧maxwell K n B V=0)↔
      proca K (light n) (lightField n B V)=0∧proca K (heavy n) (heavyField n B V)=0)∧
    (lightDelta n-1)*(lightDelta n-2)=light n/4∧
    (heavyDelta n-1)*(heavyDelta n-2)=heavy n/4∧
    Module.finrank ℂ (cartanOneLens n k m q)=
      if (k:ℤ)∣(∑a:Fin 4,q a)-m then oneStableMultiplicity n q else 0:=
  ⟨actual_refined_vector_angular_mode n k m q W,diagonal_equiv K n B V,
    light_boundary n,heavy_boundary n,actual_one_cartan_lens_rank n hk m q⟩

end D4FluxActualOneFormCartanMixedMass
#print axioms AdS4CFT3.D4FluxActualOneFormCartanMixedMass.actual_refined_mixed_vector_branches
