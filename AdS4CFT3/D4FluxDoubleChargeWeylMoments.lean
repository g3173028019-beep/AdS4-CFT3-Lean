import AdS4CFT3.D4FluxUnitaryFundamentalPieri

/-! # One-cycle and two-cycle scalar moments in a repeated two-color block

At determinant charge one, twice-grade two states of two identical
colors have two Bose contractions. Integrating the identity
contraction (Tr U)² against det(U)⁻¹ contributes +1 after division
by the Weyl order. Integrating the swap contraction Tr(U²) instead
contributes −1. Both enter with positive sign only when the two
opposite gauge nodes are combined; dropping either sign at one
node does not implement the residual U(2) projection. The compact
integrals are evaluated by characters, not angle sampling. -/
noncomputable section
namespace AdS4CFT3.D4FluxDoubleChargeWeylMoments
open MeasureTheory
open scoped ComplexConjugate
open D4FluxIndexHaarProjection (character probability)
open D4FluxResidualWeylAlternant (Charge Cartan staircase wave powers alt matrix regular orthogonality)
open D4FluxUnitaryBlockDenominator (block fourier)
open D4FluxUnitaryFundamentalPieri (alt_integrable)
def q (i j:ℕ):Charge 2:=![(i:ℤ),(j:ℤ)]
def determinant (x:Cartan 2):ℂ:=wave (x 0)*wave (x 1)
def traces (swap:Bool) (x:Cartan 2):ℂ:=if swap then wave (x 0)^2+wave (x 1)^2 else (wave (x 0)+wave (x 1))^2
def coefficient (swap:Bool):ℂ:=if swap then -1 else 1
theorem alternates (a b:ℕ) (x:Cartan 2):
    alt (q a b) x=wave (x 0)^a*wave (x 1)^b-wave (x 1)^a*wave (x 0)^b := by
  rw [matrix,Matrix.det_fin_two];simp [q,powers]
theorem base (x:Cartan 2):alt (staircase 2) x=wave (x 1)-wave (x 0) := by
  have E:staircase 2=q 0 1:=by funext i;fin_cases i <;>rfl
  rw [E,alternates];ring
theorem rectangle (x:Cartan 2):alt (q 1 2) x=determinant x*alt (staircase 2) x := by
  rw [alternates,base,determinant];ring
theorem characters (b:Bool) (x:Cartan 2):
    traces b x*alt (staircase 2) x=alt (q 0 3) x+coefficient b*alt (q 1 2) x := by
  rw [base,alternates,alternates];cases b <;>simp [traces,coefficient] <;>ring
def kernel (b:Bool) (x:Cartan 2):ℂ:=block x*conj (determinant x)*traces b x
theorem wave_expansion (b:Bool) (x:Cartan 2):
    kernel b x=alt (q 0 3) x*conj (alt (q 1 2) x)+coefficient b*(alt (q 1 2) x*conj (alt (q 1 2) x)) := by
  calc
    _=(traces b x*alt (staircase 2) x)*conj (alt (q 1 2) x):=by rw [kernel,rectangle,D4FluxUnitaryBlockDenominator.fourier,map_mul];ring
    _=_:=by rw [characters];ring
theorem dominant (a b:ℕ) (h:a<b):StrictMono (q a b) := by
  intro i j lt;fin_cases i <;>fin_cases j <;>simp_all [q]
theorem cross:(q 0 3)≠q 1 2 := by intro e;have h:=congrFun e 0;norm_num [q] at h
theorem one_group (b:Bool):
    (∫x:Cartan 2,kernel b x ∂probability (Fin 2))=2*coefficient b := by
  simp_rw [wave_expansion]
  rw [integral_add (alt_integrable _ _) ((alt_integrable _ _).const_mul _),integral_const_mul,
    orthogonality _ _ (dominant _ _ (by decide)) (dominant _ _ (by decide)),
    orthogonality _ _ (dominant _ _ (by decide)) (dominant _ _ (by decide))]
  simp [cross];norm_num;ring
theorem identity_contraction:(∫x:Cartan 2,kernel false x ∂probability (Fin 2))=2:=by rw [one_group];norm_num [coefficient]
theorem exchange_contraction:(∫x:Cartan 2,kernel true x ∂probability (Fin 2))= -2:=by rw [one_group];norm_num [coefficient]
end AdS4CFT3.D4FluxDoubleChargeWeylMoments
#print axioms AdS4CFT3.D4FluxDoubleChargeWeylMoments.exchange_contraction
