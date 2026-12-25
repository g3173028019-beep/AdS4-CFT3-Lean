import AdS4CFT3.D4FluxHopfHilbertSpinVectorAction
import AdS4CFT3.D4FluxHopfFiniteCharacterAverage

/-! # Actual cyclic spin-vector Hilbert projection and exact polynomial mask

Average the genuine bounded deck action, weighted by the inverse
character. The average is a projection onto the actual closed
fixed-character subspace of angular L² equivalence classes. Its
action on every polynomial representative is precisely the finite
coefficient mask computed from the geometric phase average. This
provides the actual quotient operator used to descend the known
complete physical tower to a specified spin-lens character. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualLensHilbertProjection
open D4FluxActualHopfChargeEvaluation (phase phase_time_add phase_time_zero)
open D4FluxHopfLensCharacterOrbit (angle rotatedPolynomial)
open D4FluxHopfHilbertSpinVectorAction (nullAction cartAction null_zero null_add null_period
  cart_zero cart_add cart_period phase_circle action_polynomial)
open D4FluxHopfFiniteCharacterAverage (phase_time_nat polynomialAverage average_mask)
open D4FluxHopfPhysicalHilbertBasis (cartMap nullMap null_cart cart_null nullRep vector_intertwines)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaHopfPolynomialDirac (liftSubst)
open D4FluxRaritaHopfVectorTransform (vectorLift)
open D4FluxRaritaHopfNullClifford (vectorWeight)
open D4FluxRaritaHopfPolynomialProjection (mask)
open D4FluxWeakTTActualHilbertReduction (H HV)
open D4FluxPolynomialAngularDiracQuotient (rep)
open D4FluxWeakTTModeTangency (vectorRep)

def deck (b:Bool) (k:ℕ) (m:ℤ):H→L[ℂ] H:=phase (-m) (angle k) • cartAction b (angle k)
def character (b:Bool) (k:ℕ) (m:ℤ):Submodule ℂ H:=
  LinearMap.ker ((deck b k m).toLinearMap-LinearMap.id)
theorem mem_character (b:Bool) (k:ℕ) (m:ℤ) (v:H):
    v∈character b k m↔deck b k m v=v:=by
  rw [character,LinearMap.mem_ker]
  exact sub_eq_zero
theorem closed_character (b:Bool) (k:ℕ) (m:ℤ):IsClosed (character b k m:Set H):=by
  change IsClosed {v:H|deck b k m v-v=0}
  exact isClosed_eq ((deck b k m).continuous.sub continuous_id) continuous_const

def weighted (b:Bool) (m:ℤ) (t:ℝ) (v:H):H:=phase (-m) t • cartAction b t v
theorem weighted_add (b:Bool) (m:ℤ) (t s:ℝ) (v:H):
    weighted b m t (weighted b m s v)=weighted b m (t+s) v:=by
  simp only [weighted,map_smul,cart_add,phase_time_add,smul_smul]
theorem weighted_zero (b:Bool) (m:ℤ) (v:H):weighted b m 0 v=v:=by
  rw [weighted,phase_time_zero,cart_zero,one_smul]
theorem weighted_full (b:Bool) (m:ℤ) (v:H):weighted b m (2*Real.pi) v=v:=by
  rw [weighted,phase_circle,one_smul,show 2*Real.pi=0+2*Real.pi by ring,cart_period,cart_zero]
def projector (b:Bool) (k:ℕ) (m:ℤ):H→L[ℂ] H:=
  (k:ℂ)⁻¹ • ∑j∈Finset.range k,phase (-m) ((j:ℝ)*angle k) • cartAction b ((j:ℝ)*angle k)
theorem projector_apply (b:Bool) (k:ℕ) (m:ℤ) (v:H):
    projector b k m v=(k:ℂ)⁻¹ • ∑j∈Finset.range k,weighted b m ((j:ℝ)*angle k) v:=by
  simp [projector,weighted]
theorem projector_fixed (b:Bool) {k:ℕ} (hk:0<k) (m:ℤ) {v:H}
    (hv:v∈character b k m):projector b k m v=v:=by
  have H:= (mem_character b k m v).mp hv
  have E (j:ℕ):weighted b m ((j:ℝ)*angle k) v=v:=by
    induction j with
    | zero=>simp [weighted_zero]
    | succ j IH=>
      rw [Nat.cast_succ,add_mul,one_mul,←weighted_add,show weighted b m (angle k) v=v from H,IH]
  rw [projector_apply]
  simp_rw [E]
  rw [Finset.sum_const,Finset.card_range,←Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hk.ne'),one_smul]
theorem projector_character (b:Bool) {k:ℕ} (hk:0<k) (m:ℤ) (v:H):
    projector b k m v∈character b k m:=by
  rw [mem_character,projector_apply]
  simp only [map_smul,map_sum]
  have HD (j:ℕ):deck b k m (weighted b m ((j:ℝ)*angle k) v)=
      weighted b m (((j+1:ℕ):ℝ)*angle k) v:=by
    rw [Nat.cast_succ,add_mul,one_mul]
    change weighted b m (angle k) (weighted b m ((j:ℝ)*angle k) v)=_
    rw [weighted_add,add_comm]
  simp_rw [HD]
  apply congrArg (fun x:H=>(k:ℂ)⁻¹ • x)
  let f:=fun j:ℕ=>weighted b m ((j:ℝ)*angle k) v
  change (∑j∈Finset.range k,f (j+1))=∑j∈Finset.range k,f j
  have C:(k:ℝ)*angle k=2*Real.pi:=by
    unfold angle
    field_simp
  have E:f k=f 0:=by
    rw [show f k=weighted b m ((k:ℝ)*angle k) v from rfl,C,weighted_full]
    simp [f,weighted_zero]
  have S:=Finset.sum_range_succ f k
  rw [Finset.sum_range_succ' f k,E] at S
  exact add_right_cancel S
theorem projector_idempotent (b:Bool) {k:ℕ} (hk:0<k) (m:ℤ) (v:H):
    projector b k m (projector b k m v)=projector b k m v:=
  projector_fixed b hk m (projector_character b hk m v)

def nullRepMap (b:Bool):(Axis→F)→ₗ[ℂ] H:=
  (HV b).comp (LinearMap.pi fun a=>(rep.comp liftSubst).comp (LinearMap.proj a))
theorem nullRepMap_apply (b:Bool) (w:Axis→F):nullRepMap b w=nullRep b w:=rfl
def selectedCoefficients (k:ℕ) (m:ℤ) (w:Axis→F):Axis→F:=
  fun a=>mask (fun q=>(k:ℤ)∣q+vectorWeight a-m) (w a)

theorem projector_polynomial {k:ℕ} (hk:0<k) (b:Bool) (m:ℤ) (w:Axis→F):
    projector b k m (vectorRep b (vectorLift w))=
      vectorRep b (vectorLift (selectedCoefficients k m w)):=by
  rw [←vector_intertwines,←vector_intertwines,projector_apply]
  simp only [weighted,cartAction,ContinuousLinearMap.comp_apply,null_cart]
  simp_rw [←cartMap.map_smul]
  rw [←map_sum cartMap,←cartMap.map_smul]
  apply congrArg cartMap
  simp_rw [action_polynomial,←nullRepMap_apply,←(nullRepMap b).map_smul]
  rw [←map_sum (nullRepMap b),←(nullRepMap b).map_smul]
  apply congrArg (nullRepMap b)
  funext a
  simp only [Pi.smul_apply,Finset.sum_apply]
  change polynomialAverage k m a (w a)=selectedCoefficients k m w a
  exact average_mask hk m a (w a)
end D4FluxActualLensHilbertProjection
#print axioms AdS4CFT3.D4FluxActualLensHilbertProjection.projector_character
#print axioms AdS4CFT3.D4FluxActualLensHilbertProjection.projector_polynomial
