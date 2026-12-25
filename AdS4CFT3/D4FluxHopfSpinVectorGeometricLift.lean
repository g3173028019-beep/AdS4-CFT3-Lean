import AdS4CFT3.D4FluxActualHopfChargeEvaluation

/-! # The Fock and null vector phases are the actual inverse rotation lift

The null-basis action used in the Hilbert projector must represent the
geometric deck rotation with the correct sign, not an arbitrary
diagonal grading. For a null vector e_even±i e_odd, the inverse
real rotation has eigencharacter exp(±it). The actual Fock
Clifford operator intertwines the corresponding spin phase exactly
because its nonzero occupation transitions shift the spin weight
by that null vector's weight. Hence the phase accompanying pullback
is the inverse vector-spin lift of the same actual base rotation.
The two allowed spin structures for even lens order are encoded by
the central ± sign, rather than arbitrary continuous twists. -/
noncomputable section
namespace AdS4CFT3.D4FluxHopfSpinVectorGeometricLift
open D4FluxActualHopfChargeEvaluation (phase phase_add phase_weight phase_ne phase_time_add phase_time_zero)
open D4FluxRaritaHopfNullClifford (vectorWeight spinWeight K active coefficient coefficient_zero weight_step even odd dual)
open D4FluxRaritaHopfBasisTransform (U realEntry imagEntry toCart)
open D4FluxEightCliffordChiralRealization (Ket G flip)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
abbrev Spin:=Bool→Ket→ℂ

def spinLift (t:ℝ):Spin→ₗ[ℂ] Spin where
  toFun v c s:=phase (spinWeight c s) t*v c s
  map_add' v w:=by funext c s;simp [mul_add]
  map_smul' r v:=by funext c s;simp [smul_eq_mul];ring
def nullClifford (i:Axis):Spin→ₗ[ℂ] Spin where
  toFun v c s:=K c i (v (!c)) s
  map_add' v w:=by funext c s;exact congrFun (map_add (K c i) (v (!c)) (w (!c))) s
  map_smul' r v:=by funext c s;exact congrFun (map_smul (K c i) r (v (!c))) s
theorem covers_null (t:ℝ) (i:Axis) (v:Spin):
    spinLift t (nullClifford i v)=(phase (vectorWeight i) t) •
      nullClifford i (spinLift t v):=by
  funext c s
  change phase (spinWeight c s) t*((coefficient c i s:ℂ)*v (!c) (flip i s))=
    phase (vectorWeight i) t*((coefficient c i s:ℂ)*
      (phase (spinWeight (!c) (flip i s)) t*v (!c) (flip i s)))
  cases h:active c i s
  · rw [coefficient_zero h];simp
  · rw [weight_step c i s h,phase_add]
    ring

theorem spin_add (t s:ℝ) (v:Spin):spinLift t (spinLift s v)=spinLift (t+s) v:=by
  funext c k
  change phase (spinWeight c k) t*(phase (spinWeight c k) s*v c k)=
    phase (spinWeight c k) (t+s)*v c k
  rw [phase_time_add];ring
theorem spin_zero (v:Spin):spinLift 0 v=v:=by
  funext c s;change phase (spinWeight c s) 0*v c s=v c s;rw [phase_time_zero,one_mul]

theorem inverse_vector_column (a i:Axis) (t:ℝ):
    (Real.cos t:ℂ)*U a i+(vectorWeight a:ℂ)*(Real.sin t:ℂ)*U (dual a) i=
      phase (vectorWeight i) t*U a i:=by
  rw [phase_weight]
  fin_cases a <;>fin_cases i <;>
    norm_num [U,realEntry,imagEntry,vectorWeight,even,odd,dual,Fin.ofNat] <;>
    ring_nf <;>simp [Complex.I_sq] <;>ring
variable {E:Type*} [AddCommGroup E] [Module ℂ E]
def inverseRotate (t:ℝ) (w:Axis→E) (a:Axis):E:=
  (Real.cos t:ℂ) • w a+((vectorWeight a:ℂ)*(Real.sin t:ℂ)) • w (dual a)
def diagonal (t:ℝ) (w:Axis→E) (i:Axis):E:=phase (vectorWeight i) t • w i
theorem cart_inverse_rotation (t:ℝ) (w:Axis→E):
    toCart (diagonal t w)=inverseRotate t (toCart w):=by
  funext a
  simp only [toCart,diagonal,inverseRotate,Finset.smul_sum,smul_smul,←Finset.sum_add_distrib,←add_smul]
  apply Finset.sum_congr rfl;intro i _
  rw [inverse_vector_column,mul_comm]
end D4FluxHopfSpinVectorGeometricLift
#print axioms AdS4CFT3.D4FluxHopfSpinVectorGeometricLift.covers_null
#print axioms AdS4CFT3.D4FluxHopfSpinVectorGeometricLift.cart_inverse_rotation
