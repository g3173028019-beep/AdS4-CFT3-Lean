import AdS4CFT3.D4FluxActualTensorCartanReynolds

/-! # A genuine joint character projection preserves each matching coefficient

For an actual linearly extracted coefficient whose true
plane character equals the prescribed one, the corresponding
finite Reynolds phase factors cancel exactly on that
coefficient, for every positive averaging level. Iterate
the four verified averaging operations. This supplies the
coefficient reconstruction step in the true homogeneous
TT Cartan decomposition.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanMatchingProjection
open D4FluxActualTensorCartanReynolds
open D4FluxActualTensorExactReynolds (avg avg_apply twist_apply)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualHaarDeckProjection (phase_reciprocal)
variable {E:Type*} [AddCommGroup E] [Module ℂ E]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem plane_matching_coefficient (A:FourCircle E) (c:E→ₗ[ℂ]ℂ) (q:Fin 4→ℤ)
    (D:∀a:Fin 4,∀t:ℝ,∀v:E,c ((A.plane a).turn t v)=phase (q a) t*c v)
    {k:ℕ} (hk:0<k) (a:Fin 4) (v:E):
    c (avg (A.plane a) k (q a) v)=c v:=by
  rw [avg_apply,map_smul,map_sum]
  simp only [twist_apply,map_smul,D,smul_eq_mul,←mul_assoc,phase_reciprocal,one_mul,Finset.sum_const,Finset.card_range]
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.ne_of_gt hk),one_mul]

theorem list_matching_coefficient (A:FourCircle E) (c:E→ₗ[ℂ]ℂ) (q:Fin 4→ℤ)
    (D:∀a:Fin 4,∀t:ℝ,∀v:E,c ((A.plane a).turn t v)=phase (q a) t*c v)
    {k:ℕ} (hk:0<k) (l:List (Fin 4)) (v:E):
    c (jointAvgList A k q l v)=c v:=by
  induction l with
  | nil=>rfl
  | cons a l IH=>
    change c (avg (A.plane a) k (q a) (jointAvgList A k q l v))=c v
    rw [plane_matching_coefficient A c q D hk a,IH]

theorem joint_matching_coefficient (A:FourCircle E) (c:E→ₗ[ℂ]ℂ) (q:Fin 4→ℤ)
    (D:∀a:Fin 4,∀t:ℝ,∀v:E,c ((A.plane a).turn t v)=phase (q a) t*c v)
    {k:ℕ} (hk:0<k) (v:E):
    c (jointAvg A k q v)=c v:=list_matching_coefficient A c q D hk allPlanes v

end D4FluxActualTensorCartanMatchingProjection
#print axioms AdS4CFT3.D4FluxActualTensorCartanMatchingProjection.joint_matching_coefficient
