import AdS4CFT3.D4FluxActualScalarPlaneRotation
import AdS4CFT3.D4FluxActualTensorHighestHopfCharacter

/-! # True real covector rotation in one independent orbital plane

The genuine null coframe basis diagonalizes a single real
plane rotation, not just the simultaneous Hopf turn. The
selected actual two Cartesian covectors rotate by their
real cos/sin matrix, whereas the other six Cartesian
covectors are fixed. This checks the vector-spinor slot
factor geometrically before using independent Cartan ranks.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanVectorPlaneCovector
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualScalarPlaneRotation (real_slot_weight)
open D4FluxActualFormCircleCharacter (phase phase_zero_charge)
open D4FluxActualFormHopfPullback (phase_plus phase_minus)
open D4FluxActualNullCoframeTransform
  (Coframe realCov nullCov nullCobasis nullCobasis_apply evenAxis oddAxis plane plane_even plane_odd
   weight_even weight_odd null_even null_odd unnull_even unnull_odd inverse_null)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def planeCovTurn (a:Fin 4) (t:ℝ):Coframe→ₗ[ℂ]Coframe:=
  nullCobasis.constr ℂ fun i=>phase (slotPlaneWeight a i) t • nullCov i

theorem planeCov_null (a:Fin 4) (t:ℝ) (i:Axis):
    planeCovTurn a t (nullCov i)=phase (slotPlaneWeight a i) t • nullCov i:=by
  rw [←nullCobasis_apply,planeCovTurn,Module.Basis.constr_basis,nullCobasis_apply]

theorem cov_even_inverse (b:Fin 4):
    realCov (evenAxis b)=(1/2:ℂ) • (nullCov (evenAxis b)+nullCov (oddAxis b)):=by
  rw [←inverse_null realCov (evenAxis b),unnull_even]
  rfl

theorem cov_odd_inverse (b:Fin 4):
    realCov (oddAxis b)=(-Complex.I/2) • (nullCov (evenAxis b)-nullCov (oddAxis b)):=by
  rw [←inverse_null realCov (oddAxis b),unnull_odd]
  rfl

theorem own_even_cov (a:Fin 4) (t:ℝ):
    planeCovTurn a t (realCov (evenAxis a))=
      (Real.cos t:ℂ) • realCov (evenAxis a)-(Real.sin t:ℂ) • realCov (oddAxis a):=by
  conv_lhs=>rw [cov_even_inverse,map_smul,map_add,planeCov_null,planeCov_null,real_slot_weight,real_slot_weight,
    plane_even,plane_odd,if_pos rfl,if_pos rfl,weight_even,weight_odd,phase_plus,phase_minus]
  simp only [nullCov,null_even,null_odd,smul_add,smul_sub,smul_smul]
  have E:Complex.I^2= -1:=by rw [pow_two,Complex.I_mul_I]
  match_scalars <;>ring_nf <;>simp only [E] <;>ring

theorem own_odd_cov (a:Fin 4) (t:ℝ):
    planeCovTurn a t (realCov (oddAxis a))=
      (Real.cos t:ℂ) • realCov (oddAxis a)+(Real.sin t:ℂ) • realCov (evenAxis a):=by
  conv_lhs=>rw [cov_odd_inverse,map_smul,map_sub,planeCov_null,planeCov_null,real_slot_weight,real_slot_weight,
    plane_even,plane_odd,if_pos rfl,if_pos rfl,weight_even,weight_odd,phase_plus,phase_minus]
  simp only [nullCov,null_even,null_odd,smul_add,smul_sub,smul_smul]
  have E:Complex.I^2= -1:=by rw [pow_two,Complex.I_mul_I]
  match_scalars <;>ring_nf <;>simp only [E] <;>ring

theorem other_even_cov (a b:Fin 4) (t:ℝ) (H:b≠a):
    planeCovTurn a t (realCov (evenAxis b))=realCov (evenAxis b):=by
  rw [cov_even_inverse,map_smul,map_add,planeCov_null,planeCov_null,real_slot_weight,real_slot_weight,
    plane_even,plane_odd,if_neg H,if_neg H,phase_zero_charge,one_smul,one_smul]

theorem other_odd_cov (a b:Fin 4) (t:ℝ) (H:b≠a):
    planeCovTurn a t (realCov (oddAxis b))=realCov (oddAxis b):=by
  rw [cov_odd_inverse,map_smul,map_sub,planeCov_null,planeCov_null,real_slot_weight,real_slot_weight,
    plane_even,plane_odd,if_neg H,if_neg H,phase_zero_charge,one_smul,one_smul]

end D4FluxActualCartanVectorPlaneCovector
#print axioms AdS4CFT3.D4FluxActualCartanVectorPlaneCovector.own_even_cov
#print axioms AdS4CFT3.D4FluxActualCartanVectorPlaneCovector.own_odd_cov
