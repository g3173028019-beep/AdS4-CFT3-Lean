import AdS4CFT3.D4FluxActualFockPlaneWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # The actual Spin half-angle turn in each independent complex plane

Exponentiating the genuine real Clifford bivector in one plane
gives the usual cos(t/2) + sin(t/2) Γ_even Γ_odd. Its actual
Weyl-Fock realization is diagonal with the independently derived
doubled individual occupation weight. This proves the geometric
half-angle phase of each Fock component and makes explicit the
central sign at a 2π rotation, before combining with orbital
polynomial weights.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFockPlaneSpinTurn
open D4FluxActualFockPlaneWeights (even4 odd4 spinPlaneWeight2 actual_plane_generator plane_bit)
open D4FluxEightCliffordChiralRealization (Ket S G occ)
set_option backward.isDefEq.respectTransparency false

def halfPhase (q:ℤ) (t:ℝ):ℂ:=Complex.exp (Complex.I*(q:ℂ)*((t/2:ℝ):ℂ))

theorem spinPlaneWeight_sign (c:Bool) (s:Ket) (a:Fin 4):
    spinPlaneWeight2 c s a=1∨spinPlaneWeight2 c s a= -1:=by
  rcases plane_bit c s a with H|H <;>simp [spinPlaneWeight2,H]

theorem halfPhase_sign (q:ℤ) (t:ℝ) (H:q=1∨q= -1):
    halfPhase q t=(Real.cos (t/2):ℂ)+(Real.sin (t/2):ℂ)*Complex.I*(q:ℂ):=by
  rcases H with rfl|rfl
  · unfold halfPhase
    rw [Int.cast_one,mul_one,mul_comm Complex.I,Complex.exp_mul_I]
    simp
  · unfold halfPhase
    rw [Int.cast_neg,Int.cast_one,mul_neg,mul_one,neg_mul,mul_comm Complex.I]
    rw [show -( ((t/2:ℝ):ℂ)*Complex.I)= (-((t/2:ℝ):ℂ))*Complex.I by ring,
      Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    simp <;>ring

def spinPlaneTurn (c:Bool) (a:Fin 4) (t:ℝ) (v:S):S:=
  (Real.cos (t/2):ℂ) • v+(Real.sin (t/2):ℂ) • G c (even4 a) (G (!c) (odd4 a) v)

theorem true_spin_plane_turn (c:Bool) (a:Fin 4) (t:ℝ) (v:S) (s:Ket):
    spinPlaneTurn c a t v s=halfPhase (spinPlaneWeight2 c s a) t*v s:=by
  unfold spinPlaneTurn
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [actual_plane_generator,halfPhase_sign _ _ (spinPlaneWeight_sign c s a)]
  ring

theorem actual_plane_2pi_sign (c:Bool) (a:Fin 4) (v:S):
    spinPlaneTurn c a (2*Real.pi) v= -v:=by
  unfold spinPlaneTurn
  have E:2*Real.pi/2=Real.pi:=by ring
  rw [E,Real.cos_pi,Real.sin_pi]
  push_cast
  simp

end D4FluxActualFockPlaneSpinTurn
#print axioms AdS4CFT3.D4FluxActualFockPlaneSpinTurn.true_spin_plane_turn
#print axioms AdS4CFT3.D4FluxActualFockPlaneSpinTurn.actual_plane_2pi_sign
