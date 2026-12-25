import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticCoupled
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEJLWave
/-! True original static extremal coupled Schwarzschild equations. -/
noncomputable section
set_option maxHeartbeats 400000
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma static_phase_zero (u:ℝ):phase 3 0 u=1:=by simp [phase]
lemma static_field_eq (Y:ℝ→ℂ):fieldSch 3 0 Y=Y:=by
  funext u;simp [fieldSch,static_phase_zero]
lemma static_slope_eq (Y D:ℝ→ℂ):slopeSch 3 0 Y D=D:=by
  funext u;simp [slopeSch,static_phase_zero]
lemma static_momentum_eq (Y D:ℝ→ℂ):momSch 3 0 Y D=(fun u=>(f 3 u:ℂ)*D u):=by
  funext u;simp [momSch,preMomentum,static_phase_zero]

theorem static_coupled_schwarz_physical {K:ℝ} (K0:0<K) {ψ ψd v vd:ℝ→ℂ}
    (A:StaticInvariantPair K (rootP 3 K) (rootM 3 K) ψ ψd v vd):
    CoupledSchwarz 3 K 0 (fieldSch 3 0 ψ) (slopeSch 3 0 ψ ψd) (momSch 3 0 ψ ψd)
      (fieldSch 3 0 v) (slopeSch 3 0 v vd) (momSch 3 0 v vd):=by
  rw [static_field_eq,static_slope_eq,static_momentum_eq,static_field_eq,static_slope_eq,static_momentum_eq]
  constructor
  · intro u U;obtain ⟨_,_,h,_,_,_,_,_⟩:=A.pairEquation u U;exact h
  · intro u U;obtain ⟨_,_,_,_,h,_,_,_⟩:=A.pairEquation u U;exact h
  · intro _ _;rfl
  · intro _ _;rfl
  · intro u U
    obtain ⟨Z,T,p,pd,q,qd,E,F⟩:=A.pairEquation u U
    obtain ⟨a,b,_,_⟩:=extreme_ejl_couplings K0 U
    rw [a,b] at E
    apply ((fp_is_deriv 3 u).ofReal_comp.fun_mul pd).congr_deriv
    norm_num at E ⊢
    linear_combination (norm:=ring) E
  · intro u U
    obtain ⟨Z,T,p,pd,q,qd,E,F⟩:=A.pairEquation u U
    obtain ⟨_,_,a,b⟩:=extreme_ejl_couplings K0 U
    rw [a,b] at F
    apply ((fp_is_deriv 3 u).ofReal_comp.fun_mul qd).congr_deriv
    push_cast at F
    norm_num at F ⊢
    linear_combination (norm:=ring) F

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
