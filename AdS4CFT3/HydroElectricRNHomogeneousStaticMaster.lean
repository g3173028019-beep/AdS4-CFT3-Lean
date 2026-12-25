import AdS4CFT3.HydroElectricRNHomogeneousStaticPolynomial
import AdS4CFT3.HydroElectricRNHomogeneousOpticalDirichlet
/-!
# Closed-form homogeneous static master and true UV slope

The elementary polynomial solution is now tied to the original
RN finite-momentum master at exactly K=c=s=0. The hot incoming
Dirichlet theorem identifies the actual global solution with
this explicit function. Consequently the selected s=0 regular
optical field has exact boundary slope, exact horizon value,
and vanishing normalized horizon field at the extremal parameter.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
namespace HomogeneousStatic

lemma lapse_eq (a u:ℝ):lapse a u=f a u:=by unfold lapse f;ring
lemma lapseD_eq (a u:ℝ):lapseD a u=fp a u:=by unfold lapseD fp;ring

theorem actual_polynomial_regular {a:ℝ} (ha:0≤a) (R:ℂ):
    RegularEF a 0 0 0 (optical a R) (fun _=>opticalD a R):=by
  constructor
  · exact ((continuous_const.sub (Complex.continuous_ofReal.const_mul (gamma a:ℂ))).const_mul R).continuousOn
  · exact continuousOn_const
  · intro u U
    have P:=actual_static_optical ha R u
    rw [lapseD_eq] at P
    refine ⟨0,optical_deriv a R u,hasDerivAt_const u (opticalD a R),?_⟩
    unfold V
    push_cast
    simp
    linear_combination (norm:=ring) P

theorem actual_static_master_closed_form {a:ℝ} (ha:0≤a) (hot:a<3)
    {R:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a 0 0 0 Y D) (Y0:Y 0=R):
    EqOn Y (optical a R) (Icc 0 1)∧EqOn D (fun _=>opticalD a R) (Icc 0 1):=by
  obtain ⟨X,Q,B,C,U⟩:=HomogeneousOptical.actual_homogeneous_optical ha hot
    (show 0≤(0:ℂ).re by norm_num) R
  have P:=U Y D A Y0
  have H:=U (optical a R) (fun _=>opticalD a R) (actual_polynomial_regular ha R)
    (by simp [optical])
  have fld:EqOn Y (optical a R) (Icc 0 1):=fun u W=>(P W).trans (H W).symm
  refine ⟨fld,?_⟩
  have slope:∀u∈Ioo (0:ℝ) 1,D u=opticalD a R:=by
    intro u W
    obtain ⟨Z,F,_,_⟩:=A.equation u W
    have O:=optical_deriv a R u
    apply F.unique (O.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds W.1 W.2] with v V
    exact fld ⟨V.1.le,V.2.le⟩
  intro u W
  rcases W.1.eq_or_lt with E|E
  · subst u
    apply tendsto_nhds_unique
      (end_left A.slopeC) (show Tendsto D (𝓝[>](0:ℝ)) (𝓝 (opticalD a R)) by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
        exact (slope u U).symm)
  rcases W.2.eq_or_lt with E1|E1
  · subst u
    apply tendsto_nhds_unique (end_right A.slopeC)
      (show Tendsto D (𝓝[<](1:ℝ)) (𝓝 (opticalD a R)) by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
        exact (slope u U).symm)
  · exact slope u ⟨E,E1⟩

theorem static_master_slope {a:ℝ} (ha:0≤a) (hot:a<3)
    {R:ℂ} {Y D:ℝ→ℂ} (A:RegularEF a 0 0 0 Y D) (Y0:Y 0=R):
    D 0=-(gamma a:ℂ)*R ∧ Y 1=R*(1-(gamma a:ℂ)):=by
  have E:=actual_static_master_closed_form ha hot A Y0
  refine ⟨E.2 (by norm_num),?_⟩
  rw [E.1 (show (1:ℝ)∈Icc 0 1 by norm_num)]
  simp [optical]

end HomogeneousStatic
end AdS4CFT3.Planar.Hydro.FiniteKStability
