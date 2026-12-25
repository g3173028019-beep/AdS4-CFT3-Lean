import AdS4CFT3.TwistedABJMActualTripledGenericInteriorWork
import AdS4CFT3.TwistedABJMActualSplitSourceChartContinuity

/-! # True generic centered local work persists under physical source perturbation
At a fixed regular original shifted edge, the exact cubed four-flavor
ratios, physical twists, oriented dissipation and actual two-node test
work are continuous in the real four chemical angles. Thus strict local
negative work survives perturbations, not only equal-upper special loci. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
open AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection

theorem actual_generic_centered_angle_continuous(a:Fin 4):Continuous (fun φ:Fin 4→ℝ=>actualGenericCenteredAngle φ a):=by
  unfold actualGenericCenteredAngle
  split_ifs <;>fun_prop

theorem actual_mixed_twist_angle_continuous(a:Fin 4):Continuous (fun φ:Fin 4→ℝ=>actualMixedTwistAngle φ a):=by
  unfold actualMixedTwistAngle
  split_ifs <;>fun_prop

theorem actual_generic_q_source_continuous(z:ℂ)(a:Fin 4):Continuous (fun φ:Fin 4→ℝ=>actualGenericShiftedQ φ z a):=by
  unfold actualGenericShiftedQ
  have H:=actual_generic_centered_angle_continuous a
  fun_prop

theorem actual_shifted_twists_source_continuous(a:Fin 4):Continuous (fun φ:Fin 4→ℝ=>actualShiftedTwists φ a):=by
  simp_rw [actualShiftedTwists,actual_mixed_twist_phase]
  have H:=actual_mixed_twist_angle_continuous a
  fun_prop

theorem actual_shifted_d_source_continuousAt(φ:Fin 4→ℝ)(z:ℂ)(a:Fin 4)(R:actualGenericShiftedQ φ z a≠1):
    ContinuousAt (fun ψ:Fin 4→ℝ=>actualShiftedD ψ z a) φ:=by
  simp_rw [actual_shifted_d_formula]
  have H:=actual_generic_q_source_continuous z a
  have N:Continuous (fun ψ:Fin 4→ℝ=>3*(actualGenericShiftedQ ψ z a).im):=by fun_prop
  have D:Continuous (fun ψ:Fin 4→ℝ=>Complex.normSq (1-actualGenericShiftedQ ψ z a)):=
    Complex.continuous_normSq.comp (continuous_const.sub H)
  exact continuousAt_const.mul (N.continuousAt.div D.continuousAt (Complex.normSq_pos.mpr (sub_ne_zero.mpr R.symm)).ne')

theorem actual_shifted_work_source_continuousAt(φ:Fin 4→ℝ)(z:ℂ)(R:∀a,actualGenericShiftedQ φ z a≠1):
    ContinuousAt (fun ψ:Fin 4→ℝ=>actualShiftedPhysicalWork ψ z) φ:=by
  unfold actualShiftedPhysicalWork fourLocalWork
  simp only [Fin.sum_univ_four]
  have H(a:Fin 4):ContinuousAt (fun ψ:Fin 4→ℝ=>actualShiftedD ψ z a*
      ‖actualShiftedTwists ψ a*1-(actualShiftedTwists ψ 0-actualShiftedTwists ψ 1)‖^2) φ:=by
    have P:=actual_shifted_twists_source_continuous a
    have B:=actual_shifted_twists_source_continuous 0
    have C:=actual_shifted_twists_source_continuous 1
    have D:=actual_shifted_d_source_continuousAt φ z a (R a)
    exact D.mul ((((P.continuousAt.mul continuousAt_const).sub (B.continuousAt.sub C.continuousAt)).norm).pow 2)
  exact (((H 0).add (H 1)).add (H 2)).add (H 3)

theorem actual_shifted_natural_strip_sources_evt(φ:Fin 4→ℝ)(z:ℂ)
    (S:actualSplitNaturalStrip (actualSplitLowerAngle φ) (actualSplitUpperAngle φ) z):
    ∀ᶠψ:Fin 4→ℝ in 𝓝 φ,actualSplitNaturalStrip (actualSplitLowerAngle ψ) (actualSplitUpperAngle ψ) z:=by
  have P:=actual_split_lower_angle_continuous.continuousAt (x:=φ)
  have Q:=actual_split_upper_angle_continuous.continuousAt (x:=φ)
  exact (Q.neg.eventually_lt (continuousAt_const (y:=z.im)) S.1).and
    ((continuousAt_const (y:=z.im)).eventually_lt P S.2)

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_shifted_work_source_continuousAt
