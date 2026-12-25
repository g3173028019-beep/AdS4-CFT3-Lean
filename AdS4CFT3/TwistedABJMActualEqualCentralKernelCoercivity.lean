import AdS4CFT3.TwistedABJMActualEqualAngleShortRangeKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! # Exact central phase and a global exponential coercivity bound

The actual equal-angle physical central log edge is built
from 1±i exp(t). Their principal arguments are ±arctan(exp t),
so the occupancy is exactly 2 arctan(exp t)/pi. Complementary
symmetry gives the central defect on the positive tail.
An elementary arctan lower estimate proves the true central
kernel is at least exp(-|t|)/pi globally, not just in a fixed
diameter-one cluster. -/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set MeasureTheory
theorem actual_arg_arctan_of_positive_real(z:ℂ)(H:0<z.re):
    z.arg=Real.arctan (z.im/z.re):=by
  have A:|z.arg|<Real.pi/2:=Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl H)
  rw [←Complex.tan_arg]
  exact (Real.arctan_tan (abs_lt.mp A).1 (abs_lt.mp A).2).symm

theorem actual_equal_central_phase_arctan(t:ℝ):
    actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles 0 t=2*Real.arctan (Real.exp t)/Real.pi:=by
  have X:actualFixedAngleLogPoint 0 t=(t:ℂ):=by simp [actualFixedAngleLogPoint]
  unfold actualFixedAnglePhaseOccupancy
  rw [X,actual_equal_angle_log_edge_explicit,←Complex.ofReal_exp]
  have r2:(2:ℂ).re=2:=by norm_num
  have i2:(2:ℂ).im=0:=by norm_num
  simp only [Complex.sub_im,Complex.mul_im,r2,i2,Complex.log_im,zero_mul,add_zero,mul_zero]
  have A: (1-(Real.exp t:ℂ)*Complex.I).re=1:=by simp [Complex.sub_re,Complex.mul_re]
  have B: (1+(Real.exp t:ℂ)*Complex.I).re=1:=by simp [Complex.add_re,Complex.mul_re]
  rw [actual_arg_arctan_of_positive_real _ (by rw [A];norm_num),
    actual_arg_arctan_of_positive_real _ (by rw [B];norm_num)]
  simp only [A,B,Complex.sub_im,Complex.add_im,Complex.one_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    mul_one,add_zero,zero_add,zero_sub,div_one,Real.arctan_neg]
  ring

theorem actual_equal_central_defect_arctan(t:ℝ):
    actualEqualCentralPhaseDefect t=2*Real.arctan (Real.exp (-t))/Real.pi:=by
  unfold actualEqualCentralPhaseDefect
  rw [←(actual_equal_angle_matter_radial_symmetry t 0 actual_equal_zero_allowed).1,
    actual_equal_central_phase_arctan]

theorem actual_arctan_lower_on_unit {x:ℝ}(X:x∈Icc (0:ℝ) 1):
    x/2≤Real.arctan x:=by
  let f(t:ℝ):ℝ:=Real.arctan t-t/2
  have D(t:ℝ):HasDerivAt f (1/(1+t^2)-1/2) t:=
    (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).div_const 2)
  have M:MonotoneOn f (Icc 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _=>(D t).continuousAt.continuousWithinAt)
      (fun t _=>(D t).differentiableAt.differentiableWithinAt)
    intro t Ht
    have T: t∈Icc (0:ℝ) 1:=interior_subset Ht
    rw [(D t).deriv,sub_nonneg]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg T.1 (sub_nonneg.mpr T.2)]
  have E:=M (show (0:ℝ)∈Icc 0 1 by norm_num) X X.1
  simpa only [f,Real.arctan_zero,zero_div,sub_zero,sub_nonneg] using E

theorem actual_equal_central_defect_lower{t:ℝ}(T:0≤t):
    Real.exp (-t)/Real.pi≤actualEqualCentralPhaseDefect t:=by
  rw [actual_equal_central_defect_arctan]
  have E:Real.exp (-t)≤1:=by
    rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (neg_nonpos.mpr T)
  have H:=actual_arctan_lower_on_unit ⟨(Real.exp_pos _).le,E⟩
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  linarith

theorem actual_equal_central_kernel_global_lower(t:ℝ):
    Real.exp (-|t|)/Real.pi≤actualEqualCentralShortKernel t:=by
  have E:=integral_mono_ae ((integrableOn_exp_neg_Ioi |t|).div_const Real.pi)
    (actual_equal_central_defect_integrable (abs_nonneg t))
    (show (fun u=>Real.exp (-u)/Real.pi)≤ᵐ[volume.restrict (Ioi |t|)] actualEqualCentralPhaseDefect from by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u U
      exact actual_equal_central_defect_lower ((abs_nonneg t).trans U.le))
  simpa only [actualEqualCentralShortKernel,actualEqualCentralTail,integral_div,integral_exp_neg_Ioi] using E

#print axioms actual_equal_central_phase_arctan
#print axioms actual_equal_central_kernel_global_lower
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
