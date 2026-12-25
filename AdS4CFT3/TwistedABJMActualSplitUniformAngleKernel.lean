import AdS4CFT3.TwistedABJMActualSplitPhysicalCommonOffset
import AdS4CFT3.TwistedABJMActualSplitPhysicalKernelMass
/-! # Uniform genuine angular response of the short-range physical kernel

The original aggregate sinh denominators admit a true nonzero-radius
bound uniform up to *both* potentially degenerate walls. For s=t+iα,
|u|≤1:
  cosh t−1 ≤ |sinh s+i u| ≤ cosh t+1.
Consequently |Re E| is at most log[(cosh t+1)/(cosh t−1)] at t≠0,
independent of any angle margin. The original short-range kernel's
angular derivative is exactly −Re E/(2π). Its resulting Lipschitz
estimate is valid throughout the entire natural strip at nonzero
radial differences, allowing variable physical marks to be frozen
without assuming a uniform distance from actual matter walls.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Filter

theorem actual_split_sinh_shift_norm_sq(t α u:ℝ):
    ‖Complex.sinh (actualFixedAngleLogPoint α t)+I*(u:ℂ)‖^2=
      (Real.cosh t)^2-1+(Real.sin α)^2+2*Real.cosh t*u*Real.sin α+u^2:=by
  let s:=actualFixedAngleLogPoint α t
  have R:s.re=t:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  have I0:s.im=α:=by simp [s,actualFixedAngleLogPoint,Complex.mul_im]
  change ‖Complex.sinh s+I*(u:ℂ)‖^2=_
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,sub_zero,zero_add,add_zero]
  rw [(actual_split_sinh_parts s).1,(actual_split_sinh_parts s).2,R,I0]
  have H:=Real.cosh_sq_sub_sinh_sq t
  have J:=Real.sin_sq_add_cos_sq α
  nlinarith [congrArg (fun z:ℝ=>(Real.sinh t)^2*z) J,
    congrArg (fun z:ℝ=>(Real.sin α)^2*z) H,H]

theorem actual_split_sinh_shift_norm_bound(t α u:ℝ)(U:|u|≤1):
    Real.cosh t-1≤‖Complex.sinh (actualFixedAngleLogPoint α t)+I*(u:ℂ)‖∧
      ‖Complex.sinh (actualFixedAngleLogPoint α t)+I*(u:ℂ)‖≤Real.cosh t+1:=by
  let n:=‖Complex.sinh (actualFixedAngleLogPoint α t)+I*(u:ℂ)‖
  let C:=Real.cosh t
  let x:=Real.sin α
  have E:n^2=C^2-1+x^2+2*C*u*x+u^2:=actual_split_sinh_shift_norm_sq t α u
  have C1:1≤C:=Real.one_le_cosh t
  have H:|x|≤1:=Real.abs_sin_le_one _
  have Z:|u*x|≤1:=by rw [abs_mul];exact mul_le_one₀ U (abs_nonneg _) H
  have ux:=abs_le.mp Z
  have F:n^2=(C-1)^2+(x+u)^2+2*(C-1)*(1+u*x):=by rw [E];ring
  have B:0≤2*(C-1)*(1+u*x):=by
    have C0:=sub_nonneg.mpr C1
    have U0:0≤1+u*x:=by linarith [ux.1]
    exact mul_nonneg (mul_nonneg (by norm_num) C0) U0
  have Low:(C-1)^2≤n^2:=by nlinarith [F,B,sq_nonneg (x+u)]
  have xx:x^2≤1:=by have F:=abs_le.mp H; nlinarith [mul_nonneg (show 0≤1-x by linarith [F.2]) (show 0≤1+x by linarith [F.1])]
  have uu:u^2≤1:=by have F:=abs_le.mp U;nlinarith [mul_nonneg (show 0≤1-u by linarith [F.2]) (show 0≤1+u by linarith [F.1])]
  have Up:n^2≤(C+1)^2:=by nlinarith [E,xx,uu,mul_le_mul_of_nonneg_left ux.2 (show 0≤C by linarith)]
  have n0:0≤n:=norm_nonneg _
  exact ⟨le_of_pow_le_pow_left₀ (by norm_num:2≠0) n0 Low,
    le_of_pow_le_pow_left₀ (by norm_num:2≠0) (by linarith) Up⟩

def actualSplitLogAngleModulus(t:ℝ):ℝ:=
  Real.log ((Real.cosh t+1)/(Real.cosh t-1))

theorem actual_split_real_matter_uniform_angle(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (t α:ℝ)(T:t≠0)(A:α∈actualSplitAllowedAngles a b):
    |actualSplitRealMatter a b t α|≤actualSplitLogAngleModulus t:=by
  let s:=actualFixedAngleLogPoint α t
  let C:=Real.cosh t
  let n:=‖Complex.sinh s+I*(Real.sin b:ℂ)‖
  let d:=‖Complex.sinh s-I*(Real.sin a:ℂ)‖
  have C0:0<C-1:=sub_pos.mpr (Real.one_lt_cosh.mpr T)
  have N:C-1≤n∧n≤C+1:=actual_split_sinh_shift_norm_bound t α (Real.sin b) (Real.abs_sin_le_one b)
  have D:C-1≤d∧d≤C+1:=by
    have H:=actual_split_sinh_shift_norm_bound t α (-Real.sin a) (by rw [abs_neg];exact Real.abs_sin_le_one a)
    simpa only [s,C,d,Complex.ofReal_neg,mul_neg,←sub_eq_add_neg] using H
  have N0:=C0.trans_le N.1
  have D0:=C0.trans_le D.1
  have E:actualSplitRealMatter a b t α=Real.log n-Real.log d:=by
    unfold actualSplitRealMatter
    change (actualSplitNaturalLogEdge a b s).re=_
    unfold actualSplitNaturalLogEdge actualSplitNaturalNumerator actualSplitNaturalDenominator
    simp only [Complex.sub_re,Complex.log_re,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
    rfl
  rw [E]
  unfold actualSplitLogAngleModulus
  change |Real.log n-Real.log d|≤Real.log ((C+1)/(C-1))
  rw [Real.log_div (by linarith:C+1≠0) C0.ne']
  have Nl:=Real.log_le_log C0 N.1
  have Nu:=Real.log_le_log N0 N.2
  have Dl:=Real.log_le_log C0 D.1
  have Du:=Real.log_le_log D0 D.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem actual_split_kernel_angle_deriv(a b:ℝ)(P:actualSplitNaturalParameters a b)(t α:ℝ)
    (A:α∈actualSplitAllowedAngles a b):
    HasDerivAt (fun u=>actualSplitPhysicalKernel a b u t)
      (-actualSplitRealMatter a b t α/(2*Real.pi)) α:=by
  let f(u:ℝ):ℝ:=actualSplitJointPairPotential a b t u-max t 0+actualSplitPhysicalBulkOffset a b 0
  have E:HasDerivAt f (-actualSplitRealMatter a b t α/(2*Real.pi)) α:=
    ((actual_split_joint_pair_angle_deriv a b P t α (actual_split_natural_zero_allowed a b P) A).sub_const _).add_const _
  have F:f=ᶠ[𝓝 α] (fun u=>actualSplitPhysicalKernel a b u t):=by
    filter_upwards [(show IsOpen (actualSplitAllowedAngles a b) from isOpen_Ioo).mem_nhds A] with u U
    exact actual_split_physical_pair_common_exact P U t
  exact E.congr_of_eventuallyEq F.symm

theorem actual_split_kernel_angle_lipschitz(a b:ℝ)(P:actualSplitNaturalParameters a b)(t α β:ℝ)
    (T:t≠0)(A:α∈actualSplitAllowedAngles a b)(B:β∈actualSplitAllowedAngles a b):
    |actualSplitPhysicalKernel a b β t-actualSplitPhysicalKernel a b α t|≤
      actualSplitLogAngleModulus t/(2*Real.pi)*|β-α|:=by
  have E:∀x∈actualSplitAllowedAngles a b,
      HasDerivWithinAt (fun u=>actualSplitPhysicalKernel a b u t) (-actualSplitRealMatter a b t x/(2*Real.pi))
        (actualSplitAllowedAngles a b) x:=fun x X=>(actual_split_kernel_angle_deriv a b P t x X).hasDerivWithinAt
  have F:∀x∈actualSplitAllowedAngles a b,‖-actualSplitRealMatter a b t x/(2*Real.pi)‖≤
      actualSplitLogAngleModulus t/(2*Real.pi):=by
    intro x X
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (show 0<2*Real.pi by positivity)]
    exact div_le_div_of_nonneg_right (actual_split_real_matter_uniform_angle a b P t x T X) (by positivity)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le E F
    (show Convex ℝ (actualSplitAllowedAngles a b) from convex_Ioo _ _) A B

#print axioms actual_split_sinh_shift_norm_bound
#print axioms actual_split_real_matter_uniform_angle
#print axioms actual_split_kernel_angle_lipschitz
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
