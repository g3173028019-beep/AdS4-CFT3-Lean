import AdS4CFT3.TwistedVacuumValueLimit
import AdS4CFT3.TwistedSymmetricBethe
/-! # Exact principal-branch dilogarithm behind the genuine minimax kernel
The four chiral multiplets in the ABJM finite imaginary Bethe potential
are not replaced by an identically normalized symbol. Their principal
logarithms give the variational force, their unit-disk tails fix the
integration constant, and inversion gives the complete linear branch. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Complex Set Filter MeasureTheory RadialBethe
open scoped Topology
theorem symmetric_bare_form (a t:ℝ):bare symQ a t=2*(radial (a+Real.pi/2) t-radial (a+Real.pi/2+Real.pi) t):=by
  unfold bare four symQ equalCharges;simp only;rw [show a+(2*Real.pi-Real.pi/2)=a+Real.pi/2+Real.pi by ring];ring
private theorem chamber_nodes (a t:ℝ):node (a+Real.pi/2) t=1-I*Complex.exp (sa t (-a)) ∧
    node (a+Real.pi/2+Real.pi) t=1+I*Complex.exp (sa t (-a)):=by
  constructor <;>apply Complex.ext <;>simp [sa,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,
    Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Real.cos_add_pi,Real.sin_add_pi] <;>ring
theorem norm_slope {a:ℝ}(ha:angle a)(s:ℝ):
    2*(logSlope (a+Real.pi/2) (-s)-logSlope (a+Real.pi/2+Real.pi) (-s))=ell s a:=by
  have neg:angle (-a):=by constructor <;>linarith [ha.1,ha.2]
  have e:=B_formula neg (-s);rw [Real.sinh_neg,Real.cos_neg,neg_div,Real.arctan_neg] at e
  have z:=chamber_nodes a (-s);unfold logSlope;rw [z.1,z.2]
  unfold B L at e;simp only [Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.sub_im,Complex.log_im,zero_mul,add_zero] at e
  unfold ell;linarith
theorem radial_uniform_tail (θ:ℝ){s:ℝ}(hs:0≤s):‖radial θ (-s)‖≤Real.exp (-s)*zetaTwo:=by
  unfold zetaTwo
  rw [RadialBethe.inside (neg_nonpos.mpr hs)];unfold small
  apply tsum_of_norm_bounded ((Real.summable_one_div_nat_pow.mpr (by decide:1<2)).hasSum.mul_left (Real.exp (-s)))
  intro n;by_cases hn:n=0
  · simp [hn,liTerm]
  have nn:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have ex:Real.exp ((n:ℝ)*(-s))≤Real.exp (-s):=Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr nn) hs])
  unfold liTerm;rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),abs_of_pos (Real.exp_pos _),mul_comm (Real.exp (-s))]
  exact mul_le_mul (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _)) ex (Real.exp_pos _).le (by positivity)
private theorem radial_falls (θ:ℝ):Tendsto (fun s:ℝ=>radial θ (-s)) atTop (𝓝 0):=by
  have cv:Tendsto (fun s:ℝ=>Real.exp (-s)*zetaTwo) atTop (𝓝 0):=by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const zetaTwo
  apply squeeze_zero_norm' _ cv
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs;exact radial_uniform_tail θ hs
private theorem radial_deriv {θ:ℝ}(h:θ∈Set.Ioo 0 (2*Real.pi))(s:ℝ):HasDerivAt (radial θ) (logSlope θ s) s:=by
  have c:=continuous_logSlope h.1 h.2
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) s) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add (small θ 0)
private theorem phases_in {a:ℝ}(ha:angle a):a+Real.pi/2∈Set.Ioo 0 (2*Real.pi) ∧ a+Real.pi/2+Real.pi∈Set.Ioo 0 (2*Real.pi):=by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>linarith [ha.1,ha.2,Real.pi_pos]
theorem principal_bare_kernel {a:ℝ}(ha:angle a)(s:ℝ):bare symQ a (-s)=potential s a:=by
  let u:=a+Real.pi/2;let v:=a+Real.pi/2+Real.pi
  obtain ⟨hu,hv⟩:=phases_in ha
  let F:=fun x:ℝ=> -(2*(radial u (-x)-radial v (-x)))
  have der(x:ℝ):HasDerivAt F (ell x a) x:=by
    have a1:HasDerivAt (fun t:ℝ=>radial u (-t)) (-logSlope u (-x)) x:=by
      simpa [u,Function.comp_def] using ((radial_deriv hu (-x)).comp x (hasDerivAt_id' x).neg)
    have a2:HasDerivAt (fun t:ℝ=>radial v (-t)) (-logSlope v (-x)) x:=by
      simpa [v,Function.comp_def] using ((radial_deriv hv (-x)).comp x (hasDerivAt_id' x).neg)
    apply (((a1.sub a2).const_mul 2).neg).congr_deriv
    change -(2*(-logSlope u (-x)- -logSlope v (-x)))=ell x a;rw [←norm_slope ha];dsimp only [u,v];ring
  have lim:Tendsto F atTop (𝓝 0):=by simpa [F] using (((radial_falls u).sub (radial_falls v)).const_mul 2).neg
  have I:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=s) (fun t _=>der t) (ell_int s ha) lim
  rw [symmetric_bare_form];change _=∫x in Set.Ioi s,ell x a
  rw [I];dsimp [F,u,v];ring
theorem bare_full_branch {a:ℝ}(ha:angle a)(t:ℝ):
    bare symQ a t=potential |t| a+2*Real.pi*max t 0:=by
  rcases le_total t 0 with tn|tp
  · rw [abs_of_nonpos tn,max_eq_right tn,mul_zero,add_zero];simpa using principal_bare_kernel ha (-t)
  · rw [abs_of_nonneg tp,max_eq_left tp,←principal_bare_kernel ha,symmetric_bare_form,symmetric_bare_form]
    obtain ⟨h1,h2⟩:=phases_in ha
    rw [continued_branch h1.1 h1.2 tp,continued_branch h2.1 h2.2 tp,RadialBethe.inside (neg_nonpos.mpr tp),RadialBethe.inside (neg_nonpos.mpr tp)]
    ring
theorem potential_angle_even (s a:ℝ):potential s (-a)=potential s a:=by unfold potential ell;simp only [Real.cos_neg]
#print axioms bare_full_branch
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
