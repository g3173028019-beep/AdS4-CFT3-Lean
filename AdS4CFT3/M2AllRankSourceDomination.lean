import AdS4CFT3.M2AllRankLocalizedOrdered
import AdS4CFT3.M2AllRankPairedMassShift
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Finite-N analytic control of the original shifted determinant
The mass product is ≤1, its logarithmic slope is bounded by N², and
its second derivative by N⁴+N², uniformly in all real shifts and Cartan
coordinates. The original FI phase has norm one. These estimates
justify differentiating the actual localized numerator twice, not just
formally expanding a divergent characteristic function. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.M2AllRankOrdered
open Finset Real MassGas Oscillatory QuantumGas MeasureTheory Filter Set
open M2FIRankTwo (sech sech_cont tanh_gap_deriv hyperbolic_unit)
variable {N:ℕ}

theorem links_count : (∑_p:Fin N×Fin N,(1:ℝ))=(N:ℝ)^2:=by simp [pow_two]

theorem score_bound (b:ℝ)(x:Vec N):|tanhSum b x|≤(N:ℝ)^2:=by
  change ‖∑p:Fin N×Fin N,tanh (pairGap x p+b)‖≤_
  refine (norm_sum_le _ _).trans ?_
  rw [←links_count];apply sum_le_sum;intro p _;exact (abs_tanh_lt_one _).le

theorem curvature_bound (b:ℝ)(x:Vec N):0≤sechSum b x∧sechSum b x≤(N:ℝ)^2:=by
  constructor
  · apply sum_nonneg;intro p _;positivity
  · rw [←links_count];apply sum_le_sum;intro p _;nlinarith only [hyperbolic_unit (pairGap x p+b),sq_nonneg (tanh (pairGap x p+b))]

theorem uniform_mask_jet (b:ℝ)(x:Vec N):
    |maskFirst b x|≤(N:ℝ)^2 ∧ |maskSecond b x|≤(N:ℝ)^4+(N:ℝ)^2:=by
  obtain ⟨p,u⟩:=mask_is_bounded b x
  obtain ⟨z,s⟩:=curvature_bound b x
  have h:=score_bound b x
  constructor
  · rw [maskFirst,abs_mul,abs_neg,abs_of_nonneg p.le]
    exact (mul_le_mul_of_nonneg_right u (abs_nonneg _)).trans ((one_mul _).le.trans h)
  · rw [maskSecond,abs_mul,abs_of_nonneg p.le]
    refine (mul_le_mul_of_nonneg_right u (abs_nonneg _)).trans ?_
    rw [one_mul];refine (show |tanhSum b x^2-sechSum b x|≤|tanhSum b x^2|+|sechSum b x| from by simpa only [Real.norm_eq_abs] using norm_sub_le (tanhSum b x^2) (sechSum b x)).trans ?_
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg z]
    have h2:=mul_self_le_mul_self (abs_nonneg _) h
    rw [←pow_two, sq_abs] at h2
    nlinarith only [h2,s]

theorem spatial_mask_cont (b:ℝ):Continuous (mirrorMask (N:=N) b):=by
  unfold mirrorMask massLink pairGap;fun_prop (disch:=intros;positivity)

theorem spatial_score_cont (b:ℝ):Continuous (tanhSum (N:=N) b):=by
  have ct:Continuous Real.tanh:=continuous_iff_continuousAt.mpr (fun u=>(tanh_gap_deriv u).continuousAt)
  apply continuous_finsetSum;intro p _;apply ct.comp
  unfold pairGap;fun_prop

theorem spatial_curve_cont (b:ℝ):Continuous (sechSum (N:=N) b):=by
  apply continuous_finsetSum;intro p _;apply Continuous.pow
  apply sech_cont.comp;unfold pairGap;fun_prop

theorem first_spatial_cont (b:ℝ):Continuous (maskFirst (N:=N) b):=
  (spatial_mask_cont b).neg.mul (spatial_score_cont b)

theorem second_spatial_cont (b:ℝ):Continuous (maskSecond (N:=N) b):=
  (spatial_mask_cont b).mul (((spatial_score_cont b).pow 2).sub (spatial_curve_cont b))

theorem tame_mirror_mask (b:ℝ):Tame (fun x:Vec N=>(mirrorMask b x:ℂ)):=by
  refine ⟨Complex.continuous_ofReal.comp (spatial_mask_cont b),1,by norm_num,fun x=>?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mask_is_bounded _ _).1.le]
  exact (mask_is_bounded b x).2

theorem tame_mirror_first (b:ℝ):Tame (fun x:Vec N=>(maskFirst b x:ℂ)):=by
  refine ⟨Complex.continuous_ofReal.comp (first_spatial_cont b),(N:ℝ)^2,sq_nonneg _,fun x=>?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs];exact (uniform_mask_jet b x).1

theorem differentiate_cloud_gas (ζ b:ℝ)(F G:ℝ→Vec N→ℝ)(source:∀v,Tame (fun x:Vec N=>(F v x:ℂ)))
    (ct:∀v,Continuous (G v))(B:ℝ)(bound:∀v x,|G v x|≤B)(slope:∀v x,HasDerivAt (fun t=>F t x) (G v x) v):
    HasDerivAt (fun t=>unnormalized ζ (fun x:Vec N=>(F t x:ℂ))) (unnormalized ζ (fun x=>(G b x:ℂ))) b:=by
  let p(v:ℝ)(x:Vec N):ℂ:=gasWeight ζ x*(F v x:ℂ)
  let q(v:ℝ)(x:Vec N):ℂ:=gasWeight ζ x*(G v x:ℂ)
  have weight:Continuous (gasWeight (N:=N) ζ):=
    (twist_cont _).mul (Complex.continuous_ofReal.comp (continuous_minor (k:=1) (by decide)))
  have deriv:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=p) (F':=q) (μ:=volume) (s:=Set.univ)
    (bound:=fun x:Vec N=>minor 1 x*B) (univ_mem (f:=𝓝 b))
    (Eventually.of_forall (fun v=>(weight.mul (source v).cont).aestronglyMeasurable))
    (absolute_convergence ζ (source b))
    ((weight.mul (Complex.continuous_ofReal.comp (ct b))).aestronglyMeasurable)
    (Eventually.of_forall (fun x v _=>show ‖q v x‖≤minor 1 x*B from by
      simp only [q,gasWeight,norm_mul,twist_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (minor_bounds (k:=1) (by decide) x).1]
      exact mul_le_mul_of_nonneg_left (bound v x) (minor_bounds (k:=1) (by decide) x).1))
    ((minor_integrable (k:=1) (by decide)).mul_const B)
    (Eventually.of_forall (fun x v _=>(slope v x).ofReal_comp.const_mul (gasWeight ζ x)))
  exact deriv.2.const_mul _

#print axioms differentiate_cloud_gas
#print axioms uniform_mask_jet
end AdS4CFT3.M2AllRankOrdered
