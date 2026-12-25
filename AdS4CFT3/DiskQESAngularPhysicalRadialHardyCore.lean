import AdS4CFT3.DiskQESAngularWeightedGradientHilbert
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Physical radial Hardy estimate at the degenerate disk axis

For the actual Jacobi weight p=(1−t²)/t² the reciprocal
is bounded above by 1/(1−t). A true anchored radial graph
satisfies |u(t)|² ≤ −log(1−t) ∫₀¹ p u′² via a weighted
Cauchy-Schwarz estimate on compact radial subintervals,
then the physical UV trace. The logarithmic axis factor
is integrable. This is the basic missing estimate needed
to reconstruct height in L² from a sequence of convergent
physical gradient vectors.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_L2_inner_real_measure {μ : Measure ℝ} {f g : ℝ→ℝ} (F : MemLp f 2 μ) (G : MemLp g 2 μ):
    inner ℝ (F.toLp f) (G.toLp g)=∫x,f x*g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.coeFn_toLp,G.coeFn_toLp] with x X Y
  rw [X,Y,RCLike.inner_apply];simp [mul_comm]

theorem integral_real_cauchy_sq {μ : Measure ℝ} {f g : ℝ→ℝ} (F : MemLp f 2 μ) (G : MemLp g 2 μ):
    (∫x,f x*g x ∂μ)^2≤(∫x,f x^2 ∂μ)*(∫x,g x^2 ∂μ) := by
  rw [←actual_L2_inner_real_measure F G]
  have E:=real_inner_mul_inner_self_le (F.toLp f) (G.toLp g)
  rw [←sq,actual_L2_inner_real_measure F F,actual_L2_inner_real_measure G G] at E
  simpa only [sq] using E

theorem physical_inverse_radial_weight_le {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (radialWeight t)⁻¹≤1/(1-t) := by
  unfold radialWeight ang
  rw [inv_div]
  have G:=Renyi.Disk.gap T.1.le T.2
  apply (div_le_div_iff₀ G (sub_pos.mpr T.2)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr T.2.le) (show 0≤1+t-t^2 by nlinarith only [T.1,T.2,mul_nonneg T.1.le (sub_nonneg.mpr T.2.le)])]

theorem radial_inverse_log_bound {r t : ℝ} (R : r∈Ioo (0:ℝ) 1) (T : t∈Ioo (0:ℝ) 1) (RT : r<t):
    (∫s in r..t,(radialWeight s)⁻¹)≤ -log (1-t) := by
  have Z:uIcc r t⊆Ioo (0:ℝ) 1:=by rw [uIcc_of_le RT.le];exact fun x X=>⟨R.1.trans_le X.1,X.2.trans_lt T.2⟩
  have P:ContinuousOn (fun s=>(radialWeight s)⁻¹) (uIcc r t):=by
    intro x X
    have V:=Z X
    unfold radialWeight ang
    have C:ContinuousAt (fun s:ℝ=>( (1-s^2)/s^2)⁻¹) x:=by
      fun_prop (disch:=first | exact (sq_pos_of_pos V.1).ne' | positivity | exact div_ne_zero (Renyi.Disk.gap V.1.le V.2).ne' (sq_pos_of_pos V.1).ne')
    exact C.continuousWithinAt
  have C:ContinuousOn (fun s:ℝ=>1/(1-s)) (uIcc r t):=by
    intro x X;have V:=Z X;exact (show ContinuousAt (fun s:ℝ=>1/(1-s)) x by fun_prop (disch:=linarith only [V.2])).continuousWithinAt
  have I:IntervalIntegrable (fun s=>(radialWeight s)⁻¹) volume r t:=P.intervalIntegrable
  have J:IntervalIntegrable (fun s:ℝ=>1/(1-s)) volume r t:=C.intervalIntegrable
  have E:=intervalIntegral.integral_mono_on_of_le_Ioo RT.le I J
    (fun x X=>physical_inverse_radial_weight_le (Z (by rw [uIcc_of_le RT.le];exact Ioo_subset_Icc_self X)))
  have L:(∫s in r..t,1/(1-s))= -log (1-t)+log (1-r):=by
    have D:∀x∈uIcc r t,HasDerivAt (fun s:ℝ=> -log (1-s)) (1/(1-x)) x:=by
      intro x X;have V:=Z X
      apply ((((hasDerivAt_id' x).const_sub 1).log (by linarith only [V.2])).neg).congr_deriv
      field_simp [show 1-x≠0 by linarith only [V.2] ] <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D C.intervalIntegrable];ring
  rw [L] at E
  have K:log (1-r)≤0:=log_nonpos (by linarith only [R.2]) (by linarith only [R.1])
  linarith only [E,K]

theorem radial_compact_weighted_cauchy {u : ℝ→ℝ} (U : radialC2 u) {r t : ℝ}
    (R : r∈Ioo (0:ℝ) 1) (T : t∈Ioo (0:ℝ) 1) (RT : r<t)
    (I : IntegrableOn (fun s=>radialWeight s*(deriv u s)^2) (Ioo (0:ℝ) 1) volume):
    (u t-u r)^2≤(∫s in Ioo (0:ℝ) 1,radialWeight s*(deriv u s)^2)*(-log (1-t)) := by
  let p:=radialWeight
  let f:=fun s=>sqrt (p s)*deriv u s
  let g:=fun s=>(sqrt (p s))⁻¹
  let μ:=volume.restrict (Ioc r t)
  have Z:uIcc r t⊆Ioo (0:ℝ) 1:=by rw [uIcc_of_le RT.le];exact fun x X=>⟨R.1.trans_le X.1,X.2.trans_lt T.2⟩
  have pc:∀x∈uIcc r t,ContinuousAt p x:=by
    intro x X;have V:=Z X;unfold p radialWeight ang;fun_prop (disch:=exact (sq_pos_of_pos V.1).ne')
  have pp:∀x∈uIcc r t,0<p x:=fun x X=>div_pos (ang_pos (Z X)) (sq_pos_of_pos (Z X).1)
  have fc:ContinuousOn f (uIcc r t):=by
    intro x X;exact (((pc x X).sqrt).mul ((U x (Z X)).2.continuousAt)).continuousWithinAt
  have gc:ContinuousOn g (uIcc r t):=by
    intro x X;exact (((pc x X).sqrt).inv₀ (sqrt_pos.mpr (pp x X)).ne').continuousWithinAt
  have F2:Integrable (fun s=>f s^2) μ:=by
    have K:IntervalIntegrable (fun s=>f s^2) volume r t:=(fc.pow 2).intervalIntegrable
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le RT.le).mp K
  have G2:Integrable (fun s=>g s^2) μ:=by
    have K:IntervalIntegrable (fun s=>g s^2) volume r t:=(gc.pow 2).intervalIntegrable
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le RT.le).mp K
  have F0:Integrable f μ:=(intervalIntegrable_iff_integrableOn_Ioc_of_le RT.le).mp fc.intervalIntegrable
  have G0:Integrable g μ:=(intervalIntegrable_iff_integrableOn_Ioc_of_le RT.le).mp gc.intervalIntegrable
  have F:MemLp f 2 μ:=(memLp_two_iff_integrable_sq F0.aestronglyMeasurable).mpr F2
  have G:MemLp g 2 μ:=(memLp_two_iff_integrable_sq G0.aestronglyMeasurable).mpr G2
  have C:=integral_real_cauchy_sq F G
  have A:(∫s,f s*g s ∂μ)=u t-u r:=by
    unfold μ
    rw [←intervalIntegral.integral_of_le RT.le]
    have E:(∫s in r..t,f s*g s)=∫s in r..t,deriv u s:=by
      apply intervalIntegral.integral_congr;intro x X
      unfold f g;field_simp [(sqrt_pos.mpr (pp x X)).ne']
    rw [E]
    have Dc:ContinuousOn (deriv u) (uIcc r t):=fun x X=>(U x (Z X)).2.continuousAt.continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x X=>(U x (Z X)).1.hasDerivAt) Dc.intervalIntegrable
  rw [A] at C
  have E1:(∫s,f s^2 ∂μ)≤∫s in Ioo (0:ℝ) 1,radialWeight s*(deriv u s)^2:=by
    have E:(∫s,f s^2 ∂μ)=∫s in Ioc r t,radialWeight s*(deriv u s)^2:=by
      unfold μ
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x X;have Z0:x∈uIcc r t:=by rw [uIcc_of_le RT.le];exact Ioc_subset_Icc_self X
      change (sqrt (p x)*deriv u x)^2=p x*(deriv u x)^2
      rw [mul_pow,sq_sqrt (pp x Z0).le]
    rw [E]
    apply setIntegral_mono_set I
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x X
      exact mul_nonneg (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le (sq_nonneg _)
    · exact ae_of_all _ fun x X=>⟨R.1.trans X.1,X.2.trans_lt T.2⟩
  have E2:(∫s,g s^2 ∂μ)≤ -log (1-t):=by
    have E:(∫s,g s^2 ∂μ)=∫s in r..t,(radialWeight s)⁻¹:=by
      unfold μ;rw [intervalIntegral.integral_of_le RT.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x X;have Z0:x∈uIcc r t:=by rw [uIcc_of_le RT.le];exact Ioc_subset_Icc_self X
      change (sqrt (p x))⁻¹ ^ 2=(p x)⁻¹
      rw [inv_pow,sq_sqrt (pp x Z0).le]
    rw [E];exact radial_inverse_log_bound R T RT
  have G3:0≤∫s,g s^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have F3:0≤∫s in Ioo (0:ℝ) 1,radialWeight s*(deriv u s)^2:=setIntegral_nonneg measurableSet_Ioo
    (fun x X=>mul_nonneg (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le (sq_nonneg _))
  exact C.trans (mul_le_mul E1 E2 G3 F3)

#print axioms radial_compact_weighted_cauchy
end AdS4CFT3.DiskQES.Angular
