import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalActualWave
import Mathlib.Analysis.Calculus.MeanValue
/-!
# Sharp endpoint estimates for the extremal EF field

A double-zero lapse requires a stronger oscillatory numerator
estimate than plain absolute-integral bounds. The derivative
of the first integrated-by-parts residual is w times O(x).
We use the real mean-value norm bound on compact subintervals,
then take the left endpoint to zero. This argument applies on
the oscillatory boundary where there is no exponential decay.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma weighted_primitive_bound {s F G:ℝ→ℂ} {C x:ℝ} {n:ℕ}
    (X:x∈Ioo (0:ℝ) 1) (C0:0≤C)
    (O:MonotoneOn (fun y=>‖s y‖) (Ioo 0 1))
    (D:∀y∈Ioo (0:ℝ) 1,HasDerivAt F (s y*G y) y)
    (B:∀y∈Ioo (0:ℝ) 1,‖G y‖≤C*y^n)
    (T:Tendsto F (𝓝[>](0:ℝ)) (𝓝 0)):
    ‖F x‖≤‖s x‖*C*x^(n+1):=by
  let M:=‖s x‖*C*x^n
  have E:∀y∈Ioo (0:ℝ) x,‖F x-F y‖≤M*(x-y):=by
    intro y Y
    have mid:∀v∈Icc y x,v∈Ioo (0:ℝ) 1:=fun v V=>⟨Y.1.trans_le V.1,V.2.trans_lt X.2⟩
    have J:∀v∈Icc y x,‖deriv F v‖≤M:=by
      intro v V
      rw [(D v (mid v V)).deriv,norm_mul]
      have e:=pow_le_pow_left₀ (mid v V).1.le V.2 n
      have q:=mul_le_mul (O (mid v V) X V.2)
        ((B v (mid v V)).trans (mul_le_mul_of_nonneg_left e C0))
        (norm_nonneg _) (norm_nonneg (s x))
      exact q.trans_eq (by unfold M;ring)
    have L:=Convex.norm_image_sub_le_of_norm_deriv_le
      (fun v V=>(D v (mid v V)).differentiableAt) J (convex_Icc y x)
      (left_mem_Icc.mpr Y.2.le) (right_mem_Icc.mpr Y.2.le)
    simpa only [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr Y.2)] using L
  have A:Tendsto (fun y=>‖F x-F y‖) (𝓝[>](0:ℝ)) (𝓝 ‖F x‖):=by
    simpa only [sub_zero] using (T.const_sub (F x)).norm
  have Q:Tendsto (fun y:ℝ=>M*(x-y)) (𝓝[>](0:ℝ)) (𝓝 (M*x)):=by
    have t:Tendsto (fun y:ℝ=>y) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using (t.const_sub x).const_mul M
  have b:=le_of_tendsto_of_tendsto A Q (Filter.mem_of_superset (Ioo_mem_nhdsGT X.1) E)
  exact b.trans_eq (by unfold M;rw [pow_succ];ring)

lemma ext_p_exact (x:ℝ):p 3 x=x^2*(1+2*(1-x)+3*(1-x)^2):=by
  unfold p
  rw [ext_f_exact]
  ring
lemma ext_p_lower {x:ℝ} (X:x∈Ioo (0:ℝ) 1):x^2≤p 3 x:=by
  rw [ext_p_exact]
  have B:1≤1+2*(1-x)+3*(1-x)^2:=by nlinarith [X.2.le,sq_nonneg (1-x)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left B (sq_nonneg x)
lemma ext_p_upper {x:ℝ} (X:x∈Ioo (0:ℝ) 1):p 3 x≤6*x^2:=by
  have e:=ext_f_upper (reverse_chart ⟨X.1,X.2.le⟩)
  unfold p
  convert e using 1 <;>ring
lemma ext_p_slope_bound {x:ℝ} (X:x∈Ioo (0:ℝ) 1):|fp 3 (1-x)|≤12*x:=by
  have N:0≤1-x:=sub_nonneg.mpr X.2.le
  have ex:fp 3 (1-x)= -12*x*(1-x)^2:=by unfold fp;ring
  rw [ex,abs_of_nonpos (by nlinarith [mul_nonneg X.1.le (sq_nonneg (1-x))]: -12*x*(1-x)^2≤0)]
  have b:(1-x)^2≤1:=by nlinarith [mul_nonneg X.1.le N]
  nlinarith [mul_nonneg X.1.le (sub_nonneg.mpr b)]

lemma ext_weight_bound {s:ℂ} (S:0≤s.re) {x:ℝ} (X:x∈Ioo (0:ℝ) 1):
    ‖w 3 s x‖≤1:=by
  have D:=ext_weight_order S ⟨X.1,X.2.le⟩ (show (1:ℝ)∈Ioc 0 1 by norm_num) X.2.le
  simpa [w,phase,depth] using D

/-- Weighted product vanishes at the double horizon if the
unweighted light profile tends to zero. The oscillatory phase
is only bounded, not assumed to have a limit there. -/
lemma ext_weight_mul_zero {s:ℂ} (S:0≤s.re) {F:ℝ→ℂ}
    (H:Tendsto F (𝓝[>](0:ℝ)) (𝓝 0)):
    Tendsto (fun x=>w 3 s x*F x) (𝓝[>](0:ℝ)) (𝓝 0):=by
  apply squeeze_zero_norm' (a:=fun x=>‖F x‖)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (ext_weight_bound S X) (norm_nonneg _)).trans_eq (one_mul _)
  · simpa only [norm_zero] using H.norm

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
