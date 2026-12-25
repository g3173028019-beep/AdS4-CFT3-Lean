import AdS4CFT3.DiskQESAngularCubicModeMoments
import AdS4CFT3.DiskQESAngularPhysicalWeakBoundaryFlux

/-!
# Actual cubic radial source Fourier moment vanishes at the physical axis
The true bounded leading Jacobi quadratic density controls
the physical radial linear current by √p√(2B). Multiplying
by κ≤t²B and integrating the actual cosine phase gives
|A(t)|≤2π t² B √p √(2B). The degeneracy p→0 at the
axis therefore forces the actual shifted source-current
moment A to vanish at that endpoint. No bounded
unweighted radial derivative at the axis is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_cubic_radial_mode_axis_envelope {h : ℝ→ℝ→ℝ} {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (q : ℕ) (β t : ℝ) (T : t∈Ioo (0:ℝ) 1):
    |cubicSourceRadialCosMoment h q β t|≤(2*π)*t^2*B*sqrt (radialWeight t)*sqrt (2*B) := by
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
    (f:=fun φ=>physicalCubicRadialCurrent h t φ*cos ((q:ℝ)*φ+β))
    (C:=t^2*B*sqrt (radialWeight t)*sqrt (2*B)) (fun φ _=>by
      have K:=cubic_weak_multiplier_bound D (x:=(t,φ)) T
      have A:cubicWeakMultiplier h (t,φ)≤t^2*B:=mul_le_mul_of_nonneg_left (D (t,φ) T) (sq_nonneg _)
      rw [Real.norm_eq_abs,abs_mul]
      calc
        _≤|physicalCubicRadialCurrent h t φ| * 1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
        _=cubicWeakMultiplier h (t,φ)*|linearRadial h t φ| :=by
          unfold physicalCubicRadialCurrent;rw [mul_one,abs_mul,abs_of_nonneg K.1]
        _≤_:= (mul_le_mul A (bounded_quad_linear_radial_current B0 D T φ) (abs_nonneg _) (mul_nonneg (sq_nonneg _) B0)).trans_eq (by ring))
  rw [intervalIntegral.integral_of_le (by positivity),sub_zero,abs_of_nonneg (by positivity : 0≤2*π),Real.norm_eq_abs] at E
  exact E.trans_eq (by ring)

theorem actual_cubic_radial_source_axis_zero {h : ℝ→ℝ→ℝ} {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (q : ℕ) (β : ℝ):
    Tendsto (cubicSourceRadialCosMoment h q β) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C:ContinuousAt radialWeight 1:=by
    unfold radialWeight ang
    have P:Continuous (fun t:ℝ=>t^2):=continuous_id.pow 2
    exact (continuous_const.sub P).continuousAt.div P.continuousAt (by norm_num)
  have P:Tendsto radialWeight (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:=C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ)≤𝓝 1)
    have V:radialWeight 1=0:=by norm_num [radialWeight,ang]
    rwa [V] at E
  have T:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=nhdsWithin_le_nhds
  have L:=((((T.pow 2).const_mul (2*π)).mul_const B).mul P.sqrt).mul_const (sqrt (2*B))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _
    (by simpa only [sqrt_zero,mul_zero,zero_mul] using L)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  rw [Real.norm_eq_abs]
  exact actual_cubic_radial_mode_axis_envelope B0 D q β t T

#print axioms actual_cubic_radial_source_axis_zero
end AdS4CFT3.DiskQES.Angular
