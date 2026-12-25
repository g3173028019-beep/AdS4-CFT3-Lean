import AdS4CFT3.AnnularHRTTiltedCaps
import AdS4CFT3.AnnularRTFixedRoundCut

/-!
# Order of cutoff subtraction and maximin on an explicit sloped slice

A cap lifted to T=τ+λ(z−δ) on fixed circular data (r,δ) has leading
perimeter r√(1−λ²)/δ. Consequently applying the usual un-tilted RT
counterterm separately on this slice gives −∞ when λ≠0. This is an
actual admissible competitor, not a claim that the lifted hemisphere
is the minimum on that slice. The maximin theorem instead optimizes at
fixed cutoff before subtracting the common perimeter.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularHRT
open AdS4CFT3.AnnularRT

def tiltedCapArea (b k δ : ℝ) := ∫z in δ..b,tiltedCapDensity b k z
def fixedTiltedCap (r k δ : ℝ) := tiltedCapArea (sphereRadius r δ) k δ

theorem cap_reference_integral {b δ : ℝ} (D : 0<δ) (H : δ≤b) :
    (∫z in δ..b,b/z^2)=b/δ-1 := by
  rw [←hemisphere_regulated D H]
  simp only [intervalIntegral.integral_of_le H,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ Z=>(hemisphere_pullback ⟨D.trans Z.1,Z.2⟩).symm)

theorem tilted_cap_area_bounds {b k δ : ℝ} (D : 0<δ) (H : δ≤b) (K : k^2<1) :
    normalTiltFactor k*(b/δ-1)≤tiltedCapArea b k δ ∧
      tiltedCapArea b k δ≤normalTiltFactor k*(b/δ-1)+k^2/normalTiltFactor k := by
  have bp := D.trans_le H
  have sp : 0<normalTiltFactor k := sqrt_pos.mpr (sub_pos.mpr K)
  have den (z : ℝ) : 0<sqrt (b^2*(1-k^2)+k^2*z^2)+b*normalTiltFactor k := add_pos_of_nonneg_of_pos (sqrt_nonneg _) (mul_pos bp sp)
  have cr : Continuous (tiltRemainder b k) := continuous_const.div
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sqrt.add continuous_const) (fun z=>(den z).ne')
  have ref : IntervalIntegrable (fun z:ℝ=>b/z^2) volume δ b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (continuous_id.continuousOn.pow 2)
    intro z Z; rw [uIcc_of_le H] at Z; exact pow_ne_zero 2 (D.trans_le Z.1).ne'
  have E : tiltedCapArea b k δ=normalTiltFactor k*(b/δ-1)+(∫z in δ..b,tiltRemainder b k z) := by
    rw [←cap_reference_integral D H,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add (ref.const_mul _) (cr.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr; intro z Z
    rw [uIcc_of_le H] at Z
    change tiltedCapDensity b k z=_
    rw [tilt_exact_subtraction bp K (D.trans_le Z.1).ne']; ring
  have low := intervalIntegral.integral_nonneg (μ:=volume) H (fun s _=>(tilt_remainder_uniform bp K s).1)
  have high := intervalIntegral.integral_mono_on (μ:=volume) H (cr.intervalIntegrable δ b) intervalIntegrable_const
    (fun s _=>(tilt_remainder_uniform bp K s).2)
  rw [intervalIntegral.integral_const] at high; simp only [smul_eq_mul] at high
  have C : (b-δ)*(k^2/(b*normalTiltFactor k))≤k^2/normalTiltFactor k := by
    calc _ ≤b*(k^2/(b*normalTiltFactor k)) := mul_le_mul_of_nonneg_right (by linarith only [D]) (div_nonneg (sq_nonneg _) (mul_pos bp sp).le)
         _ = _ := by field_simp [bp.ne',sp.ne']
  rw [E]; exact ⟨le_add_of_nonneg_right low,add_le_add_right (high.trans C) _⟩

theorem tilted_perimeter_limit {r k : ℝ} (rp : 0<r) (K : k^2<1) :
    Tendsto (fun δ=>δ*fixedTiltedCap r k δ) (𝓝[>] (0:ℝ)) (𝓝 (r*normalTiltFactor k)) := by
  have R : Tendsto (sphereRadius r) (𝓝[>] (0:ℝ)) (𝓝 r) := by
    simpa only [radius_at_rim rp] using ((radius_cont r).continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have z : Tendsto (fun δ:ℝ=>δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lo := (R.sub z).mul_const (normalTiltFactor k)
  have hi := lo.add (z.mul_const (k^2/normalTiltFactor k))
  simp only [sub_zero,zero_mul,add_zero] at lo hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi _ _
  all_goals filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ D
  all_goals have large : δ≤sphereRadius r δ := ((lt_sqrt (show 0≤δ from (show 0<δ from D).le)).mpr (by linarith only [sq_pos_of_pos rp])).le
  · have L := mul_le_mul_of_nonneg_left (tilted_cap_area_bounds D large K).1 (show 0<δ from D).le
    change (sphereRadius r δ-δ)*normalTiltFactor k≤δ*tiltedCapArea (sphereRadius r δ) k δ
    convert L using 1; field_simp [(show 0<δ from D).ne']
  · have U := mul_le_mul_of_nonneg_left (tilted_cap_area_bounds D large K).2 (show 0<δ from D).le
    change δ*tiltedCapArea (sphereRadius r δ) k δ≤(sphereRadius r δ-δ)*normalTiltFactor k+δ*(k^2/normalTiltFactor k)
    convert U using 1; field_simp [(show 0<δ from D).ne']

theorem tilted_common_subtraction_escapes {r k : ℝ} (rp : 0<r) (K : k^2<1) (kv : k≠0) :
    Tendsto (fun δ=>fixedTiltedCap r k δ-r/δ) (𝓝[>] (0:ℝ)) atBot := by
  have f : normalTiltFactor k<1 := by
    apply (sqrt_lt' zero_lt_one).mpr; linarith only [sq_pos_of_ne_zero kv]
  have neg : r*normalTiltFactor k-r<0 := by linarith only [mul_lt_mul_of_pos_left f rp]
  have L := (tilted_perimeter_limit rp K).sub_const r
  have lim := (tendsto_inv_nhdsGT_zero : Tendsto (fun x:ℝ=>x⁻¹) (𝓝[>] 0) atTop).atTop_mul_neg neg L
  apply lim.congr'; filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ D
  change δ⁻¹*(δ*fixedTiltedCap r k δ-r)=fixedTiltedCap r k δ-r/δ
  field_simp [(show 0<δ from D).ne']

#print axioms tilted_perimeter_limit
#print axioms tilted_common_subtraction_escapes
end AdS4CFT3.AnnularHRT
