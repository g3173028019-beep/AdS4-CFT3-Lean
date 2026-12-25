import AdS4CFT3.AnnularRTFixedRoundCut
import AdS4CFT3.AnnularRTReferenceWitness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Actual connected competitors pinned to the two fixed cutoff circles

At fixed z=δ an unmodified ideal-boundary catenoid does not in general
land on the prescribed Euclidean radii. Keep the actual polar sine,
truncate at its two exact target heights, and apply a small affine
change of the cyclic log radius. The resulting smooth embedded surface
has exactly the required (r,δ),(R,δ) boundary data. Its affine slope
tends to one for a waist matching the unregulated modulus.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def exactAngle (a r δ : ℝ) := arcsin ((circularRim r δ).height/a)
def sourceGap (a r R δ : ℝ) := profile a 0 (π-exactAngle a R δ)-profile a 0 (exactAngle a r δ)
def fitSlope (a r R δ : ℝ) := 2*cutoffWidth r R δ/sourceGap a r R δ
def fittedLog (a r R δ s : ℝ) := (circularRim r δ).scale+fitSlope a r R δ*(profile a 0 s-profile a 0 (exactAngle a r δ))
def fittedRZ (a r R δ s : ℝ) := (rho (zeta a s) (fittedLog a r R δ s),depth (zeta a s) (fittedLog a r R δ s))

theorem rim_height_tends {r : ℝ} (rp : 0<r) : Tendsto (fun δ=>(circularRim r δ).height) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have H := (continuousAt_id.div (radius_cont r).continuousAt (by rw [radius_at_rim rp]; exact rp.ne')).tendsto
  have J : Tendsto (fun δ=>δ/sphereRadius r δ) (𝓝[>] (0:ℝ)) (𝓝 (0/sphereRadius r 0)) := H.mono_left nhdsWithin_le_nhds
  change Tendsto (fun δ=>δ/sphereRadius r δ) _ _; simpa only [zero_div] using J

theorem exact_angle_tends {r a : ℝ} (rp : 0<r) (ap : 0<a) : Tendsto (exactAngle a r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have H := (rim_height_tends rp).div_const a
  rw [zero_div] at H
  apply tendsto_nhdsWithin_iff.mpr; refine ⟨?_,?_⟩
  · unfold exactAngle
    simpa only [arcsin_zero,Function.comp_def] using continuous_arcsin.continuousAt.tendsto.comp H
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ D
    exact arcsin_pos.mpr (div_pos (circular_rim_height rp D).1 ap)

theorem exact_angle_spec {r a : ℝ} (rp : 0<r) (ap : 0<a) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),exactAngle a r δ∈Ioo (0:ℝ) (π/2) ∧ zeta a (exactAngle a r δ)=(circularRim r δ).height := by
  filter_upwards [(rim_height_tends rp).eventually_lt_const ap,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ S D
  have H := div_pos (circular_rim_height rp D).1 ap
  have J := (div_lt_one ap).mpr S
  refine ⟨⟨arcsin_pos.mpr H,arcsin_lt_pi_div_two.mpr J⟩,?_⟩
  unfold zeta exactAngle; rw [sin_arcsin (by linarith only [H]) J.le]; field_simp [ap.ne']

theorem source_gap_tends {a r R : ℝ} (A : a∈Ioo (0:ℝ) 1) (rp : 0<r) (Rp : 0<R) :
    Tendsto (sourceGap a r R) (𝓝[>] (0:ℝ)) (𝓝 (2*halfWidth a)) := by
  have H := (tendsto_nhdsWithin_iff.mp (exact_angle_tends rp A.1)).1
  have B := (tendsto_nhdsWithin_iff.mp (exact_angle_tends Rp A.1)).1
  have right := ((profile_d A 0 π).continuousAt.tendsto.comp (by
    simpa only [sub_zero] using B.const_sub π : Tendsto (fun δ=>π-exactAngle a R δ) (𝓝[>] 0) (𝓝 π)))
  have left := (profile_d A 0 0).continuousAt.tendsto.comp H
  unfold sourceGap
  simpa only [Function.comp_def,profile_outer_scale A,zero_add,(zero_profile A).1,sub_zero] using right.sub left

theorem fit_slope_tends {a r R : ℝ} (A : a∈Ioo (0:ℝ) 1) (rp : 0<r) (sep : r<R) (fit : halfWidth a=boundaryWidth r R) :
    Tendsto (fitSlope a r R) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have B := (cutoff_width_tends rp sep).const_mul 2
  have V := source_gap_tends A rp (rp.trans sep)
  have D : 0<2*halfWidth a := mul_pos (by norm_num) (halfWidth_positive A)
  have H := B.div V D.ne'
  change Tendsto (fun δ=>2*cutoffWidth r R δ/sourceGap a r R δ) _ (𝓝 (2*boundaryWidth r R/(2*halfWidth a))) at H
  unfold fitSlope
  simpa only [←fit,div_self D.ne'] using H

theorem fitted_log_d {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (r R δ s : ℝ) : HasDerivAt (fittedLog a r R δ) (fitSlope a r R δ*waistSpeed a s) s :=
  (((profile_d A 0 s).sub_const _).const_mul _).const_add _

theorem fitted_strict_mono {a k : ℝ} (A : a∈Ioo (0:ℝ) 1) (r R δ : ℝ) (K : k=fitSlope a r R δ) (pos : 0<k) :
    StrictMonoOn (fittedLog a r R δ) (Icc 0 π) := by
  intro s S t T lt; unfold fittedLog
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right ((profile_strict_mono A 0) S T lt) _) (K ▸ pos)) _

theorem fixed_rims_exact {a r R : ℝ} (A : a∈Ioo (0:ℝ) 1) (rp : 0<r) (sep : r<R) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),fittedRZ a r R δ (exactAngle a r δ)=(r,δ) ∧
      fittedRZ a r R δ (π-exactAngle a R δ)=(R,δ) := by
  have gap := (source_gap_tends A rp (rp.trans sep)).eventually_const_lt (mul_pos (by norm_num : (0:ℝ)<2) (halfWidth_positive A))
  filter_upwards [exact_angle_spec rp A.1,exact_angle_spec (rp.trans sep) A.1,gap,self_mem_nhdsWithin (s:=Ioi (0:ℝ))]
    with δ L H G D
  have e : fittedLog a r R δ (π-exactAngle a R δ)=(circularRim R δ).scale := by
    change (circularRim r δ).scale+(2*cutoffWidth r R δ/sourceGap a r R δ)*sourceGap a r R δ=_
    rw [div_mul_cancel₀ _ G.ne']; unfold cutoffWidth; ring
  have t : zeta a (π-exactAngle a R δ)=(circularRim R δ).height := by simpa only [zeta,sin_pi_sub] using H.2
  constructor
  · simp only [fittedRZ,fittedLog,sub_self,mul_zero,add_zero,L.2]; exact Prod.ext (actual_circular_rim rp D).1 (actual_circular_rim rp D).2
  · unfold fittedRZ; rw [t,e]; exact Prod.ext (actual_circular_rim (rp.trans sep) D).1 (actual_circular_rim (rp.trans sep) D).2

theorem fitted_meridian_embedded {a r R δ : ℝ} (A : a∈Ioo (0:ℝ) 1) (K : 0<fitSlope a r R δ) :
    InjOn (fittedRZ a r R δ) (Icc 0 π) := by
  have shell (s : ℝ) (S : s∈Icc (0:ℝ) π) : (fittedRZ a r R δ s).1^2+(fittedRZ a r R δ s).2^2=exp (2*fittedLog a r R δ s) :=
    meridian_shell _ _ ⟨mul_nonneg A.1.le (sin_nonneg_of_mem_Icc S),(mul_le_of_le_one_right A.1.le (sin_le_one _)).trans A.2.le⟩
  intro s S t T E
  have F := shell s S; rw [E,shell t T] at F
  apply (fitted_strict_mono A r R δ rfl K).injOn S T
  linarith only [exp_injective F]

#print axioms fixed_rims_exact
#print axioms fitted_meridian_embedded
end AdS4CFT3.AnnularRT
