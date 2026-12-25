import AdS4CFT3.AnnularRTLargeGap

/-!
# Witness curves inside the unrestricted meridian competition class

The explicit connected extrema satisfy the exact same cutoff and derivative
conditions as arbitrary competitors. Their regulated cost coincides with
their directly computed physical Gram area. Thus the nonempty small-gap
phase is an existence theorem, not an assumption about a trial profile.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def referenceCurve (a : ℝ) : MeridianCurve := ⟨zeta a,profile a 0,tVelocity a,waistSpeed a⟩
def referenceCuts : MeridianCuts := ⟨id,fun l=>π-l,fun _=>π/2,id,id⟩

theorem reference_cost {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) π) :
    (referenceCurve a).cost s=actualDensity a 0 s := by
  have T := zeta_interior A S
  have V := tVelocity_is_derivative a s
  have W := profile_d A 0 s
  have R := (param_rho_d T V W).deriv
  have Z := (param_depth_d V W).deriv
  change deriv (surfaceRadius a 0) s=_ at R
  change deriv (surfaceDepth a 0) s=_ at Z
  unfold actualDensity; rw [R,Z,surfaceRadius,surfaceDepth,param_area T]; rfl

theorem reference_is_good {a l : ℝ} (A : a∈Ioo (0:ℝ) 1) (L : l∈Ioc (0:ℝ) (π/2)) :
    referenceCuts.good (referenceCurve a) a l := by
  change l≤π/2 ∧ π/2≤π-l ∧ _ ∧ _ ∧ zeta a (π/2)=a ∧ zeta a l=zeta a l ∧ zeta a (π-l)=zeta a l
  refine ⟨L.2,by linarith only [L.2],⟨fun s _=>⟨tVelocity_is_derivative a s,profile_d A 0 s⟩,
    (continuous_const.mul continuous_cos).continuousOn,(waistSpeed_cont A).continuousOn⟩,?_,by simp [zeta],rfl,by simp [zeta]⟩
  intro s S
  change s∈Icc l (π-l) at S
  have si : s∈Ioo (0:ℝ) π := ⟨L.1.trans_le S.1,by linarith only [S.2,L.1]⟩
  exact ⟨(zeta_interior A si).1,mul_le_of_le_one_right A.1.le (sin_le_one s)⟩

theorem reference_approaches {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    referenceCuts.approaches (referenceCurve a) a (halfWidth a) := by
  have near : ∀ᶠ l in 𝓝[>] (0:ℝ),l∈Ioo (0:ℝ) (π/2) := Ioo_mem_nhdsGT (show (0:ℝ)<π/2 by positivity)
  refine ⟨near.mono (fun l L=>reference_is_good A (Ioo_subset_Ioc_self L)),tendsto_id,tendsto_id,?_⟩
  have C : Continuous (profile a 0) := continuous_iff_continuousAt.mpr (fun s=>(profile_d A 0 s).continuousAt)
  have F : Continuous (fun l:ℝ=>profile a 0 (π-l)-profile a 0 l) := (C.comp (continuous_const.sub continuous_id)).sub C
  have J : Tendsto (fun l:ℝ=>profile a 0 (π-l)-profile a 0 l) (𝓝[>] 0) (𝓝 (profile a 0 (π-0)-profile a 0 0)) :=
    F.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun l:ℝ=>profile a 0 (π-l)-profile a 0 l) (𝓝[>] 0) (𝓝 (2*halfWidth a))
  simpa only [sub_zero,profile_outer_scale A,(boundary_scale_and_waist a 0).1,zero_add] using J

theorem reference_cut_cost {a l : ℝ} (A : a∈Ioo (0:ℝ) 1) (L : l∈Ioc (0:ℝ) (π/2)) :
    referenceCuts.renormalized (referenceCurve a) a l=2*(branchIntegral a l-angleCounter a l) := by
  have O : l≤π-l := by linarith only [L.2]
  have Q : (∫s in l..π-l,(referenceCurve a).cost s)=∫s in l..π-l,actualDensity a 0 s := by
    apply intervalIntegral.integral_congr; intro s S; rw [uIcc_of_le O] at S
    exact reference_cost A ⟨L.1.trans_le S.1,by linarith only [S.2,L.1]⟩
  change (∫s in l..π-l,(referenceCurve a).cost s)-angleCounter a l-angleCounter a l=_
  rw [Q,physical_integral_halves A L L 0]; ring

theorem reference_ren_limit {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    Tendsto (referenceCuts.renormalized (referenceCurve a) a) (𝓝[>] 0) (𝓝 (connectedArea a)) := by
  apply ((finite_half_limit A).const_mul 2).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<π/2 by positivity)] with l L
  exact (reference_cut_cost A (Ioo_subset_Ioc_self L)).symm

#print axioms reference_ren_limit
end AdS4CFT3.AnnularRT
