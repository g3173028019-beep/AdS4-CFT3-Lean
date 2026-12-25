import AdS4CFT3.HydroElectricRNIntrinsicBoundaryTransfer
import AdS4CFT3.HydroSpectralGlobalRNOptics

/-!
# Applying the horizon-tapered ODE estimate to the constructed global bulk field

The radial Volterra inverse fixes a normalized ingoing bulk solution
already known to exist at every causal Laplace frequency. We now insert
that particular solution into the differential estimates. Unlike an
estimate just at the conformal boundary, this gives a quantitative
error that improves all the way to the horizon, even on the real axis.
-/
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic
open GlobalRN Hor.RN

theorem stored_lapse (a x : ℝ) : lapse a x=Planar.f a x := by unfold lapse Planar.f; ring

theorem stored_drive (a k m : ℝ) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    Radial.val (Radial.drive a k m) x=DC.lift (potential a k m) x := by
  rw [potential_real a k m hx]; simp [Radial.val,Radial.drive] <;> push_cast <;> ring

theorem global_ingoing_wave {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :
    IsWave a k m s (field ha hs (potential a k m)) (GlobalRN.current ha hs (potential a k m)) := by
  let W:=potential a k m; have G:=actual_wave ha hs W
  refine ⟨(field_continuous ha hs W).continuousOn,?_,(unit_at_horizon ha hs W).1,(unit_at_horizon ha hs W).2,?_,?_⟩
  · intro u hu; rcases hu.2.eq_or_lt with eq|ut
    · subst u; rw [continuousWithinAt_Icc_iff_Iic zero_lt_one,←continuousWithinAt_Iio_iff_Iic]
      change Tendsto _ _ (𝓝 (GlobalRN.current ha hs W 1)); rw [(unit_at_horizon ha hs W).2]; exact G.Jtip
    · exact (G.dj u ⟨hu.1,ut⟩).continuousAt.continuousWithinAt
  · intro u hu; rw [stored_lapse]; exact G.dy u ⟨hu.1.le,hu.2⟩
  · intro u hu; rw [stored_lapse,stored_drive a k m ⟨hu.1.le,hu.2.le⟩]; exact G.dj u ⟨hu.1.le,hu.2⟩

/-- Independent whole-radius error for the actual solution. This
recovers the fifth-order optical transfer while strengthening the
radial estimate with the precise vanishing horizon weight. -/
theorem global_horizon_taper {a : ℝ} (ha : a<3) (k m : ℝ) : ∃M≥0,∃B≥0,∀(s:ℂ) (hs:0≤s.re),
    B<‖s‖ → ∀u∈Icc (0:ℝ) 1, let W:=potential a k m
    ‖error a k m s (field ha hs W) (GlobalRN.current ha hs W) u‖^2≤
      2*(M*‖s⁻¹‖^4)^2*(Real.exp (2*(1-u))-1) := by
  obtain ⟨M,mp,B,bp,E⟩:=tapered_error ha k m
  obtain ⟨S,_,N⟩:=normalization ha k m
  refine ⟨M,mp,max B S,bp.trans (le_max_left ..),?_⟩
  intro s hs lg; have sol:=global_ingoing_wave ha k m hs
  apply E s _ _ hs ((le_max_left ..).trans_lt lg) sol
  exact fun x hx=>(N s _ _ hs ((le_max_right ..).trans_lt lg) sol x hx).1

/-- This is the ratio of boundary traces of the specific global radial
inverse, not a universal implication on a hypothetical family. -/
theorem global_trace_fifth {ι : Type*} {l : Filter ι} {a : ℝ} (ha : a<3) (k m : ℝ)
    {b : ℂ} (rel : b*(m:ℂ)=(k:ℂ)^2/2) {s : ι→ℂ} (hs : ∀i,0≤(s i).re)
    (big : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>(polarTrace b k m (s i) (field ha (hs i) (potential a k m))
      (GlobalRN.current ha (hs i) (potential a k m))-Transfer.masterJet (a:ℂ) k m (s i)⁻¹)/((s i)⁻¹)^5) l (𝓝 0) :=
  fifth_from_wave ha k m rel hs big (fun i=>global_ingoing_wave ha k m (hs i))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic
