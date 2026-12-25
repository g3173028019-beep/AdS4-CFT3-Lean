import AdS4CFT3.HydroElectricRNIntrinsicPhysicalBulk

/-!
# The actual fifth-order master response at fixed radial momentum

First divide the uniformly controlled current by the boundary source,
which tends to one, so there is no hidden source-free assumption. Next
divide the actual polar numerator by the actual Robin source. The
fourth-order estimate for current propagates through that division.
-/
noncomputable section
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN Hor.RN

/-- Transfer from the bulk defect, not an independent hypothesis on an
outgoing or frequency-normalized radial solution. -/
theorem boundary_cubic_current {ι : Type*} {l : Filter ι} {a : ℝ} (ha : a<3)
    (k m : ℝ) {s : ι→ℂ} (hs : ∀i,0≤(s i).re) (lg : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>(GlobalRN.current ha (hs i) (potential a k m) 0/GlobalRN.source ha k m (hs i)-
      Transfer.localCurrent (a:ℂ) (k:ℂ) (m:ℂ) (s i)⁻¹)/((s i)⁻¹)^3) l (𝓝 0) := by
  obtain ⟨C,_,S,_,bound⟩:=Intrinsic.trace_estimate ha k m
  have ti:Tendsto (fun i=>(s i)⁻¹) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp lg)
  apply Transfer.third_negligible (A:=C) ti
  · filter_upwards [lg.eventually_gt_atTop 0] with i p using inv_ne_zero (norm_pos_iff.mp p)
  filter_upwards [lg.eventually_gt_atTop S] with i p
  exact (bound _ _ _ (hs i) p (Intrinsic.global_ingoing_wave ha k m (hs i))).2

/-- Dividing the true traces by `s² Y` produces exactly the two
polynomials in the normalized current. This identity leaves all
physical response conventions unchanged near infinity. -/
theorem actual_normalization {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (sn : s≠0)
    (k m : ℝ) (yn : GlobalRN.source ha k m hs≠0) :
    let w:=GlobalRN.current ha hs (potential a k m) 0/GlobalRN.source ha k m hs
    master ha k m hs=Transfer.reducedResponse (Optical.B k m:ℂ) k m w s⁻¹/
      Transfer.reducedSource (Optical.B k m:ℂ) k w s⁻¹ := by
  let Y:=GlobalRN.source ha k m hs; let J:=GlobalRN.current ha hs (potential a k m) 0; let B:ℂ:=(Optical.B k m:ℂ)
  have N:Transfer.reducedResponse B k m (J/Y) s⁻¹=numerator ha k m hs/(s^2*Y) := by
    unfold Transfer.reducedResponse numerator normal; push_cast
    change _=((k:ℂ)*(J-s*Y)-(B*(k:ℂ)+m)*Y)/(s^2*Y)
    have n:Y≠0 := yn; field_simp [sn,n]; ring
  have R:Transfer.reducedSource B k (J/Y) s⁻¹=robin ha k m hs/(s^2*Y) := by
    unfold Transfer.reducedSource robin normal
    change _=((s^2+(k:ℂ)/2)*Y-B*(J-s*Y))/(s^2*Y)
    have n:Y≠0 := yn; field_simp [sn,n]; ring
  change _=Transfer.reducedResponse B k m (J/Y) s⁻¹/Transfer.reducedSource B k (J/Y) s⁻¹
  rw [N,R]; unfold master; exact (div_div_div_cancel_right₀ (mul_ne_zero (pow_ne_zero 2 sn) (show Y≠0 from yn)) _ _).symm

/-- Five determined complex coefficients on *any* closed-half-plane
large-frequency path, including the oscillatory physical boundary. -/
theorem master_fifth {ι : Type*} {l : Filter ι} {a : ℝ} (ha : a<3)
    (k m : ℝ) (mn : m≠0) {s : ι→ℂ} (hs : ∀i,0≤(s i).re) (lg : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>(master ha k m (hs i)-Transfer.masterJet (a:ℂ) k m (s i)⁻¹)/((s i)⁻¹)^5) l (𝓝 0) := by
  have b:(Optical.B k m:ℂ)*(m:ℂ)=(k:ℂ)^2/2 := by unfold Optical.B; push_cast; field_simp [mn]
  have t:=Intrinsic.global_trace_fifth ha k m b hs lg
  obtain ⟨C,_,S,_,bound⟩:=Intrinsic.trace_estimate ha k m
  apply t.congr'
  filter_upwards [lg.eventually_gt_atTop 0,lg.eventually_gt_atTop S] with i pos p
  have y:= (bound _ _ _ (hs i) p (Intrinsic.global_ingoing_wave ha k m (hs i))).1
  have yn:GlobalRN.source ha k m (hs i)≠0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans y)
  rw [actual_normalization ha (hs i) (norm_pos_iff.mp pos) k m yn]; rfl

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
