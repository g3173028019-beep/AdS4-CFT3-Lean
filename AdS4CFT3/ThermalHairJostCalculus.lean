import AdS4CFT3.ThermalHairJostKernel

/-!
# Differentiating the horizon integral without differentiating at its pole

On every interior radial point the masked primitives satisfy ordinary
FTC identities. The first equation fixes the effective radial
derivative. The other recovers the physical weighted Klein–Gordon
momentum, without requiring that the arbitrary endpoint value of the
masked slope is its one-sided limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory
open scoped Topology Interval

variable {R b c M : ℝ} {w V : ℝ→ℂ} {p : ℝ→ℝ}

lemma slab_bdd {h : ℝ→ℂ} (H : ContinuousOn h (Icc R b)) :
    ∃ B : ℝ,0≤B ∧ ∀ x∈Ioc R b,‖h x‖≤B := by
  obtain ⟨B,E⟩:=isCompact_Icc.bddAbove_image H.norm
  exact ⟨max 0 B,le_max_left ..,fun x hx=>(E ⟨x,⟨hx.1.le,hx.2⟩,rfl⟩).trans (le_max_right ..)⟩

lemma Patch.driver_integrable (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : Continuous h) (x y : ℝ) :
    IntervalIntegrable (driving R b w V h) volume x y := by
  obtain ⟨_,e,j⟩:=slab_bdd (R:=R) (b:=b) H.continuousOn
  exact A.driving_int H.continuousOn e j x y

lemma Patch.slope_integrable (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : Continuous h) (x y : ℝ) :
    IntervalIntegrable (flux R b w V p h) volume x y := by
  obtain ⟨_,e,j⟩:=slab_bdd (R:=R) (b:=b) H.continuousOn
  exact A.flux_int H.continuousOn e j x y

lemma Patch.inner_continuous (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : Continuous h) :
    Continuous (inner R b w V h) :=
  intervalIntegral.continuous_primitive (A.driver_integrable H) R

lemma Patch.primitive_continuous (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : Continuous h) :
    Continuous (integral R b w V p h) :=
  intervalIntegral.continuous_primitive (A.slope_integrable H) R

lemma trim_germ {f : ℝ→ℂ} {y : ℝ} (e : y∈Ioo R b) : trim R b f=ᶠ[𝓝 y] f := by
  filter_upwards [Ioo_mem_nhds e.1 e.2] with x v
  exact if_pos (show x∈Ioc R b from ⟨v.1,v.2.le⟩)

lemma slab_mem {y : ℝ} (e : y∈Ioo R b) : Ioc R b∈𝓝 y :=
  mem_of_superset (Ioo_mem_nhds e.1 e.2) (fun _ v=>⟨v.1,v.2.le⟩)

lemma Patch.inner_jet (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : Continuous h) {y : ℝ} (e : y∈Ioo R b) :
    HasDerivAt (inner R b w V h) (w y*(V y*h y)) y := by
  have K:=((A.phase.mul (A.load.mul H.continuousOn)).continuousAt (slab_mem e)).congr_of_eventuallyEq (trim_germ e)
  have D:=intervalIntegral.integral_hasDerivAt_right (A.driver_integrable H R y)
    (A.driving_meas H.continuousOn).stronglyMeasurable.stronglyMeasurableAtFilter K
  unfold inner; apply D.congr_deriv; exact if_pos (show y∈Ioc R b from ⟨e.1,e.2.le⟩)

lemma Patch.flux_cont_at (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : Continuous h) {y : ℝ} (e : y∈Ioo R b) :
    ContinuousAt (flux R b w V p h) y := by
  have v:y∈Ioc R b:=⟨e.1,e.2.le⟩
  apply ContinuousAt.congr_of_eventuallyEq _ (trim_germ e)
  exact (A.inner_continuous H).continuousAt.div ((A.phase.continuousAt (slab_mem e)).mul
    (Complex.continuous_ofReal.continuousAt.comp (A.principal.continuousAt (slab_mem e))))
    (mul_ne_zero (A.nonzero y v) (Complex.ofReal_ne_zero.mpr (A.positive v).ne'))

lemma Patch.integral_jet (A : Patch R b c M w V p) {h : ℝ→ℂ} (H : Continuous h) {y : ℝ} (e : y∈Ioo R b) :
    HasDerivAt (integral R b w V p h) (inner R b w V h y/(w y*(p y:ℂ))) y := by
  obtain ⟨_,u,j⟩:=slab_bdd (R:=R) (b:=b) H.continuousOn
  have D:=intervalIntegral.integral_hasDerivAt_right (A.slope_integrable H R y)
    (A.flux_meas H.continuousOn u j).stronglyMeasurable.stronglyMeasurableAtFilter (A.flux_cont_at H e)
  unfold integral; apply D.congr_deriv; exact if_pos (show y∈Ioc R b from ⟨e.1,e.2.le⟩)

lemma Patch.inner_sub (A : Patch R b c M w V p) {f g : ℝ→ℂ} (F : Continuous f) (G : Continuous g) (y : ℝ) :
    inner R b w V (fun x=>f x-g x) y=inner R b w V f y-inner R b w V g y := by
  unfold inner; rw [←intervalIntegral.integral_sub (A.driver_integrable F ..) (A.driver_integrable G ..)]
  congr 1; funext x; unfold driving trim; split_ifs <;> ring

lemma Patch.integral_sub (A : Patch R b c M w V p) {f g : ℝ→ℂ} (F : Continuous f) (G : Continuous g) (y : ℝ) :
    integral R b w V p (fun x=>f x-g x) y=integral R b w V p f y-integral R b w V p g y := by
  unfold integral; rw [←intervalIntegral.integral_sub (A.slope_integrable F ..) (A.slope_integrable G ..)]
  congr 1; funext x; unfold flux trim; split_ifs
  · dsimp only; rw [A.inner_sub F G]; ring
  · ring

#print axioms Patch.integral_jet
end AdS4CFT3.Scalar.Thermal.Jost
