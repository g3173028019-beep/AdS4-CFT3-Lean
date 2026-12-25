import AdS4CFT3.HydroDensityMixedThermalRays
import AdS4CFT3.HydroDensityRNBandMeasurement

/-!
# Static covariance and isolated channels of the two-source boundary theory

After stripping local contacts, the static response is the sum of two
independent positive rank-one forms. One form couples only to electric
sources, while sound couples to a definite mixture. The resulting full
static covariance is positive definite, even though the individual
mode covariances are singular. The correlation coefficient is independent
of the metric/electric conversion factor ν.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Filter MeasureTheory Set
open scoped Topology ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral.Mixed
open Charge Density Sound

def heatWeight (a : ℝ) : ℝ := (RN.horizonOverlap a)^2/RN.diffWidth a
def acousticSlope (a ν : ℝ) : ℝ := 3*(1+a)/(8*ν)
def covariance (a ν : ℝ) (u v : Source) : ℝ :=
  2*RN.soundWeight a*acousticCharge a ν u*acousticCharge a ν v +
    heatWeight a*u.2*v.2

def metric : Source := (1,0)
def electricSource : Source := (0,1)

theorem split_suscept {a : ℝ} (ap : 0<a) :
    2*RN.soundWeight a + heatWeight a=RN.isoSuscept a := by
  unfold heatWeight RN.soundWeight RN.horizonOverlap RN.diffWidth RN.isoSuscept
  field_simp [show 1+a≠0 by positivity,show 3+a≠0 by positivity]; ring

theorem source_charges (a ν : ℝ) : acousticCharge a ν metric = -acousticSlope a ν ∧
    acousticCharge a ν electricSource=1 := by simp [acousticCharge,metric,electricSource,acousticSlope]

theorem heat_positive {a : ℝ} (ap : 0<a) (hot : a<3) : 0<heatWeight a := by
  have h : 0<RN.horizonOverlap a := by unfold RN.horizonOverlap; have := sub_pos.mpr hot; positivity
  exact div_pos (sq_pos_of_pos h) (RN.diff_width_pos ap)

theorem components {a : ℝ} (ap : 0<a) (ν : ℝ) :
    covariance a ν metric metric=2*RN.soundWeight a*(acousticSlope a ν)^2 ∧
    covariance a ν metric electricSource= -(2*RN.soundWeight a*acousticSlope a ν) ∧
    covariance a ν electricSource electricSource=RN.isoSuscept a := by
  obtain ⟨m,e⟩ := source_charges a ν
  unfold covariance; rw [m,e]; dsimp [metric,electricSource]
  constructor
  · ring
  constructor
  · ring
  · simpa using split_suscept ap

/-- The determinant is strictly positive when both master channels are
physically present. Its formula also explains why the normalized mixed
correlation has magnitude <1 away from the extremal endpoint. -/
theorem covariance_determinant {a ν : ℝ} (ap : 0<a) :
    covariance a ν metric metric * covariance a ν electricSource electricSource -
      (covariance a ν metric electricSource)^2 =
      2*RN.soundWeight a*(acousticSlope a ν)^2*heatWeight a := by
  obtain ⟨m,e,n⟩ := components ap ν
  rw [m,e,n,←split_suscept ap]; ring

theorem positive_definite {a ν : ℝ} (ap : 0<a) (hot : a<3) (nn : ν≠0) (v : Source)
    (vn : v≠0) : 0<covariance a ν v v := by
  have bp : 0<RN.soundWeight a := by unfold RN.soundWeight; positivity
  have hp := heat_positive ap hot
  by_cases d : v.2=0
  · have m : v.1≠0 := by
      intro m; apply vn; exact Prod.ext m d
    have s : acousticCharge a ν v≠0 := by
      unfold acousticCharge; rw [d,zero_sub]; apply neg_ne_zero.mpr
      exact div_ne_zero (mul_ne_zero (by positivity) m) (mul_ne_zero (by norm_num) nn)
    unfold covariance; simp only [d,mul_zero,add_zero]
    nlinarith [mul_pos bp (sq_pos_of_ne_zero s)]
  · unfold covariance
    nlinarith [mul_pos hp (sq_pos_of_ne_zero d),mul_nonneg bp.le (sq_nonneg (acousticCharge a ν v))]

/-- A pressure-balanced source is dark to sound; a metric-only source
is dark to charge diffusion. These are distinct directions and should
not be confused with vanishing response to both sources. -/
def soundDark (a ν : ℝ) : Source := (1,acousticSlope a ν)

theorem selectivity (a ν : ℝ) :
    acousticCharge a ν (soundDark a ν)=0 ∧ metric.2=0 ∧
      covariance a ν metric (soundDark a ν)=0 := by
  have z : acousticCharge a ν (soundDark a ν)=0 := by
    simp [acousticCharge,soundDark,acousticSlope]
  exact ⟨z,rfl,by unfold covariance; rw [z]; simp [metric]⟩

/-- Static correlator of arbitrary real mixed sources from the *same*
genuine two-row radial problem, not from an assumed covariance matrix. -/
theorem mixed_static {a : ℝ} (ap : 0<a) (hot : a<3) {ν : ℝ} (nn : ν≠0)
    (u v : Source) {q : ℕ → ℝ} (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => (measuredResponse ap hot ν u v (q n) 0).re) atTop
      (𝓝 (covariance a ν u v)) := by
  have t := real_heat_complex ap hot nn u v 0
  have qn : Tendsto q atTop realPunct :=
    tendsto_nhdsWithin_iff.mpr ⟨qz,Eventually.of_forall (fun n => (qp n).ne')⟩
  have W := Complex.continuous_re.continuousAt.tendsto.comp (t.comp qn)
  have dn : dc a=RN.diffWidth a := dc_formula ap
  have b : DC.b a=RN.soundWeight a := rfl
  have H : DC.h a=RN.horizonOverlap a := rfl
  unfold covariance heatWeight
  simpa only [Function.comp_def,heatFreq,mul_zero,Complex.ofReal_zero,sub_zero,
    ←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_div,←Complex.ofReal_add,
    Complex.ofReal_re,b,H,dn,mul_div_assoc,mul_comm,mul_left_comm,mul_assoc] using W

/-- Detector application to the entire source plane, with the same
static-dispersion scope as for charge alone. In particular one can
measure mixed covariances by polarization of four diagonal readings. -/
theorem band_covariance {a β c Ω : ℝ} (ap : 0<a) (hot : a<3) (hb : 0<β)
    {ν : ℝ} (nn : ν≠0) (v : Source) (Ωp : 0<Ω) (cp : 0<c) (cs : c^2=1/2)
    {f : ℝ → ℝ → ℂ} (ext : sameResponse f (measuredResponse ap hot ν v v))
    {S B : ℝ → ℝ → ℝ} (H : thermalMeasurement f β S B) {q : ℕ → ℝ}
    (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) (pos : ∀ n ω, 0≤S (q n) ω)
    (D : StaticDispersion β f S B q) (is : ∀ n, IntegrableOn (S (q n)) (band Ω)) :
    Tendsto (fun n => irWeight Ω S (q n)/(2*π)) atTop (𝓝 (covariance a ν v v/β)) := by
  let h := v.2*RN.horizonOverlap a
  let b := RN.soundWeight a*(acousticCharge a ν v)^2
  have bp : 0≤b := by unfold b RN.soundWeight; positivity
  have eq : (2*π/β)*covariance a ν v v=modeMass β h b (RN.diffWidth a) := by
    unfold covariance modeMass heatWeight h b; ring
  have run : Run β h b (RN.diffWidth a) (RN.soundWidth a) c f S B q :=
    ⟨ext.rays (diagonal_rays ap hot nn v),hb,bp,RN.diff_width_pos ap,
      RN.sound_width_pos ap,cp,cs,H,qp,qz,pos⟩
  have z := run.band_limit Ωp D is (ext.static qz (mixed_static ap hot nn v v qp qz)) eq
  convert z.div_const (2*π) using 2; field_simp [hb.ne',Real.pi_ne_zero]

/-- Squared energy/charge correlation from the end-to-end static matrix.
The arbitrary real source conversion ν drops out. -/
def corrSq (a ν : ℝ) :=
  (covariance a ν metric electricSource)^2 /
    (covariance a ν metric metric*covariance a ν electricSource electricSource)

theorem corr_acoustic_fraction {a ν : ℝ} (ap : 0<a) (nn : ν≠0) :
    corrSq a ν=2*RN.soundWeight a/RN.isoSuscept a := by
  obtain ⟨m,e,n⟩ := components ap ν
  have bn : RN.soundWeight a≠0 := by unfold RN.soundWeight; positivity
  have sn : acousticSlope a ν≠0 := by unfold acousticSlope; exact div_ne_zero (by positivity) (mul_ne_zero (by norm_num) nn)
  have pn : RN.isoSuscept a≠0 := by unfold RN.isoSuscept; positivity
  unfold corrSq; rw [m,e,n]; field_simp [bn,sn,pn]

end AdS4CFT3.Planar.Hydro.Spectral.Mixed
