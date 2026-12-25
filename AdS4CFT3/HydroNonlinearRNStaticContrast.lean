import AdS4CFT3.HydroNonlinearRNIsothermalDifference
import AdS4CFT3.HydroSpectralGlobalRNHydroConcentration

/-!
# A genuine static susceptibility gap between distinct charge biases

The full inverse-frequency weighted spectral integral in physical units
has the previously calibrated thermodynamic Hessian as its exact small
physical-momentum limit. The electric entry grows strictly with positive
bias. This supplies the nontrivial input needed to turn the zero-area
redistribution law into an observable spectral crossing.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand GlobalRN

def inverseDensity (F : Spectrum) (u v : Source) (ω : ℝ) := (F u v ω).im/ω

def staticReading (F : Spectrum) (u v : Source) := ∫ω:ℝ,inverseDensity F u v ω

theorem dimensional_static {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) (u v : Source) :
    let F:=staticSpectrum hot (electricUnit Q r) (forceSource u) (forceSource v) (K/r)
    Integrable (inverseDensity (dimensionalAxis hot r K) u v) ∧
    staticReading (dimensionalAxis hot r K) u v=r*RN.horizonTemp Q r*(∫ω:ℝ,F ω) := by
  dsimp only
  let F:=staticSpectrum hot (electricUnit Q r) (forceSource u) (forceSource v) (K/r)
  let T:=RN.horizonTemp Q r
  have I:Integrable F := (physical_dispersion (sq_pos_of_pos qp) hot (div_ne_zero kn rp.ne')
    (unit_positive qp rp).ne' (forceSource u) (forceSource v)).1
  have e:inverseDensity (dimensionalAxis hot r K) u v=fun ω=>T*F (r⁻¹*ω) := by
    funext ω; unfold inverseDensity; rw [axis_units,show r⁻¹*ω=ω/r by ring]
    unfold F staticSpectrum T; by_cases n:ω=0
    · simp [n]
    · field_simp [n,rp.ne']
  unfold staticReading; rw [e]
  refine ⟨((I.comp_mul_left' (inv_ne_zero rp.ne')).const_mul T),?_⟩
  rw [integral_const_mul,Measure.integral_comp_inv_mul_left,abs_of_pos rp,smul_eq_mul]
  change T*(r*∫ω:ℝ,F ω)=r*T*(∫ω:ℝ,F ω); ring

theorem static_longwave {β α : ℝ} (bp : 0<β) (ap : 0<α) (u v : Source)
    {K : ℕ → ℝ} (kp : ∀n,0<K n) (kz : Tendsto K atTop (𝓝 0)) :
    Tendsto (fun n=>staticReading (forceSpectrum β α (K n)) u v) atTop (𝓝 (Real.pi*hessianValue β α u v)) := by
  let Q:=chartCharge α; let r:=chartRadius β α; let T:=RN.horizonTemp Q r; let ν:=electricUnit Q r
  have P:0<Q := charge_positive ap; have R:0<r := div_pos (radius_positive α) bp
  have H:Q^2<3 := admissible_chart α
  have q:∀n,0<K n/r := fun n=>div_pos (kp n) R
  have Z:Tendsto (fun n=>K n/r) atTop (𝓝 0) := by simpa only [zero_div] using kz.div_const r
  have d:=mixed_weak (sq_pos_of_pos P) H (unit_positive P R).ne' (forceSource u) (forceSource v)
    q Z (φ:=fun _=>1) aestronglyMeasurable_const continuousAt_const (C:=1) zero_le_one (fun _=>by simp)
  simp only [one_mul] at d
  have g:=d.const_mul (r*T)
  have a:r*T*(Real.pi*covariance (Q^2) ν (forceSource u) (forceSource v))=
      Real.pi*hessianValue β α u v := by
    rw [←physical_hessian bp α u v,←full_hessian P R H]
    change (r*T)*(Real.pi*covariance (Q^2) ν _ _)=Real.pi*(r*T*covariance (Q^2) ν _ _); ring
  rw [a] at g; apply g.congr; intro n
  exact (dimensional_static P R H (kp n).ne' u v).2.symm

theorem positive_charge_convex : StrictMonoOn charge2 (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
    ((continuous_iff_continuousAt.mpr (fun x=>(charge_third x).continuousAt)).continuousOn)
  intro x hx
  rw [(charge_third x).deriv]; exact (charge_signs x).2.2.1.mpr (interior_subset hx)

theorem electric_static_gap {β α α' : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<α')
    {K : ℕ → ℝ} (kp : ∀n,0<K n) (kz : Tendsto K atTop (𝓝 0)) :
    ∀ᶠ n in atTop,staticReading (forceSpectrum β α (K n)) electricSource electricSource<
      staticReading (forceSpectrum β α' (K n)) electricSource electricSource := by
  have E:=static_longwave bp ap electricSource electricSource kp kz
  have F:=static_longwave bp (ap.trans lt) electricSource electricSource kp kz
  apply E.eventually_lt F
  have z:=positive_charge_convex ap (ap.trans lt) lt
  simp only [hessianValue,electricSource,mul_zero,zero_mul,zero_add,one_mul,mul_one]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right z (sq_pos_of_pos bp)) Real.pi_pos

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
