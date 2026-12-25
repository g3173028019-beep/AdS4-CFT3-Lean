import AdS4CFT3.HydroDensityMassieuHessian

/-!
# The entire thermodynamic Hessian from energy/charge spectral measurements

Set the actual electric unit ν=Q²/μ with μ=2Qr and apply the factor −2
between the conjugate energy source and the boundary metric source.
The common calibration rT then converts the *whole* contact-subtracted
retarded static bilinear form into the grand-canonical Hessian. No
individual entry is fitted to determine the other entries. Two diagonal
spectral measurements suffice for a signed mixed detector by polarization.
-/
noncomputable section
set_option maxHeartbeats 600000
open Real Complex Filter MeasureTheory Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral
open Mixed RN Charge

namespace Grand

def electricUnit (Q r : ℝ) := Q^2 / Thermo.chemical Q r
def forceSource (u : Source) : Source := (-2*u.1,u.2)

def hessian (Q r : ℝ) (u v : Source) : ℝ :=
  (-onAlpha energy Q r)*u.1*v.1 +
  onBeta energy Q r*(u.1*v.2+u.2*v.1) +
  onBeta RN.numberDensity Q r*u.2*v.2

theorem unit_eq {Q r : ℝ} (qp : 0<Q) (rp : 0<r) :
    electricUnit Q r=Q/(2*r) := by
  unfold electricUnit Thermo.chemical; field_simp [qp.ne',rp.ne']

theorem unit_positive {Q r : ℝ} (qp : 0<Q) (rp : 0<r) : 0<electricUnit Q r := by
  rw [unit_eq qp rp]; positivity

/-- Coordinate conversion of the static bilinear form. Keeping it
separate from the thermodynamic calculation makes the −2 sign in the
mixed component and the square factor in the energy component auditable. -/
theorem expansion (a ν : ℝ) (u v : Source) :
    covariance a ν (forceSource u) (forceSource v) =
      4*(2*RN.soundWeight a*(acousticSlope a ν)^2)*u.1*v.1 +
      4*RN.soundWeight a*acousticSlope a ν*(u.1*v.2+u.2*v.1) +
      (2*RN.soundWeight a+heatWeight a)*u.2*v.2 := by
  unfold covariance acousticCharge acousticSlope forceSource
  dsimp only; ring

/-- The normalized Einstein–Maxwell response reproduces all three
independently differentiated grand-canonical fluctuation entries,
including their relative sign and absolute scale. -/
theorem full_hessian {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (u v : Source) :
    r*RN.horizonTemp Q r*covariance (Q^2) (electricUnit Q r) (forceSource u) (forceSource v) =
      hessian Q r u v := by
  obtain ⟨ee,_⟩ := fixed_alpha_fluctuations rp hot
  obtain ⟨en,n⟩ := fixed_beta_fluctuations rp hot
  unfold hessian
  rw [ee,en,n,expansion,split_suscept (sq_pos_of_pos qp),unit_eq qp rp]
  unfold RN.pressure RN.numberDensity RN.soundWeight acousticSlope
  field_simp [qp.ne',rp.ne',show 1+Q^2≠0 by positivity]; ring

theorem force_source_nonzero {u : Source} (un : u≠0) : forceSource u≠0 := by
  intro z
  have m := congrArg Prod.fst z
  have n := congrArg Prod.snd z
  change -2*u.1=0 at m
  change u.2=0 at n
  exact un (Prod.ext (by change u.1=0; linarith) n)

/-- The strict convexity form for the grand potential is obtained
without a general assumption that its Hessian is positive definite. -/
theorem hessian_strict {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (u : Source) (un : u≠0) : 0<hessian Q r u u := by
  rw [←full_hessian qp rp hot]
  exact mul_pos (mul_pos rp (temperature_positive rp hot))
    (positive_definite (sq_pos_of_pos qp) hot (unit_positive qp rp).ne' _ (force_source_nonzero un))

theorem hessian_polarization (Q r : ℝ) (u v : Source) :
    (hessian Q r (u+v) (u+v) - hessian Q r (u-v) (u-v))/4 = hessian Q r u v := by
  unfold hessian
  dsimp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

/-- Determinant per unit physical volume in the same gravitational
units as the equation of state. It vanishes near extremality with the
thermal powers explicitly visible, not as an assumption of convexity. -/
theorem hessian_determinant {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) :
    hessian Q r metric metric*hessian Q r electricSource electricSource -
      (hessian Q r metric electricSource)^2 =
      2*r^4*(RN.horizonTemp Q r)^2*(3-Q^2)^2/(3+Q^2) := by
  obtain ⟨ee,_⟩ := fixed_alpha_fluctuations rp hot
  obtain ⟨en,n⟩ := fixed_beta_fluctuations rp hot
  unfold hessian
  rw [ee,en,n]
  simp only [metric,electricSource,mul_zero,mul_one,add_zero,zero_add]
  unfold RN.pressure RN.numberDensity RN.isoSuscept
  field_simp [show 3+Q^2≠0 by positivity]; ring

end Grand

/-- Actual spectral assumptions for one diagonal experiment. The
dispersion and positivity arguments must be supplied for that physical
global channel, not for an arbitrarily totalized radial germ. -/
structure MixedExperiment {a : ℝ} (ap : 0<a) (hot : a<3) (ν β Ω : ℝ)
    (v : Source) (q : ℕ → ℝ) where
  retarded : ℝ → ℝ → ℂ
  forward : ℝ → ℝ → ℝ
  reverse : ℝ → ℝ → ℝ
  germ_eq : sameResponse retarded (measuredResponse ap hot ν v v)
  kms : thermalMeasurement retarded β forward reverse
  positive : ∀ n ω, 0≤forward (q n) ω
  dispersion : StaticDispersion β retarded forward reverse q
  local_integrable : ∀ n, IntegrableOn (forward (q n)) (band Ω)

namespace MixedExperiment
variable {a : ℝ} {ap : 0<a} {hot : a<3} {ν β Ω c : ℝ} {v : Source} {q : ℕ → ℝ}
variable (E : MixedExperiment ap hot ν β Ω v q)

def reading (n : ℕ) : ℝ := irWeight Ω E.forward (q n)/(2*π)

theorem calibrated (nn : ν≠0) (hb : 0<β) (Ωp : 0<Ω) (cp : 0<c) (cs : c^2=1/2)
    (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => β*E.reading n) atTop (𝓝 (covariance a ν v v)) := by
  have t := band_covariance ap hot hb nn v Ωp cp cs E.germ_eq E.kms qp qz E.positive
    E.dispersion E.local_integrable
  have out := t.const_mul β
  rwa [show β*(covariance a ν v v/β)=covariance a ν v v by field_simp [hb.ne']] at out

end MixedExperiment

/-- Signed energy/charge Hessian obtained using two physically allowed
nonnegative detector intensities. We do *not* require positivity of their
difference. The bulk temperature unit β and the physical horizon
temperature T are kept separate until the measured susceptibility has
been extracted. -/
theorem detector_hessian {Q r β c Ω : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (hb : 0<β) (Ωp : 0<Ω) (cp : 0<c) (cs : c^2=1/2) (u v : Source) {q : ℕ → ℝ}
    (qpos : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0))
    (P : MixedExperiment (sq_pos_of_pos qp) hot (Grand.electricUnit Q r) β Ω
      (Grand.forceSource (u+v)) q)
    (M : MixedExperiment (sq_pos_of_pos qp) hot (Grand.electricUnit Q r) β Ω
      (Grand.forceSource (u-v)) q) :
    Tendsto (fun n => r*RN.horizonTemp Q r*β*(P.reading n-M.reading n)/4)
      atTop (𝓝 (Grand.hessian Q r u v)) := by
  have nn := (Grand.unit_positive qp rp).ne'
  have b := (P.calibrated nn hb Ωp cp cs qpos qz).const_mul (r*RN.horizonTemp Q r)
  have m := (M.calibrated nn hb Ωp cp cs qpos qz).const_mul (r*RN.horizonTemp Q r)
  rw [Grand.full_hessian qp rp hot] at b m
  have full := (b.sub m).div_const 4
  rw [Grand.hessian_polarization] at full
  exact full.congr (fun n => by ring)

end AdS4CFT3.Planar.Hydro.Spectral
