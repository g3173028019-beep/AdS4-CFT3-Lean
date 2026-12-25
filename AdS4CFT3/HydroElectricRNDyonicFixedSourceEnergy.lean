import AdS4CFT3.HydroElectricRNDyonicInfallToRobin
import AdS4CFT3.HydroElectricRNDyonicBrownYorkNormalization
import AdS4CFT3.HydroElectricRNDyonicLaboratoryChart
/-!
# Energy measured with both rotated electromagnetic sources held fixed

This identifies the meromorphic function, not merely a common zero of
an unspecified numerator and denominator. The two polar readouts use
the EJL source dictionary; the transverse photon uses the *opposite*
axial potentials. Brown–York energy may be rescaled and contact-shifted.
The physical Fourier chart is (k²,s=−iω), at horizon radius one.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
open Longitudinal Longitudinal.Collision Longitudinal.Orientation Longitudinal.MagneticCrossing
open PolarDuality.FiniteK

def parameter (k w:ℂ):Param:=((12/5:ℂ)*(k+C),w-C/2)
def Fourier:Param→Param:=fun p=>(K p,S p)
def inverseFourier:Param→Param:=fun p=>parameter p.1 p.2
def star:Param:=(-C,C/2)
theorem units_of_chart (p:Param):inverseFourier (Fourier p)=p:=by
  apply Prod.ext <;> dsimp [inverseFourier,Fourier,parameter,K,S] <;> ring
theorem chart_of_units (p:Param):Fourier (inverseFourier p)=p:=by
  apply Prod.ext <;> dsimp [inverseFourier,Fourier,parameter,K,S] <;> ring
theorem star_exact:Fourier 0=star ∧ inverseFourier star=0:=by
  constructor <;> apply Prod.ext <;> dsimp [Fourier,star,K,S,inverseFourier,parameter] <;> ring

theorem fourier_normal {f:Param→Param} (g:Normal f 0):
    Nonempty (Normal (f ∘ inverseFourier) star):=by
  have Fa:AnalyticAt ℂ Fourier 0:=ka.prod sa
  have Ia:AnalyticAt ℂ inverseFourier star:=
    (analyticAt_const.fun_mul (analyticAt_fst.fun_add analyticAt_const)).prod (analyticAt_snd.fun_sub analyticAt_const)
  have a:AnalyticAt ℂ f (inverseFourier star):=star_exact.2 ▸ g.analytic
  have b:AnalyticAt ℂ Fourier (g.inverse 0):=by rw [g.base];exact Fa
  have into:Tendsto inverseFourier (𝓝 star) (𝓝 0):=by
    simpa only [star_exact.2] using Ia.continuousAt.tendsto
  refine ⟨⟨Fourier ∘ g.inverse,?_,?_,a.comp Ia,b.comp g.inverseAnalytic,?_,?_⟩⟩
  · change f (inverseFourier star)=_;rw [star_exact.2,g.central]
  · change Fourier (g.inverse 0)=_;rw [g.base,star_exact.1]
  · filter_upwards [into.eventually g.leftInv] with p hp
    change Fourier (g.inverse (f (inverseFourier p)))=p;rw [hp,chart_of_units]
  · filter_upwards [g.rightInv] with p hp
    change f (inverseFourier (Fourier (g.inverse p)))=p;rw [units_of_chart,hp]

def detector (γ c s:ℝ):Param→Param:=(chart γ).dyonic ((c:ℂ)^2) ((s:ℂ)^2)
def measured (γ c s:ℝ):Param→Param:=detector γ c s ∘ inverseFourier

theorem canonical_lab {p:Param} {γ:ℝ} {ν α β contact ρ:ℂ}
    (k:K p≠0) (n:ν≠0) (rho:ρ*ν=3/5)
    (charge:α*contact= -(α*β)*ρ/(2*K p))
    (em:α*β= -(γ:ℂ)*S p) (c s:ℝ):
    let x:=(chart γ).x p
    let d:=src x
    let N:=num x (3/5) (K p) ν C
    let units:=Ward.energyUnits α β contact
    rotated (calibrated N d units) (reduced N (minor x (3/5) (K p)) units)
      d (U p) c s=detector γ c s p:=by
  dsimp only
  rw [Ward.canonical_energy k n rho charge,em]
  apply Prod.ext <;> dsimp [detector,Chart.dyonic,Chart.base,Ward.divisors,chart] <;> ring

theorem physical_readout {p:Param} {γ:ℝ} {ν α β contact ρ:ℂ}
    (k:K p≠0) (n:ν≠0) (rho:ρ*ν=3/5)
    (charge:α*contact= -(α*β)*ρ/(2*K p))
    (em:α*β= -(γ:ℂ)*S p) (c s:ℝ)
    (unsourced:src ((chart γ).x p)≠0) (boundary:(detector γ c s p).2≠0):
    let d:=src ((chart γ).x p)
    let R:=calibrated (num ((chart γ).x p) (3/5) (K p) ν C) d (Ward.energyUnits α β contact)
    R.energyMetric/d-(s:ℂ)^2*(R.energyElectric/d)*U p*(R.densityMetric/d)/
        den (R.densityElectric/d) (U p) c s=
      (detector γ c s p).1/(detector γ c s p).2:=by
  have eq:=canonical_lab k n rho charge em c s
  have schur:=physical_schur (x:=(chart γ).x p) (a:=3/5) (C:=C) (U:=U p)
    (c:=(c:ℂ)) (s:=(s:ℂ)) (Ward.energyUnits α β contact) k n unsourced
  dsimp only at schur eq ⊢;rw [eq] at schur;exact schur boundary

/-- The Green function is inferred on ordinary nonsingular source
rows, not by evaluating the formally total division at the origin.
In Fourier units the two genuine divisors have independent differentials
for *every angle* on one charge circle, not for generic dyonic charge. -/
theorem physical_crossing {γ:ℝ} (h:0<γ) {c s:ℝ} (unit:c^2+s^2=1):
    Nonempty (Normal (measured γ c s) star):=by
  obtain ⟨g⟩:=all_charge_angles γ c s h unit
  exact fourier_normal g

theorem measured_no_completion {γ c s:ℝ} (h:0<γ) (unit:c^2+s^2=1) {v:Param→ℂ}
    (e:∀ᶠq in 𝓝 star,(measured γ c s q).2≠0 →
      v q=(measured γ c s q).1/(measured γ c s q).2):
    ¬ContinuousAt v star:=by
  obtain ⟨g⟩:=physical_crossing h unit
  exact no_completion g e

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
