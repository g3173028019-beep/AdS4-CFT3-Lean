import AdS4CFT3.ThermalQuotientHairExteriorData
import AdS4CFT3.ThermalHairShearHyperbolicOrbit

/-!
# Actual longitudinal, finite-hair Klein–Gordon variation

In Regge–Wheeler gauge use δg_ab=A_ab Y, δg_ij=2r² C γ_ijY and
δφ=uY. Write T=tr(A)/2+2C. The linearized density current is determined
by δ(√g g⁻¹)=√g(Tg⁻¹−g⁻¹h g⁻¹). On the areal metric the scalar KG
equation becomes
  (r²S u′)′ − (z²r²/S + D(λ+r²V″)) u
  + r² S φ′ T′ − (r²S² φ′ A_rr/D)′ + z r² φ′ A_tr/D = 0.
Neither dropping all metric terms nor using the homogeneous scalar
Jacobi potential is justified at nonzero spatial eigenvalue.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

/-- Relative volume variation of diag(−DS,D/S,r²,r²L²) after
factoring out the common scalar harmonic. -/
def polarTrace (d s : ℝ) (Att Arr size : ℂ) :=
  (-(Att/((d:ℂ)*(s:ℂ)))+(s:ℂ)/(d:ℂ)*Arr)/2+2*size

def baseFlux (S Φp : ℝ→ℝ) (r : ℝ) := r^2*S r*Φp r
def inverseRadialSource (D S Φp : ℝ→ℝ) (Arr : ℝ→ℂ) (r : ℝ) :=
  (r:ℂ)^2*(S r:ℂ)^2/(D r:ℂ)*(Φp r:ℂ)*Arr r
def mixedTimeSource (D Φp : ℝ→ℝ) (Atr : ℝ→ℂ) (z : ℂ) (r : ℝ) :=
  z*(r:ℂ)^2/(D r:ℂ)*(Φp r:ℂ)*Atr r

def polarMomentum (S : ℝ→ℝ) (u : ℝ→ℂ) (r : ℝ) := (r:ℂ)^2*(S r:ℂ)*deriv u r

/-- Linearized radial density before exploiting the background KG
equation. The trace and the inverse-metric contributions have different
signs and are not interchangeable. -/
def variedRadial (D S Φp : ℝ→ℝ) (T Arr u : ℝ→ℂ) (r : ℝ) :=
  polarMomentum S u r+(baseFlux S Φp r:ℂ)*T r-inverseRadialSource D S Φp Arr r

def variedTime (D S Φp : ℝ→ℝ) (Atr u : ℝ→ℂ) (z : ℂ) (r : ℝ) :=
  -(r:ℂ)^2/(S r:ℂ)*z*u r+(r:ℂ)^2/(D r:ℂ)*(Φp r:ℂ)*Atr r

def profileMass (g φ : ℝ) := -(9/4)+3*g*φ^2

theorem actual_potential_mass (g φ : ℝ) : HasDerivAt (qPotentialD g) (profileMass g φ) φ := by
  change HasDerivAt (fun v : ℝ=>(-(9/4):ℝ)*v+g*v^3) (-(9/4)+3*g*φ^2) φ
  apply (((hasDerivAt_id' φ).const_mul (-(9/4):ℝ)).fun_add (((hasDerivAt_id' φ).pow 3).const_mul g)).congr_deriv
  ring

theorem linearized_time_density {d s : ℝ} (d0 : d≠0) (s0 : s≠0) (r p : ℝ)
    (Atr u z : ℂ) :
    (d:ℂ)*(r:ℂ)^2*((-((d:ℂ)*(s:ℂ))⁻¹)*z*u-
      (-((d:ℂ)*(s:ℂ))⁻¹)*Atr*((s:ℂ)/(d:ℂ))*(p:ℂ)) =
      -(r:ℂ)^2/(s:ℂ)*z*u+(r:ℂ)^2/(d:ℂ)*(p:ℂ)*Atr := by
  field_simp [Complex.ofReal_ne_zero.mpr d0,Complex.ofReal_ne_zero.mpr s0]; ring

theorem linearized_radial_density {d : ℝ} (d0 : d≠0) (s r p : ℝ)
    (Arr up T : ℂ) :
    (d:ℂ)*(r:ℂ)^2*((s:ℂ)/(d:ℂ)*up+
      (T*((s:ℂ)/(d:ℂ))-((s:ℂ)/(d:ℂ))*Arr*((s:ℂ)/(d:ℂ)))*(p:ℂ))=
    (r:ℂ)^2*(s:ℂ)*up+(r:ℂ)^2*(s:ℂ)*(p:ℂ)*T-(r:ℂ)^2*(s:ℂ)^2/(d:ℂ)*(p:ℂ)*Arr := by
  field_simp [Complex.ofReal_ne_zero.mpr d0]; ring

/-- The raw density-form first variation, including both the background
potential term and its metric volume variation. -/
def rawKG (D S Φp : ℝ→ℝ) (u Arr Atr T : ℝ→ℂ) (z : ℂ) (lam Vp Vpp r : ℝ) :=
  deriv (variedRadial D S Φp T Arr u) r+z*variedTime D S Φp Atr u z r-
    ((D r:ℂ)*(lam:ℂ))*u r-(D r:ℂ)*(r:ℂ)^2*((Vpp:ℂ)*u r+(Vp:ℂ)*T r)

def metricForcing (D S Φp : ℝ→ℝ) (Arr Atr T : ℝ→ℂ) (z : ℂ) (r : ℝ) :=
  (baseFlux S Φp r:ℂ)*deriv T r-deriv (inverseRadialSource D S Φp Arr) r+mixedTimeSource D Φp Atr z r

def probeKG (D S : ℝ→ℝ) (u : ℝ→ℂ) (z : ℂ) (lam Vpp r : ℝ) :=
  deriv (polarMomentum S u) r-
    (z^2*(r:ℂ)^2/(S r:ℂ)+(D r:ℂ)*((lam:ℂ)+(r:ℂ)^2*(Vpp:ℂ)))*u r

/-- Exact identity on a background satisfying its own radial flux
equation. No perturbation equation, gauge-invariant master, or
homogeneous gravitational constraint has been assumed in the proof. -/
theorem physical_coupled_KG {D S Φp : ℝ→ℝ} {u Arr Atr T : ℝ→ℂ} {r Vp : ℝ}
    (mom : DifferentiableAt ℝ (polarMomentum S u) r) (tr : DifferentiableAt ℝ T r)
    (inv : DifferentiableAt ℝ (inverseRadialSource D S Φp Arr) r)
    (back : HasDerivAt (baseFlux S Φp) (D r*r^2*Vp) r) (z : ℂ) (lam Vpp : ℝ) :
    rawKG D S Φp u Arr Atr T z lam Vp Vpp r=probeKG D S u z lam Vpp r+
      metricForcing D S Φp Arr Atr T z r := by
  have b:HasDerivAt (fun t : ℝ=>(baseFlux S Φp t:ℂ)) ((D r*r^2*Vp:ℝ):ℂ) r:=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r back
  have h:=(mom.hasDerivAt.fun_add (b.fun_mul tr.hasDerivAt)).fun_sub inv.hasDerivAt
  unfold rawKG variedRadial
  rw [h.deriv]
  unfold variedTime probeKG metricForcing mixedTimeSource
  push_cast; ring

theorem decoupling_on_constant_background {D S : ℝ→ℝ} (Arr Atr T : ℝ→ℂ) (z : ℂ) (r : ℝ) :
    metricForcing D S (fun _=>0) Arr Atr T z r=0 := by
  unfold metricForcing inverseRadialSource baseFlux mixedTimeSource
  simp

#print axioms physical_coupled_KG
end AdS4CFT3.Scalar.Thermal.Polar
