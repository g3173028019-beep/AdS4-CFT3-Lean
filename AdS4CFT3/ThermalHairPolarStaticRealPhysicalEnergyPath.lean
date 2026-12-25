import AdS4CFT3.ThermalHairPolarStaticCanonicalJet
import AdS4CFT3.ThermalHairPolarStaticPhysicalDeformation
import AdS4CFT3.ThermalHairPolarStaticDeformedEnergy

/-!
# Physical real-background canonical energy path and S-deformation

This is the differential, real-background realization of the canonical
static transformation. The specified real functions are the actual
background Einstein–KG profiles. Differentiation of both chosen
momentum shifts uses their actual background rows. The positive energy
criterion therefore reduces to explicit inequalities on two physical
deformed potentials and their off-diagonal mixing.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Complex Set Filter
open scoped Topology ComplexConjugate

structure RealGeometry (r : ℝ) (d s Z p b M : ℝ→ℝ) (γ : ℝ) : Prop where
  lapse : HasDerivAt d (d r*γ*r*(p r)^2) r
  speed : HasDerivAt s (Z r-γ*r*(p r)^2*s r) r
  redshift : HasDerivAt Z (2*(d r+s r)/r^2-2*γ*(p r)^2*s r) r
  profile : HasDerivAt p (d r*b r/s r-2*p r/r-Z r*p r/s r+γ*r*(p r)^3) r
  force : HasDerivAt b (M r*p r) r

def lift (u : ℝ→ℝ) (r : ℝ):ℂ:=u r

theorem RealGeometry.complex {r : ℝ} {d s Z p b M : ℝ→ℝ} {γ : ℝ} (G : RealGeometry r d s Z p b M γ):
    Geometry r (lift d) (lift s) (lift Z) (lift p) (lift b) (lift M) γ:=by
  constructor
  · unfold lift lapseJ;exact_mod_cast G.lapse.ofReal_comp
  · unfold lift speedJ;exact_mod_cast G.speed.ofReal_comp
  · unfold lift redshiftJ;exact_mod_cast G.redshift.ofReal_comp
  · unfold lift profileJ;exact_mod_cast G.profile.ofReal_comp
  · unfold lift;exact_mod_cast G.force.ofReal_comp

theorem real_canonical_exact (r d s Z p b M γ lam : ℝ) (q : Canonical) :
    canonicalVelocity r d s Z p b M γ lam q=canonicalRealVelocity
      (driftR r d s Z p γ lam) (metricKinetic r s) (scalarKinetic r s γ)
      (gravR r d s Z p b γ lam) (mixingR r d Z p b γ) (matterR r d s p M γ lam) q:=by
  dsimp [canonicalVelocity,canonicalRealVelocity,driftR,metricKinetic,scalarKinetic,gravR,mixingR,matterR,
    metricDrift,gravityPotential,mixingPotential,scalarPotential]
  push_cast
  congr 1 <;> ring

theorem true_grav_shift_jet {r : ℝ} {d s Z p b M : ℝ→ℝ} {γ : ℝ}
    (G : RealGeometry r d s Z p b M γ) (zn : Z r≠0) (lam : ℝ):
    HasDerivAt (fun t=>gravShift (d t) (s t) (Z t) lam) (gravShiftJet r (d r) (s r) (Z r) (p r) γ lam) r:=by
  have J:=((G.lapse.fun_mul G.speed).fun_div G.redshift zn).const_mul (-(lam+2)/2)
  convert J using 1
  · funext t;dsimp [gravShift];ring
  · dsimp [gravShiftJet];field_simp [zn] <;> ring

theorem true_bf_shift_jet {r : ℝ} {d s Z p b M : ℝ→ℝ} {γ : ℝ}
    (G : RealGeometry r d s Z p b M γ):
    HasDerivAt (fun t=>bfShift t (s t) γ) (bfShiftJet r (s r) (Z r) (p r) γ) r:=by
  have J:=(((hasDerivAt_id' r).fun_mul G.speed).const_mul (3*γ))
  convert J using 1
  · funext t;dsimp [bfShift];ring
  · dsimp [bfShiftJet];ring

structure RealExterior (R : ℝ) (d s Z p b M : ℝ→ℝ) (γ : ℝ) : Prop where
  radius : 0<R
  speed : ∀r>R,0<s r
  redshift : ∀r>R,0<Z r
  coupling : 0<γ
  geometry : ∀r>R,RealGeometry r d s Z p b M γ

theorem actual_physical_energy_path {R : ℝ} {d s Z p b M : ℝ→ℝ} {γ lam : ℝ}
    (H : RealExterior R d s Z p b M γ) {u : ℝ→State}
    (U : Solution R (lift d) (lift s) (lift Z) (lift p) (lift b) (lift M) γ lam u) :
    EnergyPath R (fun r=>driftR r (d r) (s r) (Z r) (p r) γ lam) (fun r=>metricKinetic r (s r))
      (fun r=>scalarKinetic r (s r) γ) (fun r=>gravR r (d r) (s r) (Z r) (p r) (b r) γ lam)
      (fun r=>mixingR r (d r) (Z r) (p r) (b r) γ) (fun r=>matterR r (d r) (s r) (p r) (M r) γ lam)
      (fun r=>gravShift (d r) (s r) (Z r) lam) (fun r=>bfShift r (s r) γ)
      (canonicalCurve (lift d) (lift s) (lift Z) (lift p) (lift b) γ lam u) :=by
  refine ⟨?_,fun r h=>(true_grav_shift_jet (H.geometry r h) (H.redshift r h).ne' lam).differentiableAt,
    fun r h=>(true_bf_shift_jet (H.geometry r h)).differentiableAt⟩
  intro r hr
  have j:=canonical_actual_jet (H.geometry r hr).complex
    (ofReal_ne_zero.mpr (H.radius.trans hr).ne') (ofReal_ne_zero.mpr (H.speed r hr).ne')
    (ofReal_ne_zero.mpr (H.redshift r hr).ne') (ofReal_ne_zero.mpr H.coupling.ne') (U r hr)
  dsimp only [lift] at j
  rw [real_canonical_exact] at j;exact j

theorem real_physical_positive_sector {R : ℝ} {d s Z p b M : ℝ→ℝ} {γ lam : ℝ}
    (H : RealExterior R d s Z p b M γ)
    (G : ∀r>R,0<gravDeformed r (d r) (s r) (Z r) (p r) (b r) γ lam)
    (mix : ∀r>R,(mixingR r (d r) (Z r) (p r) (b r) γ)^2/gravDeformed r (d r) (s r) (Z r) (p r) (b r) γ lam<
      scalarDeformed r (d r) (s r) (Z r) (p r) (M r) γ lam) :
    PositiveSector R (fun r=>driftR r (d r) (s r) (Z r) (p r) γ lam) (fun r=>metricKinetic r (s r))
      (fun r=>scalarKinetic r (s r) γ) (fun r=>gravR r (d r) (s r) (Z r) (p r) (b r) γ lam)
      (fun r=>mixingR r (d r) (Z r) (p r) (b r) γ) (fun r=>matterR r (d r) (s r) (p r) (M r) γ lam)
      (fun r=>gravShift (d r) (s r) (Z r) lam) (fun r=>bfShift r (s r) γ):=by
  have e(r : ℝ)(hr : R<r):
      effectiveGravity (fun r=>driftR r (d r) (s r) (Z r) (p r) γ lam) (fun r=>metricKinetic r (s r))
        (fun r=>gravR r (d r) (s r) (Z r) (p r) (b r) γ lam) (fun r=>gravShift (d r) (s r) (Z r) lam) r
      =gravDeformed r (d r) (s r) (Z r) (p r) (b r) γ lam:=by
    unfold effectiveGravity;rw [(true_grav_shift_jet (H.geometry r hr) (H.redshift r hr).ne' lam).deriv]
    exact exact_gravity_deformation (H.radius.trans hr).ne' (H.speed r hr).ne' (H.redshift r hr).ne' _ _ _ _ _
  have f(r : ℝ)(hr : R<r):
      effectiveScalar (fun r=>scalarKinetic r (s r) γ) (fun r=>matterR r (d r) (s r) (p r) (M r) γ lam)
        (fun r=>bfShift r (s r) γ) r=scalarDeformed r (d r) (s r) (Z r) (p r) (M r) γ lam:=by
    unfold effectiveScalar;rw [(true_bf_shift_jet (H.geometry r hr)).deriv]
    exact exact_scalar_deformation (H.radius.trans hr).ne' (H.speed r hr).ne' H.coupling.ne' _ _ _ _ _
  refine ⟨?_,?_,fun r h=>(e r h).symm ▸ G r h,?_⟩
  · intro r h;have rp:=H.radius.trans h;have sp:=H.speed r h;unfold metricKinetic;positivity
  · intro r h;have rp:=H.radius.trans h;have sp:=H.speed r h;have gp:=H.coupling;unfold scalarKinetic;positivity
  · intro r hr;rw [e r hr,f r hr];exact mix r hr

#print axioms actual_physical_energy_path
#print axioms real_physical_positive_sector
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
