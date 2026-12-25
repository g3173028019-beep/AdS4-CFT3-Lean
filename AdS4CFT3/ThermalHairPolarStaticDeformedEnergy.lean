import AdS4CFT3.ThermalHairPolarStaticEnergyCriterion

/-!
# An actual radial variational exclusion theorem for coupled static waves

The endpoint limits alone and positivity of the deformed canonical
quadratic form give a rigorous no-static-mode criterion. Its kinetic
terms, off-diagonal mixing and both shifted potentials are explicit.
This is an energy criterion for the actual regular static system,
not an assertion about the sign of those functions on the complete
finite-hair solution family, or about nonstatic modes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology ComplexConjugate

def fluxCurve (q : ℝ→Canonical) (a b : ℝ→ℝ) (r : ℝ):=shiftedFlux (a r) (b r) (q r)

theorem exact_energy_derivative {r A K L B C D : ℝ} {q : ℝ→Canonical} {a b : ℝ→ℝ} {a' b' : ℝ}
    (J : CanonicalJets r q (canonicalRealVelocity A K L B C D (q r)))
    (ja : HasDerivAt a a' r) (jb : HasDerivAt b b' r) :
    HasDerivAt (fluxCurve q a b)
      (energyDensity K L (shiftedGravity A K B (a r) a') C (shiftedScalar L D (b r) b')
         (shiftedMomentum (a r) (b r) (q r))) r:=by
  let v:=canonicalRealVelocity A K L B C D (q r)
  have F:HasDerivAt (fun t=>energyFlux (q t)) (conj v.x*(q r).P+conj (q r).x*v.P+
      conj v.y*(q r).Q+conj (q r).y*v.Q).re r:=by
    have H:=((J.x.star.fun_mul J.P).fun_add (J.y.star.fun_mul J.Q))
    have A:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r H
    convert A using 1
    · funext t;rfl
    · simp [v,Complex.reCLM_apply,Complex.add_re,mul_comm] <;> ring
  have g:=ja.fun_mul (normSq_jet J.x)
  have h:=jb.fun_mul (normSq_jet J.y)
  have jet:HasDerivAt (fluxCurve q a b) _ r:=(F.fun_add g).fun_add h
  apply jet.congr_deriv
  have e:=exact_local_shifted_energy A K L B C D (a r) (b r) a' b' (q r)
  dsimp only [v] at *
  simp only [Complex.add_re] at e ⊢
  linear_combination (norm:=ring) e

structure EnergyPath (R : ℝ) (A K L B C D a b : ℝ→ℝ) (q : ℝ→Canonical) : Prop where
  equations : ∀r>R,CanonicalJets r q (canonicalRealVelocity (A r) (K r) (L r) (B r) (C r) (D r) (q r))
  shift₁ : ∀r>R,DifferentiableAt ℝ a r
  shift₂ : ∀r>R,DifferentiableAt ℝ b r

def effectiveGravity (A K B a : ℝ→ℝ) (r : ℝ):=shiftedGravity (A r) (K r) (B r) (a r) (deriv a r)
def effectiveScalar (L D b : ℝ→ℝ) (r : ℝ):=shiftedScalar (L r) (D r) (b r) (deriv b r)

structure PositiveSector (R : ℝ) (A K L B C D a b : ℝ→ℝ) : Prop where
  kinetic₁ : ∀r>R,0<K r
  kinetic₂ : ∀r>R,0<L r
  potential₁ : ∀r>R,0<effectiveGravity A K B a r
  determinant : ∀r>R,(C r)^2/effectiveGravity A K B a r<effectiveScalar L D b r

theorem energy_monotone {R : ℝ} {A K L B C D a b : ℝ→ℝ} {q : ℝ→Canonical}
    (H : EnergyPath R A K L B C D a b q) (P : PositiveSector R A K L B C D a b) :
    MonotoneOn (fluxCurve q a b) (Ioi R):=by
  have j(r : ℝ)(hr : R<r) :=exact_energy_derivative (H.equations r hr)
    (H.shift₁ r hr).hasDerivAt (H.shift₂ r hr).hasDerivAt
  apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
  · exact fun r h=>(j r h).continuousAt.continuousWithinAt
  · intro r h;rw [interior_Ioi] at h;exact (j r h).differentiableAt.differentiableWithinAt
  · intro r h;rw [interior_Ioi] at h
    rw [(j r h).deriv]
    exact energy_nonnegative (P.kinetic₁ r h).le (P.kinetic₂ r h).le (P.potential₁ r h)
      (P.determinant r h).le _

theorem equal_boundary_flux_excludes_static {R : ℝ} {A K L B C D a b : ℝ→ℝ} {q : ℝ→Canonical}
    (H : EnergyPath R A K L B C D a b q) (P : PositiveSector R A K L B C D a b) {c : ℝ}
    (tip : Tendsto (fluxCurve q a b) (𝓝[>]R) (𝓝 c)) (uv : Tendsto (fluxCurve q a b) atTop (𝓝 c)) :
    ∀r>R,(q r).x=0 ∧ (q r).y=0 ∧ (q r).P=0 ∧ (q r).Q=0:=by
  have mono:=energy_monotone H P
  have const(r : ℝ)(hr : R<r):fluxCurve q a b r=c:=by
    apply le_antisymm
    · exact ge_of_tendsto uv ((eventually_ge_atTop r).mono (fun t h=>mono hr (hr.trans_le h) h))
    · have near : ∀ᶠ t in 𝓝[>]R,t∈Ioo R r:=Ioo_mem_nhdsGT hr
      exact le_of_tendsto tip (near.mono (fun t h=>mono h.1 hr h.2.le))
  intro r hr
  have zero:HasDerivAt (fluxCurve q a b) 0 r:=(hasDerivAt_const r c).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hr] with t ht using const t ht)
  have j:=exact_energy_derivative (H.equations r hr) (H.shift₁ r hr).hasDerivAt (H.shift₂ r hr).hasDerivAt
  have J:=energy_zero_faithful (P.kinetic₁ r hr) (P.kinetic₂ r hr) (P.potential₁ r hr) (P.determinant r hr) (j.unique zero)
  dsimp [shiftedMomentum] at J
  simpa [J.1,J.2.1] using J

#print axioms exact_energy_derivative
#print axioms equal_boundary_flux_excludes_static
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
