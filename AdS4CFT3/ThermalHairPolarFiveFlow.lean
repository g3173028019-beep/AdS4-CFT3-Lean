import AdS4CFT3.ThermalHairPolarHamiltonianReduction
import AdS4CFT3.ThermalHairPolarReducedWave

/-!
# Closed radial first-order system and the retained even constraint

The five unknowns are (H,J,C,v,P_v), P_v=r²S v′. No division by
z or by a spectral combination is used at any exterior point. The
off-diagonal Einstein equation is still an algebraic relation; it
must not be counted as a sixth freely specifiable radial datum.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

abbrev Five := Fin 5→ℂ

def packFive (H J c v P : ℂ) : Five := ![H,J,c,v,P]

def scalarSlope (s r : ℝ) (w : Five) := w 4/((r:ℂ)^2*(s:ℂ))
def compactSlope (d s dp r lam γ p vp Z : ℝ) (z : ℂ) (w : Five) :=
  hamiltonianSource d s dp r lam γ p vp z (w 0) (w 1) (w 2) (w 3) (scalarSlope s r w)/(Z:ℂ)

def flow (d s dp r lam γ p vp vpp Z mix : ℝ) (z : ℂ) (w : Five) : Five :=
  let c':=compactSlope d s dp r lam γ p vp Z z w
  packFive
    ((z*w 1+2*(s:ℂ)*c'+4*(γ:ℂ)*(s:ℂ)*(p:ℂ)*w 3-(Z:ℂ)*w 0)/(s:ℂ))
    ((z*(w 0+2*w 2)-(Z:ℂ)*w 1)/(s:ℂ))
    c' (scalarSlope s r w)
    ((z^2*(r:ℂ)^2/(s:ℂ)+(d:ℂ)*((lam:ℂ)+(r:ℂ)^2*(vpp:ℂ))+4*(γ:ℂ)*(r:ℂ)^2*(s:ℂ)*(p:ℂ)^2)*w 3-
      (mix:ℂ)*w 0)

def stateOn (S : ℝ→ℝ) (H J C v : ℝ→ℂ) (r : ℝ) :=
  packFive (H r) (J r) (C r) (v r) (polarMomentum S v r)

lemma momentum_slopes {R γ : ℝ} {D S P : ℝ→ℝ} {H J C v : ℝ→ℂ} {z : ℂ}
    (M : MomentumConstraints R γ D S P z H J C v) {r : ℝ} (e : R<r)
    (dn : D r≠0) (sn : S r≠0) (ds : DifferentiableAt ℝ D r) (ss : DifferentiableAt ℝ S r)
    (dh : DifferentiableAt ℝ H r) (dj : DifferentiableAt ℝ J r) :
    deriv H r=(z*J r+2*(S r:ℂ)*deriv C r+4*(γ:ℂ)*(S r:ℂ)*(P r:ℂ)*v r-
      (qOrbitSlope D S r:ℂ)*H r)/(S r:ℂ) ∧
    deriv J r=(z*(H r+2*C r)-(qOrbitSlope D S r:ℂ)*J r)/(S r:ℂ) := by
  have a:=(density_amplitude_jet ds.hasDerivAt ss.hasDerivAt dh.hasDerivAt).unique (M.radial r e)
  have b:=(density_amplitude_jet ds.hasDerivAt ss.hasDerivAt dj.hasDerivAt).unique (M.time r e)
  unfold densitySlope at a b
  unfold qOrbitSlope;push_cast
  constructor
  · linear_combination (norm:=field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr sn] <;> ring)
      a/((D r:ℂ)*(S r:ℂ))
  · linear_combination (norm:=field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr sn] <;> ring)
      b/((D r:ℂ)*(S r:ℂ))

def flowOn (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  flow (D r) (S r) (deriv D r) r lam γ (deriv φ r) (qPotentialD g (φ r)) (profileMass g (φ r))
    (qOrbitSlope D S r) (scalarMetricCoupling D S (deriv φ) (qPotentialD g (φ r)) r) z

structure SliceEquations (g γ R lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (H J C v : ℝ→ℂ) : Prop where
  smoothH : ∀ r,R<r → DifferentiableAt ℝ H r
  smoothJ : ∀ r,R<r → DifferentiableAt ℝ J r
  smoothC : ∀ r,R<r → DifferentiableAt ℝ C r
  secondC : ∀ r,R<r → DifferentiableAt ℝ (deriv C) r
  smoothV : ∀ r,R<r → DifferentiableAt ℝ v r
  smoothP : ∀ r,R<r → DifferentiableAt ℝ (polarMomentum S v) r
  momentum : MomentumConstraints R γ D S (deriv φ) z H J C v
  scalar : ∀ r,R<r → reducedKG D S (deriv φ) H v z γ lam (qPotentialD g (φ r)) (profileMass g (φ r)) r=0
  angular : ∀ r,R<r → reducedAngular D S (deriv φ) H C v z γ lam (qPotentialD g (φ r)) r=0
  diagonal : ∀ r,R<r → diagConstraint (D r) (S r) (deriv D r) r lam γ (deriv φ r) z
    (H r) (J r) (C r) (deriv C r) (deriv (deriv C) r) (deriv v r)=0
  mixed : ∀ r,R<r → offDiagonalConstraint (D r) (S r) (deriv D r) (deriv S r) r lam γ (deriv φ r)
    z (H r) (J r) (C r) (deriv C r) (v r)=0

def retained (d s dp sp r lam γ p vp Z : ℝ) (z : ℂ) (w : Five) :=
  offDiagonalConstraint d s dp sp r lam γ p z (w 0) (w 1) (w 2) (compactSlope d s dp r lam γ p vp Z z w) (w 3)

set_option maxHeartbeats 450000 in
theorem actual_five_flow {g γ R lam : ℝ} {D S φ : ℝ→ℝ} {z : ℂ} {H J C v : ℝ→ℂ}
    (A : QPolarBackData g γ R D S φ) (M : SliceEquations g γ R lam D S φ z H J C v)
    {r : ℝ} (e : R<r) (Z : 0<qOrbitSlope D S r) :
    HasDerivAt (stateOn S H J C v) (flowOn g γ lam D S φ z r (stateOn S H J C v r)) r ∧
    retained (D r) (S r) (deriv D r) (deriv S r) r lam γ (deriv φ r) (qPotentialD g (φ r))
       (qOrbitSlope D S r) z (stateOn S H J C v r)=0 := by
  let w:=stateOn S H J C v r
  have sn:=Complex.ofReal_ne_zero.mpr (A.speed r e).ne'
  have rn:=Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'
  have dv:scalarSlope (S r) r w=deriv v r:=by
    change ((r:ℂ)^2*(S r:ℂ)*deriv v r)/((r:ℂ)^2*(S r:ℂ))=_
    field_simp [sn,rn]
  have cs:= (actual_hamiltonian_elimination A e Z (M.secondC r e) (M.angular r e)).mp (M.diagonal r e)
  let cp:=compactSlope (D r) (S r) (deriv D r) r lam γ (deriv φ r) (qPotentialD g (φ r)) (qOrbitSlope D S r) z w
  have dc:cp=deriv C r:=by
    change hamiltonianSource (D r) (S r) (deriv D r) r lam γ (deriv φ r) (qPotentialD g (φ r))
      z (H r) (J r) (C r) (v r) (scalarSlope (S r) r w)/(qOrbitSlope D S r:ℂ)=deriv C r
    rw [dv];exact cs.symm
  obtain ⟨dh,dj⟩:=momentum_slopes M.momentum e (A.lapse r e).ne' (A.speed r e).ne' (A.lapseSmooth r e) (A.speedSmooth r e)
    (M.smoothH r e) (M.smoothJ r e)
  constructor
  · apply hasDerivAt_pi.mpr
    intro i;fin_cases i
    · apply (M.smoothH r e).hasDerivAt.congr_deriv
      change deriv H r=(z*J r+2*(S r:ℂ)*cp+4*(γ:ℂ)*(S r:ℂ)*((deriv φ r:ℝ):ℂ)*v r-_)/(S r:ℂ)
      rw [dc];exact dh
    · exact (M.smoothJ r e).hasDerivAt.congr_deriv dj
    · exact (M.smoothC r e).hasDerivAt.congr_deriv dc.symm
    · exact (M.smoothV r e).hasDerivAt.congr_deriv dv.symm
    · apply (M.smoothP r e).hasDerivAt.congr_deriv
      have u:=M.scalar r e
      unfold reducedKG probeKG at u
      dsimp [flowOn,flow,stateOn,packFive];push_cast at u ⊢;linear_combination u
  · change offDiagonalConstraint _ _ _ _ _ _ _ _ _ _ _ _ cp _=0
    rw [dc];exact M.mixed r e

#print axioms actual_five_flow
end AdS4CFT3.Scalar.Thermal.Polar
