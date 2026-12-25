import AdS4CFT3.ThermalHairPolarBaseConstraint
import AdS4CFT3.ThermalHairPolarOrbitCurvature
import AdS4CFT3.ThermalHairPolarTraceRedundancy

/-!
# Remaining diagonal Einstein constraint in physical coordinates

The time–time over DS plus radial–radial over D/S combination annihilates
δK_o. The nonlinear background curvature terms then cancel, leaving
  λ D H/(2r²)−z²C/S−S C″+(S D′/D−2S/r)C′+zJ/r−2γSφ′u′=0.
Together with the off-diagonal equation and the already derived trace
identity, this accounts for every independent symmetric orbit slot.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open AxialGeometry Set Filter
open scoped Topology

def diagBaseRicci (d s dp sp r K L lam γ p : ℝ) (z H J Hp Jp C Cp Cpp up : ℂ) :=
  2*((K:ℂ)-(L:ℂ)+(lam:ℂ)/(2*(r:ℂ)^2))*H-
  2*((z^2*C-(s:ℂ)^2*(orbitAlpha d s dp sp:ℂ)*Cp)/((d:ℂ)*(s:ℂ))+
    (Cpp-(orbitBeta d s dp sp:ℂ)*Cp)*((s:ℂ)/(d:ℂ)))+
  2/(r:ℂ)*(gammaPertR d s dp sp z H J Hp Jp 0 0/((d:ℂ)*(s:ℂ))+
    (gammaPertR d s dp sp z H J Hp Jp 1 1-2*Cp)*((s:ℂ)/(d:ℂ)))-
  4*(γ:ℂ)*(p:ℂ)*up*((s:ℂ)/(d:ℂ))

def diagConstraint (d s dp r lam γ p : ℝ) (z H J C Cp Cpp up : ℂ) :=
  (lam:ℂ)*(d:ℂ)*H/(2*(r:ℂ)^2)-z^2*C/(s:ℂ)-(s:ℂ)*Cpp+
    ((s:ℂ)*(dp:ℂ)/(d:ℂ)-2*(s:ℂ)/(r:ℂ))*Cp+z*J/(r:ℂ)-2*(γ:ℂ)*(s:ℂ)*(p:ℂ)*up

theorem actual_diagonal_constraint {d s r : ℝ} (dn : d≠0) (sn : s≠0) (rn : r≠0)
    (dp sp K L lam γ p : ℝ) (z H J Hp Jp C Cp Cpp up : ℂ)
    (back : K-L=orbitCurvatureShift d s dp sp r) :
    (d:ℂ)/2*diagBaseRicci d s dp sp r K L lam γ p z H J Hp Jp C Cp Cpp up=
    diagConstraint d s dp r lam γ p z H J C Cp Cpp up := by
  unfold diagBaseRicci diagConstraint
  rw [(radial_christoffels dn sn dp sp z H J Hp Jp).1,(radial_christoffels dn sn dp sp z H J Hp Jp).2.2,
    ←Complex.ofReal_sub,back]
  unfold orbitCurvatureShift orbitAlpha sAlpha orbitBeta
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr sn,Complex.ofReal_ne_zero.mpr rn]
  ring

/-- Ric_tt of the time-independent (t,r) two-metric is
(Γʳ_tt)′+(β−α)Γʳ_tt; Γʳ_tt=S Z/2 and β−α=−S′/S. -/
def ttOrbitalRicci (D S : ℝ→ℝ) (r : ℝ) :=
  deriv (fun t=>S t*qOrbitSlope D S t/2) r+
  (orbitBeta (D r) (S r) (deriv D r) (deriv S r)-orbitAlpha (D r) (S r) (deriv D r) (deriv S r))*
    (S r*qOrbitSlope D S r/2)

theorem curvature_coordinate_gauss {D S : ℝ→ℝ} {r : ℝ} (d : D r≠0) (s : S r≠0)
    (S1 : DifferentiableAt ℝ S r) (Z : DifferentiableAt ℝ (qOrbitSlope D S) r) :
    ttOrbitalRicci D S r= -(D r*S r)*qOrbitGauss D S r := by
  have j:=(S1.hasDerivAt.fun_mul Z.hasDerivAt).div_const 2
  unfold ttOrbitalRicci qOrbitGauss
  rw [j.deriv]
  unfold orbitBeta orbitAlpha
  field_simp; ring

theorem qPolar_base_constraints {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (p : DifferentiableAt ℝ φ r) (pp : DifferentiableAt ℝ (deriv φ) r)
    (lam : ℝ) (z H J Hp Jp C Cp Cpp u up : ℂ) :
    let d:=D r; let s:=S r; let dp:=deriv D r; let sp:=deriv S r; let ph:=deriv φ r
    let K:=qOrbitGauss D S r; let L:=qPolarMultiplier g γ φ r
    offDiagonalRicci d s dp sp r K L lam γ ph z H J Hp Jp C Cp u=
      offDiagonalConstraint d s dp sp r lam γ ph z H J C Cp u ∧
    (d:ℂ)/2*diagBaseRicci d s dp sp r K L lam γ ph z H J Hp Jp C Cp Cpp up=
      diagConstraint d s dp r lam γ ph z H J C Cp Cpp up := by
  have d:=(A.lapse r e).ne'; have s:=(A.speed r e).ne'; have rn:=(A.radius.trans e).ne'
  have back:qOrbitGauss D S r-qPolarMultiplier g γ φ r=
      orbitCurvatureShift (D r) (S r) (deriv D r) (deriv S r) r:=qOrbit_curvature_match A e p pp
  exact ⟨actual_off_diagonal d s rn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ back,
    actual_diagonal_constraint d s rn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ back⟩

#print axioms qPolar_base_constraints
end AdS4CFT3.Scalar.Thermal.Polar
