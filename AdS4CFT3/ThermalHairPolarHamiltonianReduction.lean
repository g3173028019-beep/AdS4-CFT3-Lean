import AdS4CFT3.ThermalHairPolarPositiveRedshift
import AdS4CFT3.ThermalHairPolarDiagonalConstraint
import AdS4CFT3.ThermalHairPolarAngularWave

/-!
# A frequency-independent global elimination of the polar Hamiltonian constraint

Adding the angular trace equation to the orbit diagonal Einstein equation
cancels C″ exactly. The surviving coefficient of C′ is the geometric
redshift derivative Z=(DS)′/D, strictly positive throughout each actual
small-hair exterior. We keep J as an exterior variable: dividing instead
by a factor involving z² would introduce spurious interior singularities
at oscillatory frequencies.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

def angularDensityJet (d s dp sp r lam γ p vp : ℝ) (z H c cp cpp v : ℂ) :=
  (r:ℂ)^2*(s:ℂ)*cpp+(2*(r:ℂ)*(s:ℂ)+(r:ℂ)^2*(sp:ℂ))*cp-
    (z^2*(r:ℂ)^2/(s:ℂ)+(d:ℂ)*((lam:ℂ)+2))*c-
    (s:ℂ)*(1-(r:ℂ)*(dp:ℂ)/(d:ℂ))*H+
    (2*(γ:ℂ)*(d:ℂ)*(r:ℂ)^2*(vp:ℂ)-4*(γ:ℂ)*(r:ℂ)*(s:ℂ)*(p:ℂ))*v

def hamiltonianSource (d s dp r lam γ p vp : ℝ) (z H J c v u : ℂ) :=
  (2*z^2/(s:ℂ)+(d:ℂ)*((lam:ℂ)+2)/(r:ℂ)^2)*c-
    ((lam:ℂ)*(d:ℂ)/2-(s:ℂ)*(1-(r:ℂ)*(dp:ℂ)/(d:ℂ)))/(r:ℂ)^2*H-
    z*J/(r:ℂ)-(2*(γ:ℂ)*(d:ℂ)*(vp:ℂ)-4*(γ:ℂ)*(s:ℂ)*(p:ℂ)/(r:ℂ))*v+
    2*(γ:ℂ)*(s:ℂ)*(p:ℂ)*u

theorem eliminate_second_angular {r : ℝ} (rn : r≠0) (d s dp sp lam γ p vp : ℝ)
    (z H J c cp cpp v u : ℂ) :
    angularDensityJet d s dp sp r lam γ p vp z H c cp cpp v/(r:ℂ)^2+
      diagConstraint d s dp r lam γ p z H J c cp cpp u =
      ((sp:ℂ)+(s:ℂ)*(dp:ℂ)/(d:ℂ))*cp-hamiltonianSource d s dp r lam γ p vp z H J c v u := by
  unfold angularDensityJet diagConstraint hamiltonianSource
  field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem diagonal_via_first_order {r Z d s dp sp lam γ p vp : ℝ} (rn : r≠0) (zn : Z≠0)
    (red : Z=sp+s*dp/d) (z H J c cp cpp v u : ℂ)
    (ang : angularDensityJet d s dp sp r lam γ p vp z H c cp cpp v=0) :
    diagConstraint d s dp r lam γ p z H J c cp cpp u=0 ↔
      cp=hamiltonianSource d s dp r lam γ p vp z H J c v u/(Z:ℂ) := by
  have h:=eliminate_second_angular rn d s dp sp lam γ p vp z H J c cp cpp v u
  rw [ang,zero_div,zero_add] at h
  have zc:(Z:ℂ)=(sp:ℂ)+(s:ℂ)*(dp:ℂ)/(d:ℂ):=by rw [red];push_cast;rfl
  rw [←zc] at h
  rw [h,sub_eq_zero,eq_div_iff (Complex.ofReal_ne_zero.mpr zn),mul_comm (Z:ℂ)]

lemma coordinate_angular_jet {D S P : ℝ→ℝ} {H C v : ℝ→ℂ} {r : ℝ}
    (sd : DifferentiableAt ℝ S r) (cd : DifferentiableAt ℝ (deriv C) r)
    (z : ℂ) (lam γ vp : ℝ) :
    reducedAngular D S P H C v z γ lam vp r =
    angularDensityJet (D r) (S r) (deriv D r) (deriv S r) r lam γ (P r) vp z
      (H r) (C r) (deriv C r) (deriv (deriv C) r) (v r) := by
  have j:HasDerivAt (fun r : ℝ=>(r:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have p:=(((j.fun_pow 2).fun_mul sd.hasDerivAt.ofReal_comp).fun_mul cd.hasDerivAt).deriv
  dsimp only [reducedAngular,polarMomentum,angularDensityJet]
  change deriv (polarMomentum S C) r=_ at p
  rw [p];simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one] <;> ring

theorem actual_hamiltonian_elimination {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {lam : ℝ} {z : ℂ} {H J C v : ℝ→ℂ} {r : ℝ} (e : R<r) (pos : 0<qOrbitSlope D S r)
    (cd : DifferentiableAt ℝ (deriv C) r)
    (ang : reducedAngular D S (deriv φ) H C v z γ lam (qPotentialD g (φ r)) r=0) :
    diagConstraint (D r) (S r) (deriv D r) r lam γ (deriv φ r) z (H r) (J r) (C r)
        (deriv C r) (deriv (deriv C) r) (deriv v r)=0 ↔
    deriv C r=hamiltonianSource (D r) (S r) (deriv D r) r lam γ (deriv φ r) (qPotentialD g (φ r))
      z (H r) (J r) (C r) (v r) (deriv v r)/(qOrbitSlope D S r:ℂ) := by
  rw [coordinate_angular_jet (A.speedSmooth r e) cd] at ang
  apply diagonal_via_first_order (A.radius.trans e).ne' pos.ne' _ _ _ _ _ _ _ _ _ ang
  unfold qOrbitSlope;ring

#print axioms actual_hamiltonian_elimination
end AdS4CFT3.Scalar.Thermal.Polar
