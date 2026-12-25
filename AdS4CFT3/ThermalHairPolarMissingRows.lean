import AdS4CFT3.ThermalHairPolarRadialBianchi
import AdS4CFT3.ThermalHairPolarEinsteinTransport
import AdS4CFT3.ThermalHairPolarHamiltonianReduction

/-!
# The angular Einstein operator along a constrained solution

This is the reverse direction of the constraint elimination at the level of
actual differentiable radial histories. The second angular derivative and
regularity are recovered, not independently postulated as a solution input.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton
open Set Filter
open scoped Topology

def angNorm (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (w : ℝ→Vec) (r : ℝ) :=
  contracted (angularCovector r (D r) (S r) (deriv φ r : ℝ) (qPotentialD g (φ r)) γ lam z) (w r)/
    (qOrbitSlope D S r:ℂ)

theorem actual_angular_momentum {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (en : qOrbitSlope D S r≠0) {z : ℂ} {w : ℝ→Vec}
    (W : HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    polarMomentum S (fun t=>w t 2) r=angNorm g γ lam D S φ z w r := by
  have c:=(hasDerivAt_pi.mp W 2).deriv
  unfold polarMomentum;rw [c]
  exact transverse_momentum (Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne')
    (Complex.ofReal_ne_zero.mpr (A.speed r e).ne') (Complex.ofReal_ne_zero.mpr en) _ _ _ _ _ _ _

theorem actual_angular_flux_jet {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (Z : ∀ r,R<r → 0<qOrbitSlope D S r) (P : ∀ r,R<r → DifferentiableAt ℝ φ r)
    (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r) {z : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) {r : ℝ} (e : R<r) :
    HasDerivAt (polarMomentum S (fun t=>w t 2))
      (angularDrive r (D r) (S r) (deriv φ r : ℝ) (qPotentialD g (φ r)) γ lam z (w r)-
        z*einsteinCurrent g γ lam D S φ z w r/((S r:ℂ)*(qOrbitSlope D S r:ℂ)^2)) r := by
  have B:=actual_background_jet A e (P r e) (PP r e)
  have jr:HasDerivAt (fun x : ℝ=>(x:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have h:=angular_covector_jet jr B.lapse B.speed B.scalar B.potential (γ:ℂ) (lam:ℂ) z
  have q:=(contraction_jet h (W r e)).fun_div B.redshift (Complex.ofReal_ne_zero.mpr (Z r e).ne')
  have eq:polarMomentum S (fun t=>w t 2)=ᶠ[𝓝 r] angNorm g γ lam D S φ z w:=by
    filter_upwards [Ioi_mem_nhds e] with t h using actual_angular_momentum A h (Z t h).ne' (W t h)
  apply (q.congr_of_eventuallyEq eq).congr_deriv
  have a:=radial_bianchi_elimination (Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne')
    (Complex.ofReal_ne_zero.mpr (A.speed r e).ne') (Complex.ofReal_ne_zero.mpr (Z r e).ne')
    (D r:ℂ) ((deriv φ r:ℝ):ℂ) (qPotentialD g (φ r):ℂ) (profileMass g (φ r):ℂ) (γ:ℂ) (lam:ℂ) z (w r)
  dsimp only at a
  change _ = angularDrive _ _ _ _ _ _ _ _ _-z*contracted _ _/_
  dsimp only [dyn,coeffOn]
  linear_combination a

lemma angular_second_regular {R : ℝ} {S : ℝ→ℝ} {C : ℝ→ℂ} {r : ℝ}
    (e : R<r) (r0 : 0<R) (s : ∀ t,R<t → 0<S t) (sd : DifferentiableAt ℝ S r)
    (m : DifferentiableAt ℝ (polarMomentum S C) r) : DifferentiableAt ℝ (deriv C) r := by
  have j:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have den:=((j.fun_pow 2).fun_mul sd.hasDerivAt.ofReal_comp).differentiableAt
  have pn (t : ℝ) (h : R<t) : (t:ℂ)^2*(S t:ℂ)≠0:=
    mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (r0.trans h).ne')) (Complex.ofReal_ne_zero.mpr (s t h).ne')
  apply (m.fun_div den (pn r e)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds e] with t et
  simp [polarMomentum,pn t et]

theorem recovered_angular {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (Z : ∀ r,R<r → 0<qOrbitSlope D S r) (P : ∀ r,R<r → DifferentiableAt ℝ φ r)
    (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r) {z : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    {c : ℝ} (c0 : R<c) (h : einsteinCurrent g γ lam D S φ z w c=0) {r : ℝ} (e : R<r) :
    reducedAngular D S (deriv φ) (fun t=>w t 0) (fun t=>w t 2) (fun t=>w t 3) z γ lam (qPotentialD g (φ r)) r=0 ∧
    DifferentiableAt ℝ (deriv (fun t=>w t 2)) r := by
  have F:=actual_angular_flux_jet A Z P PP W e
  have C:=current_transport A Z P PP W c0 e
  rw [h,mul_zero] at C
  refine ⟨?_,angular_second_regular e A.radius A.speed (A.speedSmooth r e) F.differentiableAt⟩
  dsimp only [reducedAngular];rw [F.deriv,C,mul_zero,zero_div,sub_zero]
  unfold angularDrive
  have hd:deriv D r=D r*γ*r*(deriv φ r)^2:=by
    have j:=(div_eq_iff (A.lapse r e).ne').mp (A.logLapse r e);linear_combination j
  rw [hd];push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (A.lapse r e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne'] <;> ring

#print axioms recovered_angular
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
