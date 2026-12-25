import AdS4CFT3.ThermalHairPolarCurvatureBalance

/-!
# Nonsingular coefficients that determine the ordered scalar's horizon acceleration

The differentiated angular Einstein balance eliminates the seemingly
needed limit S″. All input limits are now those of the original finite-hair
field, its first derivative, the lapse, and the nonextreme speed slope.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

def slopeA (r s d ell : ℝ) := r*s-r*d-d*r^3*ell
def nextA (r s sp d dp ell ellp : ℝ) := s+r*sp-d-r*dp-(dp*r^3+3*d*r^2)*ell-d*r^3*ellp
def loadB (r d vp : ℝ) := d*r^2*vp
def nextB (r d dp vp vpp p : ℝ) := (dp*r^2+2*d*r)*vp+d*r^2*vpp*p
def secondTip (g γ R k d v p : ℝ) :=
  let vp:=qPotentialD g v;let vpp:=profileMass g v
  let dp:=d*(γ*R*p^2);let ell:= -3+2*γ*qPotential g v
  (nextB R d dp vp vpp p-nextA R 0 k d dp ell (2*γ*vp*p)*p)/(2*(R^2*k))

variable {g γ R : ℝ} {D S φ : ℝ→ℝ}

lemma principal_product {r : ℝ} (s : DifferentiableAt ℝ S r) :
    HasDerivAt (Jost.principal S) (2*r*S r+r^2*deriv S r) r := by
  apply (((hasDerivAt_id' r).fun_pow 2).fun_mul s.hasDerivAt).congr_deriv;ring

lemma principal_first (A : QPolarBackData g γ R D S φ) {r : ℝ} (e : R<r) :
    deriv (Jost.principal S) r=slopeA r (S r) (D r) (qPolarMultiplier g γ φ r) := by
  rw [(principal_product (A.speedSmooth r e)).deriv,slopeA]
  linear_combination r*(A.angular r e)

lemma multiplier_jet {r : ℝ} (pp : DifferentiableAt ℝ φ r) :
    HasDerivAt (qPolarMultiplier g γ φ)
      (2*γ*qPotentialD g (φ r)*deriv φ r) r := by
  apply ((((qPotential_jet g _).comp r pp.hasDerivAt).const_mul (2*γ)).const_add (-3)).congr_deriv
  ring

lemma principal_second (A : QPolarBackData g γ R D S φ) {r : ℝ} (e : R<r)
    (P : DifferentiableAt ℝ φ r) :
    HasDerivAt (deriv (Jost.principal S)) (nextA r (S r) (deriv S r) (D r) (deriv D r)
      (qPolarMultiplier g γ φ r) (2*γ*qPotentialD g (φ r)*deriv φ r)) r := by
  let L:=qPolarMultiplier g γ φ
  have d:=(A.lapseSmooth r e).hasDerivAt;have s:=(A.speedSmooth r e).hasDerivAt
  have j:=(hasDerivAt_id' r)
  have f:=((j.fun_mul s).fun_sub (j.fun_mul d)).fun_sub ((d.fun_mul (j.fun_pow 3)).fun_mul (multiplier_jet (g:=g) (γ:=γ) P))
  have eq:deriv (Jost.principal S)=ᶠ[𝓝 r] (fun t=>slopeA t (S t) (D t) (L t)):=by
    filter_upwards [Ioi_mem_nhds e] with t p using principal_first A p
  have f':HasDerivAt (fun t=>slopeA t (S t) (D t) (L t)) _ r:=f
  apply (f'.congr_of_eventuallyEq eq).congr_deriv
  unfold nextA;ring

lemma load_jet (A : QPolarBackData g γ R D S φ) {r : ℝ} (e : R<r)
    (P : DifferentiableAt ℝ φ r) :
    HasDerivAt (fun t=>loadB t (D t) (qPotentialD g (φ t)))
      (nextB r (D r) (deriv D r) (qPotentialD g (φ r)) (profileMass g (φ r)) (deriv φ r)) r := by
  have f:=(actual_potential_mass g (φ r)).comp r P.hasDerivAt
  apply (((A.lapseSmooth r e).hasDerivAt.fun_mul ((hasDerivAt_id' r).fun_pow 2)).fun_mul f).congr_deriv
  simp only [nextB,Function.comp_apply];ring

lemma lapse_tip {d p : ℝ} (A : QPolarBackData g γ R D S φ)
    (hd : Tendsto D (𝓝[>]R) (𝓝 d)) (hp : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p)) :
    Tendsto (deriv D) (𝓝[>]R) (𝓝 (d*(γ*R*p^2))) := by
  have id:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply (hd.mul ((id.const_mul γ).mul (hp.pow 2))).congr'
  filter_upwards [self_mem_nhdsWithin] with r e
  have y:=(div_eq_iff (A.lapse r e).ne').mp (A.logLapse r e)
  linear_combination -y

#print axioms principal_second
end AdS4CFT3.Scalar.Thermal.Polar
