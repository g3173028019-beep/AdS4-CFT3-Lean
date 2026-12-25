import AdS4CFT3.ThermalHairPolarCurvatureBalance
import AdS4CFT3.ThermalHairPolarOrbitGauss

/-!
# The actual orbit Gaussian curvature on the nonlinear saddle

The areal two-metric has curvature
K_o=−(S′+S D′/D)′/(2D). Differentiating the verified angular-background
balance and using the KG flux and D′/D=γr(φ′)² proves
K_o−L=(S′+S D′/D)/(rD), with L=−3+2γV. This discharges the background
curvature term in the remaining base Einstein constraint using the
actual hairy saddle, not an arbitrary 2D Ricci ansatz.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

def qOrbitSlope (D S : ℝ→ℝ) (r : ℝ) := deriv S r+(deriv D r/D r)*S r
def qOrbitGauss (D S : ℝ→ℝ) (r : ℝ) := -(deriv (qOrbitSlope D S) r)/(2*D r)

def qOrbitAux (D S L k : ℝ→ℝ) (r : ℝ) := -(D r/r)-S r/r-D r*r*L r+k r*S r

lemma qOrbit_algebra {r d s sp p pp γ l vp : ℝ} (rn : r≠0)
    (B : d*r^2*l= -d-s-r*sp)
    (KG : 2*r*s*p+r^2*sp*p+r^2*s*pp=d*r^2*vp) :
    let k:=γ*r*p^2; let dp:=d*k;
    -(dp*r-d)/r^2-(sp*r-s)/r^2-((dp*r+d)*l+d*r*(2*γ*vp*p))+
      ((γ*p^2+2*γ*r*p*pp)*s+k*sp) = -2*d*l-2*(sp+k*s)/r := by
  dsimp only
  linear_combination (norm:=field_simp [rn] <;> ring)
    ((1:ℝ)/r^2-(γ*r*p^2)/r)*B+(2*γ*p/r)*KG

theorem qOrbit_auxiliary_slope {g γ R : ℝ} {D S φ : ℝ→ℝ}
    (A : QPolarBackData g γ R D S φ) {r : ℝ} (e : R<r) :
    qOrbitSlope D S r=qOrbitAux D S (qPolarMultiplier g γ φ)
      (fun t=>γ*t*(deriv φ t)^2) r := by
  unfold qOrbitSlope qOrbitAux; rw [A.logLapse r e]
  have a:=A.angular r e
  field_simp [(A.radius.trans e).ne']
  linear_combination a

theorem qOrbit_slope_jet {g γ R : ℝ} {D S φ : ℝ→ℝ}
    (A : QPolarBackData g γ R D S φ) {r : ℝ} (e : R<r)
    (P : DifferentiableAt ℝ φ r) (PP : DifferentiableAt ℝ (deriv φ) r) :
    HasDerivAt (qOrbitSlope D S) (-2*D r*qPolarMultiplier g γ φ r-2*qOrbitSlope D S r/r) r := by
  let k:=fun t=>γ*t*(deriv φ t)^2; let L:=qPolarMultiplier g γ φ
  have dn: D r≠0:=(A.lapse r e).ne'
  have rn:r≠0:=(A.radius.trans e).ne'
  have d':deriv D r=D r*k r:=by
    have b:= (div_eq_iff dn).mp (A.logLapse r e)
    simpa [k,mul_comm] using b
  have d:HasDerivAt D (D r*k r) r:=d' ▸ (A.lapseSmooth r e).hasDerivAt
  have s:=(A.speedSmooth r e).hasDerivAt
  have kj:HasDerivAt k (γ*(deriv φ r)^2+2*γ*r*deriv φ r*deriv (deriv φ) r) r:=by
    apply (((hasDerivAt_id' r).const_mul γ).fun_mul (PP.hasDerivAt.fun_pow 2)).congr_deriv;ring
  have pj:=((qPotential_jet g (φ r)).comp r P.hasDerivAt)
  have ell:HasDerivAt L (2*γ*qPotentialD g (φ r)*deriv φ r) r:=by
    apply ((pj.const_mul (2*γ)).const_add (-3)).congr_deriv;ring
  have hd:=(d.fun_div (hasDerivAt_id' r) rn).neg
  have hs:=s.fun_div (hasDerivAt_id' r) rn
  have hl:=(d.fun_mul (hasDerivAt_id' r)).fun_mul ell
  have h:=((hd.fun_sub hs).fun_sub hl).fun_add (kj.fun_mul s)
  have eq:qOrbitSlope D S=ᶠ[𝓝 r] qOrbitAux D S L k:=by
    filter_upwards [Ioi_mem_nhds e] with t er using qOrbit_auxiliary_slope A er
  have H:HasDerivAt (qOrbitAux D S L k) _ r:=h
  apply (H.congr_of_eventuallyEq eq).congr_deriv
  have B:=(A.kg r e)
  have prod:=(((hasDerivAt_id' r).fun_pow 2).fun_mul s).fun_mul PP.hasDerivAt
  have K:=prod.unique B
  have kg:2*r*S r*deriv φ r+r^2*deriv S r*deriv φ r+r^2*S r*deriv (deriv φ) r=
      D r*r^2*qPotentialD g (φ r):=by
    convert K using 1 <;> ring
  have aim:=qOrbit_algebra (γ:=γ) rn (A.angular r e) kg
  unfold qOrbitSlope
  rw [A.logLapse r e]
  dsimp [k,L] at *
  convert aim using 1 <;> ring

theorem qOrbit_curvature_match {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (p : DifferentiableAt ℝ φ r) (pp : DifferentiableAt ℝ (deriv φ) r) :
    qOrbitGauss D S r-qPolarMultiplier g γ φ r=qOrbitSlope D S r/(r*D r) := by
  unfold qOrbitGauss;rw [(qOrbit_slope_jet A e p pp).deriv]
  field_simp [(A.radius.trans e).ne',(A.lapse r e).ne'];ring

#print axioms qOrbit_curvature_match
end AdS4CFT3.Scalar.Thermal
