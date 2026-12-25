import AdS4CFT3.ThermalHairPolarIngoingStateChart
import AdS4CFT3.ThermalHairPolarOpticalConjugation
import AdS4CFT3.ThermalHairPolarIngoingCoefficients

/-!
# The projected true finite-hair solution obeys the regular four-field system

This uses actual r-derivatives of the ingoing change of variables, not an
identification of abstract tangent vectors. Thus uniqueness of the four-field
interior IVP can be applied to a seed constructed from bounded horizon data
and the known global Cauchy solution reconstructed at one interior radius.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Hamilton Set Filter
open scoped Topology

lemma project_jet {s h : ℝ→ℂ} {w : ℝ→Vec} {y : Vec} {r : ℝ} {sp z : ℂ}
    (rn : (r:ℂ)≠0) (sn : s r≠0) (hn : h r≠0)
    (W : HasDerivAt w y r) (S : HasDerivAt s sp r) (H : HasDerivAt h (h r*(z/s r)) r) :
    HasDerivAt (fun t : ℝ=>project t (s t) z (h t) (w t)) (projectTangent r (s r) sp z (h r) (w r) y) r := by
  have x:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have j (i : Fin 5):=hasDerivAt_pi.mp W i
  have v:=(j 3).fun_div H hn
  apply hasDerivAt_pi.mpr; intro i;fin_cases i
  · apply ((j 2).fun_div H hn).congr_deriv
    dsimp [projectTangent,project];field_simp [hn,sn] <;> ring
  · apply v.congr_deriv
    dsimp [projectTangent,project];field_simp [hn,sn] <;> ring
  · apply (((j 1).fun_sub (j 0)).fun_div (H.fun_mul S) (mul_ne_zero hn sn)).congr_deriv
    dsimp [projectTangent,project];field_simp [hn,sn] <;> ring
  · have u:=(j 4).fun_div (H.fun_mul (x.fun_pow 2)) (mul_ne_zero hn (pow_ne_zero 2 rn))
    apply ((u.fun_sub (((j 3).const_mul z).fun_div H hn)).fun_div S sn).congr_deriv
    dsimp [projectTangent,project];push_cast;field_simp [hn,sn,rn] <;> ring

def projectActual (S τ : ℝ→ℝ) (z : ℂ) (w : ℝ→Vec) (r : ℝ) :=
  project r (S r) z (Jost.clockFactor z τ r) (w r)

def chartOn (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  let P:=actualPoint g D S φ r
  chartDynamics (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) (P 7) γ lam z

theorem true_projected_ode {g γ R k d lam : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (G : Shear.ArealData R k d D S τ) {r : ℝ} (e : R<r) (Z : 0<qOrbitSlope D S r) (PP : DifferentiableAt ℝ (deriv φ) r)
    {z : ℂ} (det : chartDet γ lam D S φ z r≠0) {w : ℝ→Vec} (W : HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    (zero : einsteinCurrent g γ lam D S φ z w r=0) :
    HasDerivAt (projectActual S τ z w) (chartOn g γ lam D S φ z r (projectActual S τ z w r)) r := by
  have rn:=Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'
  have sn:=Complex.ofReal_ne_zero.mpr (A.speed r e).ne'
  have en:=Complex.ofReal_ne_zero.mpr Z.ne'
  have hn:Jost.clockFactor z τ r≠0:=Complex.exp_ne_zero _
  have Q:Clock R S τ:=⟨fun t h=>(A.speed t h).ne',G.optical.clock⟩
  have s:HasDerivAt (fun t=>(S t:ℂ)) (dSpeed r (S r) (qOrbitSlope D S r) (deriv φ r:ℝ) γ) r:=by
    apply (A.speedSmooth r e).hasDerivAt.ofReal_comp.congr_deriv
    rw [speed_slope A e];push_cast;rfl
  have mix:S r*regularMix D (deriv φ) r=r^2*(deriv φ r*qOrbitSlope D S r-D r*qPotentialD g (φ r)):=by
    rw [mix_exterior A e PP];field_simp [(A.speed r e).ne']
  have j:=project_jet rn sn hn W s (Q.factor_jet (z:=z) e)
  apply j.congr_deriv
  exact velocity_on_kernel rn sn en hn (D r) (deriv φ r:ℝ) (qPotentialD g (φ r)) (profileMass g (φ r))
    (regularMix D (deriv φ) r) γ lam z det (w r) zero (by exact_mod_cast mix)

#print axioms true_projected_ode
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
