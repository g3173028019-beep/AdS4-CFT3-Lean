import AdS4CFT3.ThermalHairPolarExteriorMatrix

/-!
# Exact coupled Euler system in a chart regular at conformal infinity

The variables are (H,J,C,v,L), with L=r⁻³P and P=r² S v′ the actual
canonical scalar momentum. Write x=1/r, s=S/r², n=Z/r, b=r φ′.
Then r∂ᵣ has a matrix continuous at x=0 (S/r²→1 and Z/r→2).
Unlike a vacuum substitution this identity retains every scalar and
curvature term of the four-dimensional Einstein equations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Hamilton

def rescale (r : ℂ) (w : Vec) : Vec := ![w 0,w 1,w 2,w 3,w 4/r^3]

def unpack (r : ℂ) (u : Vec) : Vec := ![u 0,u 1,u 2,u 3,r^3*u 4]

def slope (x d s n b V γ lam z : ℂ) (u : Vec) :=
  ((2*z^2*x^2/s+d*(lam+2)*x^2)*u 2+
    (s*(1-γ*b^2)-lam*d*x^2/2)*u 0-z*x*u 1-
    (2*γ*d*V-4*γ*s*b)*u 3+2*γ*b*u 4)/n

def euler (x d s n b V U γ lam z : ℂ) (u : Vec) : Vec :=
  let c:=slope x d s n b V γ lam z u
  ![z*x/s*u 1+2*c+4*γ*b*u 3-n/s*u 0,
    z*x/s*(u 0+2*u 2)-n/s*u 1,
    c,u 4/s,(z^2*x^2/s+d*(lam*x^2+U)+4*γ*s*b^2)*u 3-(b*n-d*V)*u 0-3*u 4]

def eulerTangent (r : ℂ) (w y : Vec) : Vec :=
  ![r*y 0,r*y 1,r*y 2,r*y 3,y 4/r^2-3*w 4/r^3]

theorem rescale_unpack {r : ℂ} (rn : r≠0) (v : Vec) :
    rescale r (unpack r v)=v ∧ unpack r (rescale r v)=v := by
  constructor <;> funext i <;> fin_cases i <;> dsimp [rescale,unpack] <;> field_simp [rn]

theorem euler_equals_true_velocity {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (nn : Z≠0)
    (d p V U γ lam z : ℂ) (w : Vec) :
    eulerTangent r w (vectorField r d s Z p V U γ lam z w)=
      euler r⁻¹ d (s/r^2) (Z/r) (r*p) V U γ lam z (rescale r w) := by
  funext i;fin_cases i <;> dsimp [eulerTangent,euler,vectorField,rescale,slope,transverseSlope] <;>
    field_simp [rn,sn,nn] <;> ring

def chart (w : ℝ→Vec) (r : ℝ) : Vec := rescale r (w r)
def radiusEuler (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  euler (r:ℂ)⁻¹ (D r) ((S r:ℂ)/(r:ℂ)^2) ((qOrbitSlope D S r:ℂ)/(r:ℂ))
    ((r:ℂ)*(deriv φ r:ℝ)) (qPotentialD g (φ r)) (profileMass g (φ r)) γ lam z

theorem chart_jet {r : ℝ} (rn : (r:ℂ)≠0) {w : ℝ→Vec} {y : Vec} (W : HasDerivAt w y r) :
    HasDerivAt (chart w) ((r:ℂ)⁻¹ • eulerTangent r (w r) y) r := by
  have X:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have h (i : Fin 5):=hasDerivAt_pi.mp W i
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · apply (h 0).congr_deriv;dsimp [eulerTangent];field_simp [rn]
  · apply (h 1).congr_deriv;dsimp [eulerTangent];field_simp [rn]
  · apply (h 2).congr_deriv;dsimp [eulerTangent];field_simp [rn]
  · apply (h 3).congr_deriv;dsimp [eulerTangent];field_simp [rn]
  · apply ((h 4).fun_div (X.fun_pow 3) (pow_ne_zero 3 rn)).congr_deriv
    dsimp [eulerTangent];push_cast;field_simp [rn] <;> ring

theorem original_euler_ode {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) {z : ℂ}
    {w : ℝ→Vec} {r : ℝ} (e : R<r) (n : 0<qOrbitSlope D S r)
    (W : HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    HasDerivAt (chart w) ((r:ℂ)⁻¹ • radiusEuler g γ lam D S φ z r (chart w r)) r := by
  have rn:=Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'
  apply (chart_jet rn W).congr_deriv
  exact congrArg (fun y : Vec=>(r:ℂ)⁻¹ • y) (euler_equals_true_velocity rn
    (Complex.ofReal_ne_zero.mpr (A.speed r e).ne') (Complex.ofReal_ne_zero.mpr n.ne')
    (D r) (deriv φ r:ℝ) (qPotentialD g (φ r)) (profileMass g (φ r)) γ lam z (w r))

#print axioms original_euler_ode
end AdS4CFT3.Scalar.Thermal.Polar.UV
