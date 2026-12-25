import AdS4CFT3.DiskQESCovariantNullExtremality

/-!
# The second null normal is the *only* independent stationarity condition

An arbitrary spacetime perturbation of a cone cut changes the log-radius,
time, and their jets. Subtracting the tangent motion along generators
leaves the effective normal w=δτ−σ eʰ δh. The exact finite Gram identity
below separates that residual off the cone; it is not an inference from
the constant intrinsic area of the cone. Its first variation explains
why harmonicity of e⁻ʰ suffices for both HRT Euler equations.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT

theorem K_affine (t l p q c d : ℝ) :
    K t (l*p+c) (l*q+d)=l^2*K t p q+2*l*polarProduct t p q c d+K t c d := by
  unfold K polarProduct; ring

theorem residual_gram {σ : ℝ} (unit : σ^2=1) (t h p q c d : ℝ) :
    determinant t h p q (σ*exp h*p+c) (σ*exp h*q+d)=
      1-2*σ*exp (-h)*polarProduct t p q c d-redshift h*(K t c d+(minor p q c d)^2) := by
  let l:=σ*exp h
  have A : redshift h*l^2=1 := by
    have H:=null_isometry unit h 1 1; simp only [mul_one] at H
    simpa only [l,pow_two,mul_assoc] using H
  have B : redshift h*l=σ*exp (-h) := by
    unfold l redshift; rw [exp_neg]; field_simp [(exp_pos h).ne']
  have J : minor p q (l*p+c) (l*q+d)=minor p q c d := by unfold minor; ring
  unfold determinant; change 1+K t p q-redshift h*K t (l*p+c) (l*q+d)-redshift h*(minor p q (l*p+c) (l*q+d))^2=_
  rw [K_affine,J]; linear_combination -(K t p q)*A-2*(polarProduct t p q c d)*B

def responseSlope (σ t h p q c d : ℝ) := -2*σ*exp (-h)*polarProduct t p q c d
def remainder (σ t h p q k u v c d η : ℝ) :=
  responseSlope σ t (h+η*k) (p+η*u) (q+η*v) c d-
    η*redshift (h+η*k)*(K t c d+(minor (p+η*u) (q+η*v) c d)^2)
def fullGram (σ t h p q k u v c d η : ℝ) :=
  determinant t (h+η*k) (p+η*u) (q+η*v)
    (σ*exp (h+η*k)*(p+η*u)+η*c) (σ*exp (h+η*k)*(q+η*v)+η*d)

theorem exact_remainder {σ : ℝ} (unit : σ^2=1) (t h p q k u v c d η : ℝ) :
    fullGram σ t h p q k u v c d η=1+η*remainder σ t h p q k u v c d η := by
  unfold fullGram; rw [residual_gram unit]
  unfold remainder responseSlope K polarProduct minor; ring

theorem full_gram_jet {σ : ℝ} (unit : σ^2=1) (t h p q k u v c d : ℝ) :
    HasDerivAt (fullGram σ t h p q k u v c d) (responseSlope σ t h p q c d) 0 := by
  let f:=remainder σ t h p q k u v c d
  have F : DifferentiableAt ℝ f 0 := by unfold f remainder responseSlope polarProduct redshift minor; fun_prop
  have Z : f 0=responseSlope σ t h p q c d := by simp [f,remainder]
  have H : HasDerivAt (fun x:ℝ=>1+x*f x) (responseSlope σ t h p q c d) 0 := by
    apply (((hasDerivAt_id' (0:ℝ)).fun_mul F.hasDerivAt).const_add 1).congr_deriv; simp [Z]
  exact H.congr_of_eventuallyEq (Eventually.of_forall (exact_remainder unit t h p q k u v c d))

theorem arbitrary_temporal_jet {σ h p q k u v A B : ℝ} :
    let c:=A-σ*exp h*(u+k*p); let d:=B-σ*exp h*(v+k*q)
    HasDerivAt (fun η=>σ*exp (h+η*k)*(p+η*u)+η*c) A 0 ∧
    HasDerivAt (fun η=>σ*exp (h+η*k)*(q+η*v)+η*d) B 0 := by
  have H:=(((hasDerivAt_id' (0:ℝ)).mul_const k).const_add h).exp.const_mul σ
  constructor
  · apply ((H.fun_mul (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add p)).fun_add
        ((hasDerivAt_id' (0:ℝ)).mul_const (A-σ*exp h*(u+k*p)))).congr_deriv
    simp; ring
  · apply ((H.fun_mul (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add q)).fun_add
        ((hasDerivAt_id' (0:ℝ)).mul_const (B-σ*exp h*(v+k*q)))).congr_deriv
    simp; ring

theorem effective_field_jet {h k τ : ℝ→ℝ} {x p u a : ℝ}
    (H : HasDerivAt h p x) (K0 : HasDerivAt k u x) (T : HasDerivAt τ a x) (σ : ℝ) :
    HasDerivAt (fun y=>τ y-σ*exp (h y)*k y) (a-σ*exp (h x)*(u+k x*p)) x := by
  apply (T.fun_sub ((H.exp.const_mul σ).fun_mul K0)).congr_deriv; ring

#print axioms residual_gram
#print axioms full_gram_jet
#print axioms effective_field_jet
end AdS4CFT3.DiskQES.Covariant
