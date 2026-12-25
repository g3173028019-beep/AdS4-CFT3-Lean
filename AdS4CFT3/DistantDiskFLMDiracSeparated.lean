import AdS4CFT3.DistantDiskFLMDiracBoundaryImage

/-!
# The finite-depth propagator's normalizable massless spinor limit

At large spatial separation D=1/x, the slash numerator grows as
D while the Green denominator grows as D⁴. The rescaled Dirac
image has a continuous limit at x=0 proportional to
slash(l)(1−Γ_z). This is a single rank-two spinor boundary channel,
not four independent scalar copies. The conformal spinor weights
(z a/L²)^(3/2) and 1/(2π²) multiply the entire image.
-/
noncomputable section
open Real Complex Matrix Filter Set
open scoped Topology BigOperators
namespace AdS4CFT3.DistantDiskFLM.DiracImage

def spatialNorm (l : W) : ℝ := (l 0)^2+(l 1)^2+(l 2)^2
def direction (l : W) (x : ℝ) : W := fun i=>l i/x
def scaledPoint (l : W) (z a σ x : ℝ) : V := ![(z-σ*a)*x,l 0,l 1,l 2]
def core (z a σ x : ℝ) := 1+(z-σ*a)^2*x^2
def regPrincipal (l : W) (z a σ x : ℝ) : M := (1/(core z a σ x:ℂ)^2) • slash (scaledPoint l z a σ x)
def regImage (l : W) (z a x : ℝ) : M :=
  regPrincipal l z a 1 x-regPrincipal l z a (-1) x*gamma 0

theorem core_pos (z a σ x : ℝ) : 0<core z a σ x := by unfold core; positivity

theorem direction_norm {l : W} (L : spatialNorm l=1) {x : ℝ} (X : x≠0) (z a σ : ℝ) :
    normSq (diff (direction l x) z a σ)=core z a σ x/x^2 := by
  unfold normSq diff direction core
  simp [Fin.sum_univ_four]; have H:=L; unfold spatialNorm at H
  field_simp [X]; nlinarith only [H]

theorem scaled_point {x : ℝ} (X : x≠0) (l : W) (z a σ : ℝ) :
    (fun i=>x*diff (direction l x) z a σ i)=scaledPoint l z a σ x := by
  funext i; fin_cases i <;> simp [diff,direction,scaledPoint] <;> field_simp [X]

theorem slash_scale (X : V) (a : ℝ) : slash (fun i=>a*X i)=(a:ℂ) • slash X := by
  unfold slash; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _
  rw [smul_smul,Complex.ofReal_mul]

theorem principal_factorization {l : W} (L : spatialNorm l=1) {x : ℝ} (X : x≠0) (z a σ : ℝ) :
    principal (diff (direction l x) z a σ)=(x:ℂ)^3 • regPrincipal l z a σ x := by
  rw [principal_normalized,direction_norm L X]; unfold regPrincipal
  rw [←scaled_point X,slash_scale,smul_smul,smul_smul]
  congr 1; push_cast
  have Q : (x:ℂ)≠0:=by exact_mod_cast X
  have P : (core z a σ x:ℂ)≠0:=by exact_mod_cast (core_pos z a σ x).ne'
  field_simp [P,Q] <;> ring

theorem exact_image_factorization {l : W} (L : spatialNorm l=1) {x : ℝ} (X : x≠0) (z a : ℝ) :
    image (direction l x) z a=(x:ℂ)^3 • regImage l z a x := by
  unfold image regImage; rw [principal_factorization L X,principal_factorization L X,smul_mul_assoc,smul_sub]

def boundarySlash (l : W) : M := slash (![0,l 0,l 1,l 2]:V)

theorem regular_zero (l : W) (z a : ℝ) :
    regImage l z a 0=boundarySlash l*((1:M)-gamma 0) := by
  unfold regImage regPrincipal core scaledPoint boundarySlash; simp [mul_sub,Matrix.mul_one]

def conformalFactor (L z a : ℝ) := ((z*a/L^2)^(3/2:ℝ))/(2*π^2)
def propagator (L : ℝ) (l : W) (z a x : ℝ) : M :=
  (conformalFactor L z a:ℂ) • image (direction l x) z a

theorem actual_conformal_image {l : W} (N : spatialNorm l=1) {x : ℝ} (X : x≠0) (L z a : ℝ) :
    propagator L l z a x=(x:ℂ)^3 • ((conformalFactor L z a:ℂ) • regImage l z a x) := by
  unfold propagator; rw [exact_image_factorization N X,smul_smul,smul_smul,mul_comm]

#print axioms exact_image_factorization
#print axioms regular_zero
#print axioms actual_conformal_image
end AdS4CFT3.DistantDiskFLM.DiracImage
