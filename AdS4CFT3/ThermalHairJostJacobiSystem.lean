import AdS4CFT3.ThermalHairJostFieldEquation

/-!
# Static-coordinate pencil and reduction by the geometric zero mode

Multiplying the advanced-time field by exp(zτ) removes its first
radial derivative term. The anti-symmetric Lagrange bracket with the
known static Jacobi field cancels the full nonlinear hair potential,
including its metric-constraint contribution. What remains is an
explicit first-order system suitable at the BF logarithmic end.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter
open scoped Topology

variable {R k U0 : ℝ} {S U τ : ℝ→ℝ} {h f ψ : ℝ→ℂ} {z L : ℂ}

def density (S : ℝ→ℝ) (x : ℝ) := x^2/S x
def clockFactor (z : ℂ) (τ : ℝ→ℝ) (x : ℝ) := Complex.exp (z*(τ x:ℂ))
def staticField (z : ℂ) (τ : ℝ→ℝ) (h : ℝ→ℂ) (x : ℝ) := clockFactor z τ x*h x

structure StaticWave (R : ℝ) (L : ℂ) (S U : ℝ→ℝ) (ψ : ℝ→ℂ) : Prop where
  field : ∀ x,R<x → DifferentiableAt ℝ ψ x
  kg : ∀ x,R<x → HasDerivAt (momentum (principal S) ψ) (((U x:ℂ)+L*(density S x:ℂ))*ψ x) x

lemma clockFactor_jet (G : Background R k U0 S U τ) {x : ℝ} (rx : R<x) :
    HasDerivAt (clockFactor z τ) (clockFactor z τ x*(z*(S x:ℂ)⁻¹)) x := by
  apply (((G.clock x rx).ofReal_comp.const_mul z).cexp).congr_deriv
  simp only [clockFactor,Complex.ofReal_inv]

lemma staticField_jet (G : Background R k U0 S U τ) (H : Master R z S U h) {x : ℝ} (rx : R<x) :
    HasDerivAt (staticField z τ h) (clockFactor z τ x*(deriv h x+z*(S x:ℂ)⁻¹*h x)) x := by
  apply ((clockFactor_jet G rx).fun_mul (H.field x rx).hasDerivAt).congr_deriv
  ring

lemma staticField_momentum (G : Background R k U0 S U τ) (H : Master R z S U h) {x : ℝ} (rx : R<x) :
    momentum (principal S) (staticField z τ h) x=
      clockFactor z τ x*(momentum (principal S) h x+z*(x:ℂ)^2*h x) := by
  unfold momentum; rw [(staticField_jet G H rx).deriv]
  unfold principal; push_cast; field_simp [Complex.ofReal_ne_zero.mpr (G.positive x rx).ne'] <;> simp only [id_eq] <;> ring

theorem Master.static (G : Background R k U0 S U τ) (H : Master R z S U h) :
    StaticWave R (z^2) S U (staticField z τ h) := by
  refine ⟨fun x e=>(staticField_jet G H e).differentiableAt,?_⟩
  intro x rx
  have j:=((clockFactor_jet (z:=z) G rx).fun_mul ((H.kg x rx).fun_add
    (((((hasDerivAt_id x).ofReal_comp).fun_pow 2).const_mul z).fun_mul (H.field x rx).hasDerivAt)))
  apply (j.congr_of_eventuallyEq ?_).congr_deriv
  · unfold load momentum principal staticField density; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (G.positive x rx).ne'] <;> simp only [id_eq] <;> ring
  · filter_upwards [Ioi_mem_nhds rx] with y e using staticField_momentum G H e

def quotient (f ψ : ℝ→ℂ) (x : ℝ) := ψ x/f x
def bracket (S : ℝ→ℝ) (f ψ : ℝ→ℂ) (x : ℝ) :=
  f x*momentum (principal S) ψ x-ψ x*momentum (principal S) f x
def alphaCoeff (S : ℝ→ℝ) (f : ℝ→ℂ) (x : ℝ) := ((principal S x:ℂ)*(f x)^2)⁻¹
def betaCoeff (S : ℝ→ℝ) (L : ℂ) (f : ℝ→ℂ) (x : ℝ) := L*(density S x:ℂ)*(f x)^2

lemma quotient_jet (G : Background R k U0 S U τ) (H : StaticWave R L S U ψ)
    (F : StaticWave R 0 S U f) {x : ℝ} (rx : R<x) (n : f x≠0) :
    HasDerivAt (quotient f ψ) (alphaCoeff S f x*bracket S f ψ x) x := by
  apply ((H.field x rx).hasDerivAt.fun_div (F.field x rx).hasDerivAt n).congr_deriv
  unfold alphaCoeff bracket momentum
  have p:(principal S x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (mul_pos (sq_pos_of_pos (G.radius.trans rx)) (G.positive x rx)).ne'
  field_simp [n,p] <;> ring

lemma bracket_jet (H : StaticWave R L S U ψ) (F : StaticWave R 0 S U f) {x : ℝ} (rx : R<x) (n : f x≠0) :
    HasDerivAt (bracket S f ψ) (betaCoeff S L f x*quotient f ψ x) x := by
  apply (((F.field x rx).hasDerivAt.fun_mul (H.kg x rx)).fun_sub
    ((H.field x rx).hasDerivAt.fun_mul (F.kg x rx))).congr_deriv
  unfold betaCoeff quotient momentum
  field_simp [n]; ring

#print axioms Master.static
#print axioms bracket_jet
end AdS4CFT3.Scalar.Thermal.Jost
