import AdS4CFT3.D4FluxActualBargmannOrbitBasisNorm

/-! # Exact normalized finite-N oscillator model product coefficients

Normalize each actual phase/Weyl orbit polynomial by its genuine
positive Gaussian norm. The normalized orbit basis is
orthonormal, and the actual product matrix element is the
integer Cartesian assignment-pair coefficient times the square
root of the output-to-input norm ratio. Both the pairing and
multiplication are actual polynomials with a proved integral
Gram form. This is the specified independent diagonal
Bargmann oscillator model; it is NOT an assertion that the
full interacting ABJM OPE is Gaussian. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualNormalizedBargmannOrbitProducts
open MeasureTheory MvPolynomial
open scoped ComplexConjugate
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualCartesianBargmannMonomials (Config gaussian)
open D4FluxActualBargmannPolynomialGram (gram evalPair)
open D4FluxActualResidualHomogeneousOrbitLabels (Label actualExponent)
open D4FluxActualResidualHilbertSpace (sector representative)
open D4FluxActualResidualOrbitProductConstants (orbitBasis product true_structure_constant count)
open D4FluxActualBargmannOrbitBasisNorm (orbitNorm orbitNorm_pos exact_orbit_gram gram_basis_any)
variable {N k d e:ℕ} [NeZero k]
theorem gram_scaled (a b:ℂ) (F G:Polys N):
    gram (a • F) (b • G)=conj a*b*gram F G:=by
  have E(x:Config N):evalPair (a • F) (b • G) x=(conj a*b)*evalPair F G x:=by
    simp only [evalPair,smul_eq_C_mul,map_mul,eval_C]
    ring
  simp_rw [gram,E]
  rw [integral_const_mul]
def scale (s:Label N k d):ℂ:=((Real.sqrt (orbitNorm s:ℝ))⁻¹:ℝ)
theorem sqrt_pos_norm (s:Label N k d):0<Real.sqrt (orbitNorm s:ℝ):=
  Real.sqrt_pos_of_pos (by exact_mod_cast orbitNorm_pos s)
theorem scale_conj (s:Label N k d):conj (scale s)=scale s:=Complex.conj_ofReal _
theorem scale_squared (s:Label N k d):
    scale s*scale s*(orbitNorm s:ℂ)=1:=by
  have P:(0:ℝ)<Real.sqrt (orbitNorm s:ℝ):=sqrt_pos_norm s
  have E:(Real.sqrt (orbitNorm s:ℝ))^2=(orbitNorm s:ℝ):=Real.sq_sqrt (Nat.cast_nonneg _)
  change (((Real.sqrt (orbitNorm s:ℝ))⁻¹:ℝ):ℂ)*(((Real.sqrt (orbitNorm s:ℝ))⁻¹:ℝ):ℂ)*(orbitNorm s:ℂ)=1
  norm_cast
  field_simp [P.ne']
  nlinarith
def normalized (s:Label N k d):sector N k d:=scale s • orbitBasis s
theorem orthonormal_orbit (s t:Label N k d):
    gram (normalized s).val (normalized t).val=if s=t then 1 else 0:=by
  change gram (scale s • (orbitBasis s).val) (scale t • (orbitBasis t).val)=_
  rw [gram_scaled,scale_conj,exact_orbit_gram]
  by_cases H:s=t
  · subst t
    rw [if_pos rfl,if_pos rfl,scale_squared]
  · simp [H]
theorem exact_scale_ratio (s:Label N k d) (t:Label N k e) (r:Label N k (d+e)):
    scale r*(scale s*scale t)*(orbitNorm r:ℂ)=
      ((Real.sqrt (orbitNorm r:ℝ)/(Real.sqrt (orbitNorm s:ℝ)*Real.sqrt (orbitNorm t:ℝ)):ℝ):ℂ):=by
  have R:=sqrt_pos_norm r
  have S:=sqrt_pos_norm s
  have T:=sqrt_pos_norm t
  have E:(Real.sqrt (orbitNorm r:ℝ))^2=(orbitNorm r:ℝ):=Real.sq_sqrt (Nat.cast_nonneg _)
  unfold scale
  norm_cast
  field_simp [R.ne',S.ne',T.ne']
  nlinarith
theorem actual_normalized_product (s:Label N k d) (t:Label N k e) (r:Label N k (d+e)):
    gram (normalized r).val ((normalized s).val*(normalized t).val)=
      (count s t (actualExponent (representative r)):ℂ)*
        ((Real.sqrt (orbitNorm r:ℝ)/(Real.sqrt (orbitNorm s:ℝ)*Real.sqrt (orbitNorm t:ℝ)):ℝ):ℂ):=by
  change gram (scale r • (orbitBasis r).val)
    ((scale s • (orbitBasis s).val)*(scale t • (orbitBasis t).val))=_
  rw [show (scale s • (orbitBasis s).val)*(scale t • (orbitBasis t).val)=
      (scale s*scale t) • ((orbitBasis s).val*(orbitBasis t).val) by
        rw [smul_mul_assoc,mul_smul_comm,smul_smul],
    gram_scaled,scale_conj]
  have E:=gram_basis_any r (product (orbitBasis s) (orbitBasis t))
  rw [true_structure_constant] at E
  change gram (orbitBasis r).val ((orbitBasis s).val*(orbitBasis t).val)=_ at E
  rw [E,←mul_assoc,exact_scale_ratio]
  ring
end AdS4CFT3.D4FluxActualNormalizedBargmannOrbitProducts
#print axioms AdS4CFT3.D4FluxActualNormalizedBargmannOrbitProducts.orthonormal_orbit
#print axioms AdS4CFT3.D4FluxActualNormalizedBargmannOrbitProducts.actual_normalized_product
