import AdS4CFT3.D4FluxNeutralLensDifferential

/-! # Matrix-valued neutral meson on the actual lens space

The Hermitian convention is H_A(z)=z†Az. Its trace-free part is
the same (1,1) sphere harmonic already used for the fifteen
ABJM mesons, with the transpose dictated by the coordinate
convention of the mixed-polynomial dictionary. Between two
holomorphic monomials its exact angular matrix element is the
coefficient of (Tr A+Σ Aᵢⱼ zⱼ∂ᵢ), divided by q+4. -/
noncomputable section
namespace AdS4CFT3.D4FluxNeutralLensSource
open Gravity MeasureTheory ABJM
open scoped ComplexConjugate
open HarmonicNorm (Row lensMon lensMon_mk lensProbability moment weight)
open D4FluxNeutralLensToeplitzKernel (neutral neutral_measurable coordinates integrable)
open D4FluxNeutralLensDifferential (basisPoly exponent exponent_injective generator generator_coeff withTrace trace_free response contact scale)
abbrev Pair:=Fin 4×Fin 4
def source (k:ℕ) [NeZero k] (M:ColorMatrix 4) (x:Lens k):ℂ:=∑u:Pair,M u.1 u.2*neutral k u.1 u.2 x
theorem representative {k:ℕ} [NeZero k] (M:ColorMatrix 4) (s:SevenSphere):
    source k M (Quotient.mk'' s)=∑i,∑j,M i j*(conj (s.val i)*s.val j) := by
  simp only [source,Fintype.sum_prod_type,coordinates]
theorem same_meson {k:ℕ} [NeZero k] (M:ColorMatrix 4) (s:SevenSphere):
    source k M (Quotient.mk'' s)=mixedEval (fun i=>s.val i) (flavorPoly M.transpose) := by
  rw [representative,flavorPoly_eval,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
  simp only [Matrix.transpose_apply,Complex.star_def];ring
theorem harmonic (M:ColorMatrix 4) (H:Matrix.trace M=0):
    mixedTrace (flavorPoly M.transpose)=0 := by rw [flavor_trace_contraction,Matrix.trace_transpose,H];simp
def meson (k:ℕ) [NeZero k] (M:ColorMatrix 4) (H:Matrix.trace M=0):invariantBiforms k 1 1:=
  ⟨⟨⟨flavorPoly M.transpose,flavorPoly_biform _⟩,harmonic M H⟩,by rw [mixed_orbifold_sector,if_pos (by simp)];trivial⟩
theorem realized (k:ℕ) [NeZero k] (M:ColorMatrix 4) (H:Matrix.trace M=0):
    source k M=mixedLensRestriction k 1 1 (meson k M H) := by
  funext x;induction x using Quotient.inductionOn with | _ s=>exact same_meson M s
theorem contact_sum (M:ColorMatrix 4) (a b:Row):
    (∑i,∑j,M i j*contact a b i j)=Matrix.trace M*(basisPoly a).coeff (exponent b) := by
  classical
  by_cases E:a=b
  · subst b;simp [contact,basisPoly,MvPolynomial.coeff_monomial,Matrix.trace,Matrix.diag]
  · simp [contact,basisPoly,MvPolynomial.coeff_monomial,E,Ne.symm E,exponent_injective.eq_iff]
theorem combined (M:ColorMatrix 4) (a b:Row):
    (∑i,∑j,M i j*(response a b i j+contact a b i j))=
    (withTrace M (basisPoly a)).coeff (exponent b) := by
  simp only [withTrace,MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,generator_coeff,mul_add,
    Finset.sum_add_distrib,contact_sum]
theorem integral_matrix {k:ℕ} [NeZero k] (M:ColorMatrix 4) (a b:Row) (A:k∣weight a) (B:k∣weight b):
    ((weight b:ℂ)+4)*(∫x,source k M x*lensMon a A x*conj (lensMon b B x) ∂lensProbability k)=
       (withTrace M (basisPoly a)).coeff (exponent b)*(moment b:ℂ) := by
  have pt (x:Lens k):source k M x*lensMon a A x*conj (lensMon b B x)=
      ∑u:Pair,M u.1 u.2*(neutral k u.1 u.2 x*lensMon a A x*conj (lensMon b B x)):=by
    simp only [source,Finset.sum_mul];apply Finset.sum_congr rfl;intro u _;ring
  simp_rw [pt]
  rw [integral_finsetSum _ (fun u _=>(integrable a b A B u.1 u.2).const_mul _),Finset.mul_sum]
  simp only [integral_const_mul]
  calc
    _=∑u:Pair,M u.1 u.2*((response a b u.1 u.2+contact a b u.1 u.2)*(moment b:ℂ)):=by
      apply Finset.sum_congr rfl;intro u _;rw [mul_left_comm,scale]
    _=_:=by simp only [Fintype.sum_prod_type,←mul_assoc,←Finset.sum_mul,combined]
theorem traceless_amplitude {k:ℕ} [NeZero k] (M:ColorMatrix 4) (T:Matrix.trace M=0) (a b:Row)
    (A:k∣weight a) (B:k∣weight b):
    (∫x,source k M x*lensMon a A x*conj (lensMon b B x) ∂lensProbability k)=
    (generator M (basisPoly a)).coeff (exponent b)*(moment b:ℂ)/((weight b:ℂ)+4) := by
  have h:=integral_matrix M a b A B;rw [trace_free M T] at h
  apply (eq_div_iff (by exact_mod_cast (show (weight b:ℕ)+4≠0 by omega))).mpr
  exact (mul_comm _ _).trans h
end AdS4CFT3.D4FluxNeutralLensSource
#print axioms AdS4CFT3.D4FluxNeutralLensSource.traceless_amplitude
