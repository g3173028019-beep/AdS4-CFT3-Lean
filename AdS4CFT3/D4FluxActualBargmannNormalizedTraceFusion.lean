import AdS4CFT3.D4FluxActualBargmannTraceWordContractions
import AdS4CFT3.D4FluxActualNormalizedBargmannOrbitProducts

/-! # Exact normalized single-output trace fusion in the Bargmann model

A positive mixed row trace has genuine Gaussian norm squared
N times its mixed factorial. Normalize using the true square
root. The matrix element of a product of arbitrary normalized
positive traces against one normalized output trace vanishes
unless the output row equals the sum of all inputs. When it
does not vanish it is exactly the square root of the output
norm divided by the product of the input square roots.
For two input traces the exact N dependence is N^{-1/2}.
That power is specific to this *independent diagonal Gaussian*
model; it is not the large-N N^{-3/4} normalization of the
interacting ABJM single-particle CFT OPE. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannNormalizedTraceFusion
open MvPolynomial
open scoped ComplexConjugate
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualUniversalTraceCollisionRelations (Letter plus traceMap)
open D4FluxActualTraceCollisionNormalForm (word)
open D4FluxActualMultiflavorResidualRing (trace)
open D4FluxActualBargmannPolynomialGram (gram)
open D4FluxActualNormalizedBargmannOrbitProducts (gram_scaled)
open D4FluxActualBargmannTraceWordContractions (rowFact rowFact_pos totalRows actual_trace_product exact_single_trace_word exact_single_trace_pair)
variable {k m:ℕ}
def normSq (N:ℕ) (r:Letter k):ℝ:=(N:ℝ)*(rowFact r.val:ℝ)
def amplitude (N:ℕ) (r:Letter k):ℝ:=Real.sqrt (normSq N r)
def normalization (N:ℕ) (r:Letter k):ℂ:=((amplitude N r)⁻¹:ℝ)
def normalizedTrace (N:ℕ) (r:Letter k):Polys N:=normalization N r • trace r.val
theorem amplitude_pos {N:ℕ} (hN:0<N) (r:Letter k):0<amplitude N r:=
  Real.sqrt_pos_of_pos (mul_pos (by exact_mod_cast hN) (by exact_mod_cast rowFact_pos r.val))
theorem normalization_conj (N:ℕ) (r:Letter k):conj (normalization N r)=normalization N r:=Complex.conj_ofReal _
theorem amplitude_sq (N:ℕ) (r:Letter k):amplitude N r^2=normSq N r:=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
theorem normalized_pair {N:ℕ} (hN:0<N) (r s:Letter k):
    gram (normalizedTrace N r) (normalizedTrace N s)=if r=s then 1 else 0:=by
  rw [normalizedTrace,normalizedTrace,gram_scaled,normalization_conj,exact_single_trace_pair]
  by_cases H:r=s
  · subst s
    rw [if_pos rfl,if_pos rfl]
    unfold normalization
    have E:=amplitude_sq N r
    have P:=amplitude_pos hN r
    norm_cast
    field_simp [P.ne']
    simpa [normSq,Nat.cast_mul] using E.symm
  · simp [H]
theorem actual_normalized_word (N:ℕ) (v:Fin m→Letter k):
    (∏j:Fin m,normalizedTrace N (v j))=
      (∏j:Fin m,normalization N (v j)) • traceMap N k (word v):=by
  simp_rw [normalizedTrace,smul_eq_C_mul,Finset.prod_mul_distrib,←map_prod,actual_trace_product]
theorem single_output_normalized {N:ℕ} (hN:0<N) (r:Letter k) (v:Fin m→Letter k):
    gram (normalizedTrace N r) (∏j:Fin m,normalizedTrace N (v j))=
      if r.val=totalRows v then (amplitude N r:ℂ)*(∏j:Fin m,normalization N (v j)) else 0:=by
  rw [normalizedTrace,actual_normalized_word,gram_scaled,normalization_conj,exact_single_trace_word]
  by_cases H:r.val=totalRows v
  · rw [if_pos H,if_pos H]
    have E:(normalization N r)*((N:ℂ)*(rowFact r.val:ℂ))=(amplitude N r:ℂ):=by
      have P:=amplitude_pos hN r
      have S:=amplitude_sq N r
      unfold normalization
      norm_cast
      field_simp [P.ne']
      simpa [normSq,Nat.cast_mul] using S.symm
    rw [mul_comm (normalization N r),mul_assoc,E,mul_comm]
  · simp [H]
theorem amplitude_factor (N:ℕ) (r:Letter k):
    amplitude N r=Real.sqrt (N:ℝ)*Real.sqrt (rowFact r.val:ℝ):=by
  unfold amplitude normSq
  exact Real.sqrt_mul (Nat.cast_nonneg _) _
theorem two_to_one_fusion {N:ℕ} (hN:0<N) (r s:Letter k):
    (Real.sqrt (N:ℝ):ℂ)*
      gram (normalizedTrace N (plus r s)) (normalizedTrace N r*normalizedTrace N s)=
      ((Real.sqrt (rowFact (plus r s).val:ℝ)/
        (Real.sqrt (rowFact r.val:ℝ)*Real.sqrt (rowFact s.val:ℝ)):ℝ):ℂ):=by
  let v:Fin 2→Letter k:=![r,s]
  have E:=single_output_normalized hN (plus r s) v
  have T:(plus r s).val=totalRows v:=by simp [plus,totalRows,v,Fin.sum_univ_two]
  rw [if_pos T,Fin.prod_univ_two,Fin.prod_univ_two] at E
  change gram (normalizedTrace N (plus r s)) (normalizedTrace N r*normalizedTrace N s)=
    (amplitude N (plus r s):ℂ)*(normalization N r*normalization N s) at E
  rw [E]
  have P:0<Real.sqrt (N:ℝ):=Real.sqrt_pos_of_pos (by exact_mod_cast hN)
  have R:0<Real.sqrt (rowFact r.val:ℝ):=Real.sqrt_pos_of_pos (by exact_mod_cast rowFact_pos r.val)
  have S:0<Real.sqrt (rowFact s.val:ℝ):=Real.sqrt_pos_of_pos (by exact_mod_cast rowFact_pos s.val)
  unfold normalization
  simp_rw [amplitude_factor]
  norm_cast
  field_simp [P.ne',R.ne',S.ne'] <;>ring
end AdS4CFT3.D4FluxActualBargmannNormalizedTraceFusion
#print axioms AdS4CFT3.D4FluxActualBargmannNormalizedTraceFusion.single_output_normalized
#print axioms AdS4CFT3.D4FluxActualBargmannNormalizedTraceFusion.two_to_one_fusion
