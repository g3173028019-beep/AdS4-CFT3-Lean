import AdS4CFT3.M2AllRankProtectedTraceGramCore
import AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits
import Mathlib.Algebra.MvPolynomial.Coeff

/-! # The original localized protected trace feature is a true matrix coefficient

For the verified arbitrary-rank opposite-null trace Gram's
color edge words, the actual ordinary commuting matrix-entry
trace polynomial has the expected monomial inventory.
Symmetrizing the edge words multiplies each inventory's
coefficient by the strictly positive size of its stabilizer.
Consequently vanishing of every original Gram feature is
equivalent to vanishing of the literal trace polynomial.
No operator lift, quantum F-term, or new physical input.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualProtectedTracePolynomialFeatures
open Finset MvPolynomial
open M2AllRankTraceGram (TraceType Coloring EdgeWord edgeWord symCount traceFeature coefficientVector)
open D4FluxActualFiniteTupleWeylOrbits (bag actual_Weyl_orbit_iff)
variable {N n:ℕ}

abbrev EdgeColor (N:ℕ):=Fin N×Fin N
abbrev MatrixPoly (N:ℕ):=MvPolynomial (EdgeColor N) ℂ

def wordExponent (v:EdgeWord N n):EdgeColor N→₀ℕ:=
  Finsupp.equivFunOnFinite.symm (fun e=>Multiset.count e (bag v).val)

theorem exponent_apply (v:EdgeWord N n) (e:EdgeColor N):
    wordExponent v e=Multiset.count e (bag v).val:=rfl

theorem exponent_eq_iff (u v:EdgeWord N n):
    wordExponent u=wordExponent v↔bag u=bag v:=by
  constructor
  · intro H
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro e
    exact congrArg (fun f:EdgeColor N→₀ℕ=>f e) H
  · intro H
    apply Finsupp.ext
    intro e
    rw [exponent_apply,exponent_apply,H]

theorem exponent_perm (v:EdgeWord N n) (p:TraceType n):
    wordExponent (v∘p)=wordExponent v:=
  (exponent_eq_iff _ _).mpr ((actual_Weyl_orbit_iff _ _).mpr ⟨p,rfl⟩)

theorem symCount_left_perm (u v:EdgeWord N n) (p:TraceType n):
    symCount (u∘p) v=symCount u v:=by
  unfold symCount
  let E:TraceType n≃TraceType n:=Equiv.mulLeft p
  conv_rhs => rw [←Equiv.sum_comp E]
  apply sum_congr rfl
  intro q _
  rfl

theorem symCount_inventory (u v:EdgeWord N n):
    symCount u v=if wordExponent u=wordExponent v then symCount v v else 0:=by
  classical
  by_cases H:wordExponent u=wordExponent v
  · rw [if_pos H]
    obtain ⟨p,rfl⟩:=(actual_Weyl_orbit_iff u v).mp ((exponent_eq_iff u v).mp H)
    exact symCount_left_perm v v p
  · rw [if_neg H]
    unfold symCount
    apply sum_eq_zero
    intro p _
    have Z:u∘p≠v:=by
      intro E
      apply H
      exact (exponent_perm u p).symm.trans (congrArg wordExponent E)
    simp [Z]

theorem stabilizer_pos (v:EdgeWord N n):0<symCount v v:=by
  unfold symCount
  have H:(1:ℝ)≤∑p:TraceType n,if v∘p=v then 1 else 0:=by
    apply le_trans _ (Finset.single_le_sum (f:=fun p:TraceType n=>if v∘p=v then (1:ℝ) else 0) (fun _ _=>by split <;> norm_num) (mem_univ 1))
    simp
  linarith

def literalTrace (s:TraceType n):MatrixPoly N:=
  ∑u:Coloring N n,monomial (wordExponent (edgeWord s u)) (1:ℂ)

def literalOperator (a:TraceType n→ℂ):MatrixPoly N:=
  ∑s:TraceType n,a s • literalTrace s

theorem trace_feature_coeff (s:TraceType n) (v:EdgeWord N n):
    (traceFeature s v:ℂ)=
      (symCount v v:ℂ)*(literalTrace (N:=N) s).coeff (wordExponent v):=by
  classical
  unfold traceFeature literalTrace
  rw [Complex.ofReal_sum,MvPolynomial.coeff_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [symCount_inventory,coeff_monomial]
  by_cases H:wordExponent (edgeWord s u)=wordExponent v
  · simp [H]
  · simp [H,Ne.symm H]

theorem actual_feature_coeff (a:TraceType n→ℂ) (v:EdgeWord N n):
    coefficientVector a v=(symCount v v:ℂ)*(literalOperator a).coeff (wordExponent v):=by
  unfold coefficientVector literalOperator
  rw [MvPolynomial.coeff_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [trace_feature_coeff,MvPolynomial.coeff_smul]
  simp only [smul_eq_mul]
  ring

theorem feature_zero_iff_literal_zero (a:TraceType n→ℂ):
    (∀v:EdgeWord N n,coefficientVector a v=0)↔literalOperator (N:=N) a=0:=by
  classical
  constructor
  · intro H
    ext d
    change (literalOperator (N:=N) a).coeff d=0
    by_cases D:∃v:EdgeWord N n,wordExponent v=d
    · obtain ⟨v,rfl⟩:=D
      have E:=H v
      rw [actual_feature_coeff] at E
      have P:(symCount v v:ℂ)≠0:=by exact_mod_cast (stabilizer_pos v).ne'
      simpa only [MvPolynomial.coeff_zero] using (mul_eq_zero.mp E).resolve_left P
    · unfold literalOperator literalTrace
      simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul]
      apply sum_eq_zero
      intro s _
      have E:(∑u:Coloring N n,(monomial (wordExponent (edgeWord s u)) (1:ℂ):MatrixPoly N).coeff d)=0:=by
        apply sum_eq_zero
        intro u _
        rw [coeff_monomial]
        have V:wordExponent (edgeWord s u)≠d:=fun Z=>D ⟨edgeWord s u,Z⟩
        simp [V,Ne.symm V]
      rw [E,smul_zero]
  · intro H v
    rw [actual_feature_coeff,H]
    simp

end M2ActualProtectedTracePolynomialFeatures
#print axioms AdS4CFT3.M2ActualProtectedTracePolynomialFeatures.feature_zero_iff_literal_zero
