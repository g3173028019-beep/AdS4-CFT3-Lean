import AdS4CFT3.M2HiggsRankTwoPBWSymbol
/-! # Faithfulness of the principal symbol as a genuine brane polynomial
The real geometric span is appropriate because the normalized
microscopic operator algebra in the archive is over ℝ. Each
coefficient can be read by restricting to the actual antisymmetric
two-brane slice and taking the corresponding monomial coefficient.
Complexification is not silently dropped from the statement. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwoPBW
open Finset MvPolynomial M2HiggsMixedTrace M2HiggsRankTwo MesonShiftTrace

theorem scalar_actions_agree (a:ℝ)(P:Functions 2):a • P=C (a:ℂ)*P:=by rw [Algebra.smul_def];rfl

def geometricLayer (n:ℕ):(Fin (2*n+1)→ℝ)→ₗ[ℝ]Functions 2 where
  toFun:=realizeLayer n
  map_add' f g:=by
    simp only [realizeLayer,Pi.add_apply,Complex.ofReal_add,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c f:=by
    simp only [realizeLayer,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,map_mul,RingHom.id_apply,
      scalar_actions_agree,Finset.mul_sum,mul_assoc]

def realPrincipal (n:ℕ):Ops→ₗ[ℝ]Functions 2:=(geometricLayer n).comp (layer n)

def geometricIndex (n:ℕ)(r:Fin (2*n+1)):Bool→₀ℕ:=
  Finsupp.single false (2*n-r.val)+Finsupp.single true r.val

theorem indices_separate (n:ℕ):Function.Injective (geometricIndex n):=by
  intro i j eq;apply Fin.ext
  have e:=congrArg (fun f:Bool→₀ℕ=>f true) eq
  simpa [geometricIndex] using e

theorem read_on_cover (n:ℕ)(v:Fin (2*n+1)→ℝ):
    slice (geometricLayer n v)=∑r:Fin (2*n+1),monomial (geometricIndex n r) (v r:ℂ):=by
  change slice (realizeLayer n v)=_
  rw [realizeLayer,map_sum]
  apply Finset.sum_congr rfl;intro r _
  rw [map_mul,map_mul,map_pow,map_pow,read_gap,read_gap,show slice (C (v r:ℂ))=C (v r:ℂ) from slice.commutes _]
  rw [C_mul_X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,mul_one];rfl

theorem polynomial_recovers_row (n:ℕ)(v:Fin (2*n+1)→ℝ)(r:Fin (2*n+1)):
    (slice (geometricLayer n v)).coeff (geometricIndex n r)=(v r:ℂ):=by
  rw [read_on_cover,coeff_sum,Finset.sum_eq_single r]
  · simp [coeff_monomial]
  · intro j _ ne
    have ij:geometricIndex n j≠geometricIndex n r:=fun e=>ne (indices_separate n e)
    simp [coeff_monomial,ij,Ne.symm ij]
  · simp

theorem geometric_layer_faithful (n:ℕ):Function.Injective (geometricLayer n):=by
  intro f g eq;funext r
  have e:=congrArg (fun P:Functions 2=>(slice P).coeff (geometricIndex n r)) eq
  change (slice (geometricLayer n f)).coeff _=(slice (geometricLayer n g)).coeff _ at e
  rw [polynomial_recovers_row,polynomial_recovers_row] at e
  exact Complex.ofReal_injective e

def evenMonomial (n:ℕ)(r:Fin (2*n+1)):Functions 2:=
  (gap false)^(2*n-r.val)*(gap true)^r.val

def realGradedCone (n:ℕ):Submodule ℝ (Functions 2):=Submodule.span ℝ (Set.range (evenMonomial n))

theorem geometric_image (n:ℕ):LinearMap.range (geometricLayer n)=realGradedCone n:=by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    change (∑r:Fin (2*n+1),C (v r:ℂ)*(gap false)^(2*n-r.val)*(gap true)^r.val)∈realGradedCone n
    apply Submodule.sum_mem _;intro r _
    rw [mul_assoc,←scalar_actions_agree]
    exact (realGradedCone n).smul_mem _ (Submodule.subset_span ⟨r,rfl⟩)
  · apply Submodule.span_le.mpr;rintro _ ⟨r,rfl⟩
    use (fun s=>if s=r then 1 else 0)
    change realizeLayer n _=evenMonomial n r
    rw [realizeLayer,Finset.sum_eq_single r]
    · simp [evenMonomial]
    · intro j _ ne;simp [ne]
    · simp

#print axioms geometric_layer_faithful
#print axioms geometric_image
end AdS4CFT3.M2HiggsRankTwoPBW

