import AdS4CFT3.D4FluxTwoFlavorInvariantCoordinates
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Fixed monopole determinant weight is the true polynomial degree

Each of the three binary-pencil coefficients carries one determinant
character under both nodes. We prove necessity *and* sufficiency of
degree p in those coordinates for a gauge covariant of weight p.
The argument tests a particular complex color matrix after the
already established compact-group polynomial continuation; its scalar
determinant character is not counted twice. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoFlavorHomogeneousWeight
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental)
open D4FluxGNOStackBifundamental (character)
open D4FluxTwoFlavorColorLaw (P law val left_complex)
open D4FluxTwoFlavorDeterminantPencil (M Triple coefficients sectionA sectionB onto linear_change)
open D4FluxTwoFlavorInvariantCoordinates (CoeffPolynomial unique_coordinates)
def dilate (t:ℂ) (Q:CoeffPolynomial):CoeffPolynomial:=
  ∑e∈Q.support,MvPolynomial.monomial e (t^e.degree*Q.coeff e)
theorem coefficient (t:ℂ) (Q:CoeffPolynomial) (e:Fin 3→₀ℕ):
    (dilate t Q).coeff e=t^e.degree*Q.coeff e := by
  classical
  by_cases h:e∈Q.support
  · simp [dilate,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,h]
  · have z:=MvPolynomial.notMem_support_iff.mp h;simp [dilate,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,h,z]
theorem evaluate (t:ℂ) (Q:CoeffPolynomial) (v:Triple):
    MvPolynomial.eval v (dilate t Q)=MvPolynomial.eval (fun i=>t*v i) Q := by
  rw [dilate,map_sum,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl;intro e _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype e _ (fun _=>pow_zero _)]
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finsupp.degree_eq_sum];ring
theorem degree_iff (p:ℕ) (Q:CoeffPolynomial):Q.IsHomogeneous p ↔
    ∀(t:ℂ) (v:Triple),MvPolynomial.eval (fun i=>t*v i) Q=t^p*MvPolynomial.eval v Q := by
  constructor
  · intro h t v;exact h.eval_smul t v
  · intro h
    have E:dilate 2 Q=MvPolynomial.C ((2:ℂ)^p)*Q:=by
      apply MvPolynomial.funext;intro v;rw [evaluate,h,map_mul,MvPolynomial.eval_C]
    intro e he;change Finsupp.weight (fun _:Fin 3=>(1:ℕ)) e=p;rw [←Finsupp.degree_eq_weight_one]
    have eq:=congrArg (fun W:CoeffPolynomial=>W.coeff e) E
    change (dilate 2 Q).coeff e=(MvPolynomial.C ((2:ℂ)^p)*Q).coeff e at eq
    rw [coefficient,MvPolynomial.coeff_C_mul] at eq
    have powers:((2:ℂ)^e.degree)=(2:ℂ)^p:=mul_right_cancel₀ he eq
    exact Nat.pow_right_injective (a:=2) le_rfl (by exact_mod_cast powers)
def stretch (s:ℂ):M:=!![s,0;0,1]
theorem transport (s:ℂ) (v:Triple):coefficients (stretch s*sectionA v) (stretch s*sectionB v)=
    fun i=>s*v i:=by
  have T:=linear_change (stretch s) 1 (sectionA v) (sectionB v)
  simpa [stretch,Matrix.det_fin_two,onto] using T
theorem fixed_degree {p:ℕ} {F:P 2} (H:law p F) (Q:CoeffPolynomial)
    (param:∀A B:M,val F A B=MvPolynomial.eval (coefficients A B) Q):Q.IsHomogeneous p := by
  rw [degree_iff];intro s v
  have t:=left_complex H (sectionA v) (sectionB v) (stretch s)
  rw [param,param,transport,onto] at t;simpa [stretch,det_fin_two] using t
theorem converse {p:ℕ} {F:P 2} (Q:CoeffPolynomial) (d:Q.IsHomogeneous p)
    (param:∀A B:M,val F A B=MvPolynomial.eval (coefficients A B) Q):law p F := by
  intro U V A B;rw [param,param]
  unfold bifundamental;rw [linear_change]
  have c:(U.val.det*(star V.val).det)=character U V:=by
    simp [character,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose]
  rw [c];exact (degree_iff p Q).mp d _ _
theorem classification {p:ℕ} (F:P 2):law p F ↔
    ∃!Q:CoeffPolynomial,Q.IsHomogeneous p ∧ ∀A B:M,val F A B=MvPolynomial.eval (coefficients A B) Q := by
  constructor
  · intro H;obtain ⟨Q,repr,uniq⟩:=unique_coordinates H
    exact ⟨Q,⟨fixed_degree H Q repr,repr⟩,fun S h=>uniq S h.2⟩
  · rintro ⟨Q,⟨d,h⟩,_⟩;exact converse Q d h
end AdS4CFT3.D4FluxTwoFlavorHomogeneousWeight
#print axioms AdS4CFT3.D4FluxTwoFlavorHomogeneousWeight.classification
