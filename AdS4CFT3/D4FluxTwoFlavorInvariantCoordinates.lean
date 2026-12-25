import AdS4CFT3.D4FluxTwoFlavorDeterminantPencil

/-! # All rank-two regular doublet covariants factor through the pencil

We prove existence and uniqueness of a polynomial in the three pencil
coefficients for any holomorphic covariant of the physical residual
U(2)×U(2). The explicit section gives algebraic independence including
singular pencils. The dense-open argument requires only a joint minor,
not exclusion of physically legitimate rank-deficient letters. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoFlavorInvariantCoordinates
open Matrix Complex
open D4FluxHolomorphicColorExtension (regular coord const add sub mul substitution principal)
open D4FluxTwoFlavorColorLaw (Ind P val law first second inputs reg_value)
open D4FluxTwoFlavorDeterminantPencil (M Triple coefficients sectionA sectionB onto delta regular_chart)
abbrev CoeffPolynomial:=MvPolynomial (Fin 3) ℂ
theorem det_regular {ι:Type*} {A:(ι→ℂ)→M} (u:∀i j,regular (fun x=>A x i j)):
    regular (fun x=>(A x).det):=by
  simp only [Matrix.det_fin_two];exact sub (mul (u 0 0) (u 1 1)) (mul (u 0 1) (u 1 0))
theorem triples_regular {ι:Type*} (A B:(ι→ℂ)→M) (u:∀i j,regular (fun x=>A x i j))
    (v:∀i j,regular (fun x=>B x i j)) (i:Fin 3):regular (fun x=>coefficients (A x) (B x) i):=by
  fin_cases i
  · exact det_regular u
  · exact sub (sub (add (mul (u 0 0) (v 1 1)) (mul (u 1 1) (v 0 0))) (mul (u 0 1) (v 1 0))) (mul (u 1 0) (v 0 1))
  · exact det_regular v
theorem section_polynomial (F:P 2):regular (fun x:Triple=>val F (sectionA x) (sectionB x)):=by
  apply reg_value
  · intro i j;fin_cases i <;>fin_cases j <;>first | exact const _ | exact coord 0
  · intro i j;fin_cases i <;>fin_cases j <;>first | exact const _ | exact coord 1 |
      (change regular (fun x:Triple=> -(x 2));simpa only [zero_sub] using (sub (const (ι:=Fin 3) 0) (coord (2:Fin 3))))
theorem extends_all {p:ℕ} {F:P 2} (H:law p F) (A B:M):
    val F A B=val F (sectionA (coefficients A B)) (sectionB (coefficients A B)) := by
  let X:=@first 2; let Y:=@second 2
  have u:∀i j,regular (fun x:Ind 2→ℂ=>X x i j):=fun i j=>coord (false,(i,j))
  have v:∀i j,regular (fun x:Ind 2→ℂ=>Y x i j):=fun i j=>coord (true,(i,j))
  have D:regular (fun x=>delta (X x) (Y x)):=sub (mul (u 0 0) (v 1 0)) (mul (v 0 0) (u 1 0))
  have nonempty:∃x,delta (X x) (Y x)≠0:=by
    refine ⟨inputs (sectionA 0) (sectionB 0),?_⟩
    norm_num [delta,X,Y,first,second,inputs,sectionA,sectionB]
  let f (x:Ind 2→ℂ):=val F (X x) (Y x)
  let g (x:Ind 2→ℂ):=val F (sectionA (coefficients (X x) (Y x))) (sectionB (coefficients (X x) (Y x)))
  have h:=principal (f:=f) (g:=g) (reg_value F X Y u v) (substitution (section_polynomial F)
    (triples_regular X Y u v)) D nonempty (fun x h=>regular_chart H _ _ h) (inputs A B)
  exact h
/-- Existence plus uniqueness, not just a family of trial dressings. -/
theorem unique_coordinates {p:ℕ} {F:P 2} (H:law p F):
    ∃!Q:CoeffPolynomial,∀A B:M,val F A B=MvPolynomial.eval (coefficients A B) Q := by
  obtain ⟨S,e⟩:=section_polynomial F
  refine ⟨S,fun A B=>(extends_all H A B).trans (e _).symm,?_⟩
  intro Q h;apply MvPolynomial.funext;intro x
  have q:=h (sectionA x) (sectionB x);rw [onto] at q;exact q.symm.trans (e x).symm
end AdS4CFT3.D4FluxTwoFlavorInvariantCoordinates
#print axioms AdS4CFT3.D4FluxTwoFlavorInvariantCoordinates.unique_coordinates
