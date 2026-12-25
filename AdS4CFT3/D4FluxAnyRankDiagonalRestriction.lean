import AdS4CFT3.D4FluxTwoFlavorColorLaw
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Complex.Module

/-! # Arbitrary finite color multiplicity: diagonal data separate two-flavor operators

Two general complex matter matrices need not be simultaneously
diagonalizable. Nevertheless a regular compact color semi-invariant
of fixed determinant weight is uniquely determined by its values on
simultaneous diagonal pairs. The proof first removes the first matrix
by its compact unitary frame. At A=1, testing the second matrix on
Hermitians suffices by complex polynomial continuation along real
lines, and every such Hermitian admits an actual *unitary* spectral
resolution. This is not a false simultaneous-diagonalization claim. -/
noncomputable section
namespace AdS4CFT3.D4FluxAnyRankDiagonalRestriction
open Matrix Complex
open scoped ComplexStarModule
open ABJM (ColorMatrix UN bifundamental)
open D4FluxHolomorphicSingleLetter (Entry)
open D4FluxHolomorphicColorExtension (regular point mat compact_dense substitution)
open D4FluxTwoFlavorColorLaw (P law val reg_value)
theorem real_axis {f g:(Unit→ℂ)→ℂ} (F:regular f) (G:regular g)
    (on:∀t:ℝ,f (fun _=>t)=g (fun _=>t)):∀t:ℂ,f (fun _=>t)=g (fun _=>t) := by
  obtain ⟨p,hp⟩:=F;obtain ⟨q,hq⟩:=G
  have eq:p=q:=by
    apply MvPolynomial.funext_set (fun _:Unit=>Set.range Complex.ofReal) (fun _=>Set.infinite_range_of_injective Complex.ofReal_injective)
    intro v hv;obtain ⟨t,ht⟩:=hv () (Set.mem_univ ())
    have cv:v=fun _=>(t:ℂ):=funext fun u=>by cases u;exact ht.symm
    rw [hp,hq,cv,on]
  intro t;rw [←hp,←hq,eq]
theorem hermitian_dense {n:ℕ} {f g:(Entry n→ℂ)→ℂ} (F:regular f) (G:regular g)
    (herm:∀A:ColorMatrix n,A.IsHermitian→f (point A)=g (point A)) (A:ColorMatrix n):
    f (point A)=g (point A) := by
  let X:ColorMatrix n:=realPart A
  let Y:ColorMatrix n:=imaginaryPart A
  let line (t:ℂ):ColorMatrix n:=X+t•Y
  have atI:line Complex.I=A:=realPart_add_I_smul_imaginaryPart A
  have entries (e:Entry n):regular (fun v:Unit→ℂ=>point (line (v ())) e):=by
    exact D4FluxHolomorphicColorExtension.add (D4FluxHolomorphicColorExtension.const _)
      (D4FluxHolomorphicColorExtension.mul (D4FluxHolomorphicColorExtension.coord ()) (D4FluxHolomorphicColorExtension.const _))
  have realH (t:ℝ):(line t).IsHermitian:=by
    change star (X+(t:ℂ)•Y)=_
    rw [star_add,star_smul,show star X=X from (realPart A).property,show star Y=Y from (imaginaryPart A).property]
    simp [line]
  rw [←atI];apply real_axis (substitution F entries) (substitution G entries) (fun t=>herm _ (realH t))
theorem left_slice_regular {n:ℕ} (F:P n) (B:ColorMatrix n):regular (fun x=>val F (mat x) B):=
  reg_value F _ _ (fun i j=>D4FluxHolomorphicColorExtension.coord (i,j)) (fun _ _=>D4FluxHolomorphicColorExtension.const _)
theorem right_slice_regular {n:ℕ} (F:P n) (A:ColorMatrix n):regular (fun x=>val F A (mat x)):=
  reg_value F _ _ (fun _ _=>D4FluxHolomorphicColorExtension.const _) (fun i j=>D4FluxHolomorphicColorExtension.coord (i,j))
theorem unit_character {n:ℕ} (U:UN n):D4FluxGNOStackBifundamental.character U U=1:=by
  have eq:=congrArg Matrix.det (Unitary.coe_mul_star_self U)
  simpa [D4FluxGNOStackBifundamental.character,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose] using eq
theorem identity_chart {n p:ℕ} {F G:P n} (hf:law p F) (hg:law p G)
    (diagonal:∀v:Fin n→ℂ,val F 1 (Matrix.diagonal v)=val G 1 (Matrix.diagonal v))
    (B:ColorMatrix n):val F 1 B=val G 1 B := by
  apply hermitian_dense (right_slice_regular F 1) (right_slice_regular G 1) _ B
  intro A HA
  let U:=HA.eigenvectorUnitary
  let v:Fin n→ℂ:=Complex.ofReal ∘ HA.eigenvalues
  have d:bifundamental (U,U) (Matrix.diagonal v)=A:=HA.spectral_theorem.symm
  have one:bifundamental (U,U) (1:ColorMatrix n)=1:=by simp [bifundamental]
  have f:=hf U U 1 (Matrix.diagonal v)
  have g:=hg U U 1 (Matrix.diagonal v)
  change val F 1 A=val G 1 A
  rw [d,one,unit_character,one_pow,one_mul] at f g;rw [f,g,diagonal]
theorem determines {n p:ℕ} {F G:P n} (hf:law p F) (hg:law p G)
    (diag:∀v:Fin n→ℂ,val F 1 (diagonal v)=val G 1 (diagonal v)):F=G := by
  have all (A B:ColorMatrix n):val F A B=val G A B:=by
    apply compact_dense (left_slice_regular F B) (left_slice_regular G B) _ A
    intro U
    change val F U.val B=val G U.val B
    have f:=hf U 1 1 (star U.val*B);have g:=hg U 1 1 (star U.val*B)
    have eq:=identity_chart hf hg diag (star U.val*B)
    simpa [bifundamental,←Matrix.mul_assoc] using (f.trans ((congrArg (_*·) eq).trans g.symm))
  apply MvPolynomial.funext;intro x
  simpa [val,D4FluxTwoFlavorColorLaw.packs] using all (D4FluxTwoFlavorColorLaw.first x) (D4FluxTwoFlavorColorLaw.second x)
end AdS4CFT3.D4FluxAnyRankDiagonalRestriction
#print axioms AdS4CFT3.D4FluxAnyRankDiagonalRestriction.determines
