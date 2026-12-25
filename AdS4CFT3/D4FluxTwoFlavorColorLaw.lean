import AdS4CFT3.D4FluxHolomorphicColorExtension

/-! # Microscopic compact Gauss character on a pair of chiral matrices

Different SU(2)-flavor components share both color frames. An arbitrary
joint polynomial in their 2n² complex entries covariant under the
physical unitary group has an exact polynomial transformation law even
for *singular* complex left or right color matrices. The transformations
here are auxiliary polynomial identities, not physical gauge orbits of
an arbitrary singular configuration. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoFlavorColorLaw
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental)
open D4FluxHolomorphicSingleLetter (Entry)
open D4FluxHolomorphicColorExtension (regular point mat compact_dense substitution)
open D4FluxGNOStackBifundamental (character)
abbrev Ind (n:ℕ):=Bool×Entry n
abbrev P (n:ℕ):=MvPolynomial (Ind n) ℂ
def inputs {n:ℕ} (A B:ColorMatrix n) (t:Ind n):ℂ:=if t.1 then B t.2.1 t.2.2 else A t.2.1 t.2.2
def val {n:ℕ} (F:P n) (A B:ColorMatrix n):ℂ:=MvPolynomial.eval (inputs A B) F
def first {n:ℕ} (x:Ind n→ℂ):ColorMatrix n:=fun i j=>x (false,(i,j))
def second {n:ℕ} (x:Ind n→ℂ):ColorMatrix n:=fun i j=>x (true,(i,j))
theorem packs {n:ℕ} (x:Ind n→ℂ):inputs (first x) (second x)=x:=by
  funext ⟨s,i,j⟩;cases s <;>rfl
theorem reg_value {ι:Type*} {n:ℕ} (F:P n) (A B:(ι→ℂ)→ColorMatrix n)
    (L:∀i j,regular (fun x=>A x i j)) (R:∀i j,regular (fun x=>B x i j)):
    regular (fun x=>val F (A x) (B x)) := by
  apply substitution (f:=fun y=>MvPolynomial.eval y F) (g:=fun x=>inputs (A x) (B x)) ⟨F,fun _=>rfl⟩
  rintro ⟨s,i,j⟩;cases s
  · exact L i j
  · exact R i j
theorem reg_product {ι:Type*} {n:ℕ} (A B:(ι→ℂ)→ColorMatrix n)
    (L:∀i j,regular (fun x=>A x i j)) (R:∀i j,regular (fun x=>B x i j)) (i j:Fin n):
    regular (fun x=>(A x*B x) i j) :=
  D4FluxHolomorphicColorExtension.sum fun k=>D4FluxHolomorphicColorExtension.mul (L i k) (R k j)
def law {n:ℕ} (p:ℕ) (F:P n):Prop:=∀(U V:UN n) (A B:ColorMatrix n),
  val F (bifundamental (U,V) A) (bifundamental (U,V) B)=character U V^p*val F A B
theorem left_complex {n p:ℕ} {F:P n} (H:law p F) (A B L:ColorMatrix n):
    val F (L*A) (L*B)=L.det^p*val F A B := by
  let m: (Entry n→ℂ)→ColorMatrix n:=mat
  have M:∀i j,regular (fun x=>m x i j):=fun i j=>D4FluxHolomorphicColorExtension.coord (i,j)
  have fixed (X:ColorMatrix n):∀i j,regular (fun _:Entry n→ℂ=>X i j):=fun i j=>D4FluxHolomorphicColorExtension.const _
  apply compact_dense (f:=fun x=>val F (m x*A) (m x*B))
    (g:=fun x=>(m x).det^p*val F A B) _ _ _ L
  · exact reg_value F _ _ (reg_product _ _ M (fixed A)) (reg_product _ _ M (fixed B))
  · exact D4FluxHolomorphicColorExtension.mul (D4FluxHolomorphicColorExtension.pw
      (D4FluxHolomorphicColorExtension.reg_det n) p) (D4FluxHolomorphicColorExtension.const _)
  · intro U
    have MM:m (point U.val)=U.val:=by ext i j;rfl
    rw [MM]
    simpa [bifundamental,character] using H U 1 A B
theorem right_complex {n p:ℕ} {F:P n} (H:law p F) (A B R:ColorMatrix n):
    val F (A*R) (B*R)=R.det^p*val F A B := by
  let m:(Entry n→ℂ)→ColorMatrix n:=mat
  have M:∀i j,regular (fun x=>m x i j):=fun i j=>D4FluxHolomorphicColorExtension.coord (i,j)
  have fixed (X:ColorMatrix n):∀i j,regular (fun _:Entry n→ℂ=>X i j):=fun i j=>D4FluxHolomorphicColorExtension.const _
  apply compact_dense (f:=fun x=>val F (A*m x) (B*m x))
    (g:=fun x=>(m x).det^p*val F A B) _ _ _ R
  · exact reg_value F _ _ (reg_product _ _ (fixed A) M) (reg_product _ _ (fixed B) M)
  · exact D4FluxHolomorphicColorExtension.mul (D4FluxHolomorphicColorExtension.pw
      (D4FluxHolomorphicColorExtension.reg_det n) p) (D4FluxHolomorphicColorExtension.const _)
  · intro U
    have E:=H 1 (star U) A B
    change val F (1*A*star (star U.val)) (1*B*star (star U.val))=
      ((1:ColorMatrix n).det*star ((star U.val).det))^p*val F A B at E
    have MM:m (point U.val)=U.val:=by ext i j;rfl
    rw [MM]
    simpa [Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose] using E
theorem both {n p:ℕ} {F:P n} (H:law p F) (L R A B:ColorMatrix n):
    val F (L*A*R) (L*B*R)=(L.det*R.det)^p*val F A B := by
  rw [right_complex H,left_complex H,mul_pow];ring
end AdS4CFT3.D4FluxTwoFlavorColorLaw
#print axioms AdS4CFT3.D4FluxTwoFlavorColorLaw.both
