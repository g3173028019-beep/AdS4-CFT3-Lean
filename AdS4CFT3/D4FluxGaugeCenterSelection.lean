import AdS4CFT3.D4FluxPerturbativeFirstLetters
import AdS4CFT3.D4FluxUnitChargeScalarPair
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Relative central U(1) selection of the two-node ABJM Haar integral

Rotating the second compact color node translates the product Haar probability
measure. An angular observable of nonzero relative center weight is therefore
annihilated, even when it is multiplied by the full ordered-root density.
The degree-j piece of any finite product of same-sign scalar creation factors
has center weight j times the sign, with no rank or flavor regularity condition. -/
noncomputable section
namespace AdS4CFT3.D4FluxGaugeCenterSelection
open MeasureTheory
open RankOneBF (T μ ch ch_mean ch_add)
open D4FluxIndexHaarProjection (Holonomy probability character edge at_edge)
open D4FluxAnyRankResidualWeylIntegral (Color density root)
open D4FluxUnitChargeScalarPair (boson degree)
open Polynomial (C X)
def center {n:ℕ} (a:T):Holonomy (Color n):=fun i=>if i.1 then a else 0
def shift {n:ℕ} (a:T) (x:Holonomy (Color n)):=center a+x
def Covariant {n:ℕ} (p:ℤ) (F:Holonomy (Color n)→ℂ):Prop:=
  ∀a x,F (shift a x)=ch p a*F x
theorem edge_charge {n:ℕ} (q:ℤ) (i j:Fin n):
    Covariant q (character (edge (true,j) (false,i) q)) := by
  intro a x;rw [at_edge,at_edge];change ch q ((a+x (true,j))-(0+x (false,i)))=_
  rw [zero_add,add_sub_assoc,ch_add]
theorem density_neutral {n:ℕ} (a:T) (x:Holonomy (Color n)):density (shift a x)=density x := by
  unfold density;apply Finset.prod_congr rfl;intro u _
  simp only [root,at_edge,shift,Pi.add_apply,center];congr 2;abel
theorem scalar {n:ℕ} {p:ℤ} {F:Holonomy (Color n)→ℂ} (H:Covariant p F) (c:ℂ):
    Covariant p (fun x=>c*F x) := by intro a x;dsimp only;rw [H a x];ring
theorem product {n:ℕ} {p q:ℤ} {F G:Holonomy (Color n)→ℂ} (H:Covariant p F) (J:Covariant q G):
    Covariant (p+q) (fun x=>F x*G x) := by
  intro a x;dsimp only;rw [H a x,J a x,AddCircle.fourier_add];ring
theorem haar {n:ℕ} {p:ℤ} {F:Holonomy (Color n)→ℂ} (P:p≠0) (H:Covariant p F):
    (∫x,F x ∂probability (Color n))=0 := by
  obtain ⟨a,A⟩:∃a:T,ch p a≠1:=by
    by_contra! h;have M:=ch_mean p; simpa [h,P] using M
  let z:=∫x,F x ∂probability (Color n)
  have h:z=ch p a*z:=by
    calc
      z=∫x,F (shift a x) ∂probability (Color n):=(integral_add_left_eq_self (μ:=probability (Color n)) F (center a)).symm
      _=∫x,ch p a*F x ∂probability (Color n):=integral_congr_ae (ae_of_all _ (fun x=>H a x))
      _=_:=integral_const_mul _ _
  change z=0
  exact (mul_eq_zero.mp (show (1-ch p a)*z=0 by linear_combination h)).resolve_left (sub_ne_zero.mpr A.symm)
theorem with_density {n:ℕ} {p:ℤ} {F:Holonomy (Color n)→ℂ} (P:p≠0) (H:Covariant p F):
    (∫x,density x*F x ∂probability (Color n))=0 := by
  apply haar (p:=p) P;intro a x;dsimp only;rw [density_neutral,H a x];ring
theorem line_scale (d:ℕ) (u t:ℂ):
    boson d (t*u)=(boson d u).comp (C t*X) := by
  ext j;simp only [degree,Polynomial.comp_C_mul_X_coeff];split_ifs <;>simp [mul_pow,mul_comm]
def distribution {n:ℕ} {I:Type*} (d:ℕ) (S:Finset I) (w:I→Holonomy (Color n)→ℂ)
    (x:Holonomy (Color n)):Polynomial ℂ:=∏i∈S,boson d (w i x)
theorem graded {n:ℕ} {I:Type*} (d j:ℕ) (S:Finset I) (w:I→Holonomy (Color n)→ℂ)
    (q:ℤ) (H:∀i∈S,Covariant q (w i)):
    Covariant ((j:ℤ)*q) (fun x=>(distribution d S w x).coeff j) := by
  intro a x
  have E:distribution d S w (shift a x)=(distribution d S w x).comp (C (ch q a)*X):=by
    rw [distribution,distribution,Polynomial.prod_comp];apply Finset.prod_congr rfl
    intro i hi;rw [H i hi,line_scale]
  dsimp only;rw [E,Polynomial.comp_C_mul_X_coeff,D4FluxAbelianIndexOneLoop.power,mul_comm]
theorem scalar_balance {n:ℕ} {I J:Type*} (d i j:ℕ) (H:i≠j) (S:Finset I) (V:Finset J)
    (a:I→Holonomy (Color n)→ℂ) (b:J→Holonomy (Color n)→ℂ)
    (A:∀u∈S,Covariant 1 (a u)) (B:∀v∈V,Covariant (-1) (b v)):
    (∫x,density x*((distribution d S a x).coeff i*(distribution d V b x).coeff j) ∂probability (Color n))=0 := by
  apply with_density (p:=(i:ℤ)*1+(j:ℤ)*(-1))
  · omega
  · exact product (graded d i S a 1 A) (graded d j V b (-1) B)
end AdS4CFT3.D4FluxGaugeCenterSelection
#print axioms AdS4CFT3.D4FluxGaugeCenterSelection.scalar_balance
