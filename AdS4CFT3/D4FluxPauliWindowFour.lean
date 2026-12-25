import AdS4CFT3.D4FluxCubicBosonFermionShell
import AdS4CFT3.D4FluxPerturbativeFirstLetters

/-! # Exact fermion correction at physical weight two

A derivative oscillator beginning above the target degree can be deleted
from a product, not from its unrestricted polynomial. Through doubled grade
four no pair of grade-three fermions survives. Their Pauli factors therefore
combine into one signed linear sum multiplying the degree-one scalar term.
All statements are coefficient identities, valid before integrating the
two compact color nodes and independently of the number of letters. -/
noncomputable section
namespace AdS4CFT3.D4FluxPauliWindowFour
open Polynomial (C X)
open D4FluxUnitChargeScalarPair (boson degree)
open D4FluxCubicBosonFermionShell (pauli)
def Through (d:ℕ) (U V:Polynomial ℂ):Prop:=∀j≤d,U.coeff j=V.coeff j
theorem reflexive (d:ℕ) (U:Polynomial ℂ):Through d U U:=fun _ _=>rfl
theorem transitive {d:ℕ} {U V W:Polynomial ℂ} (a:Through d U V) (b:Through d V W):Through d U W:=
  fun j h=>(a j h).trans (b j h)
theorem multiply {d:ℕ} {U V P Q:Polynomial ℂ} (a:Through d U V) (b:Through d P Q):Through d (U*P) (V*Q) := by
  intro j J;rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
  apply Finset.sum_congr rfl;rintro ⟨i,t⟩ h
  have E:i+t=j:=Finset.mem_antidiagonal.mp h
  rw [a i (by omega),b t (by omega)]
theorem products {d:ℕ} {I:Type*} (S:Finset I) (P Q:I→Polynomial ℂ) (H:∀i∈S,Through d (P i) (Q i)):
    Through d (∏i∈S,P i) (∏i∈S,Q i) := by
  classical
  induction S using Finset.induction with
  | empty=>simp [reflexive]
  | insert i s h ih=>
    simp only [Finset.prod_insert h];exact multiply (H _ (Finset.mem_insert_self _ _)) (ih (fun a A=>H a (Finset.mem_insert_of_mem A)))
theorem discard {d e:ℕ} (H:d<e) (u:ℂ):Through d (1-C u*X^e) 1 := by
  intro j J;rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow,if_neg (by omega),sub_zero]
theorem bose_cut {e d:ℕ} (H:e≤d) (u:ℂ):Through e (boson d u) (boson e u) := by
  intro j J;rw [degree,degree,if_pos (J.trans H),if_pos J]
theorem pairs (u v:ℂ):Through 4 (pauli u*pauli v) (pauli (u+v)) := by
  have E:pauli u*pauli v=pauli (u+v)+C (u*v)*X^6:=by simp [pauli,map_add,map_mul];ring
  intro j J;rw [E,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,if_neg (by omega),add_zero]
def fermions {I:Type*} (S:Finset I) (w:I→ℂ):Polynomial ℂ:=∏i∈S,pauli (w i)
theorem collective {I:Type*} (S:Finset I) (w:I→ℂ):
    Through 4 (fermions S w) (pauli (∑i∈S,w i)) := by
  classical
  induction S using Finset.induction with
  | empty=>simp [fermions,pauli,reflexive]
  | insert i s notin ih=>
    rw [fermions,Finset.prod_insert notin,Finset.sum_insert notin]
    exact transitive (multiply (reflexive 4 _) ih) (pairs _ _)
theorem subtract (B:Polynomial ℂ) (u:ℂ):
    (B*pauli u).coeff 4=B.coeff 4-u*B.coeff 1 := by
  rw [pauli,mul_sub,mul_one,←mul_assoc,Polynomial.coeff_sub,Polynomial.coeff_mul_X_pow',if_pos (by decide)]
  rw [Polynomial.coeff_mul_C];ring
theorem physical {I:Type*} (S:Finset I) (w:I→ℂ) (B:Polynomial ℂ):
    (B*fermions S w).coeff 4=B.coeff 4-(∑i∈S,w i)*B.coeff 1 := by
  rw [(multiply (reflexive 4 B) (collective S w)) 4 le_rfl,subtract]
end AdS4CFT3.D4FluxPauliWindowFour
#print axioms AdS4CFT3.D4FluxPauliWindowFour.physical
