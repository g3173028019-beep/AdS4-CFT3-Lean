import AdS4CFT3.D4FluxUnitChargeScalarPair
import AdS4CFT3.D4FluxRankOneFullCyclic

/-! # The first grade where ordinary trace differs from a scalar Hilbert count

In the single-brane index, through oscillator grade three (weight
3/2), no derivative oscillator can contribute. Four polarized
bosons give their complete symmetric cube; the four opposite
flavor fermions begin at this grade and subtract their actual
holonomy characters. This polynomial computation keeps the gauge
angle until the cyclic projection. It is not the coefficient of
the scalar chiral-ring product. -/
noncomputable section
namespace AdS4CFT3.D4FluxCubicBosonFermionShell
open Polynomial (C X)
open RankOneBF (T ch)
open D4FluxAbelianAllOrderFock (Local fermion flav includeAtom cap deg charge1)
open D4FluxAbelianIndexOneLoop (determinant line)
open D4FluxUnitChargeScalarPair (boson degree)
open D4FluxRankTwoGroundCharacter (chi hom)
def polar (d:ℕ) (u h:ℂ):Polynomial ℂ:=boson d (u*h)*boson d (u⁻¹*h)
theorem polarized (d j:ℕ) (J:j≤d) (u h:ℂ):(polar d u h).coeff j=chi j u*h^j := by
  rw [polar,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i b=>(boson d (u*h)).coeff i*(boson d (u⁻¹*h)).coeff b)]
  simp only [chi,hom,Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi
  have L:i≤j:=by simpa using hi
  rw [degree,degree,if_pos (L.trans J),if_pos ((Nat.sub_le _ _).trans J),mul_pow,mul_pow]
  calc _=(u^i*(u⁻¹)^(j-i))*h^(i+(j-i)):=by rw [pow_add];ring
       _=_:=by rw [Nat.add_sub_of_le L]
def pauli (u:ℂ):Polynomial ℂ:=1-C u*X^3
theorem subtract (B:Polynomial ℂ) (u:ℂ):(B*pauli u).coeff 3=B.coeff 3-u*B.coeff 0 := by
  rw [show B*pauli u=B-C u*(B*X^3) by unfold pauli;ring,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
  have E:(B*X^3).coeff (0+3)=B.coeff 0:=Polynomial.coeff_mul_X_pow B 3 0
  rw [show 0+3=3 by decide] at E;rw [E]
theorem constant (B:Polynomial ℂ) (u:ℂ):(B*pauli u).coeff 0=B.coeff 0 := by
  simp [Polynomial.coeff_zero_eq_eval_zero,pauli]
def base (r s:ℂ) (x:T):Polynomial ℂ:=polar 3 r (ch 1 x)*polar 3 s (ch (-1) x)
def f (o b:Bool) (r s:ℂ) (x:T):ℂ:=
  (if b then (if o then s else r) else (if o then s else r)⁻¹)*ch (if o then 1 else -1) x
theorem scalar_atom (d:ℕ) (o b:Bool) (r s:ℂ) (x:T):
    line (d:=d) (o,false,b,0) r s x=
      boson d ((if b then (if o then r else s) else (if o then r else s)⁻¹)*ch (if o then 1 else -1) x) := by
  rw [D4FluxAbelianIndexOneLoop.range_line];cases o <;>simp [boson,cap,fermion,includeAtom,deg,flav,charge1,
    D4FluxAbelianIndexOneLoop.amp,D4FluxAbelianIndexOneLoop.kind]
theorem fermion_atom (o b:Bool) (r s:ℂ) (x:T):line (d:=3) (o,true,b,0) r s x=pauli (f o b r s x) := by
  rw [D4FluxAbelianIndexOneLoop.fermion_line _ (by rfl)];cases o <;>rfl
theorem factors (r s:ℂ) (x:T):determinant 3 r s x=
    base r s x*pauli (f true true r s x)*pauli (f true false r s x)*pauli (f false true r s x)*pauli (f false false r s x) := by
  unfold determinant;change (∏a:Bool×Bool×Bool×Fin 1,line (d:=3) a r s x)=_
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,Fin.prod_univ_one,scalar_atom,fermion_atom,base,polar,ite_true,Bool.false_eq_true,ite_false];ring
theorem vacuum (r s:ℂ) (x:T):(base r s x).coeff 0=1:=by
  rw [base,Polynomial.mul_coeff_zero,polarized 3 0 (by decide),polarized 3 0 (by decide)];simp [chi,hom]
def cubicFlavor (r s:ℂ) (i:ℕ):ℂ:=chi i r*chi (3-i) s
def q (i:ℕ):ℤ:=(i:ℤ)-((3-i:ℕ):ℤ)
theorem bosonic (r s:ℂ) (x:T):(base r s x).coeff 3=∑i∈Finset.range 4,cubicFlavor r s i*ch (q i) x := by
  rw [base,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>(polar 3 r (ch 1 x)).coeff i*(polar 3 s (ch (-1) x)).coeff j)]
  apply Finset.sum_congr rfl;intro i h;have H:i≤3:=by have u:=Finset.mem_range.mp h;omega
  rw [polarized 3 i H,polarized 3 (3-i) (Nat.sub_le _ _),D4FluxAbelianIndexOneLoop.power,D4FluxAbelianIndexOneLoop.power]
  have Q:q i=(i:ℤ)*1+((3-i:ℕ):ℤ)*(-1):=by unfold q;ring
  rw [Q,AddCircle.fourier_add,cubicFlavor];ring
theorem signed (r s:ℂ) (x:T):(determinant 3 r s x).coeff 3=
    (∑i∈Finset.range 4,cubicFlavor r s i*ch (q i) x)-(s+s⁻¹)*ch 1 x-(r+r⁻¹)*ch (-1) x := by
  rw [factors];simp only [subtract,constant,vacuum,bosonic,f,Bool.false_eq_true,ite_true,ite_false,mul_one];ring
end AdS4CFT3.D4FluxCubicBosonFermionShell
#print axioms AdS4CFT3.D4FluxCubicBosonFermionShell.signed
