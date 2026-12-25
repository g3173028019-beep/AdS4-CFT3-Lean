import AdS4CFT3.ChiralSpinOrbit
import Mathlib.Algebra.Polynomial.Derivative
/-! # Polynomial SU(2) realization of the finite chiral localizing operators
On the degree-≤ℓ affine chart of Sym^ℓ C², J₋=∂, J₊=ℓX−X²∂,
J₃=X∂−ℓ/2. The angular scalar is the actual quadratic Casimir; the
Dirac-type spin coupling is an operator on a pair of polynomials.
This proves the finite matrices used earlier have those operator coefficients.
-/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular
open Polynomial
abbrev Pol := Polynomial ℂ
def jMinus (p : Pol) : Pol := derivative p
def jPlus (l : ℕ) (p : Pol) : Pol := C (l:ℂ)*X*p-X^2*derivative p
def jThree (l : ℕ) (p : Pol) : Pol := X*derivative p-C ((l:ℂ)/2)*p
def casimir (l : ℕ) (p : Pol) : Pol := jThree l (jThree l p)+
  C (1/2:ℂ)*(jPlus l (jMinus p)+jMinus (jPlus l p))
theorem commutator_plus_minus (l : ℕ) (p : Pol) :
    jPlus l (jMinus p)-jMinus (jPlus l p)=C (2:ℂ)*jThree l p := by
  unfold jPlus jMinus jThree
  simp only [derivative_sub,derivative_mul,derivative_C,derivative_X,derivative_X_pow,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,map_ofNat,zero_mul,mul_zero,one_mul,mul_one,
    zero_add,add_zero]
  have h2 : C ((l:ℂ)/2)*2=C (l:ℂ) := by rw [←map_ofNat C 2,←map_mul];congr 1;ring
  linear_combination p*h2
theorem casimir_scalar (l : ℕ) (p : Pol) :
    casimir l p=C (((l:ℂ)/2)*((l:ℂ)/2+1))*p := by
  unfold casimir jThree jPlus jMinus
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_C,derivative_X,derivative_X_pow,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,map_ofNat,zero_mul,mul_zero,one_mul,mul_one,
    zero_add,add_zero,map_add,map_mul,map_one]
  let a := C ((l:ℂ)/2)
  let h := C (1/2:ℂ)
  have hl : C (l:ℂ)=2*a := by unfold a;rw [←map_ofNat C 2,←map_mul];congr 1;ring
  have hh : (2:Pol)*h=1 := by unfold h;rw [←map_ofNat C 2,←map_mul];norm_num
  rw [hl]
  change _=(a*(a+1))*p
  linear_combination (X^2*derivative (derivative p)+X*derivative p-2*a*X*derivative p-a*p)*(-hh)

theorem jMinus_monomial (q : ℕ) : jMinus (X^q) = C (q:ℂ)*X^(q-1) :=
  derivative_X_pow _
theorem jThree_monomial (l q : ℕ) : jThree l (X^q) = C (magnetic l q:ℂ)*X^q := by
  unfold jThree magnetic
  rw [derivative_X_pow]
  cases q with
  | zero => simp
  | succ q => simp only [Nat.succ_sub_one,Nat.cast_add_one,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_ofNat,map_sub,pow_succ];push_cast;ring
theorem jPlus_monomial (l q : ℕ) : jPlus l (X^q) = C ((l:ℂ)-q)*X^(q+1) := by
  unfold jPlus;rw [derivative_X_pow]
  cases q with
  | zero => simp
  | succ q => simp only [Nat.succ_sub_one,Nat.cast_add_one,map_sub,pow_succ];ring
theorem highest_stable (l : ℕ) : jPlus l (X^l)=0 := by simp [jPlus_monomial]
theorem lowest_stable : jMinus (1:Pol)=0 := derivative_one

def scalarPoly (l : ℕ) (d u : ℝ) (p : Pol) : Pol :=
  C 4*casimir l p-C (4*(1-(d:ℂ)))*jThree l p+C ((d:ℂ)^2+(u:ℂ)^2)*p
theorem scalar_monomial (l q : ℕ) (d u : ℝ) :
    scalarPoly l d u (X^q)=C (bosValue l q d u:ℂ)*X^q := by
  unfold scalarPoly;rw [casimir_scalar,jThree_monomial]
  rw [show C (4:ℂ)* (C (((l:ℂ)/2)*((l:ℂ)/2+1))*X^q)-
        C (4*(1-(d:ℂ)))*(C (magnetic l q:ℂ)*X^q)+C ((d:ℂ)^2+(u:ℂ)^2)*X^q =
        C (4*(((l:ℂ)/2)*((l:ℂ)/2+1))-4*(1-(d:ℂ))*(magnetic l q:ℂ)+((d:ℂ)^2+(u:ℂ)^2))*X^q by
          simp only [map_add,map_mul,map_sub];ring]
  unfold bosValue;push_cast;congr 2;ring

/-- Spin-up receives J₋ applied to down; spin-down receives J₊ applied to up.
The diagonal parts give the cartan and spin-frame constants, respectively. -/
def spinPoly (l : ℕ) (α β γ : ℂ) (p : Pol×Pol) : Pol×Pol :=
  (C α*(jThree l p.1+jMinus p.2)+C (β+γ)*p.1,
   C α*(jPlus l p.1-jThree l p.2)+C (γ-β)*p.2)
def ket {l : ℕ} (b : Raw l) : Pol×Pol :=
  if b.1=0 then (X^b.2.val,0) else (0,X^b.2.val)
def atKet {l : ℕ} (a : Raw l) (p : Pol×Pol) : ℂ :=
  if a.1=0 then p.1.coeff a.2.val else p.2.coeff a.2.val
private theorem coeff_lower {l : ℕ} (q r : Fin (l+1)) :
    (jMinus (X^r.val)).coeff q.val = if q.val+1=r.val then (r.val:ℂ) else 0 := by
  rw [jMinus_monomial,coeff_C_mul,coeff_X_pow]
  by_cases hr : r.val=0
  · rw [hr];simp
  · have he : q.val=r.val-1 ↔ q.val+1=r.val := by omega
    by_cases h : q.val+1=r.val
    · simp only [if_pos (he.mpr h),if_pos h,mul_one]
    · simp only [if_neg (mt he.mp h),if_neg h,mul_zero]
private theorem coeff_raise {l : ℕ} (q r : Fin (l+1)) :
    (jPlus l (X^r.val)).coeff q.val = if q.val=r.val+1 then ((l:ℂ)-r.val) else 0 := by
  simp only [jPlus_monomial,coeff_C_mul,coeff_X_pow];split_ifs <;> simp
/-- Matrix entry in the *unpaired product basis*, computed from differential
operators, not from doublet determinants. -/
theorem spinPoly_matrix (l : ℕ) (α β γ : ℂ) (a b : Raw l) :
    atKet a (spinPoly l α β γ (ket b))=productSpinOrbit l α β γ a b := by
  rcases a with ⟨s,q⟩;rcases b with ⟨t,r⟩
  have hz : jThree l 0=0 := by simp [jThree]
  have hl : jPlus l 0=0 := by simp [jPlus]
  have hm : jMinus 0=0 := by simp [jMinus]
  fin_cases s <;> fin_cases t <;>
    simp [atKet,ket,spinPoly,productSpinOrbit,hz,hl,hm,coeff_C_mul,
      coeff_lower,coeff_raise,jThree_monomial,coeff_X_pow,←Fin.ext_iff] <;>
    split_ifs <;> simp_all [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,←Fin.ext_iff] <;> ring_nf <;>
    simp_all [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,←Fin.ext_iff] <;> ring
#print axioms spinPoly_matrix
#print axioms scalar_monomial
end AdS4CFT3.OneLoop.Angular
