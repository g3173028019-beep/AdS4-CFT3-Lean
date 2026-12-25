import AdS4CFT3.M2DunklFiniteNormalizedCubicWard
/-! # Physical rectangular double-trace couplings
The Cauchy convolution initially ranges over the total color-current
degree and a momentum split. Its inactive boundary terms vanish by
their binomial coefficients. Reindexing puts it in the exact rectangular
(n,m) order and binomial convention of Gaiotto–Abajian (2.12);
the order of the two noncommuting operators is never exchanged. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {N:ℕ}

theorem strip_to_window {A:Type*}[AddCommMonoid A] (a b i:ℕ)(hi:i≤a)(f:ℕ→A)
    (lo:∀ s < i,f s=0)(hi':∀s,i+b<s→f s=0):
    ∑s∈range (a+b+1),f s=∑m∈range (b+1),f (i+m):=by
  rw [show a+b+1=i+((b+1)+(a-i)) by omega,Finset.sum_range_add,
    Finset.sum_eq_zero (fun x hx=>lo x (mem_range.mp hx)),zero_add,Finset.sum_range_add,
    Finset.sum_eq_zero (f:=fun x=>f (i+(b+1+x))) (fun x _=>hi' _ (by omega)),add_zero]

def rawCell (N:ℕ)(c:ℂ)(a b i s:ℕ):Endo N:=
  ((((s:ℂ)+1)*(((a+b-s:ℕ):ℂ)+1))*(s.choose i:ℂ)*((a+b-s).choose (a-i):ℂ)) •
    (mixedTrace N c i (s-i)*mixedTrace N c (a-i) ((a+b-s)-(a-i)))

theorem raw_cell_left (c:ℂ)(a b i s:ℕ)(lt:s < i):rawCell N c a b i s=0:=by
  simp [rawCell,Nat.choose_eq_zero_of_lt lt]

theorem raw_cell_right (c:ℂ)(a b i s:ℕ)(hi:i≤a)(lt:i+b<s)(hs:s≤a+b):
    rawCell N c a b i s=0:=by
  have h:a+b-s<a-i:=by omega
  simp [rawCell,Nat.choose_eq_zero_of_lt h]

/-- Printed coefficient of one output current in Eq. (2.12). -/
def rectangleWeight (i m:ℕ):ℂ:=((i+m+1).choose (i+1):ℂ)*((i:ℂ)+1)

theorem words_rectangle_weight (i m:ℕ):
    (((i:ℂ)+m)+1)*((i+m).choose i:ℂ)=rectangleWeight i m:=by
  unfold rectangleWeight;exact_mod_cast Nat.add_one_mul_choose_eq (i+m) i

def rectangleCell (N:ℕ)(c:ℂ)(a b i m:ℕ):Endo N:=
  (rectangleWeight i m*rectangleWeight (a-i) (b-m)) •
    (mixedTrace N c i m*mixedTrace N c (a-i) (b-m))

theorem raw_cell_active (c:ℂ)(a b i m:ℕ)(hi:i≤a)(hm:m≤b):
    rawCell N c a b i (i+m)=rectangleCell N c a b i m:=by
  rw [rawCell,rectangleCell,Nat.add_sub_cancel_left,
    show a+b-(i+m)=(a-i)+(b-m) by omega,Nat.add_sub_cancel_left]
  rw [←words_rectangle_weight,←words_rectangle_weight]
  push_cast;congr 1;ring

/-- Outer sum over remaining positions m, inner over momenta i,
exactly as in the paper. N=0 and a=0 or b=0 need no separate branch. -/
def paperRectangle (N:ℕ)(c:ℂ)(a b:ℕ):Endo N:=
  ∑m∈range (b+1),∑i∈range (a+1),rectangleCell N c a b i m

theorem physical_rectangular_pair (c:ℂ)(a b:ℕ):
    normalizedPair N c (a+b) a=paperRectangle N c a b:=by
  unfold normalizedPair paperRectangle
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (∑s∈range (a+b+1),∑i∈range (a+1),rawCell N c a b i s)=_
  rw [Finset.sum_comm]
  conv_rhs=>rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i hi
  have bound:i≤a:=by have h:=mem_range.mp hi;omega
  let f (s:ℕ):Endo N:=if s≤a+b then rawCell N c a b i s else 0
  have keep(s:ℕ)(hs:s≤a+b):f s=rawCell N c a b i s:=if_pos hs
  have lower(s:ℕ)(hs:s < i):f s=0:=by rw [keep _ (by omega),raw_cell_left _ _ _ _ _ hs]
  have upper(s:ℕ)(hs:i+b<s):f s=0:=by
    by_cases h:s≤a+b
    · rw [keep _ h,raw_cell_right _ _ _ _ _ bound hs h]
    · exact if_neg h
  calc
    _=∑s∈range (a+b+1),f s:=Finset.sum_congr rfl (fun s hs=>(keep s (by have h:=mem_range.mp hs;omega)).symm)
    _=∑m∈range (b+1),f (i+m):=strip_to_window a b i bound f lower upper
    _=_:=by
      apply Finset.sum_congr rfl;intro m hm
      have h:m≤b:=by have t:=mem_range.mp hm;omega
      rw [keep _ (by omega),raw_cell_active _ _ _ _ _ bound h]

theorem physical_cubic_equation_2_12 (c:ℂ)(a b:ℕ)(P:Wave N)(sym:P.IsSymmetric):
    bracket (mixedTrace N c 3 0) (mixedTrace N c a (b+3)) P=
      (3*((b:ℂ)+3)) • mixedTrace N c (a+2) (b+2) P+
      (sigmaTwo c*(((b:ℂ)+3)*(b+2)*(b+1))/4) • mixedTrace N c a b P+
      ((3/2:ℂ)*sigmaThree c*((a+b+3).choose a:ℂ)⁻¹) • paperRectangle N c a b P:=by
  rw [normalized_physical_cubic_row _ _ _ P sym,physical_rectangular_pair]

#print axioms physical_rectangular_pair
#print axioms physical_cubic_equation_2_12
end AdS4CFT3.M2DunklFinite
