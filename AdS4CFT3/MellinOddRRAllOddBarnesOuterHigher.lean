import AdS4CFT3.MellinOddRRAllOddBarnesOuterCore
import AdS4CFT3.MellinOddRRAllOddRisingVandermonde
/-!
# Exact outer angular Barnes sums at every higher odd RR shell

For r=u+2 the shifted Gamma ratio is the finite rising
product (j+11/2)_u. Expand it relative to the true
ascending basis (j+1)_i, i≤3. Every resulting term is
a positive reciprocal Gamma tail with a known sum.
This gives a finite exact outer readout for all r≥2,
all angular Taylor indices n, and every physical spin
subsequently extracted from them.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesOuterHigher
open Real Finset
open MellinOddRRAllOddBarnesOuterCore (A Y common outer tailTerm tailAnswer tail_sum gamma_poch shift_one)
open MellinOddRRAllOddBarnesModePolynomial (pref C)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddBarnesColumnGamma (poly)
noncomputable section

theorem gamma_ratio (u j:ℕ):
    Gamma (A (u+2)+j)/Gamma ((j:ℝ)+11/2)=
      (poch ((j:ℚ)+11/2) u:ℝ):=by
  have H:=gamma_poch ((j:ℚ)+11/2) (by positivity) u
  push_cast at H
  unfold A
  push_cast
  rw [show (u:ℝ)+2+7/2+j=j+11/2+u by ring,←H]
  field_simp [(Gamma_pos_of_pos (by positivity:(0:ℝ)<j+11/2)).ne']

theorem finite_poly (r j:ℕ):poly r j=pref r*∑i∈range 4,C r i*poch ((j:ℚ)+1) i:=by
  rw [MellinOddRRAllOddBarnesModePolynomial.actual]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,poch,mul_one]

def T (u i l:ℕ):ℚ:=(u.choose l:ℚ)*poch ((9/2:ℚ)-i) (u-l)

theorem shift_expand (u i j:ℕ):
    Gamma ((j:ℝ)+1)*(poch ((j:ℚ)+1) i:ℝ)*(poch ((j:ℚ)+11/2) u:ℝ)=
      ∑l∈range (u+1),(T u i l:ℝ)*Gamma ((j:ℝ)+i+l+1):=by
  rw [shift_one,
    show (j:ℚ)+11/2=((j:ℚ)+i+1)+(9/2-i) by ring,
    MellinOddRRAllOddRisingVandermonde.addition]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  unfold T
  push_cast
  have H:=gamma_poch ((j:ℚ)+i+1) (by positivity) l
  push_cast at H
  rw [show (j:ℝ)+i+l+1=j+i+1+l by ring,←H]
  ring

def answer (u n:ℕ):ℝ:=common (u+2) n*(pref (u+2):ℝ)*
  (∑i∈range 4,(C (u+2) i:ℝ)*(∑l∈range (u+1),(T u i l:ℝ)*
    tailAnswer ((i:ℝ)+l+1) (Y (u+2) n)))

theorem term (u n j:ℕ):outer (u+2) n j=
    common (u+2) n*(pref (u+2):ℝ)*
    (∑i∈range 4,(C (u+2) i:ℝ)*(∑l∈range (u+1),(T u i l:ℝ)*
      tailTerm ((i:ℝ)+l+1) (Y (u+2) n) j)):=by
  rw [MellinOddRRAllOddBarnesOuterCore.exact,finite_poly]
  push_cast
  rw [show common (u+2) n*((pref (u+2):ℝ)*∑i∈range 4,(C (u+2) i:ℝ)*(poch ((j:ℚ)+1) i:ℝ))*
      Gamma ((j:ℝ)+1)*Gamma (A (u+2)+j)/(Gamma ((j:ℝ)+11/2)*Gamma (Y (u+2) n+j))=
      common (u+2) n*(pref (u+2):ℝ)*
      ((∑i∈range 4,(C (u+2) i:ℝ)*(poch ((j:ℚ)+1) i:ℝ))*
       (Gamma ((j:ℝ)+1)*(Gamma (A (u+2)+j)/Gamma ((j:ℝ)+11/2)) /Gamma (Y (u+2) n+j))) by ring]
  rw [gamma_ratio,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  calc
    _=(C (u+2) i:ℝ)*((Gamma ((j:ℝ)+1)*(poch ((j:ℚ)+1) i:ℝ)*
      (poch ((j:ℚ)+11/2) u:ℝ))/Gamma (Y (u+2) n+j)):=by ring
    _=_:=by
      rw [shift_expand,Finset.sum_div]
      unfold tailTerm
      congr 1
      apply sum_congr rfl
      intro l hl
      rw [show (i:ℝ)+l+1+j=j+i+l+1 by ring]
      ring

theorem summed (u n:ℕ):HasSum (outer (u+2) n) (answer u n):=by
  have H (i:ℕ)(I:i∈range 4)(l:ℕ)(L:l∈range (u+1)):
      HasSum (tailTerm ((i:ℝ)+l+1) (Y (u+2) n))
        (tailAnswer ((i:ℝ)+l+1) (Y (u+2) n)):=by
    apply tail_sum (by positivity)
    have i3:(i:ℝ)≤3:=by exact_mod_cast (show i≤3 by have:=mem_range.mp I;omega)
    have lu:(l:ℝ)≤u:=by exact_mod_cast (show l≤u by have:=mem_range.mp L;omega)
    unfold Y
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) u]
  have inner (i:ℕ)(I:i∈range 4):
      HasSum (fun j=>∑l∈range (u+1),(T u i l:ℝ)*tailTerm ((i:ℝ)+l+1) (Y (u+2) n) j)
        (∑l∈range (u+1),(T u i l:ℝ)*tailAnswer ((i:ℝ)+l+1) (Y (u+2) n)):=
    hasSum_sum (fun l L=>(H i I l L).mul_left (T u i l:ℝ))
  have J:=hasSum_sum (fun i I=>(inner i I).mul_left (C (u+2) i:ℝ))
  unfold answer
  exact (J.mul_left (common (u+2) n*(pref (u+2):ℝ))).congr_fun (term u n)

#print axioms summed
end
end AdS4CFT3.MellinOddRRAllOddBarnesOuterHigher
