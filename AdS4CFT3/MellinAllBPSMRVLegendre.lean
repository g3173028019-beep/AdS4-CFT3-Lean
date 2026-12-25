import AdS4CFT3.MellinAllBPSPairedResidue
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Calculus.Deriv.Add
/-!
# Recover the maximally R-symmetry-violating zeros from the full aabb residues

For the original Mellin tensor at σ=0, τ=1 only the i=0
polarizations remain. Their factorial coefficients are *precisely*
the already normalized shifted Legendre coefficients. The reflection
property at 0 and 1 fixes their first two angular moments, which
derive both MRV zeroes without putting either zero into the sum.
-/
namespace AdS4CFT3.MellinAllBPSMRVLegendre
open Finset Polynomial
open MellinAllBPSPairedResidue (multiplier boson common paired shifted)
open MellinAllBPSExchangeResidue (residue)
noncomputable section

def coeff (h j:ℕ):ℝ:=(-1:ℝ)^j*(h.choose j:ℝ)*((h+j).choose h:ℝ)

theorem as_coefficient (h j:ℕ):multiplier h 0 j=coeff h j:=by
  by_cases H:j≤h
  · have a:(h.choose j:ℝ)*(j.factorial:ℝ)*(h-j).factorial=h.factorial:=by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial H
    have b:((h+j).choose h:ℝ)*(h.factorial:ℝ)*j.factorial=(h+j).factorial:=by
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial h j
    have F:(h.factorial:ℝ)≠0:=by positivity
    have G:(j.factorial:ℝ)≠0:=by positivity
    have J:((h-j).factorial:ℝ)≠0:=by positivity
    simp only [multiplier,Nat.zero_add,if_pos H,Nat.sub_zero,Nat.add_zero,Nat.factorial_zero,
      Nat.cast_one,one_pow,mul_one,coeff]
    rw [←b,←a];field_simp [F,G,J] <;> ring
  · simp [multiplier,coeff,H,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge H)]

def poly (h:ℕ) (x:ℝ):ℝ:=∑j∈range (h+1),coeff h j*x^j
def d1 (h:ℕ) (x:ℝ):ℝ:=∑j∈range (h+1),coeff h j*(j:ℝ)*x^(j-1)
def d2 (h:ℕ) (x:ℝ):ℝ:=∑j∈range (h+1),coeff h j*(j:ℝ)*((j-1:ℕ):ℝ)*x^(j-2)

theorem def_aeval (h:ℕ) (x:ℝ):poly h x=aeval x (shiftedLegendre h):=by
  simp [poly,coeff,shiftedLegendre,map_sum,map_mul]

theorem reflected (h:ℕ) (x:ℝ):poly h x=(-1:ℝ)^h*poly h (1-x):=by
  rw [def_aeval,def_aeval,shiftedLegendre_eval_symm h x]

theorem prime (h:ℕ) (x:ℝ):HasDerivAt (poly h) (d1 h x) x:=by
  apply HasDerivAt.fun_sum
  intro j _
  convert ((hasDerivAt_pow j x).const_mul (coeff h j)) using 1;ring

theorem twice (h:ℕ) (x:ℝ):HasDerivAt (d1 h) (d2 h x) x:=by
  apply HasDerivAt.fun_sum
  intro j _
  convert ((hasDerivAt_pow (j-1) x).const_mul (coeff h j*(j:ℝ))) using 1
  rw [show j-1-1=j-2 by omega];ring

theorem reflect_derivative {f g:ℝ→ℝ} {a:ℝ} (H:∀x,f x=a*f (1-x))
    (D:∀x,HasDerivAt f (g x) x) (x:ℝ):g x=(-a)*g (1-x):=by
  have I:HasDerivAt (fun z:ℝ=>1-z) (-1) x:=by
    simpa only [Pi.sub_def,id_eq,zero_sub] using (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have A:=((D (1-x)).comp x I).const_mul a
  have F:(fun z=>a*f (1-z))=f:=funext (fun z=>(H z).symm)
  change HasDerivAt (fun z=>a*f (1-z)) _ _ at A
  rw [F] at A
  linear_combination (D x).unique A

theorem origin0 (h:ℕ):poly h 0=1:=by
  unfold poly
  rw [sum_eq_single 0]
  · simp [coeff]
  · intro j _ ne;rw [zero_pow ne,mul_zero]
  · simp

theorem origin1 (h:ℕ):d1 h 0= -(h:ℝ)*(h+1):=by
  by_cases z:h=0
  · subst h;norm_num [d1,coeff,Finset.sum_range_succ]
  unfold d1
  rw [sum_eq_single 1]
  · simp [coeff,Nat.choose_succ_self_right]
  · intro j hj ne
    by_cases a:j=0
    · simp [a]
    · rw [zero_pow (by omega: j-1≠0),mul_zero]
  · intro H;exfalso;apply H;exact mem_range.mpr (by omega)

theorem origin2 (h:ℕ):d2 h 0=((h:ℝ)-1)*h*(h+1)*(h+2)/2:=by
  by_cases H:2≤h
  · have j:2*(h.choose 2:ℝ)=(h:ℝ)*(h-1):=by
      have I:2*(h.choose 2:ℝ)=(h:ℝ)*((h-1:ℕ):ℝ):=by exact_mod_cast Nat.two_mul_choose_two h
      rwa [Nat.cast_sub (by omega:1≤h),Nat.cast_one] at I
    have k:2*((h+2).choose h:ℝ)=((h:ℝ)+2)*(h+1):=by
      rw [Nat.choose_symm_add]
      have A:=Nat.two_mul_choose_two (h+2)
      rw [show h+2-1=h+1 by omega] at A
      exact_mod_cast A
    unfold d2
    rw [sum_eq_single 2]
    · simp only [coeff,even_two.neg_one_pow,Nat.cast_ofNat,Nat.reduceSub,Nat.cast_one,pow_zero,mul_one,one_mul]
      linear_combination (norm:=ring) (2*((h+2).choose h:ℝ))*j/2+((h:ℝ)*(h-1))*k/2
    · intro i hi ne
      by_cases z:i<2
      · interval_cases i <;> norm_num
      · rw [zero_pow (by omega:i-2≠0),mul_zero]
    · intro q;exfalso;apply q;exact mem_range.mpr (by omega)
  · have H':h≤1:=by omega
    interval_cases h <;> norm_num [d2,coeff,Finset.sum_range_succ]

theorem endpoint (h:ℕ):
    poly h 1=(-1:ℝ)^h ∧
    d1 h 1=(-1:ℝ)^h*h*(h+1) ∧
    d2 h 1=(-1:ℝ)^h*((h:ℝ)-1)*h*(h+1)*(h+2)/2:=by
  have A:=reflected h 1
  have R:=reflect_derivative (reflected h) (prime h)
  have B:=R 1
  have C:=reflect_derivative R (twice h) 1
  rw [sub_self,origin0,mul_one] at A
  rw [sub_self,origin1] at B
  rw [sub_self,origin2] at C
  exact ⟨A,by linear_combination B,by linear_combination C⟩

def measured (h:ℕ) (T U:ℝ):ℝ:=∑j∈range (h+1),coeff h j*boson h 0 j T U

theorem moment (h:ℕ) (T U:ℝ):measured h T U=
    4*U^2*(d2 h 1+d1 h 1)+(4*(h:ℝ)*(h+1))*T*U*poly h 1-
    4*T*U*d1 h 1-(4*(h:ℝ)*(h+1))*U*d1 h 1:=by
  unfold measured poly d1 d2
  simp only [one_pow,mul_one,mul_add,Finset.mul_sum]
  simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro j _
  cases j with
  | zero=>simp [boson] <;> ring
  | succ j=>simp only [boson,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_zero,Nat.cast_one];ring

theorem both_zeros (h:ℕ) (T U:ℝ):measured h T U=
    2*(-1:ℝ)^h*(h:ℝ)^2*(h+1)^2*U*(U-2):=by
  obtain ⟨A,B,C⟩:=endpoint h
  rw [moment,A,B,C];ring

/-- Direct full σ=0,τ=1 projection of the normalized source across
every radial m, including finite and infinite towers. -/
theorem original_zeros (N:ℝ) {a b h:ℕ} (ab:a≤b) (ha:h≤a) (m:ℕ) (t u:ℝ):
    (∑j∈range (a+1),residue N (paired a b) (2*h) m 0 j t u)=
      common N a b h m*(2*(-1:ℝ)^h*(h:ℝ)^2*(h+1)^2*
        shifted a b u*(shifted a b u-2)):=by
  rw [←both_zeros h (shifted a b t) (shifted a b u)]
  unfold measured
  rw [mul_sum]
  symm
  calc _=∑j∈range (h+1),residue N (paired a b) (2*h) m 0 j t u:=by
         apply sum_congr rfl;intro j _
         rw [MellinAllBPSPairedResidue.factor N ab,as_coefficient];ring
       _=_:=by
         apply sum_subset (Finset.range_mono (by omega))
         intro j hj hj'
         have z:h<j:=by simp only [mem_range] at hj hj';omega
         rw [MellinAllBPSPairedResidue.factor N ab]
         simp [multiplier,Nat.not_le.mpr z]

#print axioms both_zeros
#print axioms original_zeros
end
end AdS4CFT3.MellinAllBPSMRVLegendre
