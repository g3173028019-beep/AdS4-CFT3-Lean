import AdS4CFT3.D4FluxPureOrientationIndex
import AdS4CFT3.D4FluxUnitaryMesonColorTrace

/-! # Separating the two matter orientations in the zero-GNO determinant

For arbitrary truncation d, the vector factor is the constant
polynomial given by the full Weyl density. Splitting the matter
oscillators by their electric sign gives the two products U,V.
The coefficient of x² in their product has the exact three pieces
U₂+U₁V₁+V₂. The first and last are the two previously constructed
same-sign subdeterminants; the mixed term must be kept when taking
a gauge trace. Variable x here is the square root of the standard
index fugacity, so its second coefficient has physical weight one. -/
noncomputable section
namespace AdS4CFT3.D4FluxPerturbativeColorPolynomials
open Polynomial (C X)
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell (Flux Modes loop entry maxOcc cost)
open D4FluxNonabelianHolonomyShell (projected division)
open D4FluxIndexHaarProjection (Holonomy probability character)
open D4FluxAnyRankResidualWeylIntegral (Color Root density root)
open D4FluxAbelianAllOrderFock (Local includeAtom positive)
open D4FluxPureOrientationIndex (keep)
abbrev Matter (n d:ℕ):=Fin n×Fin n×Local d
def oneLine {n d:ℕ} (r s:ℂ) (x:Holonomy (Color n)) (a:Matter n d):Polynomial ℂ:=∑j,entry (0:Flux n) 0 r s x (.inl a) j
def half {n:ℕ} (d:ℕ) (o:Bool) (r s:ℂ) (x:Holonomy (Color n)):Polynomial ℂ:=
  ∏a:Matter n d,if a.2.2.1=o then oneLine r s x a else 1
theorem adjoints (n d:ℕ) (r s:ℂ) (x:Holonomy (Color n)):
    (∏a:Root n,∑j,entry (d:=d) (0:Flux n) 0 r s x (.inr a) j)=C (density x) := by
  rw [density,map_prod];apply Finset.prod_congr rfl;intro a _
  have z:cost (d:=d) (0:Flux n) 0 (.inr a)=0:=by simp [cost]
  change (∑j:Fin 2,entry (d:=d) (0:Flux n) 0 r s x (.inr a) j)=_
  simp [Fin.sum_univ_two,entry,z,D4FluxNonabelianOrdinaryIndexShell.letter,D4FluxNonabelianOrdinaryIndexShell.gauge,map_sub];ring
theorem separate (n d:ℕ) (r s:ℂ) (x:Holonomy (Color n)):
    loop d (0:Flux n) 0 r s x=C (density x)*(half d true r s x*half d false r s x) := by
  unfold loop;rw [Fintype.prod_sum_type,adjoints,mul_comm,half,half,←Finset.prod_mul_distrib]
  congr 1;apply Finset.prod_congr rfl;intro a _;cases h:a.2.2.1 <;>simp [h,oneLine]
theorem restricted (n d:ℕ) (o:Bool) (r s:ℂ) (x:Holonomy (Color n)):
    D4FluxIndexModeSubdeterminants.determinant (d:=d) (keep o) (0:Flux n) 0 r s x=C (density x)*half d o r s x := by
  unfold D4FluxIndexModeSubdeterminants.determinant
  rw [Fintype.prod_sum_type];simp only [keep,ite_true,adjoints,beq_iff_eq]
  rw [mul_comm];rfl
theorem line_const {n d:ℕ} (r s:ℂ) (x:Holonomy (Color n)) (a:Matter n d):
    (oneLine r s x a).coeff 0=1 := by
  classical
  rw [oneLine,Polynomial.finsetSum_coeff,Finset.sum_eq_single 0]
  · simp [entry]
  · intro j _ ne;have J:0<j.val:=Nat.pos_of_ne_zero (fun z=>ne (Fin.ext z))
    have b:0<cost (d:=d) (0:Flux n) 0 (.inl a):=by
      rcases a with ⟨i,h,u⟩;simp [cost];exact positive (includeAtom u)
    simp only [entry,Polynomial.coeff_C_mul_X_pow];rw [if_neg (Nat.ne_of_lt (Nat.mul_pos J b))]
  · simp
theorem constant (n d:ℕ) (o:Bool) (r s:ℂ) (x:Holonomy (Color n)):
    (half d o r s x).coeff 0=1 := by
  rw [half,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_prod];apply Finset.prod_eq_one;intro a _
  split_ifs
  · rw [←Polynomial.coeff_zero_eq_eval_zero,line_const]
  · simp
theorem second (U V:Polynomial ℂ) (a:U.coeff 0=1) (b:V.coeff 0=1):
    (U*V).coeff 2=U.coeff 2+U.coeff 1*V.coeff 1+V.coeff 2 := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>U.coeff i*V.coeff j)]
  norm_num [Finset.sum_range_succ,a,b];ring
theorem second_split (n:ℕ) (r s:ℂ) (x:Holonomy (Color n)):
    (loop 2 (0:Flux n) 0 r s x).coeff 2=
      (D4FluxIndexModeSubdeterminants.determinant (d:=2) (keep true) (0:Flux n) 0 r s x).coeff 2+
      density x*((half 2 true r s x).coeff 1*(half 2 false r s x).coeff 1)+
      (D4FluxIndexModeSubdeterminants.determinant (d:=2) (keep false) (0:Flux n) 0 r s x).coeff 2 := by
  rw [separate,restricted,restricted]
  simp only [Polynomial.coeff_C_mul,second _ _ (constant n 2 true r s x) (constant n 2 false r s x)];ring
end AdS4CFT3.D4FluxPerturbativeColorPolynomials
#print axioms AdS4CFT3.D4FluxPerturbativeColorPolynomials.second_split
