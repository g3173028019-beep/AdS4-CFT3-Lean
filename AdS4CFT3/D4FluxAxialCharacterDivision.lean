import AdS4CFT3.D4FluxSpinEightAxialWeyl
import Mathlib.Algebra.Polynomial.Taylor

/-! # Existence of the finite polynomial axial Weyl character

On the M-theory torus axis every exponent in the normalized SO(8) alternant
is even. Halve it, translate its polynomial to the identity, and compute
the first six Taylor coefficients. Each is an alternating three-row minor
applied to a quadratic in the squared shifted weights and hence vanishes.
This proves exact polynomial divisibility for *all* dominant Spin(8) labels,
including the singular torus point, without assuming an already constructed
character or the existence of a numerical quotient. -/
noncomputable section
namespace AdS4CFT3.D4FluxAxialCharacterDivision
open Polynomial (C X)
open D4FluxElevenDimensionalKKFields (Label chargeBound)
open D4FluxSpinEightAxialWeyl (P minor exponents vandermonde denominator numerator character IsCharacter)
def Dominant (w:Label):Prop:=0≤w.a ∧0≤w.b ∧0≤w.c ∧0≤w.d
def high (w:Label) (i:Fin 4):ℕ:=((exponents w 0+exponents w i)/2).toNat
def low (w:Label) (i:Fin 4):ℕ:=((exponents w 0-exponents w i)/2).toNat
theorem paired (w:Label) (H:Dominant w) (i:Fin 4):
    2*(high w i:ℤ)=exponents w 0+exponents w i ∧2*(low w i:ℤ)=exponents w 0-exponents w i := by
  rcases H with ⟨a,b,c,d⟩
  fin_cases i <;>simp [high,low,exponents,chargeBound,Matrix.cons_val_succ] <;>omega
def folded (w:Label):P:=∑i:Fin 4,C (minor (exponents w) i/768)*(X^(high w i)+X^(low w i))
theorem unfold_axis (w:Label) (H:Dominant w):numerator w=(folded w).comp (X^2) := by
  unfold numerator D4FluxSpinEightAxialWeyl.numeratorK folded;simp only [Polynomial.sum_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.add_comp,Polynomial.pow_comp,Polynomial.X_comp,←pow_mul]
  apply Finset.sum_congr rfl;intro i _
  have E:=paired w H i
  have h:(exponents w 0+exponents w i).toNat=2*high w i:=by omega
  have l:(exponents w 0-exponents w i).toNat=2*low w i:=by omega
  rw [h,l]
def comb :ℕ→ℚ→ℚ
  | 0,_=>1
  | j+1,x=>comb j x*(x-j)/(j+1)
theorem nat_choose (n j:ℕ):(n.choose j:ℚ)=comb j n := by
  induction j with
  | zero=>simp [comb]
  | succ j ih=>
    rw [comb,←ih];apply (eq_div_iff (by positivity : (j:ℚ)+1≠0)).2
    by_cases J:j≤n
    · have E:=congrArg (fun a:ℕ=>(a:ℚ)) (Nat.choose_succ_right_eq n j)
      simpa [Nat.cast_sub J] using E
    · have h:n<j:=by omega
      rw [Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (by omega : n<j+1)]
      simp
def pairedChoose (j:ℕ) (M u:ℚ):ℚ:=comb j ((M+u)/2)+comb j ((M-u)/2)
theorem interpolate (j:Fin 6) (M:ℚ):∃A B E:ℚ,∀u:ℚ,pairedChoose j M u=A+B*u^2+E*u^4 := by
  let A:=pairedChoose j M 0
  let E:=(pairedChoose j M 2-A-4*(pairedChoose j M 1-A))/12
  refine ⟨A,pairedChoose j M 1-A-E,E,?_⟩
  intro u;fin_cases j <;>simp [A,E,pairedChoose,comb] <;>ring
theorem alternation (v:Fin 4→ℤ) (a b c:ℚ):
    (∑i:Fin 4,minor v i*(a+b*(v i:ℚ)^2+c*(v i:ℚ)^4))=0 := by
  simp [minor,vandermonde,Fin.sum_univ_succ,Matrix.cons_val_succ];ring
theorem six_jets (w:Label) (H:Dominant w) (j:Fin 6):
    ((folded w).comp (X+1)).coeff j=0 := by
  let v:=exponents w
  rcases interpolate j (v 0) with ⟨A,B,E,U⟩
  have T (i:Fin 4):((high w i).choose j:ℚ)+((low w i).choose j:ℚ)=A+B*(v i:ℚ)^2+E*(v i:ℚ)^4:=by
    have G:=paired w H i
    have P:(high w i:ℚ)=((v 0:ℚ)+v i)/2:=by apply (eq_div_iff (by norm_num)).2;exact_mod_cast ((mul_comm _ _).trans G.1)
    have Q:(low w i:ℚ)=((v 0:ℚ)-v i)/2:=by apply (eq_div_iff (by norm_num)).2;exact_mod_cast ((mul_comm _ _).trans G.2)
    rw [nat_choose,nat_choose,P,Q];exact U _
  simp only [folded,Polynomial.sum_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.add_comp,Polynomial.pow_comp,Polynomial.X_comp,
    Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_X_add_one_pow,T]
  have Z:=alternation v A B E
  calc
    _=(1/768:ℚ)*∑i:Fin 4,minor v i*(A+B*(v i:ℚ)^2+E*(v i:ℚ)^4):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;dsimp only [v];ring
    _=0:=by rw [Z,mul_zero]
theorem folded_divides (w:Label) (H:Dominant w):(X-1)^6∣folded w := by
  have e:(X^6:P)∣(folded w).comp (X+1):=Polynomial.X_pow_dvd_iff.mpr (fun n N=>six_jets w H ⟨n,N⟩)
  obtain ⟨g,G⟩:=e
  refine ⟨g.comp (X-1),?_⟩
  have C:=congrArg (fun f:P=>f.comp (X-1)) G
  simpa [Polynomial.comp_assoc,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.add_comp] using C
theorem divides (w:Label) (H:Dominant w):denominator∣numerator w := by
  rcases folded_divides w H with ⟨g,G⟩
  refine ⟨g.comp (X^2),?_⟩
  rw [unfold_axis w H,G,Polynomial.mul_comp,Polynomial.pow_comp]
  simp [Polynomial.sub_comp,denominator];ring
theorem isCharacter (w:Label) (H:Dominant w):IsCharacter w (character w):=by
  unfold IsCharacter character D4FluxSpinEightAxialWeyl.IsCharacterK D4FluxSpinEightAxialWeyl.characterK
  rw [mul_comm];exact EuclideanDomain.mul_div_cancel' D4FluxSpinEightAxialWeyl.nonzero (divides w H)
end AdS4CFT3.D4FluxAxialCharacterDivision
#print axioms AdS4CFT3.D4FluxAxialCharacterDivision.isCharacter
