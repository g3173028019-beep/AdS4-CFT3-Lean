import AdS4CFT3.TwistedABJMCyclicResolvedChiralMode
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # Actual transverse chiral resonance contributes only a simple pole per color
The three Fourier components of one microscopic ABJM chiral are not
independently singular entries. At any nontrivial character l the
row operation H↦H−z^l L removes *both* poles in that high-color row
without approximating z by a root of unity. Clearing one low row,
not both rows, then gives a denominator-free matrix for each selected
chiral. Regular remainders may include the other three flavors and
off-diagonal edges: this does not assert that those are bounded on
a physical saddle. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Matrix Complex
variable {d:ℕ}{ω:ℂ}

def reverseFrequency {d:ℕ}(l:Fin d)(hl:0<l.val):Fin d:=⟨d-l.val,by omega⟩

theorem two_charge_rows (h:IsPrimitiveRoot ω d)(hd:0<d){z:ℂ}(safe:z^d≠1)(l:Fin d)(hl:0<l.val):
    z^l.val*filteredSlope ω z d l.val=filteredSlope ω z d 0 ∧
    filteredSlope ω z d (reverseFrequency l hl).val-z^l.val*filteredSlope ω z d 0=(d:ℂ)*z^l.val:=by
  have e:z^l.val*z^(d-l.val)=z^d:=by rw [←pow_add,show l.val+(d-l.val)=d by omega]
  have e':d-(reverseFrequency l hl).val=l.val:=by unfold reverseFrequency;dsimp;omega
  have nz:1-z^d≠0:=sub_ne_zero.mpr (Ne.symm safe)
  rw [actual_chiral_character h hd safe l,neutral_chiral_mode h hd safe,
    actual_chiral_character h hd safe (reverseFrequency l hl),e']
  constructor
  · rw [←mul_div_assoc]
    apply congrArg (fun w:ℂ=>w/(1-z^d))
    linear_combination (d:ℂ)*e
  · field_simp [nz] <;>ring

theorem single_divisor_principal_minor (h:IsPrimitiveRoot ω d)(hd:0<d){z:ℂ}(safe:z^d≠1)(l:Fin d)(hl:0<l.val):
    filteredSlope ω z d l.val*filteredSlope ω z d (reverseFrequency l hl).val-(filteredSlope ω z d 0)^2=
      (d:ℂ)*filteredSlope ω z d 0:=by
  obtain ⟨a,b⟩:=two_charge_rows h hd safe l hl
  linear_combination (filteredSlope ω z d l.val)*b+((d:ℂ)+filteredSlope ω z d 0)*a

variable {J:Type*}[Fintype J]
abbrev PairMatrix (J:Type*):=Matrix (J⊕J) (J⊕J) ℂ

def transverseSitePoles (ω:ℂ)(d:ℕ)(l:Fin d)(hl:0<l.val)(z σ:J→ℂ):PairMatrix J:=
  fromBlocks (diagonal (fun i=> -σ i*filteredSlope ω (z i) d 0))
    (diagonal (fun i=>σ i*filteredSlope ω (z i) d l.val))
    (diagonal (fun i=> -σ i*filteredSlope ω (z i) d (reverseFrequency l hl).val))
    (diagonal (fun i=>σ i*filteredSlope ω (z i) d 0))
def removeHigh (q:J→ℂ):PairMatrix J:=fromBlocks 1 0 (-diagonal q) 1
def clearLow (den:J→ℂ):PairMatrix J:=fromBlocks (diagonal den) 0 0 1
def regularizedSitePoles (d:ℕ)(l:Fin d)(z σ:J→ℂ):PairMatrix J:=
  fromBlocks (diagonal (fun i=> -σ i*d*(z i)^d))
    (diagonal (fun i=>σ i*d*(z i)^(d-l.val))) (diagonal (fun i=> -σ i*d*(z i)^l.val)) 0

theorem cleared_actual_pole_rows (h:IsPrimitiveRoot ω d)(hd:0<d)(l:Fin d)(hl:0<l.val)(z σ:J→ℂ)
    (safe:∀i,(z i)^d≠1):
    clearLow (fun i=>1-(z i)^d)*(removeHigh (fun i=>(z i)^l.val)*transverseSitePoles ω d l hl z σ)=
      regularizedSitePoles d l z σ:=by
  have de0(i:J):(1-(z i)^d)*filteredSlope ω (z i) d 0=(d:ℂ)*(z i)^d:=by
    rw [neutral_chiral_mode h hd (safe i)];field_simp [sub_ne_zero.mpr (Ne.symm (safe i))]
  have de1(i:J):=(cleared_transverse_chiral h hd (safe i) l)
  have high(i:J):(-((z i)^l.val))*(-σ i*filteredSlope ω (z i) d 0)+
      -σ i*filteredSlope ω (z i) d (reverseFrequency l hl).val= -σ i*d*(z i)^l.val:=by
    linear_combination -σ i*(two_charge_rows h hd (safe i) l hl).2
  have both(i:J):(-((z i)^l.val))*(σ i*filteredSlope ω (z i) d l.val)+σ i*filteredSlope ω (z i) d 0=0:=by
    linear_combination -σ i*(two_charge_rows h hd (safe i) l hl).1
  simp only [clearLow,removeHigh,transverseSitePoles,regularizedSitePoles,Matrix.fromBlocks_multiply,
    zero_mul,mul_zero,zero_add,add_zero,one_mul,neg_mul,Matrix.diagonal_mul_diagonal]
  ext p q
  rcases p with i|i <;>rcases q with j|j <;>simp only [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.add_apply,Matrix.neg_apply,Matrix.zero_apply]
  all_goals by_cases eq:i=j
  all_goals first
    | subst j;simp only [Matrix.diagonal_apply_eq];first
        | linear_combination -σ i*de0 i
        | linear_combination σ i*de1 i
        | linear_combination high i
        | linear_combination both i
    | simp [Matrix.diagonal_apply,eq]

/-- Determinant-one high shear and the diagonal low-row scaling yield
a product of just m divisors for m selected color tails. Unlike a
row-by-row triangle estimate this identity retains their cancellations. -/
theorem one_divisor_each_color (h:IsPrimitiveRoot ω d)(hd:0<d)(l:Fin d)(hl:0<l.val)
    (z σ:J→ℂ)(safe:∀i,(z i)^d≠1)(R:PairMatrix J):
    (∏i:J,(1-(z i)^d))*(R+transverseSitePoles ω d l hl z σ).det=
       (clearLow (fun i=>1-(z i)^d)*(removeHigh (fun i=>(z i)^l.val)*R)+regularizedSitePoles d l z σ).det:=by
  rw [←cleared_actual_pole_rows h hd l hl z σ safe,←Matrix.mul_add,←Matrix.mul_add,
    Matrix.det_mul,Matrix.det_mul]
  simp only [clearLow,removeHigh,det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_diagonal,mul_one,one_mul]

#print axioms single_divisor_principal_minor
#print axioms one_divisor_each_color
end AdS4CFT3.Twisted.CyclicSector
