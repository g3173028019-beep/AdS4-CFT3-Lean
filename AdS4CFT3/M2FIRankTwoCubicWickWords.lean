import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
/-! # Rank-two cubic trace with the actual six Gaussian pairings
Two ordered null insertions have opposite polarizations. Each cyclic
word in Tr(X³) is a labelled triple of colors; a valid Wick pairing is
a permutation matching each oriented edge to a reversed edge of Tr(Y³).
We keep all nonplanar pairings and all repeated fields. Basic Gaussian
Wick and the localized adjoint covariance are the only physical input. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwoCubic
open Finset Real
abbrev Cycle:=Fin 3→Bool
abbrev Pairing:=Cycle×Cycle×Equiv.Perm (Fin 3)
def next (i:Fin 3):Fin 3:=i+1
def edge (w:Cycle)(i:Fin 3):Bool×Bool:=(w i,w (next i))
def matchPair (u:Pairing):Bool:=
  decide (∀i:Fin 3,edge u.1 i=(edge u.2.1 (u.2.2 i)).swap)
def crossCount (w:Cycle):ℕ:=
  (([0,1,2]:List (Fin 3)).filter (fun i=>decide (edge w i=(false,true)))).length
def weight (h:ℝ)(a:Bool×Bool):ℝ:=if a.1=a.2 then 1 else if a.1=false then 1+h else 1-h

theorem no_double_cross (w:Cycle):crossCount w≤1:=by
  cases h₀:w 0 <;>cases h₁:w 1 <;>cases h₂:w 2 <;>
    norm_num [crossCount,edge,next,h₀,h₁,h₂]

/-- A nonconstant closed length-three path uses precisely one off-diagonal
propagator in each orientation. Their product is 1−h², not (1+h)². -/
theorem closed_path_weight (w:Cycle)(h:ℝ):
    (∏i:Fin 3,weight h (edge w i))=(1-h^2)^(crossCount w):=by
  cases h₀:w 0 <;>cases h₁:w 1 <;>cases h₂:w 2 <;>
    norm_num [Fin.prod_univ_three,crossCount,weight,edge,next,h₀,h₁,h₂] <;>ring

def admissiblePairs:Finset Pairing:=univ.filter (fun u=>matchPair u=true)
def sector (n:ℕ):Finset Pairing:=admissiblePairs.filter (fun u=>crossCount u.1=n)

set_option maxRecDepth 10000 in
theorem pairing_table:(sector 0).card=12 ∧ (sector 1).card=18:=by decide +kernel

theorem sectors_disjoint:Disjoint (sector 0) (sector 1):=by
  apply Finset.disjoint_left.mpr;intro u h0 h1
  have a:crossCount u.1=0:=(mem_filter.mp h0).2
  have b:crossCount u.1=1:=(mem_filter.mp h1).2
  omega

theorem decompose_pairs:admissiblePairs=sector 0∪sector 1:=by
  ext u;constructor
  · intro hu
    have bound:=no_double_cross u.1
    by_cases h:crossCount u.1=0
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,by omega⟩)
  · intro hu;rcases mem_union.mp hu with h|h <;>exact (mem_filter.mp h).1

def fullWick (h:ℝ):ℝ:=∑u∈admissiblePairs,∏i:Fin 3,weight h (edge u.1 i)

theorem cubic_wick_at_gap (h:ℝ):fullWick h=12+18*(1-h^2):=by
  rw [fullWick,decompose_pairs,sum_union sectors_disjoint]
  have calcBin(n:ℕ):(∑u∈sector n,∏i:Fin 3,weight h (edge u.1 i))=
      ((sector n).card:ℝ)*(1-h^2)^n:=by
    calc _ = ∑_u∈sector n,(1-h^2)^n:=by
               apply sum_congr rfl;intro u hu;rw [closed_path_weight,(mem_filter.mp hu).2]
         _ = _:=by rw [sum_const,nsmul_eq_mul]
  rw [calcBin,calcBin,pairing_table.1,pairing_table.2];norm_num

/-- The normalization includes three factors of 1/2 from the physical
unit-time jump convention. The choice of orientation h↔−h is immaterial. -/
def cubicInsertion (t:ℝ):ℝ:=fullWick (tanh t)/8

theorem physical_cubic_kernel (t:ℝ):
    cubicInsertion t=(12+18*(cosh t)⁻¹^2)/8:=by
  rw [cubicInsertion,cubic_wick_at_gap]
  have e:1-tanh t^2=(cosh t)⁻¹^2:=by
    rw [tanh_eq_sinh_div_cosh];field_simp [(cosh_pos t).ne']
    nlinarith [cosh_sq_sub_sinh_sq t]
  rw [e]

#print axioms cubic_wick_at_gap
#print axioms physical_cubic_kernel
end AdS4CFT3.M2FIRankTwoCubic
