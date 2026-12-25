import AdS4CFT3.TwistedABJMActualMixedRadialBallBudget
import Mathlib.Algebra.Order.Field.GeomSum
/-! # Exponential radial tails and finite shell populations

In exact logarithmic Cartesian variables the actual center Cartan
ratio has modulus exp(v.re−u.re), so its small/large tail weight
is exp(−|v.re−u.re|). If every radial unit shell around a chosen
row contains at most B opposite-node roots, summing these genuine
weights is bounded by B/(1−exp(−1)), independently of N.

This is a finite deterministic counting estimate. A square-root
population bound B_N=O(√N) is an explicit density input, not
established by the Bethe equations here.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N:ℕ}

theorem actual_log_cartan_ratio_modulus(l:CoeffPoint N)(i j:Fin N):
    actualCandidateRadialModulus l i j=Real.exp ((l (.inr j)).re-(l (.inl i)).re):=by
  simp [actualCandidateRadialModulus,actualLogChartRatio,Complex.norm_exp,Complex.sub_re]

def radialUnitShell {I:Type*}[Fintype I](x:I→ℝ)(c:ℝ)(n:ℕ):Finset I:=
  univ.filter (fun i=>⌊|x i-c|⌋₊=n)

theorem radial_unit_shell_distance {I:Type*}[Fintype I](x:I→ℝ)(c:ℝ)(n:ℕ)
    (i:I)(H:i∈radialUnitShell x c n):
    (n:ℝ)≤|x i-c|∧|x i-c|<(n:ℝ)+1:=by
  have E:⌊|x i-c|⌋₊=n:=(mem_filter.mp H).2
  have L:=Nat.floor_le (abs_nonneg (x i-c))
  have U:=Nat.lt_floor_add_one |x i-c|
  rw [E] at L U
  exact ⟨L,U⟩

theorem radial_shell_exponential_weight_bound {I:Type*}[Fintype I](x:I→ℝ)(c:ℝ)
    {B:ℝ}(B0:0≤B)(Count:∀n:ℕ,((radialUnitShell x c n).card:ℝ)≤B):
    (∑i:I,Real.exp (-|x i-c|))≤B/(1-Real.exp (-1)):=by
  classical
  let s:Finset I:=univ
  let n(i:I):ℕ:=⌊|x i-c|⌋₊
  let M:ℕ:=s.sup n+1
  have maps:∀i∈s,n i∈range M:=by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  have E:∑i∈s,Real.exp (-|x i-c|)=
      ∑j∈range M,∑i∈radialUnitShell x c j,Real.exp (-|x i-c|):=by
    rw [←Finset.sum_fiberwise_of_maps_to maps (fun i=>Real.exp (-|x i-c|))]
    rfl
  have fiber(j:ℕ):∑i∈radialUnitShell x c j,Real.exp (-|x i-c|)≤B*(Real.exp (-1))^j:=by
    have H(i:I)(hi:i∈radialUnitShell x c j):Real.exp (-|x i-c|)≤(Real.exp (-1))^j:=by
      rw [←Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have D:=(radial_unit_shell_distance x c j i hi).1
      linarith
    calc
      _≤∑i∈radialUnitShell x c j,(Real.exp (-1))^j:=Finset.sum_le_sum H
      _=((radialUnitShell x c j).card:ℝ)*(Real.exp (-1))^j:=by simp [nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (Count j) (by positivity)
  have q1:Real.exp (-1)<1:=by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num)
  have q0:0<Real.exp (-1):=Real.exp_pos _
  have Geo:(∑j∈range M,(Real.exp (-1))^j)≤(1-Real.exp (-1))⁻¹:=by
    let q:=Real.exp (-1)
    have hq:q<1:=q1
    have hq0:0<q:=q0
    change (∑j∈range M,q^j)≤(1-q)⁻¹
    rw [geom_sum_eq hq.ne,inv_eq_one_div]
    have E:(q^M-1)/(q-1)=(1-q^M)/(1-q):=by
      field_simp [sub_ne_zero.mpr hq.ne,sub_ne_zero.mpr hq.ne.symm] <;> ring
    rw [E]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le M]) (sub_pos.mpr hq).le
  change ∑i∈s,Real.exp (-|x i-c|)≤_
  rw [E]
  calc
    _≤∑j∈range M,B*(Real.exp (-1))^j:=Finset.sum_le_sum (fun j _=>fiber j)
    _=B*∑j∈range M,(Real.exp (-1))^j:=by rw [Finset.mul_sum]
    _≤B*(1-Real.exp (-1))⁻¹:=
      mul_le_mul_of_nonneg_left Geo B0
    _=_:=by rw [div_eq_mul_inv]

theorem actual_radial_tail_weight_eq(l:CoeffPoint N)(i j:Fin N):
    min (actualCandidateRadialModulus l i j) (actualCandidateRadialModulus l i j)⁻¹=
      Real.exp (-|(l (.inr j)).re-(l (.inl i)).re|):=by
  rw [actual_log_cartan_ratio_modulus,←Real.exp_neg]
  let t:ℝ:=(l (.inr j)).re-(l (.inl i)).re
  change min (Real.exp t) (Real.exp (-t))=Real.exp (-|t|)
  by_cases T:0≤t
  · rw [abs_of_nonneg T,min_eq_right (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_neg (lt_of_not_ge T),neg_neg,min_eq_left (Real.exp_le_exp.mpr (by linarith))]

def actualRadialRowShellPopulationBound(l:CoeffPoint N)(B:ℝ):Prop:=
  (∀i:Fin N,∀n:ℕ,((radialUnitShell (fun j:Fin N=>(l (.inr j)).re) (l (.inl i)).re n).card:ℝ)≤B)∧
  (∀j:Fin N,∀n:ℕ,((radialUnitShell (fun i:Fin N=>(l (.inl i)).re) (l (.inr j)).re n).card:ℝ)≤B)

theorem actual_radial_row_tail_population_bound(l:CoeffPoint N){B:ℝ}(B0:0≤B)
    (C:actualRadialRowShellPopulationBound l B):
    (∀i:Fin N,∑j:Fin N,min (actualCandidateRadialModulus l i j) (actualCandidateRadialModulus l i j)⁻¹
      ≤B/(1-Real.exp (-1))) ∧
    (∀j:Fin N,∑i:Fin N,min (actualCandidateRadialModulus l i j) (actualCandidateRadialModulus l i j)⁻¹
      ≤B/(1-Real.exp (-1))) :=by
  constructor
  · intro i
    simp_rw [actual_radial_tail_weight_eq]
    exact radial_shell_exponential_weight_bound (fun j:Fin N=>(l (.inr j)).re) (l (.inl i)).re B0 (C.1 i)
  · intro j
    simp_rw [actual_radial_tail_weight_eq,abs_sub_comm]
    exact radial_shell_exponential_weight_bound (fun i:Fin N=>(l (.inl i)).re) (l (.inr j)).re B0 (C.2 j)

#print axioms radial_shell_exponential_weight_bound
#print axioms actual_radial_row_tail_population_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
