import AdS4CFT3.TwistedABJMActualGlobalRadialTransport
import AdS4CFT3.TwistedABJMActualGlobalRadialExtrema
/-! The true original real Bethe equations have an exponentially
controlled radial-cut flux. If opposite-node edges that cross a cut
have an actual measured gap D, all same-side forces cancel regardless
of their angular poles. Only the measured cross-cut population enters.
No assertion that every physical spectrum has such a gap. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}{z:CoeffPoint N}

def actualGlobalRadialCutTest(c x:ℝ):ℝ:=if c<x then 1 else 0

def actualGlobalCrossCutPopulation(z:CoeffPoint N)(c:ℝ):ℝ:=
    ∑i:Fin N,∑j:Fin N,|actualGlobalRadialCutTest c (actualGlobalUpperLogRadius z j)-
                         actualGlobalRadialCutTest c (actualGlobalLowerLogRadius z i)|

theorem actual_global_cut_population_bound(z:CoeffPoint N)(c:ℝ):
    actualGlobalCrossCutPopulation z c≤(N:ℝ)^2:=by
  unfold actualGlobalCrossCutPopulation
  calc
    _≤∑_i:Fin N,∑_j:Fin N,(1:ℝ):=by
      apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
      unfold actualGlobalRadialCutTest;split_ifs <;>norm_num
    _=_:=by simp;ring

theorem actual_global_radial_cut_pair (U:∀a,‖Y a‖=1)(V:OriginalRegularVacuum k τ Y z)(c:ℝ)
    (i j:Fin N){D:ℝ}(D0:0<D)
    (H:actualGlobalRadialCutTest c (actualGlobalUpperLogRadius z j)≠actualGlobalRadialCutTest c (actualGlobalLowerLogRadius z i)→
      D≤|actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|):
    |(actualGlobalRadialCutTest c (actualGlobalUpperLogRadius z j)-actualGlobalRadialCutTest c (actualGlobalLowerLogRadius z i))*
      actualGlobalMatterForce Y z i j|≤4/(Real.exp D-1)* |actualGlobalRadialCutTest c (actualGlobalUpperLogRadius z j)-
        actualGlobalRadialCutTest c (actualGlobalLowerLogRadius z i)|:=by
  by_cases E:actualGlobalRadialCutTest c (actualGlobalUpperLogRadius z j)=actualGlobalRadialCutTest c (actualGlobalLowerLogRadius z i)
  · simp only [E,sub_self,zero_mul,abs_zero,mul_zero,le_refl]
  · rw [abs_mul,mul_comm _ |actualGlobalMatterForce Y z i j|]
    exact mul_le_mul_of_nonneg_right (actual_global_far_radial_force U V i j D0 (H E)) (abs_nonneg _)

theorem actual_global_separated_radial_cut_balance (T:‖τ‖=1)(U:∀a,‖Y a‖=1)(V:OriginalRegularVacuum k τ Y z)
    (c:ℝ){D:ℝ}(D0:0<D)
    (H:∀i j:Fin N,actualGlobalRadialCutTest c (actualGlobalUpperLogRadius z j)≠actualGlobalRadialCutTest c (actualGlobalLowerLogRadius z i)→
      D≤|actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|):
    (k:ℝ)* |actualGlobalRadialDiscrepancy z (actualGlobalRadialCutTest c)|≤
      4/(Real.exp D-1)*actualGlobalCrossCutPopulation z c:=by
  let f:=actualGlobalRadialCutTest c
  let g(i j:Fin N):ℝ:=(f (actualGlobalUpperLogRadius z j)-f (actualGlobalLowerLogRadius z i))*actualGlobalMatterForce Y z i j
  have E:|(k:ℝ)*actualGlobalRadialDiscrepancy z f|=|∑i:Fin N,∑j:Fin N,g i j|:=
    congrArg abs (actual_global_radial_discrepancy_identity T U V f)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at E
  change (k:ℝ)* |actualGlobalRadialDiscrepancy z f|≤_
  rw [E]
  calc
    _≤∑i:Fin N,|∑j:Fin N,g i j|:=abs_sum_le_sum_abs _ _
    _≤∑i:Fin N,∑j:Fin N,|g i j|:=sum_le_sum fun i _=>abs_sum_le_sum_abs _ _
    _≤∑i:Fin N,∑j:Fin N,4/(Real.exp D-1)* |f (actualGlobalUpperLogRadius z j)-f (actualGlobalLowerLogRadius z i)|:=
      sum_le_sum fun i _=>sum_le_sum fun j _=>actual_global_radial_cut_pair U V c i j D0 (H i j)
    _=_:=by unfold actualGlobalCrossCutPopulation;simp_rw [mul_sum];rfl

theorem actual_global_separated_radial_cut_uniform (T:‖τ‖=1)(U:∀a,‖Y a‖=1)(V:OriginalRegularVacuum k τ Y z)
    (c:ℝ){D:ℝ}(D0:0<D)
    (H:∀i j:Fin N,actualGlobalRadialCutTest c (actualGlobalUpperLogRadius z j)≠actualGlobalRadialCutTest c (actualGlobalLowerLogRadius z i)→
      D≤|actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|):
    (k:ℝ)* |actualGlobalRadialDiscrepancy z (actualGlobalRadialCutTest c)|≤
      4*(N:ℝ)^2/(Real.exp D-1):=by
  have P:0<Real.exp D-1:=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr D0)
  calc
    _≤4/(Real.exp D-1)*actualGlobalCrossCutPopulation z c:=actual_global_separated_radial_cut_balance T U V c D0 H
    _≤4/(Real.exp D-1)*(N:ℝ)^2:=mul_le_mul_of_nonneg_left (actual_global_cut_population_bound z c) (div_nonneg (by norm_num) P.le)
    _=_:=by ring

#print axioms actual_global_separated_radial_cut_balance
#print axioms actual_global_separated_radial_cut_uniform
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
