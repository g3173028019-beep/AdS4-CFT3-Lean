import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
/-! # Actual integer trial occupations approximating arbitrary coarse probabilities

For a finite nonempty collection of macroscopic cells with prescribed
nonnegative probabilities summing to one, allocate one color per
cell and the floor of the remaining rank times each probability.
Assign the exact leftover to one fixed cell. For every N at least
the number of cells this has positive occupancies, exact rank sum,
and bounded count error independent of N. Thus actual lattice
trial recovery does not postulate fractional or rounded colors.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Filter
variable {C:Type*}[Fintype C]

def physicalRecoveryBaseCount(p:C→ℝ)(N:ℕ)(c:C):ℕ:=
  1+⌊((N-Fintype.card C:ℕ):ℝ)*p c⌋₊

def physicalRecoveryCount(p:C→ℝ)(c0:C)(N:ℕ)(c:C):ℕ:=
  physicalRecoveryBaseCount p N c+
    if c=c0 then N-(∑j:C,physicalRecoveryBaseCount p N j) else 0

theorem physical_recovery_base_sum_le(p:C→ℝ)(P:∀c,0≤p c)(Mass:∑c:C,p c=1)
    {N:ℕ}(H:Fintype.card C≤N):
    (∑c:C,physicalRecoveryBaseCount p N c)≤N:=by
  let M:=Fintype.card C
  let K:=N-M
  have E:(∑c:C,(physicalRecoveryBaseCount p N c:ℝ))≤(N:ℝ):=calc
    _≤∑c:C,(1+(K:ℝ)*p c):=by
      apply Finset.sum_le_sum
      intro c _
      unfold physicalRecoveryBaseCount
      change ((1+⌊(K:ℝ)*p c⌋₊:ℕ):ℝ)≤_
      push_cast
      exact add_le_add le_rfl (Nat.floor_le (mul_nonneg (by positivity) (P c)))
    _=_:=by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      ←Finset.mul_sum,Mass,Nat.cast_sub H];unfold K M;push_cast [Nat.cast_sub H];ring
  exact_mod_cast E

theorem physical_recovery_count_positive(p:C→ℝ)(c0:C)(N:ℕ)(c:C):
    0<physicalRecoveryCount p c0 N c:=by
  unfold physicalRecoveryCount physicalRecoveryBaseCount
  omega

theorem physical_recovery_count_sum(p:C→ℝ)(P:∀c,0≤p c)(Mass:∑c:C,p c=1)
    (c0:C){N:ℕ}(H:Fintype.card C≤N):
    (∑c:C,physicalRecoveryCount p c0 N c)=N:=by
  unfold physicalRecoveryCount
  rw [Finset.sum_add_distrib]
  have E:∑c:C,(if c=c0 then N-∑j:C,physicalRecoveryBaseCount p N j else 0)=
      N-(∑j:C,physicalRecoveryBaseCount p N j):=by simp
  rw [E]
  have S:=physical_recovery_base_sum_le p P Mass H
  omega

theorem physical_recovery_base_real_error(p:C→ℝ)(P:∀c,0≤p c)
    {N:ℕ}(H:Fintype.card C≤N)(c:C):
    ((N:ℝ)-(Fintype.card C:ℝ))*p c≤(physicalRecoveryBaseCount p N c:ℝ)∧
    (physicalRecoveryBaseCount p N c:ℝ)≤1+((N:ℝ)-(Fintype.card C:ℝ))*p c:=by
  let y:=((N-Fintype.card C:ℕ):ℝ)*p c
  have y0:0≤y:=by positivity [P c]
  have U:=Nat.floor_le y0
  have L:=Nat.lt_floor_add_one y
  have E:y=((N:ℝ)-(Fintype.card C:ℝ))*p c:=by unfold y;rw [Nat.cast_sub H]
  unfold physicalRecoveryBaseCount
  change _≤((1+⌊y⌋₊:ℕ):ℝ)∧((1+⌊y⌋₊:ℕ):ℝ)≤_
  push_cast
  rw [←E]
  exact ⟨by linarith,by linarith⟩

theorem physical_recovery_count_error(p:C→ℝ)(P:∀c,0≤p c)(Mass:∑c:C,p c=1)
    (c0:C){N:ℕ}(H:Fintype.card C≤N)(c:C):
    |(physicalRecoveryCount p c0 N c:ℝ)-(N:ℝ)*p c|≤(Fintype.card C:ℝ)+1:=by
  let M:ℝ:=Fintype.card C
  have p1:p c≤1:=by
    rw [←Mass]
    exact single_le_sum (fun i _=>P i) (mem_univ c)
  have B:=physical_recovery_base_real_error p P H c
  have E:(∑i:C,(physicalRecoveryBaseCount p N i:ℝ))≥(N:ℝ)-M:=calc
    _≥∑i:C,((N:ℝ)-M)*p i:=sum_le_sum fun i _=>(physical_recovery_base_real_error p P H i).1
    _=_:=by rw [←Finset.mul_sum,Mass,mul_one]
  have S:=physical_recovery_base_sum_le p P Mass H
  have R:((N-∑j:C,physicalRecoveryBaseCount p N j:ℕ):ℝ)≤M:=by
    rw [Nat.cast_sub S,Nat.cast_sum]
    linarith
  have L:0≤((if c=c0 then N-(∑j:C,physicalRecoveryBaseCount p N j) else 0:ℕ):ℝ)∧
      ((if c=c0 then N-(∑j:C,physicalRecoveryBaseCount p N j) else 0:ℕ):ℝ)≤M:=by
    constructor
    · positivity
    · by_cases Hc:c=c0
      · rw [if_pos Hc];exact R
      · rw [if_neg Hc];positivity
  unfold physicalRecoveryCount
  rw [Nat.cast_add]
  have Q:M*p c≤M:=by simpa using mul_le_mul_of_nonneg_left p1 (by positivity:0≤M)
  obtain ⟨Bl,Bu⟩:=B
  change ((N:ℝ)-M)*p c≤_ at Bl
  change _≤1+((N:ℝ)-M)*p c at Bu
  exact abs_le.mpr ⟨by linarith [L.1],by nlinarith [L.2,mul_nonneg (show 0≤M by positivity) (P c)]⟩

theorem physical_recovery_count_fraction_limit(p:C→ℝ)(P:∀c,0≤p c)(Mass:∑c:C,p c=1)
    (c0 c:C):Tendsto (fun N:ℕ=>(physicalRecoveryCount p c0 N c:ℝ)/(N:ℝ)) atTop (nhds (p c)):=by
  have H:Tendsto (fun N:ℕ=>((Fintype.card C:ℝ)+1)/(N:ℝ)) atTop (nhds 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _=>norm_nonneg _) ?_ H
  filter_upwards [eventually_ge_atTop (Fintype.card C),eventually_gt_atTop (0:ℕ)] with N HN n0
  have npos:0<(N:ℝ):=by exact_mod_cast n0
  have E:(physicalRecoveryCount p c0 N c:ℝ)/(N:ℝ)-p c=
      ((physicalRecoveryCount p c0 N c:ℝ)-(N:ℝ)*p c)/(N:ℝ):=by field_simp [npos.ne']
  rw [Real.norm_eq_abs,E,abs_div,abs_of_pos npos]
  exact div_le_div_of_nonneg_right (physical_recovery_count_error p P Mass c0 HN c) npos.le

#print axioms physical_recovery_count_sum
#print axioms physical_recovery_count_fraction_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
