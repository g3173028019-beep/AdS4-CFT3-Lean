import AdS4CFT3.TwistedABJMActualSplitWallForceBudget
import Mathlib.Order.Interval.Finset.Fin
/-!
# Actual split selected radial escape bound from both original rows

The true phase flow after subtracting its triangular integer
label is antisymmetric. For a very large positive radial site,
the true real row forces the angle below its physical mean
by a fixed positive depth; the opposite holds at a very
negative site. If an escaping set is separated from its
complement by L, its cross phase flow is at most 16 exp(-L)
per opposite site, and all internal edges cancel exactly.
Taking L~log N forbids an actual escape beyond O(N log N).
No radial order or uniform angular wall margin is assumed.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set
variable {N k:ℕ}

def actualSplitLabelSign(i j:Fin N):ℝ:=(if i < j then 1 else 0)-(if j < i then 1 else 0)

def actualSplitPhaseFlow(a b:ℝ)(x δ:ActualPairedRealPoint N)(i j:Fin N):ℝ:=
    2*actualSplitPairedW a b x δ i j-1-actualSplitLabelSign i j

lemma actual_split_label_sign_sum(i:Fin N):
    ∑j:Fin N,actualSplitLabelSign i j=(N:ℝ)-2*(i.val:ℝ)-1:=by
  have L:(∑j:Fin N,if i < j then (1:ℝ) else 0)=((N-1-i.val:ℕ):ℝ):=by
    rw [←sum_filter,show univ.filter (fun j:Fin N=>i < j)=Finset.Ioi i by ext j;simp,
      sum_const,nsmul_eq_mul,Fin.card_Ioi,mul_one]
  have R:(∑j:Fin N,if j < i then (1:ℝ) else 0)=(i.val:ℝ):=by
    rw [←sum_filter,show univ.filter (fun j:Fin N=>j < i)=Finset.Iio i by ext j;simp,
      sum_const,nsmul_eq_mul,Fin.card_Iio,mul_one]
  unfold actualSplitLabelSign
  rw [sum_sub_distrib,L,R]
  have I:i.val < N:=i.isLt
  rw [Nat.cast_sub (by omega: i.val≤N-1),Nat.cast_sub (by omega:1≤N)]
  push_cast
  ring

lemma actual_split_phase_flow_anti(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N a b)(i j:Fin N):
    actualSplitPhaseFlow a b x δ j i= -actualSplitPhaseFlow a b x δ i j:=by
  unfold actualSplitPhaseFlow actualSplitLabelSign
  rw [actual_split_paired_W_reciprocal a b P x δ OK i j]
  ring

lemma actual_split_phase_flow_row(k:ℕ)(a b d:ℝ)(x δ:ActualPairedRealPoint N)
    (Phase:∀i:Fin N,actualSplitPairedPhaseGradient k a b d x δ i=0)(i:Fin N):
    (k:ℝ)*(d+δ i)/(2*Real.pi)+∑j:Fin N,actualSplitPhaseFlow a b x δ i j=0:=by
  have E:=Phase i
  unfold actualSplitPairedPhaseGradient actualPairedSplitLinear at E
  unfold actualSplitPhaseFlow
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,actual_split_label_sign_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith

lemma actual_split_phase_flow_cross_hi(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N a b)
    {L:ℝ}(L0:0<L)(i j:Fin N)(Gap:L≤x i-x j):
    -(16*Real.exp (-L))≤ -actualSplitPhaseFlow a b x δ i j:=by
  have A:=actual_split_paired_angle_allowed_avg a b δ OK i j
  have R:actualPairedRadialDiff x i j<0:=by unfold actualPairedRadialDiff;linarith
  have H:=actual_split_occupancy_phase_negative_tail_upper a b (actualPairedAngleAvg δ i j) P
    ((actual_split_allowed_angle_strip a b 0 _).mpr A) R.le
  change actualSplitPairedW a b x δ i j≤8*Real.exp (actualPairedRadialDiff x i j) at H
  have T:actualSplitPairedW a b x δ i j≤8*Real.exp (-L):=
    H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold actualPairedRadialDiff;linarith)) (by norm_num))
  unfold actualSplitPhaseFlow actualSplitLabelSign
  split_ifs <;>linarith

lemma actual_split_phase_flow_cross_lo(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N a b)
    {L:ℝ}(L0:0<L)(i j:Fin N)(Gap:L≤x j-x i):
    -(16*Real.exp (-L))≤actualSplitPhaseFlow a b x δ i j:=by
  have E:=actual_split_phase_flow_cross_hi a b P x δ OK L0 j i Gap
  rw [actual_split_phase_flow_anti a b P x δ OK i j,neg_neg] at E
  exact E

private theorem actual_split_gap_cut(r:Fin N→ℝ)(R L:ℝ)(L0:0≤L)
    (escape:∃i,R+(N:ℝ)*L<r i):
    ∃T:Finset (Fin N),T.Nonempty∧(∀i∈T,R<r i)∧(∀i∈T,∀j∉T,L≤r i-r j):=by
  let shells : ℕ→Finset (Fin N) := fun n=>univ.filter (fun i=>R+(n:ℝ)*L<r i)
  have down(n:ℕ):shells (n+1)⊆shells n:=by
    intro i I
    have E:R+((n+1:ℕ):ℝ)*L<r i:=(mem_filter.mp I).2
    exact mem_filter.mpr ⟨mem_univ _,by push_cast at E;linarith⟩
  obtain ⟨i,I⟩:=escape
  have Full(n:ℕ)(h:n≤N):i∈shells n:=by
    apply mem_filter.mpr
    have H:(n:ℝ)≤N:=by exact_mod_cast h
    exact ⟨mem_univ _,by nlinarith [mul_nonneg (sub_nonneg.mpr H) L0]⟩
  have Stab:∃n < N,shells n=shells (n+1):=by
    by_contra! Bad
    have E(n:ℕ)(H:n≤N):(shells n).card+n≤N:=by
      induction n with
      | zero=>simpa using card_le_univ (shells 0)
      | succ n IH=>
        have D:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨down n,(Bad n (by omega)).symm⟩)
        have J:=IH (by omega)
        omega
    have F:=E N le_rfl
    have Z:=card_pos.mpr (show (shells N).Nonempty from ⟨i,Full N le_rfl⟩)
    omega
  obtain ⟨n,NN,H⟩:=Stab
  refine ⟨shells n,⟨i,Full n NN.le⟩,?_ ,?_⟩
  · intro j J
    have E:R+(n:ℝ)*L<r j:=(mem_filter.mp J).2
    linarith [mul_nonneg (Nat.cast_nonneg n) L0]
  · intro u U j J
    have E:R+((n+1:ℕ):ℝ)*L<r u:=(mem_filter.mp (H ▸ U : u∈shells (n+1))).2
    have F:r j≤R+(n:ℝ)*L:=le_of_not_gt (fun G=>J (mem_filter.mpr ⟨mem_univ _,G⟩))
    push_cast at E
    linarith

private theorem actual_split_phase_cut_cap(r φ:Fin N→ℝ)(f:Fin N→Fin N→ℝ)
    {R L m ε:ℝ}(L0:0≤L)(M:0<m)(E0:0≤ε)(small:(N:ℝ)*ε<m)
    (flow:∀i,φ i+∑j,f i j=0)(anti:∀i j,f j i= -f i j)
    (large:∀i,R<r i→m≤φ i)(tail:∀i j,L≤r i-r j→ -ε≤f i j):
    ∀i,r i≤R+(N:ℝ)*L:=by
  intro o
  by_contra! O
  obtain ⟨T,T0,Big,Cut⟩:=actual_split_gap_cut r R L L0 ⟨o,O⟩
  let U:Finset (Fin N):=univ\T
  have Inner:(∑i∈T,∑j∈T,f i j)=0:=by
    have F:(∑i∈T,∑j∈T,f i j)= -(∑i∈T,∑j∈T,f i j):=by
      rw [←sum_neg_distrib]
      simp_rw [←sum_neg_distrib,←anti]
      rw [sum_comm]
    linarith
  have split(i:Fin N):(∑j:Fin N,f i j)=(∑j∈T,f i j)+∑j∈U,f i j:=by
    unfold U
    rw [add_comm,Finset.sum_sdiff (subset_univ T)]
  have S:(∑i∈T,φ i)+(∑i∈T,∑j∈U,f i j)=0:=by
    have F:=sum_eq_zero (s:=T) (fun i _=>flow i)
    simp_rw [split,sum_add_distrib,Inner,zero_add] at F
    exact F
  have A:(T.card:ℝ)*m≤∑i∈T,φ i:=by
    simpa [nsmul_eq_mul] using sum_le_sum (s:=T) (fun i hi=>large i (Big i hi))
  have B: -(T.card:ℝ)*(U.card:ℝ)*ε≤∑i∈T,∑j∈U,f i j:=by
    have H:=sum_le_sum (s:=T) (fun i hi=>sum_le_sum (s:=U)
      (fun j hj=>tail i j (Cut i hi j (mem_sdiff.mp hj).2)))
    simp only [sum_const,nsmul_eq_mul] at H
    convert H using 1
    ring
  have T1:0<(T.card:ℝ):=by exact_mod_cast card_pos.mpr T0
  have U1:(U.card:ℝ)≤N:=by exact_mod_cast (show U.card≤N by simpa using Finset.card_le_univ U)
  have CE:0≤(T.card:ℝ)*ε:=mul_nonneg T1.le E0
  have D:=mul_le_mul_of_nonneg_right U1 CE
  have Q:=mul_lt_mul_of_pos_left small T1
  nlinarith only [S,A,B,D,Q]


theorem actual_split_true_radial_escape(a b d:ℝ)(k:ℕ)(hk:0<k)
    (P:actualSplitNaturalParameters a b)(D:-d∈actualSplitAllowedAngles a b):
    ∃C:ℝ,0≤C∧∀{N:ℕ}(x δ:ActualPairedRealPoint N)
      (OK:δ∈actualSplitPairedAllowed N a b)
      (Phase:∀i:Fin N,actualSplitPairedPhaseGradient k a b d x δ i=0)
      (RealEq:∀i:Fin N,actualSplitPairedRealRow k a b x δ i=0)
      (i:Fin N),|x i|≤(N:ℝ)*(C+Real.log ((N:ℝ)+1)):=by
  let m:=min (b-d) (a+d)/2
  let lo:=(-b-d-m)/2
  let hi:=(a-d+m)/2
  have ML:0<b-d:=by linarith [D.1]
  have MU:0<a+d:=by linarith [D.2]
  have M0:0<m:=div_pos (lt_min ML MU) (by norm_num)
  have M1:m≤(b-d)/2:=div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have M2:m≤(a+d)/2:=div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)
  have Lo:lo∈actualSplitAllowedAngles a b:=⟨by dsimp [lo];linarith [D.1,M1],
    by dsimp [lo];linarith [D.1,D.2,M0]⟩
  have Hi:hi∈actualSplitAllowedAngles a b:=⟨by dsimp [hi];linarith [D.1,D.2,M0],
    by dsimp [hi];linarith [D.2,M2]⟩
  obtain ⟨Clo,Clo0,CL⟩:=actual_split_fixed_real_force_decay P Lo
  obtain ⟨Chi,Chi0,CH⟩:=actual_split_fixed_real_force_decay P Hi
  let C:=max Clo Chi
  have C0:0≤C:=Clo0.trans (le_max_left ..)
  have Cp:0<(k:ℝ):=by exact_mod_cast hk
  let q:= (k:ℝ)*m/(2*Real.pi)
  have Q0:0<q:=by positivity
  let B:=1+32/q
  have B1:1<B:=by dsimp [B];linarith [div_pos (by norm_num:0<(32:ℝ)) Q0]
  have B0:0<B:=zero_lt_one.trans B1
  refine ⟨C/(k:ℝ)+Real.log B,add_nonneg (div_nonneg C0 Cp.le) (Real.log_nonneg B1.le),?_⟩
  intro N x δ OK Phase RealEq i
  let R:ℝ:=(N:ℝ)*C/(k:ℝ)
  let L:=Real.log (B*((N:ℝ)+1))
  let ε:=16*Real.exp (-L)
  have BP:0<B*((N:ℝ)+1):=mul_pos B0 (by positivity)
  have L0:0<L:=Real.log_pos (by nlinarith [mul_nonneg B0.le (Nat.cast_nonneg N)])
  have small:(N:ℝ)*ε<q:=by
    unfold ε L
    rw [Real.exp_neg,Real.exp_log BP]
    have E:q*B= q+32:=by dsimp [B];field_simp [Q0.ne'] <;>ring
    apply (mul_lt_mul_iff_of_pos_right BP).mp
    calc
      _=16*(N:ℝ):=by field_simp [BP.ne'] <;>ring
      _<q*(B*((N:ℝ)+1)):=by
        rw [←mul_assoc,E]
        nlinarith [mul_nonneg Q0.le (Nat.cast_nonneg N)]
  have phiHI(i:Fin N)(I:R<x i):q≤ -((k:ℝ)*(d+δ i)/(2*Real.pi)):=by
    have angle:δ i≤ -d-m:=by
      by_contra! bad
      have Bound(j:Fin N): -C≤actualSplitPairedR a b x δ i j:=by
        let t:=actualPairedRadialDiff x i j
        let v:=actualPairedAngleAvg δ i j
        have VV:v∈actualSplitAllowedAngles a b:=actual_split_paired_angle_allowed_avg a b δ OK i j
        have L0:lo≤v:=by dsimp [lo,v,actualPairedAngleAvg];linarith [bad,(OK j).1]
        have E:= (actual_split_joint_real_matter_angle_strict a b P t).monotoneOn Lo VV L0
        have Z:|actualSplitRealMatter a b t lo|≤C:= (CL t).trans
          ((mul_le_of_le_one_right Clo0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))).trans (le_max_left ..))
        change -C≤actualSplitRealMatter a b t v
        linarith [(abs_le.mp Z).1,E]
      have E:=sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin N)))=>Bound j)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at E
      have S:=RealEq i
      unfold actualSplitPairedRealRow at S
      have T: (N:ℝ)*C<(k:ℝ)*x i:=by simpa [mul_comm] using (div_lt_iff₀ Cp).mp I
      linarith
    unfold q
    have J:=mul_le_mul_of_nonneg_left (show m≤ -(d+δ i) by linarith) Cp.le
    have E:=div_le_div_of_nonneg_right J (show 0≤2*Real.pi by positivity)
    convert E using 1 <;>ring
  have phiLO(i:Fin N)(I:R< -x i):q≤ (k:ℝ)*(d+δ i)/(2*Real.pi):=by
    have angle:-d+m≤δ i:=by
      by_contra! bad
      have Bound(j:Fin N):actualSplitPairedR a b x δ i j≤C:=by
        let t:=actualPairedRadialDiff x i j
        let v:=actualPairedAngleAvg δ i j
        have VV:v∈actualSplitAllowedAngles a b:=actual_split_paired_angle_allowed_avg a b δ OK i j
        have L0:v≤hi:=by dsimp [hi,v,actualPairedAngleAvg];linarith [bad,(OK j).2]
        have E:= (actual_split_joint_real_matter_angle_strict a b P t).monotoneOn VV Hi L0
        have Z:|actualSplitRealMatter a b t hi|≤C:= (CH t).trans
          ((mul_le_of_le_one_right Chi0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))).trans (le_max_right ..))
        change actualSplitRealMatter a b t v≤C
        linarith [(abs_le.mp Z).2,E]
      have E:=sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin N)))=>Bound j)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at E
      have S:=RealEq i
      unfold actualSplitPairedRealRow at S
      have T: (N:ℝ)*C<(k:ℝ)*(-x i):=by simpa [mul_comm] using (div_lt_iff₀ Cp).mp I
      linarith
    unfold q
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) Cp.le) (by positivity)
  have HiCap:=actual_split_phase_cut_cap x (fun i=> -((k:ℝ)*(d+δ i)/(2*Real.pi)))
    (fun i j=> -actualSplitPhaseFlow a b x δ i j) L0.le Q0 (by positivity:0≤ε) small
    (fun i=>by rw [sum_neg_distrib];linarith [actual_split_phase_flow_row k a b d x δ Phase i])
    (fun i j=>by rw [actual_split_phase_flow_anti a b P x δ OK i j])
    phiHI (fun i j G=>actual_split_phase_flow_cross_hi a b P x δ OK L0 i j G) i
  have LoCap:=actual_split_phase_cut_cap (fun i=> -x i) (fun i=>(k:ℝ)*(d+δ i)/(2*Real.pi))
    (actualSplitPhaseFlow a b x δ) L0.le Q0 (by positivity:0≤ε) small
    (actual_split_phase_flow_row k a b d x δ Phase)
    (actual_split_phase_flow_anti a b P x δ OK)
    phiLO (fun i j G=>actual_split_phase_flow_cross_lo a b P x δ OK L0 i j (by linarith)) i
  have E: R+(N:ℝ)*L=(N:ℝ)*(C/(k:ℝ)+Real.log B+Real.log ((N:ℝ)+1)):=by
    unfold R L
    rw [Real.log_mul B0.ne' (by positivity)]
    ring
  rw [←E]
  exact abs_le.mpr ⟨by linarith,HiCap⟩

#print axioms actual_split_true_radial_escape
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
