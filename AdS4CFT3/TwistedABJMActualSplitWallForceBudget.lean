import AdS4CFT3.TwistedABJMActualSplitInteriorKernelLower
import AdS4CFT3.TwistedABJMActualSplitPhysicalActiveCompactness
/-!
# Genuine near-wall self logarithms controlled by original on-shell rows

For the actual split real force R(t,alpha), comparison at either
fixed strict interior angle gives |R| ≤ C exp(-|t|). For an upper
self angle the opposite-sign force of every off-diagonal entry is
bounded by the comparison at -B/2; for a lower angle use A/2.
The actual real row k x_i + Σ_j R_ij=0 therefore bounds the
self wall logarithm even when same-side near-wall terms are large.
The true physical first moment and aggregate exponential energy
then give an O(N sqrt N) summed bound, not an assumed nondegenerate
wall margin.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Filter Finset Complex
variable {A B α:ℝ} {N k:ℕ}

theorem actual_split_fixed_real_force_decay(P:actualSplitNaturalParameters A B)
    (Q:α∈actualSplitAllowedAngles A B):
    ∃C:ℝ,0≤C∧∀t:ℝ,|actualSplitRealMatter A B t α|≤C*Real.exp (-|t|):=by
  have C0:Continuous (fun t=>actualSplitRealMatter A B t α):=
    Complex.continuous_re.comp (actual_split_joint_matter_allowed_horizontal_continuous A B P Q)
  have exp0:Tendsto (fun t:ℝ=>Real.exp (-t)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  obtain ⟨T,TT⟩:=eventually_atTop.mp ((exp0.eventually (Iio_mem_nhds (by norm_num:(0:ℝ)<1/16))).mono fun _ h=>h.le)
  let L:=max T 1
  have L1:1≤L:=le_max_right _ _
  obtain ⟨u,U,HU⟩:= (isCompact_Icc (a:=0) (b:=L)).exists_isMaxOn
    ⟨0,le_rfl,by linarith⟩ C0.abs.continuousOn
  let C:=max 12 (|actualSplitRealMatter A B u α| *Real.exp L)
  have Cpos:0≤C:=(by norm_num:0≤(12:ℝ)).trans (le_max_left _ _)
  have pos(t:ℝ)(t0:0≤t):|actualSplitRealMatter A B t α|≤C*Real.exp (-t):=by
    by_cases H:t≤L
    · have M:=HU ⟨t0,H⟩
      have E:1≤Real.exp (L-t):=by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0≤L-t by linarith)
      calc
        _≤|actualSplitRealMatter A B u α|:=M
        _≤|actualSplitRealMatter A B u α| *(Real.exp L*Real.exp (-t)):=by
          rw [←Real.exp_add,show L+-t=L-t by ring]
          simpa using mul_le_mul_of_nonneg_left E (abs_nonneg (actualSplitRealMatter A B u α))
        _≤_:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · have Lt:L<t:=lt_of_not_ge H
      exact (actual_split_physical_real_tail P Q (by linarith) (TT _ ((le_max_left T 1).trans Lt.le))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ⟨C,Cpos,?_⟩
  intro t
  by_cases H:0≤t
  · simpa only [abs_of_nonneg H] using pos t H
  · have R:actualSplitRealMatter A B (-t) α=actualSplitRealMatter A B t α:=
      (actual_split_natural_matter_radial_symmetry A B P t α Q).2
    simpa only [R,abs_of_nonpos (le_of_not_ge H)] using pos (-t) (by linarith)

def actualSplitSelfForce(A B:ℝ)(δ:ActualPairedRealPoint N)(i:Fin N):ℝ:=
  actualSplitRealMatter A B 0 (δ i)

lemma actual_split_self_force_pair(A B:ℝ)(x δ:ActualPairedRealPoint N)(i:Fin N):
    actualSplitPairedR A B x δ i i=actualSplitSelfForce A B δ i:=by
  unfold actualSplitPairedR actualSplitSelfForce actualPairedRadialDiff actualPairedAngleAvg
  rw [sub_self,show (δ i+δ i)/2=δ i by ring]

lemma self_row_upper (k:ℕ)(x:ActualPairedRealPoint N)(r e:Fin N→ℝ)(i:Fin N)(C:ℝ)
    (C0:0≤C)(E:∀j,0≤e j)(R:(k:ℝ)*x i+∑j:Fin N,r j=0)
    (H:∀j,j≠i→ -C*e j≤r j):
    r i≤(k:ℝ)*|x i|+C*(∑j:Fin N,e j):=by
  have B:(-C)*(∑j∈univ.erase i,e j)≤∑j∈univ.erase i,r j:=by
    rw [Finset.mul_sum]
    exact sum_le_sum (fun j hj=>H j (mem_erase.mp hj).1)
  have L:∑j∈univ.erase i,e j≤∑j:Fin N,e j:=
    sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _=>E j)
  have S:=sum_erase_add (univ:Finset (Fin N)) r (mem_univ i)
  have V:=mul_le_mul_of_nonneg_left L C0
  have X:=mul_le_mul_of_nonneg_left (neg_abs_le (x i)) (by positivity:(0:ℝ)≤k)
  linarith

lemma self_row_lower (k:ℕ)(x:ActualPairedRealPoint N)(r e:Fin N→ℝ)(i:Fin N)(C:ℝ)
    (C0:0≤C)(E:∀j,0≤e j)(R:(k:ℝ)*x i+∑j:Fin N,r j=0)
    (H:∀j,j≠i→ r j≤C*e j):
    -(k:ℝ)*|x i|-C*(∑j:Fin N,e j)≤r i:=by
  have Z:=self_row_upper k (fun j=> -x j) (fun j=> -r j) e i C C0 E
    (by simp only [mul_neg,sum_neg_distrib];linarith [R])
    (fun j J=>by linarith [H j J])
  simp only [abs_neg] at Z
  linarith

theorem actual_split_self_wall_row_bound(P:actualSplitNaturalParameters A B):
    ∃C:ℝ,0≤C∧∀{N k:ℕ}(x δ:ActualPairedRealPoint N)
      (OK:δ∈actualSplitPairedAllowed N A B)
      (R:∀i:Fin N,actualSplitPairedRealRow k A B x δ i=0)(i:Fin N),
      |actualSplitSelfForce A B δ i|≤(k:ℝ)*|x i|+
        C*(∑j:Fin N,Real.exp (-|x j-x i|))+|actualSplitRealMatter A B 0 0|:=by
  have L:(-B/2)∈actualSplitAllowedAngles A B:=⟨by linarith [P.2.2.1],by linarith [P.1,P.2.2.1]⟩
  have U:(A/2)∈actualSplitAllowedAngles A B:=⟨by linarith [P.1,P.2.2.1],by linarith [P.1]⟩
  obtain ⟨CL,CL0,CLB⟩:=actual_split_fixed_real_force_decay P L
  obtain ⟨CU,CU0,CUB⟩:=actual_split_fixed_real_force_decay P U
  let C:=max CL CU
  have C0:0≤C:=CL0.trans (le_max_left _ _)
  refine ⟨C,C0,?_⟩
  intro N k x δ OK R i
  let e(j:Fin N):ℝ:=Real.exp (-|x j-x i|)
  have E(j:Fin N):0≤e j:=(Real.exp_pos _).le
  have Z:=actual_split_physical_zero_allowed P
  have X:0≤(k:ℝ)*|x i|+C*(∑j:Fin N,e j):=by positivity
  by_cases H:0≤δ i
  · have LI(j:Fin N): -B/2≤actualPairedAngleAvg δ i j:=by
      unfold actualPairedAngleAvg
      linarith [(OK j).1]
    have Q(j:Fin N): -C*e j≤actualSplitPairedR A B x δ i j:=by
      have M:actualSplitRealMatter A B (x j-x i) (-B/2)≤actualSplitPairedR A B x δ i j:=
        (actual_split_joint_real_matter_angle_strict A B P _).monotoneOn L
          (actual_split_paired_angle_allowed_avg A B δ OK i j) (LI j)
      have V:=mul_le_mul_of_nonneg_right (le_max_left CL CU) (E j)
      have W:=CLB (x j-x i)
      change |actualSplitRealMatter A B (x j-x i) (-B/2)|≤CL*e j at W
      linarith [neg_abs_le (actualSplitRealMatter A B (x j-x i) (-B/2))]
    have T:=self_row_upper k x (actualSplitPairedR A B x δ i) e i C C0 E (R i) (fun j _=>Q j)
    rw [actual_split_self_force_pair] at T
    have B0:actualSplitRealMatter A B 0 0≤actualSplitSelfForce A B δ i:=
      (actual_split_joint_real_matter_angle_strict A B P 0).monotoneOn Z (OK i) H
    change |actualSplitSelfForce A B δ i|≤(k:ℝ)*|x i|+C*(∑j:Fin N,e j)+|actualSplitRealMatter A B 0 0|
    exact abs_le.mpr ⟨by linarith [neg_abs_le (actualSplitRealMatter A B 0 0)],by linarith [abs_nonneg (actualSplitRealMatter A B 0 0)]⟩
  · have UI(j:Fin N):actualPairedAngleAvg δ i j≤A/2:=by
      unfold actualPairedAngleAvg
      linarith [(OK j).2]
    have Q(j:Fin N):actualSplitPairedR A B x δ i j≤C*e j:=by
      have M:actualSplitPairedR A B x δ i j≤actualSplitRealMatter A B (x j-x i) (A/2):=
        (actual_split_joint_real_matter_angle_strict A B P _).monotoneOn
          (actual_split_paired_angle_allowed_avg A B δ OK i j) U (UI j)
      have V:=mul_le_mul_of_nonneg_right (le_max_right CL CU) (E j)
      have W:=CUB (x j-x i)
      change |actualSplitRealMatter A B (x j-x i) (A/2)|≤CU*e j at W
      linarith [le_abs_self (actualSplitRealMatter A B (x j-x i) (A/2))]
    have T:=self_row_lower k x (actualSplitPairedR A B x δ i) e i C C0 E (R i) (fun j _=>Q j)
    rw [actual_split_self_force_pair] at T
    have B0:actualSplitSelfForce A B δ i≤actualSplitRealMatter A B 0 0:=
      (actual_split_joint_real_matter_angle_strict A B P 0).monotoneOn (OK i) Z (le_of_not_ge H)
    change |actualSplitSelfForce A B δ i|≤(k:ℝ)*|x i|+C*(∑j:Fin N,e j)+|actualSplitRealMatter A B 0 0|
    exact abs_le.mpr ⟨by linarith [abs_nonneg (actualSplitRealMatter A B 0 0)],by linarith [le_abs_self (actualSplitRealMatter A B 0 0)]⟩

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
