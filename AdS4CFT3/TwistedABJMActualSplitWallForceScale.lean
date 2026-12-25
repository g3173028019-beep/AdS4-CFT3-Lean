import AdS4CFT3.TwistedABJMActualSplitWallForceBudget
/-!
# Actual split-root summed self wall logarithms are at most N sqrt N

The constant depends on fixed physical chemical split and fixed
nonzero CS level, never on N or any imposed microscopic spacing.
Use the same actual saddle whose real rows and global short-range
energy have already been proved; no freely chosen trial points.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {A B d:ℝ} {k:ℕ}

theorem actual_split_physical_self_force_scale(hk:0<k)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B):
    ∃C:ℝ,0≤C∧∀{N:ℕ}(hN:0<N)(S:ActualSplitControlledSaddle N k A B d),
      (∑i:Fin N,|actualSplitSelfForce A B S.δ i|)≤C*(N:ℝ)*Real.sqrt (N:ℝ):=by
  obtain ⟨C,C0,H⟩:=actual_split_self_wall_row_bound P
  let F:=12*Real.pi*actualSplitPhysicalCap k/((k:ℝ)*actualSplitPhysicalMargin A B d)
  let G:=actualSplitPhysicalCap k/actualSplitInteriorKernelFloor B (-d)
  let M:=|actualSplitRealMatter A B 0 0|
  have F0:0≤F:=by
    dsimp [F]
    have E:=actual_split_physical_margin_pos D
    exact div_nonneg (by positivity [actual_split_physical_cap_pos k]) (by positivity)
  have G0:0≤G:=by
    dsimp [G]
    exact div_nonneg (actual_split_physical_cap_pos k).le (actual_split_interior_kernel_floor_pos P D).le
  refine ⟨(k:ℝ)*F+C*G+M,by positivity,?_⟩
  intro N hN S
  let x:=actualSplitPhysicalRadialPoint hN S
  have Q:=actual_split_saddle_allowed S
  have R:= (actual_split_physical_radial_exact_rows hN hk P D S).2
  have HF:∑i:Fin N,|x i|≤F*(N:ℝ)*Real.sqrt (N:ℝ):=
    actual_split_physical_radial_first_moment hN hk P D S
  have HG:∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|)≤G*(N:ℝ)*Real.sqrt (N:ℝ):=
    actual_split_physical_aggregate_exponential hN P D S
      (-actualSplitPairedRealRow k A B S.x S.δ ⟨0,hN⟩/(k:ℝ))
  have E:=sum_le_sum (s:=univ) (fun i _=>H x S.δ Q R i)
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at E
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at E
  change (∑i:Fin N,|actualSplitSelfForce A B S.δ i|)≤(k:ℝ)*(∑i:Fin N,|x i|)+
    C*(∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|))+(N:ℝ)*M at E
  have n1:1≤(N:ℝ):=by exact_mod_cast hN
  have s1:1≤Real.sqrt (N:ℝ):=(Real.le_sqrt (show 0≤(1:ℝ) by norm_num) (show 0≤(N:ℝ) by positivity)).mpr (by simpa using n1)
  have Z:(N:ℝ)*M≤M*(N:ℝ)*Real.sqrt (N:ℝ):=by
    nlinarith [mul_le_mul_of_nonneg_left s1 (show 0≤M*(N:ℝ) by positivity)]
  exact E.trans (by
    have A1:=mul_le_mul_of_nonneg_left HF (show 0≤(k:ℝ) by positivity)
    have A2:=mul_le_mul_of_nonneg_left HG C0
    nlinarith)

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_split_physical_self_force_scale
