import AdS4CFT3.AnnularRTCommonCutoff

/-!
# The retained interval is exactly the geometric region z≥δ

The cap selection used in the finite action is not an arbitrary
point-sampling prescription. For every sufficiently small physical UV
cutoff, each edge is strictly monotone, the compact middle remains
above the cutoff, and *all and only* points between the selected
parameters survive the actual upper-half-space regulator.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.AnnularRT

def sideRate (a b σ s : ℝ) := exp (b+σ*profile a 0 s)*a*(cos s+σ*waistSpeed a s*sin s)

theorem sideHeight_d {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (b σ s : ℝ) :
    HasDerivAt (sideHeight a b σ) (sideRate a b σ s) s := by
  have h := (((profile_d A 0 s).const_mul σ).const_add b).exp
  apply (h.fun_mul ((hasDerivAt_sin s).const_mul a)).congr_deriv
  unfold sideRate; ring

theorem sideRate_cont {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (b σ : ℝ) : Continuous (sideRate a b σ) := by
  have p : Continuous (profile a 0) := continuous_iff_continuousAt.mpr (fun s=>(profile_d A 0 s).continuousAt)
  exact ((continuous_exp.comp (continuous_const.add (continuous_const.mul p))).mul continuous_const).mul
    (continuous_cos.add ((continuous_const.mul (waistSpeed_cont A)).mul continuous_sin))

theorem strictly_monotone_cap {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (b σ : ℝ) :
    ∃c∈Ioc (0:ℝ) (π/4),StrictMonoOn (sideHeight a b σ) (Icc 0 c) := by
  have p : 0<sideRate a b σ 0 := by
    simp only [sideRate,(zero_profile A).1,mul_zero,add_zero,cos_zero,sin_zero,mul_one]; exact mul_pos (exp_pos _) A.1
  have V := (sideRate_cont A b σ).continuousAt.eventually_const_lt p
  obtain ⟨e,ep,E⟩ := Metric.eventually_nhds_iff.mp V
  let c := min (e/2) (π/4)
  have cp : 0<c := lt_min (by positivity) (by positivity)
  refine ⟨c,⟨cp,min_le_right _ _⟩,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (sideHeight_cont A b σ).continuousOn
  intro s S; rw [interior_Icc] at S
  rw [(sideHeight_d A b σ s).deriv]
  apply E; rw [Real.dist_eq,sub_zero,abs_of_pos S.1]
  exact S.2.trans ((min_le_left _ _).trans_lt (by linarith only [ep]))

theorem physical_cut_retains_exactly {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀s∈Icc (0:ℝ) π,
      (δ≤surfaceDepth a u s ↔ innerCut a u δ≤s ∧ s≤π-outerCut a u δ) := by
  let v := u+2*halfWidth a
  let L := innerCut a u
  let H := outerCut a u
  obtain ⟨x,X,mx⟩ := strictly_monotone_cap A u 1
  obtain ⟨y,Y,my⟩ := strictly_monotone_cap A v (-1)
  have middle : x≤π-y := by linarith only [X.2,Y.2,pi_pos]
  have C : Continuous (surfaceDepth a u) := (sideHeight_cont A u 1).congr (fun s=>(physical_end_heights A u s).1.symm)
  obtain ⟨b,B,bmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr middle) C.continuousOn
  have depthMid : 0<surfaceDepth a u b := (physical_end_heights A u b).1 ▸ sideHeight_pos A.1
    ⟨X.1.trans_le B.1,by linarith only [B.2,Y.1]⟩ u 1
  have q : π/4∈Ioo (0:ℝ) π := ⟨by positivity,by linarith only [pi_pos]⟩
  have Lz : Tendsto L (𝓝[>] 0) (𝓝 0) := (tendsto_nhdsWithin_iff.mp (sideCut_tends_rim A u 1)).1
  have Hz : Tendsto H (𝓝[>] 0) (𝓝 0) := (tendsto_nhdsWithin_iff.mp (sideCut_tends_rim A v (-1))).1
  filter_upwards [Ioo_mem_nhdsGT (sideHeight_pos A.1 q u 1),Ioo_mem_nhdsGT (sideHeight_pos A.1 q v (-1)),
    Ioo_mem_nhdsGT depthMid,Lz.eventually_lt_const X.1,Hz.eventually_lt_const Y.1] with δ dl dh dm lx hy
  obtain ⟨lI,el⟩ := sideCut_spec A u 1 (Ioo_subset_Ioc_self dl)
  obtain ⟨hI,eh⟩ := sideCut_spec A v (-1) (Ioo_subset_Ioc_self dh)
  have il : L δ∈Icc (0:ℝ) x := ⟨lI.1.le,lx.le⟩
  have ih : H δ∈Icc (0:ℝ) y := ⟨hI.1.le,hy.le⟩
  intro s S; change _ ↔ L δ≤s ∧ s≤π-H δ
  rcases le_or_gt s x with low|lo
  · have si : s∈Icc (0:ℝ) x := ⟨S.1,low⟩
    have bh : s≤π-H δ := by linarith only [low,middle,hy]
    rw [and_iff_left bh,(physical_end_heights A u s).1]
    calc δ≤sideHeight a u 1 s ↔ sideHeight a u 1 (L δ)≤sideHeight a u 1 s := by rw [show sideHeight a u 1 (L δ)=δ from el]
         _ ↔ L δ≤s := mx.le_iff_le il si
  rcases le_or_gt (π-y) s with high|hi
  · have si : π-s∈Icc (0:ℝ) y := ⟨sub_nonneg.mpr S.2,by linarith⟩
    have bl : L δ≤s := lx.le.trans lo.le
    have R := (physical_end_heights A u (π-s)).2
    rw [sub_sub_cancel] at R
    rw [and_iff_right bl,R]
    calc δ≤sideHeight a v (-1) (π-s) ↔ sideHeight a v (-1) (H δ) ≤ sideHeight a v (-1) (π-s) := by rw [show sideHeight a v (-1) (H δ)=δ from eh]
         _ ↔ H δ≤π-s := my.le_iff_le ih si
         _ ↔ s≤π-H δ := by constructor <;> intro h <;> linarith
  · have z := bmin (show s∈Icc x (π-y) from ⟨lo.le,hi.le⟩)
    exact ⟨fun _=>⟨lx.le.trans lo.le,by linarith only [hy,hi]⟩,fun _=>dm.2.le.trans z⟩

#print axioms physical_cut_retains_exactly
end AdS4CFT3.AnnularRT
