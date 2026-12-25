import AdS4CFT3.DiskQESCovariantRadialSmallGlobalAchronal

/-! # Explicit ambient weak achronal time slice containing the actual disk

From the verified strictly increasing physical depth, invert
the genuine radial chart on its depth interval. Extend time
to the entire Poincaré half space by clamping the depth before
that inverse. The resulting actual ambient time graph is
globally 1/3-Lipschitz in vertical depth, agrees exactly with
every actual constructed disk event, and has zero boundary
time. This supplies a concrete weak achronal ambient slice
for the disk, not just local spacelike tangencies. It does
not assert smooth differentiability at the artificial clamp
join or prove global HRT maximin.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.depth_endpoints {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    S.dimensionlessDepth 0=0 ∧ 0<S.dimensionlessDepth 1 := by
  unfold SmallActualCovariantRadialSolution.dimensionlessDepth depth
  exact ⟨mul_zero _,mul_pos (exp_pos _) zero_lt_one⟩

theorem SmallActualCovariantRadialSolution.depth_range {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):
    S.dimensionlessDepth '' Icc (0:ℝ) 1=Icc (0:ℝ) (S.dimensionlessDepth 1) := by
  apply Subset.antisymm
  · rintro z ⟨t,T,rfl⟩
    have H:=S.depth_strict_monotone.monotoneOn
    have A:=H (left_mem_Icc.mpr (zero_le_one: (0:ℝ)≤1)) T T.1
    have B:=H T (right_mem_Icc.mpr (zero_le_one: (0:ℝ)≤1)) T.2
    rw [S.depth_endpoints.1] at A
    exact ⟨A,B⟩
  · have E:=intermediate_value_Icc (zero_le_one: (0:ℝ)≤1) S.depth_continuous.continuousOn
    rwa [S.depth_endpoints.1] at E

def SmallActualCovariantRadialSolution.depthClamp {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (z : ℝ):ℝ:=max 0 (min (S.dimensionlessDepth 1) z)

theorem SmallActualCovariantRadialSolution.depth_clamp_mem {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (z : ℝ):
    S.depthClamp z∈Icc (0:ℝ) (S.dimensionlessDepth 1) := by
  unfold SmallActualCovariantRadialSolution.depthClamp
  exact ⟨le_max_left _ _,max_le S.depth_endpoints.2.le (min_le_left _ _)⟩

theorem SmallActualCovariantRadialSolution.depth_clamp_eq {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {z : ℝ} (Z : z∈Icc (0:ℝ) (S.dimensionlessDepth 1)):
    S.depthClamp z=z := by
  unfold SmallActualCovariantRadialSolution.depthClamp
  rw [min_eq_right Z.2,max_eq_right Z.1]

theorem SmallActualCovariantRadialSolution.depth_clamp_lipschitz {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (z w : ℝ):
    |S.depthClamp z-S.depthClamp w|≤|z-w| := by
  unfold SmallActualCovariantRadialSolution.depthClamp
  have E:=abs_max_sub_max_le_max (0:ℝ) (min (S.dimensionlessDepth 1) z) 0 (min (S.dimensionlessDepth 1) w)
  have E0:=abs_min_sub_min_le_max (S.dimensionlessDepth 1) z (S.dimensionlessDepth 1) w
  simp only [sub_self,abs_zero] at E E0
  rw [max_eq_right (abs_nonneg (min (S.dimensionlessDepth 1) z-min (S.dimensionlessDepth 1) w))] at E
  rw [max_eq_right (abs_nonneg (z-w))] at E0
  exact E.trans E0

theorem SmallActualCovariantRadialSolution.depth_inverse_exists {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (z : ℝ):
    ∃t∈Icc (0:ℝ) 1,S.dimensionlessDepth t=S.depthClamp z := by
  have E:=S.depth_clamp_mem z
  rw [←S.depth_range] at E
  exact E

def SmallActualCovariantRadialSolution.depthInverse {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (z : ℝ):ℝ:=
  Classical.choose (S.depth_inverse_exists z)

theorem SmallActualCovariantRadialSolution.depth_inverse_mem {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (z : ℝ):
    S.depthInverse z∈Icc (0:ℝ) 1 ∧ S.dimensionlessDepth (S.depthInverse z)=S.depthClamp z :=
  Classical.choose_spec (S.depth_inverse_exists z)

theorem SmallActualCovariantRadialSolution.depth_inverse_exact {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    S.depthInverse (S.dimensionlessDepth t)=t := by
  have E:S.dimensionlessDepth t∈Icc (0:ℝ) (S.dimensionlessDepth 1):=by
    rw [←S.depth_range]
    exact ⟨t,T,rfl⟩
  obtain ⟨U,X⟩:=S.depth_inverse_mem (S.dimensionlessDepth t)
  rw [S.depth_clamp_eq E] at X
  exact S.depth_strict_monotone.injOn U T X

def SmallActualCovariantRadialSolution.ambientVerticalTime {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u z : ℝ):ℝ:=
  exp u*S.time (S.depthInverse (z/exp u))

theorem SmallActualCovariantRadialSolution.ambient_vertical_time_lipschitz {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u z w : ℝ):
    |S.ambientVerticalTime u z-S.ambientVerticalTime u w|≤(1/3)*|z-w| := by
  obtain ⟨A,E⟩:=S.depth_inverse_mem (z/exp u)
  obtain ⟨B,F⟩:=S.depth_inverse_mem (w/exp u)
  have L:=S.time_depth_contractivity B A
  rw [E,F] at L
  have L0:=S.depth_clamp_lipschitz (z/exp u) (w/exp u)
  have L1:=L.trans (mul_le_mul_of_nonneg_left L0 (by norm_num : 0≤(1/3:ℝ)))
  unfold SmallActualCovariantRadialSolution.ambientVerticalTime
  rw [←mul_sub,abs_mul,abs_of_pos (exp_pos u)]
  have L2:=mul_le_mul_of_nonneg_left L1 (exp_nonneg u)
  have E0:exp u*((1/3)*|z/exp u-w/exp u|)=(1/3)*|z-w|:=by
    rw [←sub_div,abs_div,abs_of_pos (exp_pos u)]
    field_simp [(exp_pos u).ne']
    <;> ring
  exact L2.trans_eq E0

theorem SmallActualCovariantRadialSolution.ambient_time_matches_event {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    S.ambientVerticalTime u (S.actualEvent u t φ).spatial.z=(S.actualEvent u t φ).time := by
  have E:(S.actualEvent u t φ).spatial.z=exp u*S.dimensionlessDepth t:=by
    unfold SmallActualCovariantRadialSolution.actualEvent centerEvent polarPoint cylindricalPoint
      SmallActualCovariantRadialSolution.dimensionlessDepth depth
    rw [exp_add]
    ring
  unfold SmallActualCovariantRadialSolution.ambientVerticalTime
  rw [E,show exp u*S.dimensionlessDepth t/exp u=S.dimensionlessDepth t by field_simp [(exp_pos u).ne'],
    S.depth_inverse_exact T]
  rfl

theorem SmallActualCovariantRadialSolution.ambient_boundary_time_zero {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ):
    S.ambientVerticalTime u 0=0 := by
  have T:(0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  unfold SmallActualCovariantRadialSolution.ambientVerticalTime
  have E:S.depthInverse 0=0:=by simpa only [S.depth_endpoints.1] using S.depth_inverse_exact T
  rw [zero_div,E,S.anchored.2.1,mul_zero]

def SmallActualCovariantRadialSolution.ambientWeakTimeGraph {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) (p : UpperCoord):Event:=
  ⟨S.ambientVerticalTime u p.z,p⟩

theorem SmallActualCovariantRadialSolution.ambient_weak_graph_pair_gap {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) (p q : UpperCoord):
    (p.x-q.x)^2+(p.y-q.y)^2+(8/9)*(p.z-q.z)^2≤
      conformalEventGap (S.ambientWeakTimeGraph u p) (S.ambientWeakTimeGraph u q) := by
  have E:=S.ambient_vertical_time_lipschitz u p.z q.z
  have E0:=pow_le_pow_left₀ (abs_nonneg _) E 2
  rw [sq_abs,mul_pow,sq_abs] at E0
  unfold conformalEventGap SmallActualCovariantRadialSolution.ambientWeakTimeGraph
  dsimp
  nlinarith only [E0]

theorem SmallActualCovariantRadialSolution.actual_event_on_ambient_slice {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u : ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    S.ambientWeakTimeGraph u (S.actualEvent u t φ).spatial=S.actualEvent u t φ := by
  unfold SmallActualCovariantRadialSolution.ambientWeakTimeGraph
  rw [S.ambient_time_matches_event u T φ]

#print axioms SmallActualCovariantRadialSolution.ambient_weak_graph_pair_gap
#print axioms SmallActualCovariantRadialSolution.actual_event_on_ambient_slice
end AdS4CFT3.DiskQES.Covariant
