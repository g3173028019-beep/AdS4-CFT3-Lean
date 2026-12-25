import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Complete-space direct method for the closed temporal spacelike domain

A nonempty closed midpoint-stable subset of a real complete normed
space has a unique minimizer of a bounded-below sequentially
lower-semicontinuous functional with genuine positive strong
midpoint gap. This direct method accommodates the closed
spacelike inequality, rather than assuming strict spacelike
openness gives a compact set. It is used for the temporal
relative area loss minus a prescribed affine height functional.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant

theorem closed_midpoint_minimizer_exists_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : Set E} (N : D.Nonempty) (C : IsClosed D)
    (M : ∀u∈D,∀v∈D,(1/2:ℝ) • (u+v)∈D)
    (f : E→ℝ) (B : BddBelow (f '' D)) {c : ℝ} (C0 : 0<c)
    (S : ∀u∈D,∀v∈D,f ((1/2:ℝ) • (u+v))+c*‖u-v‖^2≤(f u+f v)/2)
    (L : ∀{u : ℕ→E} {v : E} {m : ℝ},(∀n,u n∈D)→Tendsto u atTop (𝓝 v)→
      Tendsto (fun n=>f (u n)) atTop (𝓝 m)→f v≤m):
    ∃!v:E,v∈D ∧ ∀w∈D,f v≤f w := by
  let m:=sInf (f '' D)
  have F:(f '' D).Nonempty:=N.image f
  have A:∀n:ℕ,∃u∈D,f u<m+1/((n:ℝ)+1):=by
    intro n
    obtain ⟨v,⟨u,U,rfl⟩,V⟩:=exists_lt_of_csInf_lt F
      (show m<m+1/((n:ℝ)+1) from lt_add_of_pos_right m (by positivity))
    exact ⟨u,U,V⟩
  choose u U A using A
  have K:∀n:ℕ,m≤f (u n):=fun n=>csInf_le B ⟨u n,U n,rfl⟩
  have T:Tendsto (fun n=>f (u n)) atTop (𝓝 m):=by
    have W:Tendsto (fun n:ℕ=>m+1/((n:ℝ)+1)) atTop (𝓝 m):=by
      simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add m
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds W K (fun n=>(A n).le)
  have R(p q:ℕ):c*‖u p-u q‖^2≤(f (u p)+f (u q))/2-m:=by
    have E:=S (u p) (U p) (u q) (U q)
    have N0:m≤f ((1/2:ℝ) • (u p+u q)):=csInf_le B ⟨_,M _ (U p) _ (U q),rfl⟩
    linarith only [E,N0]
  have CU:CauchySeq u:=by
    rw [Metric.cauchySeq_iff]
    intro η η0
    obtain ⟨N,HN⟩:=Metric.tendsto_atTop.mp T (c*η^2) (by positivity)
    refine ⟨N,?_⟩
    intro p P0 q Q0
    have Hp:=HN p P0
    have Hq:=HN q Q0
    rw [Real.dist_eq] at Hp Hq
    have A0:f (u p)-m<c*η^2:=(le_abs_self _).trans_lt Hp
    have B0:f (u q)-m<c*η^2:=(le_abs_self _).trans_lt Hq
    have D0:c*‖u p-u q‖^2<c*η^2:=by linarith only [R p q,A0,B0]
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) η0.le).mp (lt_of_mul_lt_mul_left D0 C0.le)
  obtain ⟨v,V⟩:=cauchySeq_tendsto_of_complete CU
  have VD:v∈D:=C.mem_of_tendsto V (Eventually.of_forall U)
  have E:f v=m:=le_antisymm (L U V T) (csInf_le B ⟨v,VD,rfl⟩)
  have A0:∀w∈D,f v≤f w:=fun w W=>E.trans_le (csInf_le B ⟨w,W,rfl⟩)
  refine ⟨v,⟨VD,A0⟩,?_⟩
  intro w W
  have Z:=S w W.1 v VD
  have P:=A0 _ (M w W.1 v VD)
  have Q:=W.2 v VD
  have B0:c*‖w-v‖^2≤0:=by linarith only [Z,P,Q]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right B0 C0) (sq_nonneg _))))

#print axioms closed_midpoint_minimizer_exists_unique
end AdS4CFT3.DiskQES.Covariant
