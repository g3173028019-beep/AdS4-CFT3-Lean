import AdS4CFT3.AnnularRTUnmarkedFiber
import AdS4CFT3.AnnularRTFixedRoundCut

/-!
# No prescribed pairing of the two circular rims

A regular compact one-dimensional slice is a finite collection of
intervals and circles. Its two marked rim intersections are the only
non-axis endpoints. We do not supply a path or an axis/through choice:
the endpoint incidence relation forces the relevant components, and
all unmarked components carry nonnegative unsigned area. The result
allows handles and multiple angular backtracks in the underlying chart
assembly; the reduction from an arbitrary smooth surface is a separate
coarea and regular-value input.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

structure PolarSkeleton (p q : FiberEnd) (n : ℕ) where
  intervals : Fin n→FiberComponent
  i : Fin n
  j : Fin n
  b : Bool
  d : Bool
  different : (i,b)≠(j,d)
  inner : (intervals i).atSide b=p
  outer : (intervals j).atSide d=q
  unmarked : ∀(v : Fin n) (t : Bool),(v,t)≠(i,b)→(v,t)≠(j,d)→((intervals v).atSide t).height=1
  loops : List ClosedFiber

def PolarSkeleton.mass {p q : FiberEnd} {n : ℕ} (S : PolarSkeleton p q n) :=
  (∑i,(S.intervals i).path.mass)+(S.loops.map (fun e=>e.2.mass)).sum

private theorem flip_forced {x y : Bool} (h : x≠y) : (!x)=y := by cases x <;> cases y <;> simp_all
private theorem not_same_side (x : Bool) : (!x)≠x := by cases x <;> decide

theorem skeleton_bound {p q : FiberEnd} {n : ℕ} (S : PolarSkeleton p q n) (P : p.height∈Ioo (0:ℝ) 1)
    (Q : q.height∈Ioo (0:ℝ) 1) {w : ℝ} (wp : 0<w) (W : q.scale-p.scale=2*w) :
    2*optimizedHalf w+1/p.height+1/q.height≤S.mass := by
  have loops (l : List ClosedFiber) : 0≤(l.map (fun e=>e.2.mass)).sum := by
    induction l with
    | nil => simp
    | cons e _ h => simpa only [List.map_cons,List.sum_cons] using add_nonneg e.2.mass_nonneg h
  unfold PolarSkeleton.mass
  apply le_add_of_le_of_nonneg _ (loops _)
  by_cases same : S.i=S.j
  · have b : S.b≠S.d := fun h=>S.different (Prod.ext same h)
    have out : (S.intervals S.i).atSide (!S.b)=q := by rw [same,flip_forced b]; exact S.outer
    have H := (S.intervals S.i).both_rims S.b P Q S.inner out wp W
    exact H.trans (Finset.single_le_sum (fun i _=>(S.intervals i).path.mass_nonneg) (Finset.mem_univ S.i))
  · have t := S.unmarked S.i (!S.b) (fun e=>not_same_side _ (congrArg Prod.snd e)) (fun e=>same (congrArg Prod.fst e))
    have u := S.unmarked S.j (!S.d) (fun e=>same (congrArg Prod.fst e).symm) (fun e=>not_same_side _ (congrArg Prod.snd e))
    have L := (S.intervals S.i).axis_opposite S.b t
    have R := (S.intervals S.j).axis_opposite S.d u
    rw [S.inner] at L; rw [S.outer] at R
    have compare : (S.intervals S.i).path.mass+(S.intervals S.j).path.mass≤∑i,(S.intervals i).path.mass := by
      have C := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>(S.intervals i).path.mass)
        (Finset.subset_univ ({S.i,S.j}:Finset (Fin n))) (fun i _ _=>(S.intervals i).path.mass_nonneg)
      simpa only [Finset.sum_pair same] using C
    linarith only [L,R,compare,optimized_le_caps w]

structure SlicedPlateau (p q : FiberEnd) where
  regularMass : ℝ→ℝ
  components : ∀ᵐ θ∂volume.restrict (Icc (0:ℝ) (2*π)),∃(n : ℕ) (S : PolarSkeleton p q n),regularMass θ=S.mass
  integrable : IntervalIntegrable regularMass volume 0 (2*π)
  criticalArea : ℝ
  criticalNonnegative : 0≤criticalArea

def SlicedPlateau.area {p q : FiberEnd} (S : SlicedPlateau p q) := (∫θ in 0..2*π,S.regularMass θ)+S.criticalArea

theorem unpaired_total_bound {p q : FiberEnd} (S : SlicedPlateau p q) (P : p.height∈Ioo (0:ℝ) 1)
    (Q : q.height∈Ioo (0:ℝ) 1) {w : ℝ} (wp : 0<w) (W : q.scale-p.scale=2*w) :
    2*optimizedHalf w≤S.area/(2*π)-1/p.height-1/q.height := by
  let c := 2*optimizedHalf w+1/p.height+1/q.height
  have ae : (fun _=>c) ≤ᵐ[volume.restrict (Icc 0 (2*π))] S.regularMass :=
    S.components.mono (fun _ ⟨_,f,e⟩=>e ▸ skeleton_bound f P Q wp W)
  have O : (0:ℝ)<2*π := by positivity
  have M := intervalIntegral.integral_mono_ae_restrict O.le intervalIntegrable_const S.integrable ae
  rw [intervalIntegral.integral_const] at M; simp only [sub_zero,smul_eq_mul] at M
  have h : c≤S.area/(2*π) := (le_div_iff₀ O).mpr (by unfold SlicedPlateau.area; linarith only [M,S.criticalNonnegative,mul_comm c (2*π)])
  unfold c at h; linarith

theorem unpaired_fixed_round_limit {r R area : ℝ} (rp : 0<r) (sep : r<R) (raw : ℝ→ℝ)
    (geo : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃S:SlicedPlateau (circularRim r δ) (circularRim R δ),S.area=raw δ)
    (finite : Tendsto (fun δ=>raw δ/(2*π)-(r+R)/δ) (𝓝[>] 0) (𝓝 area)) :
    2*optimizedHalf (boundaryWidth r R)≤area := by
  have wp := boundary_modulus_positive rp sep
  have H := ((optimizer_concave.continuousOn isOpen_Ioi).continuousAt (isOpen_Ioi.mem_nhds wp)).tendsto.comp (cutoff_width_tends rp sep)
  have low := ((H.const_mul 2).add (counter_excess_tends rp)).add (counter_excess_tends (rp.trans sep))
  simp only [add_zero] at low
  apply le_of_tendsto_of_tendsto low finite
  filter_upwards [geo,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ G d
  obtain ⟨S,e⟩ := G
  have cmp := unpaired_total_bound S (circular_rim_height rp d) (circular_rim_height (rp.trans sep) d)
    (cutoff_modulus_positive rp sep) (show (circularRim R δ).scale-(circularRim r δ).scale=2*cutoffWidth r R δ by unfold cutoffWidth; ring)
  rw [e] at cmp; dsimp only [Function.comp_apply]; rw [add_div]; linarith

#print axioms skeleton_bound
#print axioms unpaired_fixed_round_limit
end AdS4CFT3.AnnularRT
