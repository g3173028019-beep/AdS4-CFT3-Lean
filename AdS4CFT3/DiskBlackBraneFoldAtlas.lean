import AdS4CFT3.DiskBlackBraneFoldPatch

/-!
# Fold cancellation and gluing arbitrary radial subdivisions

Folds may appear and disappear at different radii. The matching datum
is the *oriented height trace*, not equality of branch counts or branch
labels. Two coincident opposite sheets make exactly zero contribution
to every trace test. Telescoping the optical work therefore proves a
single lower bound for any finite family of folded bands, with a strict
integrated penalty whenever a reverse sheet is present on a genuine band.
-/
noncomputable section
open Real Set Filter MeasureTheory Finset
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def sheetTrace {X : Type*} (t : SheetStack X) (z : X→ℝ) (f : ℝ→ℝ) := t.signed fun i=>f (z i)

theorem cancel_fold_pair {X : Type*} {z : X→ℝ} {i j : X} (t : SheetStack X) (same : z i=z j) :
    sheetTrace (.prepend i j t) z=sheetTrace t z := by
  funext f; simp only [sheetTrace,SheetStack.signed,same,sub_self,zero_add]

theorem end_pair_trace {X : Type*} {z : X→ℝ} {i j k : X} (same : z j=z k) :
    sheetTrace (.prepend i j (.single k)) z=sheetTrace (.single i) z := by
  funext f; simp only [sheetTrace,SheetStack.signed,same]; ring

def traceWork (M R l x : ℝ) (F : (ℝ→ℝ)→ℝ) :=
  x*leafNormalR M R x*(F (opticalHeight M l)-opticalHeight M l (properAltitude M R x))

theorem fold_work_trace {X : Type*} (M R l x : ℝ) (t : SheetStack X) (v : X→ℝ→ℝ) :
    foldBoundaryWork M R l t v x=traceWork M R l x (sheetTrace t (fun i=>v i x)) := by
  unfold foldBoundaryWork heightWork traceWork sheetTrace
  rw [SheetStack.signed_scale,SheetStack.signed_sub,SheetStack.signed_const]

structure FoldAtlas (X : Type*) (M R : ℝ) (n : ℕ) where
  cuts : ℕ→ℝ
  stack : ℕ→SheetStack X
  height : ℕ→X→ℝ→ℝ
  slope : ℕ→X→ℝ→ℝ
  angular : ℕ→X→ℝ→ℝ
  trace : ℕ→(ℝ→ℝ)→ℝ
  span : ∀j<n,0<cuts j ∧ cuts j<cuts (j+1) ∧ cuts (j+1)<R
  patch : ∀j<n,FoldPatch M (cuts j) (cuts (j+1)) (stack j) (height j) (slope j) (angular j)
  lowerMatch : ∀j<n,sheetTrace (stack j) (fun i=>height j i (cuts j))=trace j
  upperMatch : ∀j<n,sheetTrace (stack j) (fun i=>height j i (cuts (j+1)))=trace (j+1)
  bottom : trace 0=(fun f=>f (properAltitude M R (cuts 0)))
  top : trace n=(fun f=>f (properAltitude M R (cuts n)))

namespace FoldAtlas
variable {X : Type*} {M R : ℝ} {n : ℕ}

def area (P : FoldAtlas X M R n) :=
  ∑j ∈ range n, foldRayArea M (P.cuts j) (P.cuts (j+1)) (P.stack j) (P.height j) (P.slope j) (P.angular j)
def reverseCost (P : FoldAtlas X M R n) :=
  ∑j ∈ range n, foldReverseCost M R (P.cuts j) (P.cuts (j+1)) (P.stack j) (P.height j)

theorem least_area (P : FoldAtlas X M R n) (hM : 0≤M) (hr : 0<R) (l : ℝ) (L : l∈exteriorHeight M) :
    leafAnnulusRayArea M R (P.cuts 0) (P.cuts n)+P.reverseCost≤P.area := by
  let c := P.cuts
  let B (j : ℕ) := leafAnnulusRayArea M R (c j) (c (j+1))
  let A (j : ℕ) := foldRayArea M (c j) (c (j+1)) (P.stack j) (P.height j) (P.slope j) (P.angular j)
  let E (j : ℕ) := foldReverseCost M R (c j) (c (j+1)) (P.stack j) (P.height j)
  let W (j : ℕ) := traceWork M R l (c j) (P.trace j)
  have Q (j : ℕ) (hj : j∈range n) : B j+E j≤A j+(W (j+1)-W j) := by
    have J := mem_range.mp hj
    obtain ⟨ap,ab,bR⟩ := P.span j J
    have H := folded_patch_estimate hM hr L ap ab.le bR (P.patch j J)
    rw [fold_work_trace,fold_work_trace,P.lowerMatch j J,P.upperMatch j J] at H
    change B j+E j≤A j+W (j+1)-W j at H
    linarith only [H]
  have U := Finset.sum_le_sum Q
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_range_sub W] at U
  have eq0 : W 0=0 := by simp [W,traceWork,P.bottom,c]
  have eqn : W n=0 := by simp [W,traceWork,P.top,c]
  rw [eq0,eqn,sub_self,add_zero] at U
  have I (j : ℕ) (hj : j<n) : IntervalIntegrable (leafVerticalArea M R) volume (c j) (c (j+1)) := by
    obtain ⟨ap,ab,bR⟩ := P.span j hj
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ab.le]
    intro x hx
    exact (leafVerticalArea_contAt hM hr ⟨ap.trans_le hx.1,hx.2.trans_lt bR⟩).continuousWithinAt
  have T : ∑j ∈ range n,B j=leafAnnulusRayArea M R (c 0) (c n) := intervalIntegral.sum_integral_adjacent_intervals I
  rwa [T] at U

theorem reverseCost_nonneg (P : FoldAtlas X M R n) (hM : 0≤M) (hr : 0<R) : 0≤P.reverseCost := by
  apply sum_nonneg; intro j hj; have J := mem_range.mp hj
  obtain ⟨ap,ab,bR⟩ := P.span j J
  apply intervalIntegral.integral_nonneg ab.le
  intro x hx; have I : x∈Ioo (0:ℝ) R := ⟨ap.trans_le hx.1,hx.2.trans_lt bR⟩
  exact (P.stack j).reversed_nonneg (fun i=>(reversePenalty_pos hM hr I ((P.patch j J).exterior i x hx)).le)

theorem strict_of_fold (P : FoldAtlas X M R n) (hM : 0≤M) (hr : 0<R) (l : ℝ) (L : l∈exteriorHeight M)
    {k : ℕ} (hk : k<n) {i j : X} {t : SheetStack X} (fold : P.stack k=.prepend i j t) :
    leafAnnulusRayArea M R (P.cuts 0) (P.cuts n)<P.area := by
  have C := P.least_area hM hr l L
  let E (j : ℕ) := foldReverseCost M R (P.cuts j) (P.cuts (j+1)) (P.stack j) (P.height j)
  have N (j : ℕ) (hj : j∈range n) : 0≤E j := by
    obtain ⟨ap,ab,bR⟩ := P.span j (mem_range.mp hj)
    apply intervalIntegral.integral_nonneg ab.le
    intro x hx; have H : x∈Ioo (0:ℝ) R := ⟨ap.trans_le hx.1,hx.2.trans_lt bR⟩
    exact (P.stack j).reversed_nonneg (fun a=>(reversePenalty_pos hM hr H ((P.patch j (mem_range.mp hj)).exterior a x hx)).le)
  obtain ⟨ap,ab,bR⟩ := P.span k hk
  have kp : 0<E k := by
    have V := P.patch k hk; rw [fold] at V
    unfold E; rw [fold]; exact fold_positive_reverse hM hr ap ab bR V
  have P0 : 0<P.reverseCost := kp.trans_le (Finset.single_le_sum N (mem_range.mpr hk))
  linarith only [C,P0]

end FoldAtlas
#print axioms FoldAtlas.least_area
#print axioms FoldAtlas.strict_of_fold
end AdS4CFT3.DiskThermal.BlackBrane
