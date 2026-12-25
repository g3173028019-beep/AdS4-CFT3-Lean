import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Covering.Quotient
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! Finite isometric quotients, with the quotient topology, not a postulated
downstairs metric. Locally the quotient chord distance equals upstairs
distance anywhere the finite action is free. -/
noncomputable section
namespace AdS4CFT3.OrbitMetric
variable (G X : Type*) [Group G] [Fintype G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
abbrev Orb := Quotient (MulAction.orbitRel G X)

def repDist (x y : X) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun g : G => dist x (g • y))

omit [IsIsometricSMul G X] in
theorem repDist_le (x y : X) (g : G) : repDist G X x y ≤ dist x (g • y) :=
  Finset.inf'_le _ (Finset.mem_univ g)

theorem exists_min (x y : X) : ∃ g : G, repDist G X x y = dist x (g • y) := by
  obtain ⟨g,_,hg⟩ := (Finset.inf'_le_iff (s := Finset.univ) (H := Finset.univ_nonempty)
    (f := fun g : G => dist x (g • y))).1 (show repDist G X x y ≤ repDist G X x y from le_rfl)
  exact ⟨g, le_antisymm (repDist_le G X x y g) hg⟩

theorem rep_nonneg (x y : X) : 0 ≤ repDist G X x y := by
  obtain ⟨g,hg⟩ := exists_min G X x y; rw [hg]; exact dist_nonneg

private theorem smul_bound (x y : X) (h k : G) :
    repDist G X (h • x) (k • y) ≤ repDist G X x y := by
  obtain ⟨g,hg⟩ := exists_min G X x y
  calc
    _ ≤ dist (h • x) ((h*g*k⁻¹) • (k • y)) := repDist_le G X _ _ _
    _ = dist (h • x) (h • (g • y)) := by rw [← mul_smul, inv_mul_cancel_right, mul_smul]
    _ = _ := ((isometry_smul X h).dist_eq x (g • y)).trans hg.symm

theorem rep_invariant (x y : X) (h k : G) :
    repDist G X (h • x) (k • y) = repDist G X x y := by
  apply le_antisymm (smul_bound G X x y h k)
  simpa using smul_bound G X (h • x) (k • y) h⁻¹ k⁻¹

def quotientDist : Orb G X → Orb G X → ℝ := Quotient.lift₂ (repDist G X) (by
  intro a b c d hac hbd
  obtain ⟨h,rfl⟩ := hac
  obtain ⟨k,rfl⟩ := hbd
  exact rep_invariant G X c d h k)

theorem dist_mk (x y : X) : quotientDist G X (Quotient.mk'' x) (Quotient.mk'' y) = repDist G X x y := rfl

theorem rep_triangle (x y z : X) : repDist G X x z ≤ repDist G X x y + repDist G X y z := by
  obtain ⟨a,ha⟩ := exists_min G X x y
  obtain ⟨b,hb⟩ := exists_min G X y z
  calc
    _ ≤ dist x ((a*b) • z) := repDist_le G X x z _
    _ ≤ dist x (a • y) + dist (a • y) ((a*b) • z) := dist_triangle _ _ _
    _ = _ := by rw [ha,hb,mul_smul, (isometry_smul X a).dist_eq y (b • z)]

private theorem rep_symm_le (x y : X) : repDist G X y x ≤ repDist G X x y := by
  obtain ⟨g,hg⟩ := exists_min G X x y
  calc
    _ ≤ dist y (g⁻¹ • x) := repDist_le G X y x g⁻¹
    _ = dist (g • y) x := by
      have h := (isometry_smul X g).dist_eq y (g⁻¹ • x)
      simpa using h.symm
    _ = _ := (dist_comm _ _).trans hg.symm

theorem rep_symm (x y : X) : repDist G X x y = repDist G X y x :=
  le_antisymm (rep_symm_le G X y x) (rep_symm_le G X x y)

theorem rep_le_original (x y : X) : repDist G X x y ≤ dist x y := by
  simpa using repDist_le G X x y (1:G)

private theorem open_iff (s : Set (Orb G X)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ y, quotientDist G X x y < r → y ∈ s := by
  let Q : X → Orb G X := Quotient.mk''
  have hQ : Topology.IsQuotientMap Q := isQuotientMap_quotient_mk'
  rw [← hQ.isOpen_preimage, Metric.isOpen_iff]
  constructor
  · intro h w
    induction w using Quotient.inductionOn with
    | _ x =>
      intro hx
      obtain ⟨r,hr,hb⟩ := h x hx
      refine ⟨r,hr,?_⟩
      intro q
      induction q using Quotient.inductionOn with
      | _ y =>
        intro hy
        obtain ⟨g,hg⟩ := exists_min G X x y
        have hb' : g • y ∈ Metric.ball x r := by
          rw [Metric.mem_ball,dist_comm,← hg]; exact hy
        have hmem := hb hb'
        change Q (g • y) ∈ s at hmem
        have he : Q (g • y) = Q y := Quotient.sound ⟨g,rfl⟩
        rwa [he] at hmem
  · intro h x hx
    obtain ⟨r,hr,hb⟩ := h (Q x) hx
    refine ⟨r,hr,fun y hy => hb (Q y) ?_⟩
    exact (rep_le_original G X x y).trans_lt (by rw [dist_comm]; exact hy)

@[instance_reducible] def metricSpace : MetricSpace (Orb G X) := MetricSpace.ofDistTopology (quotientDist G X)
  (fun y => Quotient.inductionOn y fun x => by
    change repDist G X x x = 0
    exact le_antisymm (by simpa using rep_le_original G X x x) (rep_nonneg G X x x))
  (fun x y => Quotient.inductionOn₂ x y (rep_symm G X))
  (fun x y z => Quotient.inductionOn₃ x y z (rep_triangle G X))
  (open_iff G X)
  (fun x y => Quotient.inductionOn₂ x y fun a b h => by
    obtain ⟨g,hg⟩ := exists_min G X a b
    have h₁ : dist a (g • b) = 0 := hg.symm.trans h
    exact Quotient.sound ⟨g,(dist_eq_zero.mp h₁).symm⟩)

/-- Pointwise injectivity radius lower bound: in the ball with radius less
than a quarter of the smallest nontrivial displacement, the identity image
minimizes distance. The construction also handles the trivial group. -/
theorem local_distance_preserving [IsCancelSMul G X] (x : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      quotientDist G X (Quotient.mk'' y) (Quotient.mk'' z) = dist y z := by
  classical
  let f (g : G) : ℝ := if g=1 then 1 else dist x (g • x)
  let d := Finset.univ.inf' Finset.univ_nonempty f
  have hf (g : G) : 0 < f g := by
    by_cases hg : g=1
    · simp [f,hg]
    · have hn : x ≠ g • x := fun h => hg ((isCancelSMul_iff_eq_one_of_smul_eq.mp inferInstance) g x h.symm)
      simpa [f,hg] using dist_pos.mpr hn
  have hd : 0 < d := by
    obtain ⟨g,_,hg⟩ := (Finset.inf'_le_iff (s := Finset.univ) (H := Finset.univ_nonempty) (f := f)).mp
      (show d ≤ d from le_rfl)
    exact (hf g).trans_le hg
  refine ⟨d/4, by linarith, ?_⟩
  intro y hy z hz
  apply le_antisymm (rep_le_original G X y z)
  change dist y z ≤ Finset.univ.inf' _ _
  apply Finset.le_inf'; intro g _
  by_cases hg : g=1
  · simp [hg]
  · have hsep : d ≤ dist x (g • x) := by simpa [f,hg] using (Finset.inf'_le f (Finset.mem_univ g))
    have hchain := (dist_triangle x y (g • x)).trans
      (add_le_add_right (dist_triangle y (g • z) (g • x)) _)
    have hgdist := (isometry_smul X g).dist_eq z x
    have hyz := dist_triangle y x z
    change dist y x < d / 4 at hy; change dist z x < d / 4 at hz
    rw [dist_comm x y] at hchain
    rw [dist_comm x z] at hyz
    linarith

end AdS4CFT3.OrbitMetric
