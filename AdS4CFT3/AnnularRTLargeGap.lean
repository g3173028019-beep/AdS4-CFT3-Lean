import AdS4CFT3.AnnularRTSupportFinitePart
import AdS4CFT3.AnnularRTHemisphereBarrier

/-!
# Renormalized action barrier for nonstationary annuli

Each cutoff path has a maximum polar sine and two measured logarithmic
end radii. The pointwise estimate is passed to the limit with *separate*
angles at the two circular ends. No mirror symmetry or graph condition
is imposed. The supporting line is strict above the explicit large-gap
threshold, while the small-gap witness is an actual extremal surface.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

structure MeridianCuts where
  left : ℝ→ℝ
  right : ℝ→ℝ
  peak : ℝ→ℝ
  leftAngle : ℝ→ℝ
  rightAngle : ℝ→ℝ

def MeridianCuts.good (D : MeridianCuts) (c : MeridianCurve) (a δ : ℝ) : Prop :=
  D.left δ≤D.peak δ ∧ D.peak δ≤D.right δ ∧ c.smoothOn (Icc (D.left δ) (D.right δ)) ∧
  (∀s∈Icc (D.left δ) (D.right δ),c.height s∈Ioc (0:ℝ) a) ∧ c.height (D.peak δ)=a ∧
  c.height (D.left δ)=zeta a (D.leftAngle δ) ∧ c.height (D.right δ)=zeta a (D.rightAngle δ)

def MeridianCuts.width (D : MeridianCuts) (c : MeridianCurve) (δ : ℝ) := c.logScale (D.right δ)-c.logScale (D.left δ)
def MeridianCuts.regulated (D : MeridianCuts) (c : MeridianCurve) (δ : ℝ) := ∫s in D.left δ..D.right δ,c.cost s
def MeridianCuts.renormalized (D : MeridianCuts) (c : MeridianCurve) (a δ : ℝ) :=
  D.regulated c δ-angleCounter a (D.leftAngle δ)-angleCounter a (D.rightAngle δ)

theorem regulated_support {a δ : ℝ} (A : a∈Ioo (0:ℝ) 1) (c : MeridianCurve) (D : MeridianCuts) (G : D.good c a δ) :
    waistCharge a*D.width c δ+endSupport a (D.leftAngle δ)+endSupport a (D.rightAngle δ) ≤ D.renormalized c a δ := by
  obtain ⟨o,p,C,T,h,e,j⟩ := G
  have M := max_cutoff_comparison A o p c C T h
  rw [e,j] at M
  unfold MeridianCuts.width endSupport MeridianCuts.renormalized MeridianCuts.regulated
  linarith

def MeridianCuts.approaches (D : MeridianCuts) (c : MeridianCurve) (a w : ℝ) : Prop :=
  (∀ᶠ δ in 𝓝[>] (0:ℝ), D.good c a δ) ∧
  Tendsto D.leftAngle (𝓝[>] 0) (𝓝[>] 0) ∧ Tendsto D.rightAngle (𝓝[>] 0) (𝓝[>] 0) ∧
  Tendsto (D.width c) (𝓝[>] 0) (𝓝 (2*w))

theorem renormalized_charge_barrier {a w area : ℝ} (A : a∈Ioo (0:ℝ) 1) (c : MeridianCurve) (D : MeridianCuts)
    (UV : D.approaches c a w) (fin : Tendsto (D.renormalized c a) (𝓝[>] 0) (𝓝 area)) :
    2*(finiteHalfArea a+waistCharge a*(w-halfWidth a))≤area := by
  obtain ⟨good,l,r,wd⟩ := UV
  have L := (((wd.const_mul (waistCharge a)).add ((end_support_limit A).comp l)).add ((end_support_limit A).comp r))
  have M := le_of_tendsto_of_tendsto L fin (good.mono (fun δ h=>regulated_support A c D h))
  linarith

theorem disconnected_strictly_lower_at_large_gap {a w area : ℝ} (A : a∈Ioo (0:ℝ) 1) (c : MeridianCurve)
    (D : MeridianCuts) (UV : D.approaches c a w) (fin : Tendsto (D.renormalized c a) (𝓝[>] 0) (𝓝 area))
    (large : largeGap≤w) : -2<area := by
  have H := renormalized_charge_barrier A c D UV fin
  linarith only [H,supporting_value_above_caps A large]

/-- Same two competing topologies, *not* the assertion of uniqueness of
the transition or existence of a minimizing connected surface. -/
theorem separated_disk_dominance_windows :
    (∀w:ℝ,0<w→w≤π/18→∃a∈Ioo (0:ℝ) 1,halfWidth a=w ∧ connectedArea a< -2) ∧
      (∀{a w area : ℝ}, a∈Ioo (0:ℝ) 1→∀(c : MeridianCurve) (D : MeridianCuts),D.approaches c a w→
        Tendsto (D.renormalized c a) (𝓝[>] 0) (𝓝 area)→largeGap≤w→ -2<area) := by
  exact ⟨fun _ wp w=>connected_lower_than_two_caps wp w,fun A c D uv f w=>disconnected_strictly_lower_at_large_gap A c D uv f w⟩

#print axioms separated_disk_dominance_windows
end AdS4CFT3.AnnularRT
