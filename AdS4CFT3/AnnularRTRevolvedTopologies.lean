import AdS4CFT3.AnnularRTRotationalAtlas

/-!
# Annulus versus two capped disks in one competition class

The admissible finite-chart data actually contain connected and
disconnected topologies. For an annulus one interval carries both
marked rims; for two capped disks each carries one rim and one axis
endpoint. These are constructions of examples, not a requirement
that a general competitor comes with such a marked pairing.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def RevolvedStrip.component (m : RevolvedStrip) (θ : ℝ) : FiberComponent :=
  ⟨m.start,m.stop,FiberChain.cons (m.arc θ) (.nil _)⟩

theorem RevolvedStrip.component_mass (m : RevolvedStrip) (θ : ℝ) : (m.component θ).path.mass=m.mass := by
  change (m.arc θ).mass+0=m.mass; rw [m.arc_mass,add_zero]

def annulusSkeleton (m : RevolvedStrip) (θ : ℝ) : PolarSkeleton m.start m.stop 1 where
  intervals := fun _=>m.component θ
  i := 0
  j := 0
  b := false
  d := true
  different := by decide
  inner := rfl
  outer := rfl
  unmarked := by intro i side p q; fin_cases i; cases side <;> simp_all
  loops := []

def capsSkeleton (m n : RevolvedStrip) (a : m.start.height=1) (b : n.start.height=1) (θ : ℝ) : PolarSkeleton m.stop n.stop 2 where
  intervals := ![m.component θ,n.component θ]
  i := 0
  j := 1
  b := true
  d := true
  different := by decide
  inner := rfl
  outer := rfl
  unmarked := by
    intro i side p q; fin_cases i <;> cases side <;> simp_all [FiberComponent.atSide,RevolvedStrip.component]
  loops := []

theorem annulus_skeleton_mass (m : RevolvedStrip) (θ : ℝ) : (annulusSkeleton m θ).mass=m.mass := by
  simp [annulusSkeleton,PolarSkeleton.mass,m.component_mass]

theorem caps_skeleton_mass (m n : RevolvedStrip) (a : m.start.height=1) (b : n.start.height=1) (θ : ℝ) :
    (capsSkeleton m n a b θ).mass=m.mass+n.mass := by
  simp [capsSkeleton,PolarSkeleton.mass,Fin.sum_univ_two,m.component_mass,n.component_mass]

theorem ae_full_turn_inside : ∀ᵐ θ∂volume.restrict (Icc (0:ℝ) (2*π)),θ∈Ioc (0:ℝ) (2*π) := by
  rw [←Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=(0:ℝ)) (b:=2*π))]
  exact ae_restrict_mem measurableSet_Ioc

def annulusAtlas (m : RevolvedStrip) : FinitePolarAtlas m.start m.stop 1 where
  chart := fun _=>m.patch
  turn := fun _=>m.full_turn
  ordinaryFiber := by
    filter_upwards [ae_full_turn_inside] with θ H
    exact ⟨1,annulusSkeleton m θ,by simp [m.level_inside H,annulus_skeleton_mass]⟩
  criticalArea := 0
  critical_nonneg := le_rfl

def capsAtlas (m n : RevolvedStrip) (a : m.start.height=1) (b : n.start.height=1) : FinitePolarAtlas m.stop n.stop 2 where
  chart := ![m.patch,n.patch]
  turn := by intro i; fin_cases i; exact m.full_turn; exact n.full_turn
  ordinaryFiber := by
    filter_upwards [ae_full_turn_inside] with θ H
    exact ⟨2,capsSkeleton m n a b θ,by simp [Fin.sum_univ_two,m.level_inside H,n.level_inside H,caps_skeleton_mass]⟩
  criticalArea := 0
  critical_nonneg := le_rfl

theorem annulus_atlas_area (m : RevolvedStrip) : (annulusAtlas m).area=(2*π)*m.mass := by
  simp [annulusAtlas,FinitePolarAtlas.area,m.original]

theorem caps_atlas_area (m n : RevolvedStrip) (a : m.start.height=1) (b : n.start.height=1) :
    (capsAtlas m n a b).area=(2*π)*(m.mass+n.mass) := by
  simp [capsAtlas,FinitePolarAtlas.area,Fin.sum_univ_two,m.original,n.original,mul_add]

#print axioms caps_atlas_area
#print axioms annulus_atlas_area
end AdS4CFT3.AnnularRT
