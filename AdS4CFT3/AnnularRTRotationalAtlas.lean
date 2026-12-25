import AdS4CFT3.AnnularRTFinitePolarAtlas

/-!
# Realizing a surface of revolution inside the same polar atlas

The upper competitors must be members of the class controlled by the
lower theorem, not merely curves whose reduced actions have a matching
formula. Here a smooth single meridian supplies the actual two-dimensional
chart and one-dimensional Gram component. A left endpoint on the polar
axis is allowed; its zero-measure longitude degeneracy is kept distinct
from a spurious boundary circle. The angular rows and product-measure
integrability are constructed, rather than given as extra assumptions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

structure RevolvedStrip where
  c : MeridianCurve
  lo : ℝ
  hi : ℝ
  ordered : lo≤hi
  tangent : ∀s,HasDerivAt c.height (c.heightRate s) s ∧ HasDerivAt c.logScale (c.scaleRate s) s
  rateT : Continuous c.heightRate
  rateU : Continuous c.scaleRate
  height : ∀s∈Icc lo hi,c.height s∈Ioc (0:ℝ) 1
  offAxis : ∀s∈Ioc lo hi,c.height s<1

def RevolvedStrip.start (m : RevolvedStrip) : FiberEnd := ⟨m.c.height m.lo,m.c.logScale m.lo⟩
def RevolvedStrip.stop (m : RevolvedStrip) : FiberEnd := ⟨m.c.height m.hi,m.c.logScale m.hi⟩
def RevolvedStrip.mass (m : RevolvedStrip) := ∫s in m.lo..m.hi,m.c.cost s
def RevolvedStrip.map (m : RevolvedStrip) : PolarMap := ⟨fun s _=>m.c.height s,fun s _=>m.c.logScale s,fun _ x=>x⟩

theorem RevolvedStrip.regular (m : RevolvedStrip) : m.c.smoothOn (Icc m.lo m.hi) :=
  ⟨fun s _=>m.tangent s,m.rateT.continuousOn,m.rateU.continuousOn⟩

theorem RevolvedStrip.cost_integrable (m : RevolvedStrip) : IntervalIntegrable m.c.cost volume m.lo m.hi := by
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le m.ordered]
  exact MeridianCurve.cost_cont m.regular (fun s S=>(m.height s S).1)

theorem RevolvedStrip.full_jet (m : RevolvedStrip) (s x : ℝ) :
    m.map.jet s x=⟨m.c.height s,m.c.logScale s,x,m.c.heightRate s,m.c.scaleRate s,0,0,0,1⟩ := by
  simp only [PolarMap.jet,map,(m.tangent s).1.deriv,(m.tangent s).2.deriv,deriv_const,deriv_id'']

theorem RevolvedStrip.row_formula (m : RevolvedStrip) (s θ : ℝ) :
    bothOrientations (m.map.jet s) 0 (2*π) θ=m.c.cost s*((Ioc (0:ℝ) (2*π)).indicator (fun _=>1) θ) := by
  have O : (0:ℝ)≤2*π := by positivity
  unfold bothOrientations rowLevel; simp only [m.full_jet,min_eq_left O,max_eq_right O]
  by_cases H : θ∈Ioc (0:ℝ) (2*π)
  · simp only [Set.indicator_of_mem H,mul_one,PolarJet.atAngle,sub_zero,zero_div,angleCost,angularGram,
      mul_zero,zero_pow (by decide : 2≠0),add_zero,MeridianCurve.cost,meridianLength]
  · simp only [Set.indicator_of_notMem H,mul_zero]

theorem RevolvedStrip.row_regular (m : RevolvedStrip) {s : ℝ} (S : s∈Ioc m.lo m.hi) :
    IncreasingRow (m.map.jet s) 0 (2*π) := by
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · exact continuous_id.continuousOn
  · intro x _; rw [m.full_jet]; exact hasDerivAt_id' x
  · intro x _; rw [m.full_jet]; exact zero_lt_one
  · intro x _; exact ⟨(m.height s (Ioc_subset_Icc_self S)).1,m.offAxis s S⟩

def RevolvedStrip.patch (m : RevolvedStrip) : MonotonePolarPatch where
  map := m.map
  lo := m.lo
  hi := m.hi
  ordered := m.ordered
  start := fun _=>0
  stop := fun _=>2*π
  rows := fun _ S=>Or.inl (m.row_regular S)
  integrable := by
    have A := (intervalIntegrable_iff_integrableOn_Ioc_of_le m.ordered).mp m.cost_integrable
    have B : Integrable ((Ioc (0:ℝ) (2*π)).indicator (fun _:ℝ=>(1:ℝ))) := by
      exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by rw [volume_Ioc]; finiteness))
    apply (A.mul_prod B).congr; exact Eventually.of_forall (fun ⟨s,φ⟩=>(m.row_formula s φ).symm)

theorem RevolvedStrip.full_turn (m : RevolvedStrip) : FullTurnRange m.patch := by
  intro s _; simp [patch,m.full_jet,show (0:ℝ)≤2*π by positivity]

theorem RevolvedStrip.level_inside (m : RevolvedStrip) {θ : ℝ} (S : θ∈Ioc (0:ℝ) (2*π)) :
    m.patch.levelArea θ=m.mass := by
  unfold MonotonePolarPatch.levelArea patch mass; dsimp only
  apply intervalIntegral.integral_congr; intro s _
  change bothOrientations (m.map.jet s) 0 (2*π) θ=m.c.cost s
  rw [m.row_formula,Set.indicator_of_mem S,mul_one]

theorem RevolvedStrip.original (m : RevolvedStrip) : m.patch.originalArea=(2*π)*m.mass := by
  rw [original_area_on_circle m.patch m.full_turn]
  have O : (0:ℝ)≤2*π := by positivity
  rw [intervalIntegral.integral_of_le O]
  calc (∫θ in Ioc (0:ℝ) (2*π),m.patch.levelArea θ)=(∫θ in Ioc (0:ℝ) (2*π),m.mass) :=
         setIntegral_congr_fun measurableSet_Ioc (fun _ S=>m.level_inside S)
       _ = _ := by rw [←intervalIntegral.integral_of_le O,intervalIntegral.integral_const]; simp

def RevolvedStrip.density (m : RevolvedStrip) (θ s : ℝ) :=
  areaGram (polarPoint (m.c.height s) (m.c.logScale s) θ)
    (polarTangent (m.c.height s) (m.c.logScale s) θ (m.c.heightRate s) (m.c.scaleRate s) 0)
    (polarTangent (m.c.height s) (m.c.logScale s) θ 0 0 1)

theorem RevolvedStrip.true_density (m : RevolvedStrip) (θ : ℝ) {s : ℝ} (S : s∈Ioc m.lo m.hi) :
    m.density θ s=m.c.cost s := by
  unfold density; rw [true_angle_area (show m.c.height s∈Ioo (0:ℝ) 1 from ⟨(m.height s (Ioc_subset_Icc_self S)).1,m.offAxis s S⟩)]
  simp [angleCost,angularGram,MeridianCurve.cost,meridianLength]

def RevolvedStrip.arc (m : RevolvedStrip) (θ : ℝ) : FiberArc m.start m.stop where
  c := m.c
  l := m.lo
  r := m.hi
  ordered := m.ordered
  smooth := m.regular
  positive := m.height
  interiorHeight := fun s S=>m.offAxis s (Ioo_subset_Ioc_self S)
  startHeight := rfl
  endHeight := rfl
  startLog := rfl
  endLog := rfl
  heightAngle := fun _=>0
  scaleAngle := fun _=>0
  θ := θ
  gramIntegrable := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le m.ordered]
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le m.ordered).mp m.cost_integrable).congr
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun _ S=>(m.true_density θ S).symm)

theorem RevolvedStrip.arc_mass (m : RevolvedStrip) (θ : ℝ) : (m.arc θ).mass=m.mass := by
  change (∫s in m.lo..m.hi,m.density θ s)=∫s in m.lo..m.hi,m.c.cost s
  simp only [intervalIntegral.integral_of_le m.ordered]
  exact setIntegral_congr_fun measurableSet_Ioc (fun _ S=>m.true_density θ S)

#print axioms RevolvedStrip.original
#print axioms RevolvedStrip.arc_mass
end AdS4CFT3.AnnularRT
