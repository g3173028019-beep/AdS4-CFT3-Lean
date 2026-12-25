import AdS4CFT3.BoostDynamics
import AdS4CFT3.BoostSelfAdjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Exact Stone-generator domain from the spacetime/CFT core
For any completed state, existence and value of the strong derivative of
the finite-rapidity unitary are equivalent to membership in the closure
of the polynomial graph. This is stronger than equality on a dense subset. -/
namespace AdS4CFT3.BoostStone
open HilbertPackets BoostUnitary BoostGroup BoostDynamics BoostClosure BoostDeficiency BoostSelfAdjoint Filter Set MeasureTheory
open scoped Topology BigOperators InnerProductSpace
noncomputable section
local instance (d : Dimension) : NormedSpace ℝ (H d) := BoostDynamics.realH d
local instance (priority := 2000) realMod (d : Dimension) : Module ℝ (H d) := (BoostDynamics.realH d).toModule
local instance (d : Dimension) : IsScalarTower ℝ ℂ (H d) := IsScalarTower.restrictScalars ℝ ℂ (H d)

theorem move_derivative (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {x y : H d}
    (hd : HasDerivAt (fun s:ℝ=>boost d i ha s x) y 0) (t : ℝ) :
    HasDerivAt (fun s:ℝ=>boost d i ha s x) (boost d i ha t y) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  let A := ((boost d i ha t).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  have h := (A.continuous.tendsto y).comp hd
  apply h.congr;intro s
  change A (s⁻¹ • (boost d i ha (0+s) x-boost d i ha 0 x))=_
  rw [map_smul,map_sub,zero_add,boost_zero]
  change s⁻¹ • ((boost d i ha t*boost d i ha s) x-boost d i ha t x)=_
  rw [←boost_add]

def intop (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (t : ℝ) (y : H d) : H d :=
  ∫ s in (0:ℝ)..t, boost d i ha s y

theorem intop_continuous (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (t : ℝ) :
    Continuous (intop d i ha t) := by
  apply LipschitzWith.continuous (K:=‖t‖₊)
  apply LipschitzWith.of_dist_le_mul;intro x y
  rw [dist_eq_norm,dist_eq_norm,intop,intop,←intervalIntegral.integral_sub
    ((strong d i ha x).intervalIntegrable _ _) ((strong d i ha y).intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (C:=‖x-y‖)
    (f:=fun s:ℝ=>boost d i ha s x-boost d i ha s y) (fun s _=>by rw [←map_sub,LinearIsometryEquiv.norm_map])
  simpa only [sub_zero,Real.norm_eq_abs,coe_nnnorm,mul_comm] using h

theorem integral_core (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (t : ℝ) (p : Boundary d) :
    intop d i ha t (j d (T d i a p))=boost d i ha t (j d p)-j d p := by
  have hd : HasDerivAt (fun s:ℝ=>boost d i ha s (j d p)) (j d (T d i a p)) 0 := generator d i ha p
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (E:=H d) (a:=0) (b:=t)
    (f:=fun s:ℝ=>boost d i ha s (j d p)) (f':=fun s:ℝ=>boost d i ha s (j d (T d i a p)))
    (fun s _=>move_derivative d i ha hd s)
    ((strong d i ha (j d (T d i a p))).intervalIntegrable _ _)
  simpa only [intop,j,boost_zero,LinearIsometryEquiv.coe_one,id_eq] using h

theorem integral_graph (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (t : ℝ) {x y : H d}
    (hz : (x,y)∈G d i a) : intop d i ha t y=boost d i ha t x-x := by
  have hc : IsClosed {w:F d | intop d i ha t w.2=boost d i ha t w.1-w.1} :=
    isClosed_eq ((intop_continuous d i ha t).comp continuous_snd) (((boost d i ha t).continuous.comp continuous_fst).sub continuous_fst)
  apply closure_minimal (s:=((G0 d i a):Set (F d))) _ hc hz
  rintro _ ⟨p,rfl⟩;exact integral_core d i ha t p

theorem derivative_iff_graph (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (x y : H d) :
    HasDerivAt (fun s:ℝ=>boost d i ha s x) y 0 ↔ (x,y)∈(raw d i a).closure.graph := by
  rw [closure_eq,closed_graph]
  constructor
  · intro hh;apply (graph_iff d i ha _).mpr;intro p
    have hprod := hh.inner ℂ (generator d i ha p)
    simp only [LinearIsometryEquiv.inner_map_map,boost_zero,LinearIsometryEquiv.coe_one,id_eq] at hprod
    have hsum := hprod.unique (hasDerivAt_const (0:ℝ) (inner ℂ x (↑p:H d)))
    change inner ℂ y (↑p:H d)= -inner ℂ x (↑(T d i a p):H d)
    linear_combination hsum
  · intro hz
    have hc := strong d i ha y
    have hi := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=0)
      (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hi' : HasDerivAt (fun t:ℝ=>intop d i ha t y) y 0 := by simpa only [intop,boost_zero,LinearIsometryEquiv.coe_one,id_eq] using hi
    have heq : (fun t:ℝ=>boost d i ha t x)=(fun t:ℝ=>x+intop d i ha t y) := by
      funext t;rw [integral_graph d i ha t hz];abel
    rw [heq];exact hi'.const_add x

/-- The common operator is not a merely formal symmetric restriction. -/
theorem exact (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) :
    IsSelfAdjoint (Complex.I • (raw d i a).closure) ∧
      ∀ x y : H d,HasDerivAt (fun t:ℝ=>boost d i ha t x) y 0 ↔ (x,y)∈(raw d i a).closure.graph :=
  ⟨observable_selfadjoint d i ha,derivative_iff_graph d i ha⟩

#print axioms exact
end
end AdS4CFT3.BoostStone
