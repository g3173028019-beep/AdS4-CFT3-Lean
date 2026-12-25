import AdS4CFT3.DiskBlackBraneAxisKernel
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fixed-point construction at a simple rotational axis

For globally Lipschitz F=(F₁,F₂), solve u'=F₁ and (wY)'=wF₂
with w=x(2−x), u(0)=U and Y(0)=0. The target space is the actual
Banach space of continuous paths on a small closed interval. The
weighted primitive and the ordinary primitive both gain the interval
length in the sup norm. The field is subsequently localized when this
is applied to the exterior black-brane metric.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskThermal.BlackBrane

abbrev AxisPath (d : ℝ) := C(Icc (0:ℝ) d, ℝ×ℝ)

def extendPath {d : ℝ} (hd : 0≤d) (c : AxisPath d) (x : ℝ) : ℝ×ℝ :=
  c (projIcc 0 d hd x)

theorem extendPath_cont {d : ℝ} (hd : 0≤d) (c : AxisPath d) : Continuous (extendPath hd c) :=
  c.continuous.comp continuous_projIcc

def alongAxis {d : ℝ} (hd : 0≤d) (F : Phase→ℝ×ℝ) (c : AxisPath d) (x : ℝ) : ℝ×ℝ :=
  F (x,extendPath hd c x)

theorem alongAxis_cont {d : ℝ} (hd : 0≤d) {F : Phase→ℝ×ℝ} (hF : Continuous F) (c : AxisPath d) :
    Continuous (alongAxis hd F c) := hF.comp (continuous_id.prodMk (extendPath_cont hd c))

def axisStep {d : ℝ} (hd : 0≤d) (d1 : d≤1) {F : Phase→ℝ×ℝ} (hF : Continuous F) (U : ℝ)
    (c : AxisPath d) : AxisPath d :=
  let A := alongAxis hd F c
  let hA := alongAxis_cont hd hF c
  ⟨fun x=>(U+(∫ z in (0:ℝ)..x.1,(A z).1),axisPrimitive (fun z=>(A z).2) x.1),
    (continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a b=>hA.fst.intervalIntegrable a b) 0).comp continuous_subtype_val)).prodMk
      (axisPrimitive_cont hA.snd hd d1).restrict⟩

private theorem primitive_dist {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) {x B : ℝ}
    (hx : 0≤x) (H : ∀ z∈Icc 0 x, dist (f z) (g z) ≤ B) :
    dist (∫ z in (0:ℝ)..x, f z) (∫ z in (0:ℝ)..x, g z) ≤ B*x := by
  rw [Real.dist_eq,←intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have A := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=x) (f:=fun z=>f z-g z) (C:=B)
    (fun z hz=> H z (by rw [uIoc_of_le hx] at hz; exact ⟨hz.1.le,hz.2⟩))
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hx] using A

theorem axisStep_dist {d : ℝ} (hd : 0≤d) (d1 : d≤1) {F : Phase→ℝ×ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (U : ℝ) (f g : AxisPath d) :
    dist (axisStep hd d1 hF.continuous U f) (axisStep hd d1 hF.continuous U g) ≤
      (K:ℝ)*d*dist f g := by
  let V := alongAxis hd F f
  let W := alongAxis hd F g
  have v := alongAxis_cont hd hF.continuous f
  have w := alongAxis_cont hd hF.continuous g
  have B (x : ℝ) : dist (V x) (W x) ≤ (K:ℝ)*dist f g := by
    have L := hF.dist_le_mul (x,extendPath hd f x) (x,extendPath hd g x)
    rw [dist_prod_same_left] at L
    exact L.trans (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (projIcc 0 d hd x)) K.2)
  apply (ContinuousMap.dist_le (mul_nonneg (mul_nonneg K.2 hd) dist_nonneg)).mpr
  intro x
  change max (dist (U+(∫ z in (0:ℝ)..x.1,(V z).1)) (U+(∫ z in (0:ℝ)..x.1,(W z).1)))
    (dist (axisPrimitive (fun z=>(V z).2) x.1) (axisPrimitive (fun z=>(W z).2) x.1)) ≤ _
  rw [dist_add_left]
  have I := primitive_dist v.fst w.fst x.2.1 (fun z _=>(le_max_left _ _).trans (B z))
  have J := axisPrimitive_dist v.snd w.snd ⟨x.2.1,x.2.2.trans d1⟩ (fun z _=>(le_max_right _ _).trans (B z))
  have E : (K:ℝ)*dist f g*x.1 ≤ (K:ℝ)*d*dist f g := by
    calc
      _ ≤ (K:ℝ)*dist f g*d := mul_le_mul_of_nonneg_left x.2.2 (mul_nonneg K.coe_nonneg dist_nonneg)
      _ = _ := by ring
  exact max_le (I.trans E) (J.trans E)

theorem axis_fixed_path {F : Phase→ℝ×ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) (U : ℝ) :
    ∃ d>0, d≤1 ∧ ∃ A : ℝ→ℝ×ℝ, Continuous A ∧ A 0=(U,0) ∧ ∀ x∈Icc (0:ℝ) d,
      A x=(U+(∫ z in (0:ℝ)..x,(F (z,A z)).1),axisPrimitive (fun z=>(F (z,A z)).2) x) := by
  let d := 1/(2*(1+K:ℝ))
  have den : 0<2*(1+K:ℝ) := by positivity
  have d0 : 0<d := one_div_pos.mpr den
  have kn : 0≤(K:ℝ) := K.coe_nonneg
  have d1 : d≤1 := (div_le_iff₀ den).mpr (by linarith)
  have kd : (K:ℝ)*d ≤ 1/2 := by unfold d; rw [←mul_div_assoc]; apply (div_le_iff₀ den).mpr; linarith
  let T := axisStep d0.le d1 hF.continuous U
  have contract : ContractingWith (1/2:ℝ≥0) T := by
    constructor
    · norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro f g
      apply (axisStep_dist d0.le d1 hF U f g).trans
      norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
      exact mul_le_mul_of_nonneg_right kd dist_nonneg
  let c := contract.fixedPoint T
  have fix : T c=c := contract.fixedPoint_isFixedPt
  let A := extendPath d0.le c
  have flow {x : ℝ} (hx : x∈Icc 0 d) : A x =
      (U+(∫ z in (0:ℝ)..x,(F (z,A z)).1),axisPrimitive (fun z=>(F (z,A z)).2) x) := by
    have E := congrArg (fun f : AxisPath d=>f ⟨x,hx⟩) fix.symm
    change c ⟨x,hx⟩=_ at E
    change c (projIcc 0 d d0.le x)=_
    rw [projIcc_of_mem d0.le hx]
    exact E
  refine ⟨d,d0,d1,A,extendPath_cont d0.le c,?_,fun _ hx=>flow hx⟩
  simpa using flow (show (0:ℝ)∈Icc 0 d from ⟨le_rfl,d0.le⟩)

#print axioms axis_fixed_path
end AdS4CFT3.DiskThermal.BlackBrane
