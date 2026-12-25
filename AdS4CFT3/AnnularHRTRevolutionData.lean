import AdS4CFT3.AnnularHRTIntegratedSheets
import AdS4CFT3.AnnularRTRotationalAtlas

/-!
# Real surface templates shared by the static and covariant problems

A regulated meridian, including a cap with a polar endpoint, becomes
an actual two-coordinate spatial map. Integrating its coordinate
derivative Gram matrix against planar Lebesgue measure reproduces its
full 2π times meridian area. It can now be lifted to any admissible
Lorentzian graph without assuming that its lifted area has this form.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularHRT
open AdS4CFT3.AnnularRT

def revolvePoint (m : RevolvedStrip) (s x : ℝ) := polarPoint (m.c.height s) (m.c.logScale s) x
def meridionalVector (m : RevolvedStrip) (s x : ℝ) :=
  polarTangent (m.c.height s) (m.c.logScale s) x (m.c.heightRate s) (m.c.scaleRate s) 0
def circularVector (m : RevolvedStrip) (s x : ℝ) := polarTangent (m.c.height s) (m.c.logScale s) x 0 0 1

theorem revolve_partial_velocities (m : RevolvedStrip) {s : ℝ} (S : s∈Ioc m.lo m.hi) (x : ℝ) :
    VelocityAt (fun y=>revolvePoint m y x) (meridionalVector m s x) s ∧
      VelocityAt (revolvePoint m s) (circularVector m s x) x := by
  have I : m.c.height s∈Ioo (0:ℝ) 1 := ⟨(m.height s (Ioc_subset_Icc_self S)).1,m.offAxis s S⟩
  exact ⟨true_polar_tangent (t:=m.c.height) (u:=m.c.logScale) (φ:=fun _=>x) I (m.tangent s).1 (m.tangent s).2 (hasDerivAt_const s x),
    true_polar_tangent (t:=fun _=>m.c.height s) (u:=fun _=>m.c.logScale s) (φ:=id) I
      (hasDerivAt_const x _) (hasDerivAt_const x _) (hasDerivAt_id x)⟩

theorem velocity_is_coordinate {f : ℝ→UpperCoord} {v : UpperCoord} {s : ℝ} (V : VelocityAt f v s) :
    coordinateVelocity f s=v := by
  cases v; unfold coordinateVelocity; rw [V.x.deriv,V.y.deriv,V.z.deriv]

theorem velocity_regular {f : ℝ→UpperCoord} {v : UpperCoord} {s : ℝ} (V : VelocityAt f v s) :
    CurveRegular f s := ⟨V.x.differentiableAt,V.y.differentiableAt,V.z.differentiableAt⟩

def revolvePatch (m : RevolvedStrip) : ParamSheet where
  point := revolvePoint m
  region := (Ioc m.lo m.hi) ×ˢ (Ioc (0:ℝ) (2*π))
  measurable := measurableSet_Ioc.prod measurableSet_Ioc
  regular := fun q Q=>⟨velocity_regular (revolve_partial_velocities m Q.1 q.2).1,velocity_regular (revolve_partial_velocities m Q.1 q.2).2⟩
  upper := fun q Q=>mul_pos (exp_pos _) (m.height q.1 (Ioc_subset_Icc_self Q.1)).1

theorem revolve_gram_eq (m : RevolvedStrip) {q : ℝ×ℝ} (S : q.1∈Ioc m.lo m.hi) :
    (revolvePatch m).spatialDensity q=m.c.cost q.1 := by
  obtain ⟨a,b⟩ := revolve_partial_velocities m S q.2
  change areaGram (revolvePoint m q.1 q.2) (coordinateVelocity (fun y=>revolvePoint m y q.2) q.1)
    (coordinateVelocity (revolvePoint m q.1) q.2)=_
  rw [velocity_is_coordinate a,velocity_is_coordinate b]; exact m.true_density q.2 S

theorem revolve_patch_finite (m : RevolvedStrip) : IntegrableOn (revolvePatch m).spatialDensity (revolvePatch m).region := by
  have A := (intervalIntegrable_iff_integrableOn_Ioc_of_le m.ordered).mp m.cost_integrable
  have B : IntegrableOn (fun _:ℝ=>(1:ℝ)) (Ioc (0:ℝ) (2*π)) := integrableOn_const (by rw [volume_Ioc]; finiteness)
  have C := A.mul_prod B
  change Integrable (revolvePatch m).spatialDensity ((volume : Measure (ℝ×ℝ)).restrict ((Ioc m.lo m.hi) ×ˢ (Ioc (0:ℝ) (2*π))))
  rw [Measure.volume_eq_prod,←Measure.prod_restrict]
  apply C.congr
  have M := ae_restrict_mem (μ:=volume) ((measurableSet_Ioc (a:=m.lo) (b:=m.hi)).prod (measurableSet_Ioc (a:=(0:ℝ)) (b:=2*π)))
  rw [Measure.volume_eq_prod,←Measure.prod_restrict] at M
  filter_upwards [M] with q Q
  change m.c.cost q.1*1=(revolvePatch m).spatialDensity q
  rw [mul_one,revolve_gram_eq m Q.1]

theorem revolve_patch_area (m : RevolvedStrip) : (revolvePatch m).spatialArea=(2*π)*m.mass := by
  let U := Ioc m.lo m.hi
  let V := Ioc (0:ℝ) (2*π)
  have O : (0:ℝ)≤2*π := by positivity
  change (∫q in U×ˢV,(revolvePatch m).spatialDensity q)=_
  calc _ = ∫q in U×ˢV,m.c.cost q.1*(1:ℝ) := setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
         (fun _ Q=>(revolve_gram_eq m Q.1).trans (mul_one _).symm)
       _ = (∫s in U,m.c.cost s)*(∫_:ℝ in V,(1:ℝ)) := by rw [Measure.volume_eq_prod]; exact setIntegral_prod_mul (μ:=volume) (ν:=volume) m.c.cost (fun _:ℝ=>(1:ℝ)) U V
       _ = _ := by
         unfold U V
         rw [←intervalIntegral.integral_of_le m.ordered,←intervalIntegral.integral_of_le O,intervalIntegral.integral_const]
         simp [RevolvedStrip.mass,mul_comm]

def emptyPatch : ParamSheet where
  point := fun _ _=>⟨0,0,1⟩
  region := ∅
  measurable := MeasurableSet.empty
  regular := fun _ h=>h.elim
  upper := fun _ h=>h.elim

theorem empty_patch_area : emptyPatch.spatialArea=0 := by simp [ParamSheet.spatialArea,emptyPatch]
theorem empty_patch_finite : IntegrableOn emptyPatch.spatialDensity emptyPatch.region := by simp [emptyPatch]

def twoChart (P Q : ParamSheet) (i : ℕ) := if i=0 then P else if i=1 then Q else emptyPatch

def combineSheets (P Q : ParamSheet) (p : IntegrableOn P.spatialDensity P.region) (q : IntegrableOn Q.spatialDensity Q.region) : ChartedSheet where
  chart := twoChart P Q
  finiteChart := by intro i; unfold twoChart; split_ifs <;> first | exact p | exact q | exact empty_patch_finite
  finiteArea := by
    apply summable_of_ne_finset_zero (s:=({0,1}:Finset ℕ))
    intro i h; simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp [twoChart,h.1,h.2,empty_patch_area]

theorem combine_static_area (P Q : ParamSheet) (p : IntegrableOn P.spatialDensity P.region) (q : IntegrableOn Q.spatialDensity Q.region) :
    (combineSheets P Q p q).spatialArea=P.spatialArea+Q.spatialArea := by
  unfold ChartedSheet.spatialArea
  rw [tsum_eq_sum (s:=({0,1}:Finset ℕ)) (fun i I=>by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at I
    simp [combineSheets,twoChart,I.1,I.2,empty_patch_area])]
  simp [combineSheets,twoChart]

#print axioms revolve_patch_area
#print axioms combine_static_area
end AdS4CFT3.AnnularHRT
