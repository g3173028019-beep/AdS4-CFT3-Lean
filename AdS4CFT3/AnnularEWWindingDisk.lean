import AdS4CFT3.AnnularEWHemisphereImmersion
import AdS4CFT3.AnnularEWWindingTraces

/-!
# A full disk chart attaining the winding bound

Map the unit square to the area-coordinate disk X²+Y²≤c using
radius √c s and azimuth 2πt. The entire s=0 edge maps to the one
axis point. The two radial edges coincide but are oppositely oriented.
This remains a smooth spatial chart across s=0, without a denominator
from a polar angular coordinate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge

def diskChart (c : ℝ) : AreaChart where
  X := fun q=>sqrt c*q.1*cos (2*π*q.2)
  Y := fun q=>sqrt c*q.1*sin (2*π*q.2)
  regularX := by fun_prop
  regularY := by fun_prop

theorem disk_direction (c : ℝ) (v q : ChartPlane) :
    directional (diskChart c).X v q=sqrt c*(v.1*cos (2*π*q.2)-q.1*sin (2*π*q.2)*(2*π*v.2)) ∧
    directional (diskChart c).Y v q=sqrt c*(v.1*sin (2*π*q.2)+q.1*cos (2*π*q.2)*(2*π*v.2)) := by
  have R : HasDerivAt (fun s=>(lineAt q v s).1) v.1 0 := by
    apply (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add q.1).congr_deriv; ring
  have T : HasDerivAt (fun s=>(lineAt q v s).2) v.2 0 := by
    apply (((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add q.2).congr_deriv; ring
  have part := R.const_mul (sqrt c)
  have a := T.const_mul (2*π)
  have E : lineAt q v 0=q := by simp [lineAt]
  constructor
  · have D := direction_linear _ ((diskChart c).regularX.differentiable (by decide) q) v
    apply D.unique ((part.fun_mul a.cos).congr_deriv ?_)
    rw [E]; ring
  · have D := direction_linear _ ((diskChart c).regularY.differentiable (by decide) q) v
    apply D.unique ((part.fun_mul a.sin).congr_deriv ?_)
    rw [E]; ring

theorem disk_jacobian {c : ℝ} (cp : 0≤c) (q : ChartPlane) : (diskChart c).jac eS eT q=2*π*c*q.1 := by
  unfold AreaChart.jac
  rw [(disk_direction c eS q).1,(disk_direction c eS q).2,(disk_direction c eT q).1,(disk_direction c eT q).2]
  dsimp only [eS,eT]
  have trig := sin_sq_add_cos_sq (2*π*q.2)
  calc _ = 2*π*sqrt c^2*q.1 := by linear_combination (norm:=ring_nf) (2*π*sqrt c^2*q.1)*trig
       _ = _ := by rw [sq_sqrt cp]

theorem disk_area_density {c b : ℝ} (cp : 0≤c) (bp : 0<b) {q : ChartPlane} (Q : q∈squareDom) :
    ((diskChart c).hemisphere bp).density q=4*π*c*q.1 := by
  have R : 0≤q.1 := Q.1.1
  rw [AreaChart.hemisphere_density,disk_jacobian cp,abs_of_nonneg (by positivity)]; ring

theorem disk_area_integrable {c b : ℝ} (cp : 0≤c) (bp : 0<b) :
    IntegrableOn ((diskChart c).hemisphere bp).density squareDom := by
  have E : EqOn ((diskChart c).hemisphere bp).density (fun q:ChartPlane=>4*π*c*q.1) squareDom :=
    fun _ Q=>disk_area_density cp bp Q
  have H : Continuous (fun q:ChartPlane=>4*π*c*q.1) := continuous_const.mul continuous_fst
  exact (H.continuousOn.integrableOn_compact isCompact_Icc).congr_fun E.symm measurableSet_Icc

theorem disk_true_area {c b : ℝ} (cp : 0≤c) (bp : 0<b) :
    (∫q in squareDom,((diskChart c).hemisphere bp).density q)=2*π*c := by
  have eq : (∫q in squareDom,((diskChart c).hemisphere bp).density q)=(∫q in squareDom,4*π*c*q.1) :=
    setIntegral_congr_fun (s:=squareDom) measurableSet_Icc (fun q Q=>disk_area_density cp bp Q)
  rw [eq]; unfold squareDom
  rw [←Icc_prod_Icc]
  have F := setIntegral_prod_mul (μ:=volume) (ν:=volume) (fun s:ℝ=>4*π*c*s) (fun _:ℝ=>(1:ℝ)) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1)
  simp only [mul_one] at F
  rw [show (volume:(Measure ChartPlane))=volume.prod volume from rfl,F]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,integral_id]
  simp; ring

def rimArc {c : ℝ} (cp : 0≤c) : OutsideArc c where
  radius := fun _=>sqrt c
  angle := fun s=>2*π*s
  regularR := contDiff_const
  regularAngle := by fun_prop
  outside := fun _ _=>(sq_sqrt cp).ge

theorem trace_ext {P Q : PlaneTrace} (X : ∀s,P.X s=Q.X s) (Y : ∀s,P.Y s=Q.Y s) : P=Q := by
  cases P; cases Q; congr <;> funext s
  · exact X s
  · exact Y s

theorem disk_radial_edges (c : ℝ) : (diskChart c).trace .top=(diskChart c).trace .bottom := by
  apply trace_ext <;> intro s <;> simp [AreaChart.trace,diskChart,Face.line,cos_two_pi,sin_two_pi]

theorem disk_physical_edge {c : ℝ} (cp : 0≤c) : (diskChart c).trace .right=(rimArc cp).trace := by
  apply trace_ext <;> intro s <;> simp [AreaChart.trace,OutsideArc.trace,diskChart,Face.line,rimArc]

theorem disk_point_edge (c : ℝ) : (diskChart c).trace .left=⟨fun _=>0,fun _=>0⟩ := by
  apply trace_ext <;> intro s <;> simp [AreaChart.trace,diskChart,Face.line]

#print axioms disk_true_area
end AdS4CFT3.AnnularRT.Wedge
