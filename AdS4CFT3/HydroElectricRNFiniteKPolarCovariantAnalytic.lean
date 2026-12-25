import AdS4CFT3.HydroElectricRNFiniteKPolarRawAnalytic
import AdS4CFT3.HydroElectricRNFiniteKPolarActualFGBoundary
/-!
# Actual covariant retarded stress and current one-point response

The physical normal coefficients are actual global radial solutions,
and their covariant boundary-frame corrections are affine contact
terms. With the standard renormalized holographic one-point
normalization treated as an explicit input, each stress and current
component is therefore holomorphic in the causal half-plane and
has true limiting absorption at all real frequencies.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

inductive PhysicalBoundaryIndex
  | Ttt | Ttx | Txt | Txx | Tyy | Jt | Jx
  deriving DecidableEq

/-- Covariant boundary response in mixed stress / contravariant
current convention, retaining the required inverse-metric contacts. -/
def boundaryVariation (a μ cT cJ:ℂ) (M:MetricSources) (P:NormalCoefficients):
    PhysicalBoundaryIndex→ℂ
  | .Ttt=>cT*P.tt
  | .Ttx=> -cT*P.tx
  | .Txt=>cT*(P.tx+(1+a)*M.tx)
  | .Txx=>cT*P.xx
  | .Tyy=>cT*P.yy
  | .Jt=>cJ*(-P.a_t-μ*M.tt)
  | .Jx=>cJ*(P.a_x-μ*M.tx)

def PhysicalFamily.boundaryCurve (F:PhysicalFamily) (cT cJ:ℂ)
    (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex) (s:ℂ):ℂ:=
  boundaryVariation F.a F.μ cT cJ M (F.rawNormalCurve M A s) i

def PhysicalFamily.actualBoundary (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) (cT cJ:ℂ)
    (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):ℂ:=
  boundaryVariation F.a F.μ cT cJ M (F.rawNormal S M A) i

theorem PhysicalFamily.actual_boundary_curve (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    F.boundaryCurve cT cJ M A i s=F.actualBoundary S cT cJ M A i:=by
  unfold PhysicalFamily.boundaryCurve PhysicalFamily.actualBoundary
  rw [F.actual_raw_normal_curve S M A]

theorem PhysicalFamily.boundary_hol (F:PhysicalFamily) (cT cJ:ℂ)
    (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    DifferentiableOn ℂ (F.boundaryCurve cT cJ M A i) openRight:=by
  have H:=F.actual_raw_component_hol M A
  cases i
  · exact (H .energy).const_mul _
  · exact (H .energyFlux).const_mul _
  · exact ((H .energyFlux).add_const _).const_mul _
  · exact (H .longitudinalPressure).const_mul _
  · exact (H .transversePressure).const_mul _
  · exact ((H .density).neg.sub_const _).const_mul _
  · exact ((H .longitudinalCurrent).sub_const _).const_mul _

theorem PhysicalFamily.boundary_closed (F:PhysicalFamily) (cT cJ:ℂ)
    (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    ContinuousOn (F.boundaryCurve cT cJ M A i) closedRight:=by
  have H:=F.actual_raw_component_closed M A
  cases i
  · exact (H .energy).const_mul _
  · exact (H .energyFlux).const_mul _
  · exact ((H .energyFlux).add_const _).const_mul _
  · exact (H .longitudinalPressure).const_mul _
  · exact (H .transversePressure).const_mul _
  · exact ((H .density).neg.sub continuousOn_const).const_mul _
  · exact ((H .longitudinalCurrent).sub continuousOn_const).const_mul _

/-- Physical covariant mixed stress/current response, with
complete local contact terms, has the true zero-damping
limit at every real frequency. -/
theorem PhysicalFamily.boundary_limiting_absorption (F:PhysicalFamily) (cT cJ:ℂ)
    (M:MetricSources) (A:ElectricSources) (ω:ℝ) (i:PhysicalBoundaryIndex):
    Tendsto (fun ε:ℝ=>F.boundaryCurve cT cJ M A i (realAxis ω+(ε:ℂ)))
      (𝓝[>](0:ℝ)) (𝓝 (F.actualBoundary (realAxis_mem ω) cT cJ M A i)):=by
  rw [←F.actual_boundary_curve (realAxis_mem ω) cT cJ M A i]
  exact ((F.boundary_closed cT cJ M A i) _ (realAxis_mem ω)).tendsto.comp (approach_axis ω)

theorem PhysicalFamily.actual_boundary_static_current (F:PhysicalFamily) (cT cJ:ℂ)
    (M:MetricSources) (A:ElectricSources):
    F.actualBoundary (s:=0) (show (0:ℂ)∈closedRight by simp [closedRight])
      cT cJ M A .Jx=0:=by
  unfold PhysicalFamily.actualBoundary boundaryVariation
  rw [F.raw_static_current M A]
  ring

/-- The covariant physical current/stress response satisfies
the Fourier boundary Ward divergence including the perturbed
connection and volume sources. These equations involve the
actual raw normal solution, not a postulated conserved response. -/
theorem boundary_variation_wards {a μ q w cT cJ:ℂ} (N:cJ=4/3*cT)
    (nu:a/μ=μ) (M:MetricSources) (A:ElectricSources) (P:NormalCoefficients)
    (H:RawUVWard a μ q w M A P):
    let B := boundaryVariation a μ cT cJ M P;
    let m := 1+a;
    (-I*w*(B .Jt+cJ*μ*(M.xx+M.yy+M.tt)/2)+I*q*(B .Jx)=0) ∧
    (-I*w*(B .Ttt)+I*q*(B .Txt)+I*cT*m*w*(M.xx+M.yy)/2=0) ∧
    (-I*w*(B .Ttx)+I*q*(B .Txx)+I*cT*m*q*M.tt/2=
      I*cJ*μ*(q*A.atSource+w*A.axSource)) ∧
    (B .Ttt+B .Txx+B .Tyy=0) := by
  dsimp [boundaryVariation]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (norm:=ring) I*cJ*H.electric
  · linear_combination (norm:=ring) I*cT*H.energy-I*cT*w*H.trace
  · have P0:=H.momentum
    rw [nu] at P0
    rw [N]
    linear_combination (norm:=ring) -I*cT*P0+I*cT*q*H.trace
  · linear_combination (norm:=ring) cT*H.trace

theorem PhysicalFamily.actual_boundary_Wards (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (cT cJ:ℂ) (N:cJ=4/3*cT) (M:MetricSources) (A:ElectricSources):
    let B := F.actualBoundary S cT cJ M A;
    let q : ℂ := F.q;
    let w := F.w s;
    let m := 1+(F.a:ℂ);
    (-I*w*(B .Jt+cJ*(F.μ:ℂ)*(M.xx+M.yy+M.tt)/2)+I*q*(B .Jx)=0) ∧
    (-I*w*(B .Ttt)+I*q*(B .Txt)+I*cT*m*w*(M.xx+M.yy)/2=0) ∧
    (-I*w*(B .Ttx)+I*q*(B .Txx)+I*cT*m*q*M.tt/2=
      I*cJ*(F.μ:ℂ)*(q*A.atSource+w*A.axSource)) ∧
    (B .Ttt+B .Txx+B .Tyy=0) :=
  boundary_variation_wards N F.ν_eq M A _ (F.raw_normal_ward S M A)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
