import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedFullDriven
/-!
# All seven physical boundary components of the globally normalized response

The genuine normalized longitudinal density matrix drives the
actual raw Ward map, with the existing local contacts and
holographic cT,cJ kept explicit. The seven original physical
readouts are analytic wherever the true two sources are nonzero,
meromorphic throughout the half-strip, and equal the original
causal readout on its entire closed causal overlap.
-/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def normalizedRawNormalCurve (F:PhysicalFamily) (M:MetricSources) (A:ElectricSources) (s:ℂ):NormalCoefficients:=
  let P:=normalizedNormalCurve F M A s
  rawWardReadout F.a F.μ F.q (F.w s) M A P.tt P.a_t
def normalizedBoundaryCurve (F:PhysicalFamily) (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources)
    (i:PhysicalBoundaryIndex) (s:ℂ):ℂ:=
  boundaryVariation F.a F.μ cT cJ M (normalizedRawNormalCurve F M A s) i

theorem normalized_normal_densities_analytic (F:PhysicalFamily) {s:ℂ}
    (P:s∈normalizedMatrixDomain F.a F.K F.apos.le F.hot) (M:MetricSources) (A:ElectricSources):
    AnalyticAt ℂ (fun z=>(normalizedNormalCurve F M A z).tt) s∧
      AnalyticAt ℂ (fun z=>(normalizedNormalCurve F M A z).a_t) s:=by
  obtain ⟨E0,E1,J0,J1⟩:=normalized_density_analytic F.apos F.hot F.Kpos P F.μ
  have H:=physical_h_analytic F M s
  have Z:=physical_z_analytic F A s
  let R:=normalizedDensities F.a F.K F.μ F.apos.le F.hot
  have E:AnalyticAt ℂ (fun z=>(R z).energy (F.h M z) (F.z A z)) s:=(E0.mul H).add (E1.mul Z)
  have J:AnalyticAt ℂ (fun z=>(R z).charge (F.h M z) (F.z A z)) s:=(J0.mul H).add (J1.mul Z)
  have C:AnalyticAt ℂ (fun z=>chargeContact F.a F.K F.μ M (F.h M z)) s:=by
    unfold chargeContact
    exact ((analyticAt_const.mul H).add analyticAt_const).sub analyticAt_const
  exact ⟨E.add analyticAt_const,J.add C⟩

theorem normalized_normal_densities_meromorphic (F:PhysicalFamily) {s:ℂ}
    (P:s∈incomingOpenHalfStrip F.a) (M:MetricSources) (A:ElectricSources):
    MeromorphicAt (fun z=>(normalizedNormalCurve F M A z).tt) s∧
      MeromorphicAt (fun z=>(normalizedNormalCurve F M A z).a_t) s:=by
  have C0 (v:ℂ):MeromorphicAt (fun _=>v) s:=(analyticAt_const (v:=v)).meromorphicAt
  obtain ⟨E0,E1,J0,J1⟩:=normalized_density_meromorphic F.apos F.hot F.Kpos P F.μ
  have H:=(physical_h_analytic F M s).meromorphicAt
  have Z:=(physical_z_analytic F A s).meromorphicAt
  let R:=normalizedDensities F.a F.K F.μ F.apos.le F.hot
  have E:MeromorphicAt (fun z=>(R z).energy (F.h M z) (F.z A z)) s:=(E0.mul H).add (E1.mul Z)
  have J:MeromorphicAt (fun z=>(R z).charge (F.h M z) (F.z A z)) s:=(J0.mul H).add (J1.mul Z)
  have C:MeromorphicAt (fun z=>chargeContact F.a F.K F.μ M (F.h M z)) s:=by
    unfold chargeContact
    exact (((C0 _).mul H).add (C0 _)).sub (C0 _)
  exact ⟨E.add (C0 _),J.add C⟩

theorem raw_ward_boundary_meromorphic {a μ q cT cJ s:ℂ} {w f g:ℂ→ℂ}
    (W:MeromorphicAt w s) (E:MeromorphicAt f s) (J:MeromorphicAt g s)
    (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    MeromorphicAt (fun z=>boundaryVariation a μ cT cJ M
      (rawWardReadout a μ q (w z) M A (f z) (g z)) i) s:=by
  have C0 (v:ℂ):MeromorphicAt (fun _=>v) s:=(analyticAt_const (v:=v)).meromorphicAt
  have Q:MeromorphicAt (fun z=>w z/q) s:=W.div (C0 _)
  have T:MeromorphicAt (fun z=>wardMomentumFlux a q (w z) M (f z)) s:=by
    unfold wardMomentumFlux
    exact (Q.mul E).sub ((C0 _).mul ((C0 _).add (Q.mul (C0 _))))
  have O:MeromorphicAt (fun z=>rawTransversePressure a μ q (w z) M A (f z)) s:=by
    unfold rawTransversePressure
    exact (((C0 _).sub ((C0 _).mul ((C0 _).add (W.mul (C0 _))))).sub E).add (Q.mul T)
  have X:MeromorphicAt (fun z=>rawSpatialCurrent μ q (w z) M (g z)) s:=by
    unfold rawSpatialCurrent
    have V:MeromorphicAt (fun z=>w z/(2*q)) s:=W.div (C0 _)
    exact ((C0 _).mul ((C0 _).add (V.mul (C0 _)))).sub (Q.mul J)
  cases i
  · exact (C0 _).mul E
  · exact (C0 _).mul T
  · exact (C0 _).mul (T.add (C0 _))
  · exact (C0 _).mul (E.neg.sub O)
  · exact (C0 _).mul O
  · exact (C0 _).mul (J.neg.sub (C0 _))
  · exact (C0 _).mul (X.sub (C0 _))

theorem normalized_all_boundary_analytic (F:PhysicalFamily) {s:ℂ}
    (P:s∈normalizedMatrixDomain F.a F.K F.apos.le F.hot)
    (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    AnalyticAt ℂ (normalizedBoundaryCurve F cT cJ M A i) s:=by
  obtain ⟨E,J⟩:=normalized_normal_densities_analytic F P M A
  exact raw_ward_boundary_analytic (physical_frequency_analytic F s) E J M A i

theorem normalized_all_boundary_meromorphic (F:PhysicalFamily) {s:ℂ}
    (P:s∈incomingOpenHalfStrip F.a)
    (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    MeromorphicAt (normalizedBoundaryCurve F cT cJ M A i) s:=by
  obtain ⟨E,J⟩:=normalized_normal_densities_meromorphic F P M A
  exact raw_ward_boundary_meromorphic (physical_frequency_analytic F s).meromorphicAt E J M A i

theorem normalized_boundary_causal (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (cT cJ:ℂ) (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    normalizedBoundaryCurve F cT cJ M A i s=F.actualBoundary S cT cJ M A i:=by
  unfold normalizedBoundaryCurve normalizedRawNormalCurve PhysicalFamily.actualBoundary PhysicalFamily.rawNormal
  dsimp only
  rw [actual_normalized_normal_causal F S M A]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
