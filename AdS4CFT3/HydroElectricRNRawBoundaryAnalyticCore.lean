import AdS4CFT3.HydroElectricRNFiniteKPolarCovariantAnalytic
/-!
# All seven actual covariant readout entries inherit analytic source curves
For fixed physical background and spatial wave, the raw
Ward readout and covariant inverse-metric corrections are
polynomial in complex frequency and analytic input energy/
density. The existing cT,cJ normalization is kept explicit.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

theorem raw_ward_boundary_analytic {a μ q cT cJ s:ℂ} {w f g:ℂ→ℂ}
    (W:AnalyticAt ℂ w s) (E:AnalyticAt ℂ f s) (J:AnalyticAt ℂ g s)
    (M:MetricSources) (A:ElectricSources) (i:PhysicalBoundaryIndex):
    AnalyticAt ℂ (fun z=>boundaryVariation a μ cT cJ M
      (rawWardReadout a μ q (w z) M A (f z) (g z)) i) s:=by
  have Q:AnalyticAt ℂ (fun z=>w z/q) s:=W.div_const
  have T:AnalyticAt ℂ (fun z=>wardMomentumFlux a q (w z) M (f z)) s:=by
    unfold wardMomentumFlux
    exact (Q.mul E).sub (analyticAt_const.mul (analyticAt_const.add (Q.mul analyticAt_const)))
  have O:AnalyticAt ℂ (fun z=>rawTransversePressure a μ q (w z) M A (f z)) s:=by
    unfold rawTransversePressure
    exact ((analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.add (W.mul analyticAt_const)))).sub E).add (Q.mul T)
  have X:AnalyticAt ℂ (fun z=>rawSpatialCurrent μ q (w z) M (g z)) s:=by
    unfold rawSpatialCurrent
    have V:AnalyticAt ℂ (fun z=>w z/(2*q)) s:=W.div_const
    exact (analyticAt_const.mul (analyticAt_const.add (V.mul analyticAt_const))).sub (Q.mul J)
  cases i
  · exact analyticAt_const.mul E
  · exact analyticAt_const.mul T
  · exact analyticAt_const.mul (T.add analyticAt_const)
  · exact analyticAt_const.mul (E.neg.sub O)
  · exact analyticAt_const.mul O
  · exact analyticAt_const.mul (J.neg.sub analyticAt_const)
  · exact analyticAt_const.mul (X.sub analyticAt_const)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
