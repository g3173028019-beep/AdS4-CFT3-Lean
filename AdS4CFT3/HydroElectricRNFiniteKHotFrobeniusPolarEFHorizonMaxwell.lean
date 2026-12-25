import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFDensityClosed
/-! # Genuine radial derivative of the closed physical polar displacement
The invariant density equality is already a true equality of
actual field and metric jets through u=1. A short independent
derivative lemma turns it into all four Maxwell rows both on
the exterior and at the one-sided future tip.
-/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat DyonicBulk

theorem continued_density_divergence_closed (F:PhysicalFamily) (s:ℂ)
    {v vd:ℝ→ℂ} {Q:ℝ→Fin 4→Fin 4→ℂ}
    (VC:ContinuousOn v (Icc 0 1)) (DC:ContinuousOn vd (Icc 0 1))
    (D:∀u∈Ioo (0:ℝ) 1,HasDerivAt v (vd u) u)
    (E:∀u∈Ioc (0:ℝ) 1,∀i j:Fin 4,Q u i j=efInvariantDensity F s v vd u i j):
    (∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Jd:ℂ,HasDerivAt (fun x=>Q x 1 j) Jd u∧
        s*Q u 0 j+Jd+F.spatialWave*Q u 2 j=0)∧
    (∀j:Fin 4,∃Jd:ℂ,HasDerivWithinAt (fun u=>Q u 1 j) Jd (Iic 1) 1∧
      s*Q 1 0 j+Jd+F.spatialWave*Q 1 2 j=0):=by
  let q:=fun u j=>efDensityMatrix (-vd u/(F.K:ℂ)) 0
    (F.spatialWave*s/(F.K:ℂ)^2*vd u) 1 j
  have JD:∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,HasDerivAt (fun x=>Q x 1 j) (q u j) u:=by
    intro u U j
    apply (densityRadial_deriv (s:=s) (k:=F.spatialWave) (K:=(F.K:ℂ)) (D u U) j).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact E x ⟨X.1,X.2.le⟩ 1 j
  have R:∀u∈Ioc (0:ℝ) 1,∀j:Fin 4,s*Q u 0 j+q u j+F.spatialWave*Q u 2 j=0:=by
    intro u U j
    rw [E u U 0 j,E u U 2 j]
    exact densityDivergence_zero (ofReal_ne_zero.mpr F.Kpos.ne') F.spatialWave_square j
  refine ⟨fun u U j=>⟨q u j,JD u U j,R u ⟨U.1,U.2.le⟩ j⟩,?_⟩
  intro j
  have QC:ContinuousOn (fun u=>q u j) (Ioc 0 1):=
    efDensityMatrix_cont ((DC.mono Ioc_subset_Icc_self).neg.div_const _)
      continuousOn_const ((DC.mono Ioc_subset_Icc_self).const_mul _) 1 j
  have C:ContinuousOn (fun u=>Q u 1 j) (Ioc 0 1):=by
    apply (efInvariantDensity_cont F s VC DC 1 j).congr
    intro u U
    exact E u U 1 j
  exact ⟨q 1 j,horizon_derivative C QC (fun u U=>JD u U j),R 1 (by norm_num) j⟩

theorem continued_polar_closed_maxwell (F:PhysicalFamily) {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (R:PhysicalFourth F s ψ ψd v vd) {d dd:ℝ→EFComponents}
    (J:ClosedPolarJets (physicalEFInput F s ψ ψd v vd).output d dd):
    let A:=physicalEFInput F s ψ ψd v vd
    let Q:=fun u=>efDensityPert A.a (A.f u) A.s A.k (A.output u) (d u)
    (∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Jd:ℂ,HasDerivAt (fun x=>Q x 1 j) Jd u∧
        s*Q u 0 j+Jd+F.spatialWave*Q u 2 j=0)∧
    (∀j:Fin 4,∃Jd:ℂ,HasDerivWithinAt (fun u=>Q u 1 j) Jd (Iic 1) 1∧
      s*Q 1 0 j+Jd+F.spatialWave*Q 1 2 j=0):=by
  dsimp only
  have L:=R.second.pair
  apply continued_density_divergence_closed F s L.vC L.vSlopeC
  · intro u U
    obtain ⟨_,_,_,_,Vd,_,_,_⟩:=L.pairEquation u U
    exact Vd
  · exact continued_actual_closed_polar_density F R J

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
