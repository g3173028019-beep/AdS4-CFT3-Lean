import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFCovariant
import AdS4CFT3.HydroElectricRNFiniteKDyonicEFJetContinuity
/-!
# All sixteen true original polar Einstein rows through the closed future horizon
Electrical and metric derivatives are selected from the same continuously
differentiated physical EF tensor. Continuity of the original covariant
kernel extends the checked open interval equations to the true EF
event-horizon value; no division by blackening or causal sign premise.
-/
noncomputable section
set_option maxHeartbeats 175000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat EFCovariant DyonicBulk

lemma closed_polar_maxwell_vector_C {p:ℝ→EFComponents}
    (P:PolarC p) (i:Fin 4):
    ContinuousOn (fun u=>invariantMaxwellVector (p u) i) TipDomain:=by
  by_cases I:i=0
  · simp only [invariantMaxwellVector,if_pos I]
    exact P 4
  by_cases J:i=1
  · simp only [invariantMaxwellVector,if_neg I,if_pos J]
    exact P 5
  · simp only [invariantMaxwellVector,if_neg I,if_neg J]
    exact continuousOn_const

lemma closed_polar_field_tensor_C {p d dd:ℝ→EFComponents}
    (J:ClosedPolarJets p d dd) (s k:ℂ):
    TensorC (fun u=>efFieldPert s k (p u) (d u)) TipDomain:=by
  obtain ⟨P,D,_⟩:=closed_polar_C J
  have X:∀i j:Fin 4,ContinuousOn (fun u=>efGaugePartialJet s k (p u) (d u) i j) TipDomain:=by
    intro i j
    unfold efGaugePartialJet
    split_ifs
    · exact (closed_polar_maxwell_vector_C P j).const_mul _
    · exact closed_polar_maxwell_vector_C D j
    · exact (closed_polar_maxwell_vector_C P j).const_mul _
    · exact continuousOn_const
  exact fun i j=>(X i j).sub (X j i)

theorem polar_closed_einstein_of_open {A:EFReadoutInput} {s k:ℂ}
    {d dd:ℝ→EFComponents} (J:ClosedPolarJets A.output d dd)
    (Fc:ContinuousOn A.f TipDomain) (Hc:ContinuousOn A.H TipDomain)
    (E:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,efEinsteinResidual (A.b u) s k (A.output u) (d u) (dd u) i j=0):
    ∀u∈Ioc (0:ℝ) 1,∀i j:Fin 4,efEinsteinResidual (A.b u) s k (A.output u) (d u) (dd u) i j=0:=by
  have GC:=ef_physical_metric_jet_C Fc Hc
  have HC:=closed_polar_variation_C J s k
  have QC:=closed_polar_field_tensor_C J s k
  intro u U i j
  rcases U.2.lt_or_eq with h|h
  · exact E u ⟨U.1,h⟩ i j
  · subst u
    let R:=fun u=>efEinsteinResidual (A.b u) s k (A.output u) (d u) (dd u) i j
    have FC:TensorC (fun _:ℝ=>efFieldBackground A.a) TipDomain:=TensorC.const _
    have RC:ContinuousOn R TipDomain:=by
      unfold R efEinsteinResidual EFReadoutInput.b
      exact EinsteinVar_continuous GC HC FC QC A.a i j
    change R 1=0
    exact horizon_zero_of_interior RC (fun u U=>E u U i j)

theorem continued_polar_closed_einstein (F:PhysicalFamily) {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (R:PhysicalFourth F s ψ ψd v vd):
    let A:=physicalEFInput F s ψ ψd v vd
    ∃d dd:ℝ→EFComponents,ClosedPolarJets A.output d dd∧
      ∀u∈Ioc (0:ℝ) 1,∀i j:Fin 4,
        efEinsteinResidual (A.b u) s F.spatialWave (A.output u) (d u) (dd u) i j=0:=by
  let A:=physicalEFInput F s ψ ψd v vd
  have C:=continued_physical_ef_input_c2_ok F R
  obtain ⟨_,D,DD,J,E⟩:=continued_actual_ef_direct_on F R
  obtain ⟨d,dd,B,hd,hdd⟩:=actual_polar_closed_jet_pack C J
  have Fc:ContinuousOn A.f TipDomain:=fun u _=>(fp_is_deriv F.a u).ofReal_comp.continuousAt.continuousWithinAt
  have Hc:ContinuousOn A.H TipDomain:=by unfold A physicalEFInput invariantDen;fun_prop
  refine ⟨d,dd,B,polar_closed_einstein_of_open B Fc Hc ?_⟩
  intro u U i j
  rw [hd U,hdd U]
  exact E u U i j

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
