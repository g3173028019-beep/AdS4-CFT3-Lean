import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearCovariant
import AdS4CFT3.HydroElectricRNFiniteKDyonicEFJetContinuity
import AdS4CFT3.HydroElectricRNFiniteKPolarActualQuadratureInput
/-!
# Closed future-horizon original equations on the genuinely continued mode
The physical metric, inverse and second variation jets are
continuous through the future horizon. Original odd
Einstein rows vanish there by continuity, and Maxwell
radial derivatives are genuine one-sided derivatives of
the density itself, obtained by extending the continuous
physical slope. No causal sign or real-frequency
restriction is used.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotAxial Polar Polar.ComponentCompat Polar.EFCovariant ExtremalAxial DyonicBulk

lemma closed_axial_field_tensor_C {t d dd:ℝ→AxialEFComponents}
    (J:ClosedAxialJets t d dd) (s k:ℂ):
    TensorC (fun u=>axialOddField s k (t u) (d u)) TipDomain:=by
  have P:∀i j:Fin 4,ContinuousOn (fun u=>axialOddPartial s k (t u) (d u) i j) TipDomain:=by
    intro i j
    have T:ContinuousOn (fun u=>(t u).gaugeY) TipDomain:=(J.all 2).valueC
    have D:ContinuousOn (fun u=>(d u).gaugeY) TipDomain:=(J.all 2).slopeC
    by_cases U:i=1
    · subst i
      simp only [axialOddPartial,if_pos rfl,axialOddGauge]
      by_cases V:j=3
      · simp only [V,if_pos rfl];exact D
      · simp only [if_neg V];exact continuousOn_const
    · simp only [axialOddPartial,if_neg U,axialOddGauge]
      by_cases V:j=3
      · simp only [V,if_pos rfl];exact T.const_mul _
      · simp only [if_neg V,mul_zero];exact continuousOn_const
  exact fun i j=>(P i j).sub (P j i)

theorem axial_closed_einstein_of_open {O:EFReadoutInput} {s k:ℂ}
    {t d dd:ℝ→AxialEFComponents} (J:ClosedAxialJets t d dd)
    (Fc:ContinuousOn O.f TipDomain) (Hc:ContinuousOn O.H TipDomain)
    (E:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,axialOddEinstein (O.b u) s k (t u) (d u) (dd u) i j=0):
    ∀u∈Ioc (0:ℝ) 1,∀i j:Fin 4,axialOddEinstein (O.b u) s k (t u) (d u) (dd u) i j=0:=by
  have GC:=ef_physical_metric_jet_C Fc Hc
  have HC:=closed_axial_variation_C J s k
  have QC:=closed_axial_field_tensor_C J s k
  intro u U i j
  rcases U.2.lt_or_eq with h|h
  · exact E u ⟨U.1,h⟩ i j
  · subst u
    let R:=fun u=>axialOddEinstein (O.b u) s k (t u) (d u) (dd u) i j
    have FC:TensorC (fun _:ℝ=>efFieldBackground O.a) TipDomain:=TensorC.const _
    have RC:ContinuousOn R TipDomain:=by
      unfold R axialOddEinstein EFReadoutInput.b
      exact EinsteinVar_continuous GC HC FC QC O.a i j
    change R 1=0
    exact horizon_zero_of_interior RC (fun u U=>E u U i j)

theorem actual_continued_closed_einstein (F:PhysicalFamily) {n:ℝ} {s:ℂ}
    {Y D:ℝ→ℂ} {d dd:ℝ→AxialEFComponents}
    (B:ActualContinuedEigenmodeCovariant F.a (F.μ*F.q) n s Y D d dd):
    let O:=physicalEFInput F s 0 0 0 0
    let t:=hotAxialPhysicalEF F.a (F.μ*F.q) n s Y D (shearEigenPhoton F.a ((F.μ*F.q)^2) (F.μ*F.q*n) Y)
    ∀u∈Ioc (0:ℝ) 1,∀i j:Fin 4,
      axialOddEinstein (O.b u) s (Complex.I*((F.μ*F.q:ℝ):ℂ)) (t u) (d u) (dd u) i j=0:=by
  dsimp only
  let O:=physicalEFInput F s 0 0 0 0
  let k:ℂ:=Complex.I*((F.μ*F.q:ℝ):ℂ)
  let t:=hotAxialPhysicalEF F.a (F.μ*F.q) n s Y D
    (shearEigenPhoton F.a ((F.μ*F.q)^2) (F.μ*F.q*n) Y)
  have Fc:ContinuousOn O.f TipDomain:=fun u _=>(fp_is_deriv F.a u).ofReal_comp.continuousAt.continuousWithinAt
  have Hc:ContinuousOn O.H TipDomain:=by unfold O physicalEFInput invariantDen;fun_prop
  have E:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,axialOddEinstein (O.b u) s k (t u) (d u) (dd u) i j=0:=by
    intro u U
    exact B.einstein u U (O.b u) rfl rfl rfl (quad_background_coeffs F s 0 0 0 0 U).1
  exact axial_closed_einstein_of_open B.jets Fc Hc E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
