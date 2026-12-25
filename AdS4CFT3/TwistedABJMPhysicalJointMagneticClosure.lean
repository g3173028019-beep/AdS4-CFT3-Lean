import AdS4CFT3.TwistedABJMPhysicalJointLaws
import AdS4CFT3.TwistedABJMGeneralGenusMagneticCoefficient
/-! # Both selected microscopic magnetic coefficients and all integral genus twists from the actual joint Bethe laws. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real MeasureTheory Filter Finset Set
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open AdS4CFT3.Twisted.RadialBethe
set_option maxHeartbeats 700000 in
theorem two_actual_microscopic_split_coefficients {α β η k:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (H:(sortedChemicalCharges α β η).positive)(K:0<k)
    (r x:∀n:ℕ,Fin n→ℝ)(P:PhysicalJointLaws α β η k r x)(b:Bool):
    let D:=sortedChemicalCharges α β η
    let V:=fun n=>actualPairWeights α β η (r n) (x n)
    Tendsto (scaledLog (fun n=>fluxResponse (V n) (magneticSplitDir b))) atTop
      (𝓝 (predictedLinear (Real.sqrt (2*k*D.prod)) (physicalChemical α β η) (magneticSplitDir b))) :=by
  intro D V
  let ρ:=trueProfileDensity α β η k
  let q:=fun t=>η-trueProfileVoltage α β η k t
  have O:D.ordered:=by unfold D sortedChemicalCharges ordered;dsimp;constructor <;>linarith
  have Q(t:ℝ):q t∈closedChamber α β:=actual_level_voltage_chamber H K t
  have I:Integrable (fun t=>ρ t^2):=actual_level_square_integrable H O K
  have M:Measurable q:=measurable_const.sub (actual_level_phase_measurable D k)
  have R(n:ℕ)(i j:Fin n)(a:Fin 4):1-Complex.exp (Complex.I*((chirality a:ℂ)*physicalPairHolonomy η
    (x n i+x n j) (r n j-r n i)+(physicalChemical α β η a:ℂ)))≠0:=
      physical_chamber_implies_ramond_regular A B S (open_pair_chambers (P.angles n i) (P.angles n j)) _ _ _
  have Z:=exact_selected_magnetic_response_from_joint_laws A B S r x P.angles P.vectorRegular R
    P.radialRow P.nearBudget P.farBudget ρ q Q I b (actual_split_band_measurable b α β q M)
    (actual_signed_band_measurable b α β q M) (P.markedSplit b)
    (P.markedForce b) (P.work b)
  obtain ⟨i,j,l⟩:=actual_profile_split_moments_integrable A B S H K b
  rw [profile_destinations_are_local_density b α β η k ρ q i j l] at Z
  have Dst: (fun t=>localSplitDensity b α β η k t (ρ t) (η-q t))=
    (fun t=>localSplitDensity b α β η k t (physicalLevelDensity D k t) (physicalLevelPhase D k t)):=by
    funext t;dsimp only [ρ,q,trueProfileDensity,trueProfileVoltage,D]
    rw [show η-(η-physicalLevelPhase (sortedChemicalCharges α β η) k t)=
      physicalLevelPhase (sortedChemicalCharges α β η) k t by ring]
  rw [Dst,actual_original_profile_magnetic_coefficient A B S H K b] at Z
  have E:predictedLinear (Real.sqrt (2*k*D.prod)) (physicalChemical α β η) (magneticSplitDir b)=
      if b then -(Real.sqrt (2*k*D.prod)/3)*(1/D.a-1/D.b) else -(Real.sqrt (2*k*D.prod)/3)*(1/D.c-1/D.d):=by
    unfold D predictedLinear magneticSplitDir physicalChemical sortedChemicalCharges
    cases b <;>norm_num [firstSplit,secondSplit,Fin.sum_univ_four] <;>ring
  rw [E]
  exact Z

theorem all_selected_integer_fluxes_from_true_joint_laws {α β η k:ℝ}
    (A:0<α)(B:0<β)(S:α+β<π)(H:(sortedChemicalCharges α β η).positive)(K:0<k)
    (r x:∀n:ℕ,Fin n→ℝ)(P:PhysicalJointLaws α β η k r x)
    (G:ℕ→ℂ)(Gn:∀n,G n≠0)
    (n:FluxVector)(g:ℕ)(tw:∑a,n a=2*(1-(g:ℤ)))
    (universal:Tendsto (scaledLog (fun N=>universalThree (G N) (actualPairWeights α β η (r N) (x N)))) atTop
      (𝓝 (predictedUniversal (Real.sqrt (2*k*(sortedChemicalCharges α β η).prod)) (physicalChemical α β η))))
    (baryon:Tendsto (scaledLog (fun N=>fluxResponse (actualPairWeights α β η (r N) (x N)) baryonic)) atTop
      (𝓝 (predictedLinear (Real.sqrt (2*k*(sortedChemicalCharges α β η).prod)) (physicalChemical α β η) baryonic))):
    Tendsto (scaledLog (fun N=>genusLocalizedTerm g n (G N) (actualPairWeights α β η (r N) (x N)))) atTop
      (𝓝 (predictedLinear (Real.sqrt (2*k*(sortedChemicalCharges α β η).prod)) (physicalChemical α β η) n)):=by
  have R(N:ℕ)(i j:Fin N)(a:Fin 4):1-Complex.exp (Complex.I*((chirality a:ℂ)*physicalPairHolonomy η
    (x N i+x N j) (r N j-r N i)+(physicalChemical α β η a:ℂ)))≠0:=
      physical_chamber_implies_ramond_regular A B S (open_pair_chambers (P.angles N i) (P.angles N j)) _ _ _
  let V N:=actualPairWeights α β η (r N) (x N)
  have nz(N:ℕ)(a:Fin 4):V N a≠0:=
    productWeights_ne_zero _ (fun i j=>microscopic_weights_ne_zero _ _ (R N i j)) a
  have X:=two_actual_microscopic_split_coefficients A B S H K r x P true
  have Y:=two_actual_microscopic_split_coefficients A B S H K r x P false
  exact every_integer_flux_every_genus_coefficient g n G V Gn nz _ _ tw universal baryon X Y

#print axioms two_actual_microscopic_split_coefficients
#print axioms all_selected_integer_fluxes_from_true_joint_laws
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

