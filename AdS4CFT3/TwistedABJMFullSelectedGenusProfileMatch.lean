import AdS4CFT3.TwistedABJMOriginalProfileMagneticIntegrability
import AdS4CFT3.TwistedABJMSelectedActualMagneticSplitLimit
import AdS4CFT3.TwistedABJMGeneralGenusMagneticCoefficient
/-! # Close the physical joint-law destinations and the full integral
magnetic lattice at arbitrary genus
The two separate microscopic joint-law endpoints have explicit actual
profile integrals. The independently checked whole-line BHZ
calculation evaluates both destinations and inserts them into the
original integer magnetic lattice. This statement does not require
the full historical dependency closure to be recompiled; it names
the exact selected-state limit input proved by the new weak-law core. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real MeasureTheory Filter Finset
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.CyclicSector.MagneticLattice

def jointProfileDestination (b:Bool)(α β η k:ℝ):ℝ:=
  let D:=sortedChemicalCharges α β η
  let ρ:=physicalLevelDensity D k
  let q:=fun t=>η-physicalLevelPhase D k t;
  -(splitProfileBulk b α β ρ q+splitProfileWork b α β k ρ q+splitProfileSigned b α β η ρ q)

theorem joint_profile_destination_exact {α β η k:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (H:(sortedChemicalCharges α β η).positive)(K:0<k)(b:Bool):
    jointProfileDestination b α β η k=
      predictedLinear (sqrt (2*k*(sortedChemicalCharges α β η).prod))
        (physicalChemical α β η) (magneticSplitDir b):=by
  let D:=sortedChemicalCharges α β η
  let ρ:=physicalLevelDensity D k
  let q:=fun t=>η-physicalLevelPhase D k t;
  obtain ⟨i,j,l⟩:=actual_profile_split_moments_integrable A B S H K b
  change -(splitProfileBulk b α β ρ q+splitProfileWork b α β k ρ q+splitProfileSigned b α β η ρ q)=_
  rw [profile_destinations_are_local_density b α β η k ρ q i j l]
  have E:(fun t=>localSplitDensity b α β η k t (ρ t) (η-q t))=
    (fun t=>localSplitDensity b α β η k t (physicalLevelDensity D k t) (physicalLevelPhase D k t)):=by
    funext t;dsimp only [q,ρ];rw [show η-(η-physicalLevelPhase D k t)=physicalLevelPhase D k t by ring]
  rw [E]
  have Q:=actual_original_profile_magnetic_coefficient A B S H K b
  change -(∫t:ℝ,localSplitDensity b α β η k t (physicalLevelDensity D k t) (physicalLevelPhase D k t))=
    (if b then -(sqrt (2*k*D.prod)/3)*(1/D.a-1/D.b) else
      -(sqrt (2*k*D.prod)/3)*(1/D.c-1/D.d)) at Q
  rw [Q]
  unfold D predictedLinear magneticSplitDir physicalChemical sortedChemicalCharges
  cases b <;>norm_num [firstSplit,secondSplit,Fin.sum_univ_four] <;>ring_nf <;>simp

theorem actual_selected_flux_and_genus_from_joint_destinations {α β η k:ℝ}
    (A:0<α)(B:0<β)(S:α+β<π)(H:(sortedChemicalCharges α β η).positive)(K:0<k)
    (W:ℕ→Fin 4→ℂ)(wn:∀N a,W N a≠0)(G:ℕ→ℂ)(gn:∀N,G N≠0)
    (g:ℕ)(n:FluxVector)(tw:∑a,n a=2*(1-(g:ℤ)))
    (base:Tendsto (scaledLog (fun N=>universalThree (G N) (W N))) atTop
      (𝓝 (predictedUniversal (sqrt (2*k*(sortedChemicalCharges α β η).prod)) (physicalChemical α β η))))
    (baryon:Tendsto (scaledLog (fun N=>fluxResponse (W N) baryonic)) atTop
      (𝓝 (predictedLinear (sqrt (2*k*(sortedChemicalCharges α β η).prod)) (physicalChemical α β η) baryonic)))
    (splitA:Tendsto (scaledLog (fun N=>fluxResponse (W N) firstSplit)) atTop (𝓝 (jointProfileDestination true α β η k)))
    (splitB:Tendsto (scaledLog (fun N=>fluxResponse (W N) secondSplit)) atTop (𝓝 (jointProfileDestination false α β η k))):
    Tendsto (scaledLog (fun N=>genusLocalizedTerm g n (G N) (W N))) atTop
      (𝓝 (predictedLinear (sqrt (2*k*(sortedChemicalCharges α β η).prod)) (physicalChemical α β η) n)):=by
  rw [joint_profile_destination_exact A B S H K true] at splitA
  rw [joint_profile_destination_exact A B S H K false] at splitB
  exact every_integer_flux_every_genus_coefficient g n G W gn wn _ _ tw base baryon splitA splitB

#print axioms joint_profile_destination_exact
#print axioms actual_selected_flux_and_genus_from_joint_destinations
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

