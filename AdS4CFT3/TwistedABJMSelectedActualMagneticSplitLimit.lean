import AdS4CFT3.TwistedABJMActualSplitFiniteAssembly
import AdS4CFT3.TwistedABJMActualSplitContinuumDensity
import AdS4CFT3.TwistedABJMPressureDominatedWeakTransfer
import AdS4CFT3.TwistedABJMWeightedSignedForceExhaustion
/-! # Full selected microscopic independent split limits from the true
marked annulus and radial laws
This assembly states precisely the known physical finite-saddle inputs
required: the actual regularity and radial equation, the genuine
Weyl UV/far budgets, the two-color marked annulus limit and one-color
weighted CS law. The new proof eliminates every additional diagonal
strong-limit assumption. The conclusion is a localized selected
orbital coefficient, not the full index. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Complex Finset Set MeasureTheory Filter
open AdS4CFT3.Twisted.RadialBethe
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

def splitProfileBulk (b:Bool)(α β:ℝ)(ρ q:ℝ→ℝ):ℝ:=
    2*(∫t:ℝ,fullSplitMass b α β (q t)*ρ t^2)
def splitProfileWork (b:Bool)(α β k:ℝ)(ρ q:ℝ→ℝ):ℝ:=
    ∫t:ℝ,signedSelector b α β (q t)*k*t*ρ t
def splitProfileSigned (b:Bool)(α β η:ℝ)(ρ q:ℝ→ℝ):ℝ:=
    2*(∫t:ℝ,weightedSignedMass b α β η (q t)*ρ t^2)

theorem exact_selected_magnetic_response_from_joint_laws {α β η k:ℝ}
    (A:0<α)(B:0<β)(S:α+β<π)
    (r x:∀n:ℕ,Fin n→ℝ)
    (X:∀n i,2*x n i∈openChamber α β)
    (NZ:∀n i j,i≠j→node (x n j-x n i) (-radialDistance (r n) i j)≠0)
    (Reg:∀n i j a,1-Complex.exp (Complex.I*((chirality a:ℂ)*
      physicalPairHolonomy η (x n i+x n j) (r n j-r n i)+(physicalChemical α β η a:ℂ)))≠0)
    (E:∀n i,diagonalForce α β (2*x n i)=k*r n i-signedOffRow α β (r n) (x n) i)
    (near:∀ε>0,∃δ>0,∀ᶠ n in atTop,pressureNear α β δ (r n) (x n)<ε)
    (far:∀ε>0,∃T:ℝ,∀ᶠ n in atTop,pressureFar α β T (r n) (x n)<ε)
    (ρ q:ℝ→ℝ)(Q:∀t,q t∈closedChamber α β)
    (I:Integrable (fun t=>ρ t^2))
    (b:Bool)
    (meSplit:∀m,AEStronglyMeasurable (fun t:ℝ=>(∫s in cutoffSet m,splitKernel b α β (q t) s)) volume)
    (meForce:∀m,AEStronglyMeasurable (fun t:ℝ=>(∫s in cutoffSet m,weightedSignedDisk b α β (q t) s)) volume)
    (markedSplit:∀m,Tendsto (fun n=>splitBand b α β (cutoffLow m) (cutoffHigh m) (r n) (x n)) atTop
      (𝓝 (2*(∫t:ℝ,(∫s in cutoffSet m,splitKernel b α β (q t) s)*ρ t^2))))
    (markedForce:∀m,Tendsto (fun n=>annulusObservable (r n) (cutoffLow m) (cutoffHigh m)
      (fun i j=>signedSelector b α β (2*x n i)*signedRadialDisk α β
        (x n i+x n j) |r n i-r n j|)) atTop
      (𝓝 (2*(∫t:ℝ,(∫s in cutoffSet m,weightedSignedDisk b α β (q t) s)*ρ t^2))))
    (work:Tendsto (fun n=>(∑i,signedSelector b α β (2*x n i)*(-k*r n i))/canonicalScale n) atTop
      (𝓝 (splitProfileWork b α β k ρ q))):
    Tendsto (fun n=>Real.log ‖fluxResponse (actualPairWeights α β η (r n) (x n)) (magneticSplitDir b)‖/
      pairScale n) atTop (𝓝 (-(splitProfileBulk b α β ρ q+
      splitProfileWork b α β k ρ q+splitProfileSigned b α β η ρ q))) :=by
  have X':∀n i,x n i∈Icc ((α-π/2)/2) ((π/2-β)/2):=fun n i=>
    ⟨by linarith [(X n i).1],by linarith [(X n i).2]⟩
  have off:Tendsto (fun n=>splitOff b α β (r n) (x n)) atTop (𝓝 (splitProfileBulk b α β ρ q)):=by
    apply split_annuli_transfer A.le B.le S.le r x X' NZ cutoffLow cutoffHigh near far
      cutoff_low_zero cutoff_high_infinity b _ _ markedSplit
    exact actual_squared_density_split_exhaustion b A.le B.le S.le ρ q Q I meSplit
  let F n (i j:Fin n):=signedSelector b α β (2*x n i)*signedRadialDisk α β (x n i+x n j) |r n i-r n j|
  have Fcap:∀n i j,i≠j→|F n i j|≤pressurePair α β (r n) (x n) i j:=by
    intro n i j ij
    unfold F pressurePair radialDistance
    rw [abs_sub_comm (r n i) (r n j)]
    exact weighted_force_disk_pressure_control A B S b (X n i) (X n j) (NZ n i j ij)
  have force:Tendsto (fun n=>offObservable (F n)) atTop (𝓝 (splitProfileSigned b α β η ρ q)):=by
    apply pressure_dominated_full_transfer α β r x F Fcap cutoffLow cutoffHigh near far
      cutoff_low_zero cutoff_high_infinity _ _ markedForce
    exact weighted_signed_profile_exhaustion b (η:=η) A B S ρ q Q I meForce
  have diag:=diagonal_moment_limit_from_signed_weak_laws A B S r x X E b _ _ work force
  have H:=(off.add diag).neg
  rw [add_assoc]
  apply H.congr
  intro n
  rw [exact_split_normalized_decomposition b α β η (r n) (x n) (Reg n)]

set_option maxHeartbeats 800000 in
theorem profile_destinations_are_local_density (b:Bool)(α β η k:ℝ)(ρ q:ℝ→ℝ)
    (I:Integrable (fun t:ℝ=>fullSplitMass b α β (q t)*ρ t^2))
    (J:Integrable (fun t:ℝ=>signedSelector b α β (q t)*k*t*ρ t))
    (L:Integrable (fun t:ℝ=>weightedSignedMass b α β η (q t)*ρ t^2)):
    splitProfileBulk b α β ρ q+
      splitProfileWork b α β k ρ q+splitProfileSigned b α β η ρ q=
      ∫t:ℝ,localSplitDensity b α β η k t (ρ t) (η-q t):=by
  let F:ℝ→ℝ:=fun t=>2*(fullSplitMass b α β (q t)*ρ t^2)
  let G:ℝ→ℝ:=fun t=>signedSelector b α β (q t)*k*t*ρ t
  let H:ℝ→ℝ:=fun t=>2*(weightedSignedMass b α β η (q t)*ρ t^2)
  have FI:Integrable F:=I.const_mul 2
  have GI:Integrable G:=J
  have HI:Integrable H:=L.const_mul 2
  have E:splitProfileBulk b α β ρ q=(∫t:ℝ,F t):=by unfold splitProfileBulk F;rw [integral_const_mul]
  have E':splitProfileSigned b α β η ρ q=(∫t:ℝ,H t):=by unfold splitProfileSigned H;rw [integral_const_mul]
  rw [E,E']
  change (∫t:ℝ,F t)+(∫t:ℝ,G t)+(∫t:ℝ,H t)=_
  have FG: (∫t:ℝ,F t+G t)=(∫t:ℝ,F t)+(∫t:ℝ,G t):=integral_add FI GI
  have FGH:(∫t:ℝ,(F t+G t)+H t)=(∫t:ℝ,F t+G t)+(∫t:ℝ,H t):=integral_add (FI.add GI) HI
  rw [←FG,←FGH]
  apply integral_congr_ae
  filter_upwards with t
  unfold F G H localSplitDensity weightedSignedMass
  rw [show η-(η-q t)=q t by ring]
  ring

#print axioms exact_selected_magnetic_response_from_joint_laws
#print axioms profile_destinations_are_local_density
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

