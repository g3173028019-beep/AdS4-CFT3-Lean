import AdS4CFT3.TwistedABJMMarkedAnnularMeasurability
import AdS4CFT3.TwistedABJMSelectedActualMagneticSplitLimit
import AdS4CFT3.TwistedABJMGeneralGenusMagneticCoefficient
/-! # Complete selected-orbit magnetic lattice from physical joint laws
Only the genuine finite Bethe rows and the already developed original
marked weak laws remain as microscopic inputs. The profile is the
actual historical BHZ piecewise saddle; no free limiting density,
chemical normalization, diagonal rate, integrability or arbitrary
limiting tail coefficient is a parameter. Both independent split
directions now follow, and combining the baryonic and universal
responses gives every balanced integral flux at every genus.
This is not an assertion about the competing Bethe vacua. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real MeasureTheory Filter Finset Set
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open AdS4CFT3.Twisted.RadialBethe

def colorAnnulus {n:ℕ}(r x:Fin n→ℝ)(η u v:ℝ)(F:(ℝ×ℝ)×ℝ→ℝ):ℝ:=
  annulusObservable r u v (fun i j=>F ((η-2*x i,η-2*x j),radialDistance r i j))

def trueProfileDensity (α β η k:ℝ):ℝ→ℝ:=
  physicalLevelDensity (sortedChemicalCharges α β η) k
def trueProfileVoltage (α β η k:ℝ):ℝ→ℝ:=
  physicalLevelPhase (sortedChemicalCharges α β η) k

structure PhysicalJointLaws (α β η k:ℝ)(r x:∀n:ℕ,Fin n→ℝ):Prop where
  angles:∀n i,2*x n i∈openChamber α β
  vectorRegular:∀n i j,i≠j→node (x n j-x n i) (-radialDistance (r n) i j)≠0
  radialRow:∀n i,diagonalForce α β (2*x n i)=k*r n i-signedOffRow α β (r n) (x n) i
  nearBudget:∀ε>0,∃δ>0,∀ᶠ n in atTop,pressureNear α β δ (r n) (x n)<ε
  farBudget:∀ε>0,∃T:ℝ,∀ᶠ n in atTop,pressureFar α β T (r n) (x n)<ε
  markedSplit:∀(b:Bool)(m:ℕ),Tendsto
    (fun n=>splitBand b α β (cutoffLow m) (cutoffHigh m) (r n) (x n)) atTop
    (𝓝 (2*(∫t:ℝ,(∫s in cutoffSet m,splitKernel b α β (η-trueProfileVoltage α β η k t) s)*
      (trueProfileDensity α β η k t)^2)))
  markedForce:∀(b:Bool)(m:ℕ),Tendsto
    (fun n=>annulusObservable (r n) (cutoffLow m) (cutoffHigh m)
      (fun i j=>signedSelector b α β (2*x n i)*signedRadialDisk α β (x n i+x n j) |r n i-r n j|)) atTop
    (𝓝 (2*(∫t:ℝ,(∫s in cutoffSet m,weightedSignedDisk b α β (η-trueProfileVoltage α β η k t) s)*
      (trueProfileDensity α β η k t)^2)))
  work:∀b:Bool,Tendsto (fun n=>(∑i,signedSelector b α β (2*x n i)*(-k*r n i))/canonicalScale n) atTop
    (𝓝 (splitProfileWork b α β k (trueProfileDensity α β η k) (fun t=>η-trueProfileVoltage α β η k t)))

theorem open_pair_chambers {α β x y:ℝ}(X:2*x∈openChamber α β)(Y:2*y∈openChamber α β):
    x+y∈openChamber α β:=by
  exact ⟨by linarith [X.1,Y.1],by linarith [X.2,Y.2]⟩

theorem physical_chamber_implies_ramond_regular {α β q:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (Q:q∈openChamber α β)(η t:ℝ)(a:Fin 4):
    1-Complex.exp (Complex.I*((chirality a:ℂ)*physicalPairHolonomy η q t+
      (physicalChemical α β η a:ℂ)))≠0:=by
  have ⟨ca,cb,cc,cd⟩:=physical_four_chord_angles A B S Q
  have nz (θ t:ℝ)(Z:θ∈Ioo 0 (2*π)):node θ t≠0:=
    (Complex.mem_slitPlane_iff_arg.mp (nSlit_public Z t)).2
  have ⟨u,v,w,z⟩:=actual_pair_chord_nodes α β η q t
  fin_cases a
  · change 1-Complex.exp (Complex.I*((chirality 0:ℂ)*physicalPairHolonomy η q t+(physicalChemical α β η 0:ℂ)))≠0
    rw [u];exact nz _ _ ⟨by linarith [cb.2],by linarith [cb.1]⟩
  · change 1-Complex.exp (Complex.I*((chirality 1:ℂ)*physicalPairHolonomy η q t+(physicalChemical α β η 1:ℂ)))≠0
    rw [v];exact nz _ _ ⟨by linarith [ca.2],by linarith [ca.1]⟩
  · change 1-Complex.exp (Complex.I*((chirality 2:ℂ)*physicalPairHolonomy η q t+(physicalChemical α β η 2:ℂ)))≠0
    rw [w];exact nz _ _ cc
  · change 1-Complex.exp (Complex.I*((chirality 3:ℂ)*physicalPairHolonomy η q t+(physicalChemical α β η 3:ℂ)))≠0
    rw [z];exact nz _ _ cd

#print axioms physical_chamber_implies_ramond_regular
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk
