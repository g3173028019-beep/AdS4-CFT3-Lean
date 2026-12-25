import AdS4CFT3.BulkScalarPacketDiskEnergy
import AdS4CFT3.BulkBallMeasuredFirstLaw

/-!
# Arbitrary coherent stress as the actual sourced disk first-law readout

The Hamiltonian density in the previously established tomography
theorem was an arbitrary signed field e. Here it is specifically the
normal-normal contraction of a canonical KG stress with arbitrary
spatial Cauchy data. Its weighted Cartesian three-volume readout, with
all z and L factors, is exactly the physical disk-boost current. Thus
the off-center RT derivative and Brown–York modular energy difference
measure that actual matter energy iff the local sourced Hamiltonian
constraint holds. This is linearized semiclassical gravity on the
vacuum slice, not a nonlinear backreacting solution construction.
-/
noncomputable section
open Real Set MeasureTheory Filter
namespace AdS4CFT3.ScalarPacket
open BulkDiskModular BulkBallGravity BulkBallTomography

def chartPoint (P : Three) : Point := ((P 0,P 1),P 2)
def proper (U : CauchyData) (L d : ℝ) : Field := fun x y z=>
  scalarStress L (massSquared L d) (field U d (x,y) z) (v4 0 x y z)
    (fieldJet U d (x,y) z) (futureNormal L z) (futureNormal L z)
def weighted (U : CauchyData) (L d : ℝ) : Field := fun x y z=>proper U L d x y z/z^4
def chartCurrent (U : CauchyData) (L R d a b : ℝ) (P : Three) :=
  actualCurrent U L R d a b (chartPoint P).1 (chartPoint P).2
def fullStressIntegral (U : CauchyData) (L R d a b : ℝ) :=
  ∫P in capRegion a b R,chartCurrent U L R d a b P

theorem proper_readout (U : CauchyData) (L R d a b : ℝ) (P : Three) (lp : 0<L) (rp : 0<R) (Z : 0<P 2) :
    π*L^4/R*((R^2-originSq a b P)*coordField (weighted U L d) P)=chartCurrent U L R d a b P := by
  simp [chartCurrent,chartPoint,actualCurrent,weighted,proper,coordField,scalarStress,massSquared,
    fieldJet,futureNormal,originSq,boost,radiusSq,pairing,mink,metric,dualNorm,v4]
  field_simp [lp.ne',rp.ne',Z.ne'] <;> ring

theorem actual_tomographic_signal (U : CauchyData) (L d : ℝ) {R : ℝ} (lp : 0<L) (rp : 0<R) (a b : ℝ)
    (M : Measurable (measuredStress (proper U L d))) :
    modularSignal L cartMeasure (measuredStress (proper U L d)) a b R=fullStressIntegral U L R d a b := by
  change π*L^4/R*signedBall cartMeasure (readField (weighted U L d)) a b R=_
  rw [measured_volume rp a b (weighted U L d) M,←integral_const_mul]
  apply setIntegral_congr_fun (capRegion_meas a b R); intro P h
  exact proper_readout U L R d a b P lp rp h.1

theorem scalar_hamiltonian_iff (U : CauchyData) (d : ℝ) {L G : ℝ} (lp : 0<L) (gp : 0<G) {A B C : Field}
    (I : SmoothJets A) (J : SmoothJets B) (K : SmoothJets C)
    (CA : fieldContinuous A) (CB : fieldContinuous B) (CC : fieldContinuous C)
    (H : ∀a b R,0<R → ContDiff ℝ 1 (metricCurrent a b R A B C))
    (GM : Measurable (geometricStress L G A B C)) (EM : Measurable (measuredStress (proper U L d)))
    (GI : Integrable (geometricStress L G A B C) cartMeasure) (EI : Integrable (measuredStress (proper U L d)) cartMeasure) :
    (∀a b R,0<R → wardEnergy L G A C a b R-deriv (offcenterEntropy L G a b R A B C) 0=
      fullStressIntegral U L R d a b) ↔
    ∀ᵐ P ∂cartMeasure,fgScalar L A B C P.1 P.2.1 P.2.2=16*π*G*proper U L d P.1 P.2.1 P.2.2 := by
  rw [←physical_balance_iff_local lp gp I J K (proper U L d) CA CB CC H GM EM GI EI]
  constructor <;> intro h a b R rp
  · rw [actual_tomographic_signal U L d lp rp a b EM]; exact h a b R rp
  · rw [←actual_tomographic_signal U L d lp rp a b EM]; exact h a b R rp

#print axioms scalar_hamiltonian_iff
end AdS4CFT3.ScalarPacket
