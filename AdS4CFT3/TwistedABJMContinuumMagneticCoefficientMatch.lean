import AdS4CFT3.TwistedABJMActualSplitChannelOrientation
import AdS4CFT3.TwistedABJMGeneralMagneticCoefficientReduction
/-! # Exact agreement of both signed continuum moments with the
localized magnetic lattice's predicted response coefficients.
This joins the two independently computed saddle integrals to
the actual two balanced magnetic directions; convergence of
microscopic data to these moments is a separate theorem. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.ContinuumSplits
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.CyclicSector.MagneticLattice

theorem independent_continuum_matches_magnetic_lattice {D:Charges}(H:D.positive){k μ:ℝ}
    (K:0<k)(M:μ^2=2*k*D.prod):
    -(firstSplitIntegral D μ/k)=predictedLinear μ ![D.a,D.b,D.c,D.d] firstSplit ∧
    -(secondSplitIntegral D μ/k)=predictedLinear μ ![D.a,D.b,D.c,D.d] secondSplit:=by
  obtain ⟨A,B⟩:=normalized_split_level_coefficients H K M
  rw [A,B]
  norm_num [predictedLinear,firstSplit,secondSplit,Fin.sum_univ_four] <;>constructor <;>ring_nf <;>simp

#print axioms independent_continuum_matches_magnetic_lattice
end AdS4CFT3.Twisted.CyclicSector.ContinuumSplits

