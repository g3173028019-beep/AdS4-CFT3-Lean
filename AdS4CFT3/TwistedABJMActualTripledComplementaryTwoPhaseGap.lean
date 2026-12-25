import AdS4CFT3.TwistedABJMActualTripledComplementaryTwistedEnergy

/-! # Two distinct unit Fourier phases force a quantitative local gap
For the actual two self-edge phases p0,p1, not assumed equal, the two
squared twists control both node amplitudes by their geometric separation.
This is the needed coercive bound for the original transverse twisted work. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy
open Complex

theorem two_phase_gap(x y p q:ℂ)(P:‖p‖=1)(Q:‖q‖=1):
    ‖p-q‖^2*(‖x‖^2+‖y‖^2)≤4*(‖p*y-x‖^2+‖q*y-x‖^2):=by
  let e:=p*y-x
  let f:=q*y-x
  have Y:‖p-q‖*‖y‖≤‖e‖+‖f‖:=by
    rw [←norm_mul,show (p-q)*y=e-f by unfold e f;ring]
    exact norm_sub_le _ _
  have X:‖p-q‖*‖x‖≤‖e‖+‖f‖:=by
    rw [←norm_mul,show (p-q)*x=q*e-p*f by unfold e f;ring]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul,norm_mul,P,Q,one_mul,one_mul])
  have A: (‖p-q‖*‖x‖)^2≤(‖e‖+‖f‖)^2:=pow_le_pow_left₀ (by positivity) X 2
  have B: (‖p-q‖*‖y‖)^2≤(‖e‖+‖f‖)^2:=pow_le_pow_left₀ (by positivity) Y 2
  change _≤4*(‖e‖^2+‖f‖^2)
  nlinarith [sq_nonneg (‖e‖-‖f‖)]

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.TwistedEnergy.two_phase_gap
