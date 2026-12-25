import AdS4CFT3.MellinBPS2345FullFlatLimit
import AdS4CFT3.MellinBPSPublishedFlatPolar
/-!
# Mixed 2345 fixed-angle limit versus the independent 11d formula

The independent SO(8) contraction sum contributes 1/2 rather than
one in this channel. The resulting −16 normalization multiplies
the entire published flat numerator, with the N dependence already
measured by the finite-energy cubic heads. Either analytic Ward
polarization root kills the original high-energy limit.
-/
namespace AdS4CFT3.MellinBPS2345IndependentFlatMatching
open Filter
open scoped Topology
open MellinAllBPSExchangeSupport (four_distinct)
open MellinAllBPSComplexShell (full)
open MellinBPS2345FlatWeights (unit)
open MellinBPSPublishedFlatPolar (numerator reduced ward)
noncomputable section

theorem target (s t u X Y Z:ℂ):
    numerator four_distinct s t u X Y Z=MellinBPS2345FlatTensor.theta s t u X Y Z/2:=by
  have D:MellinAllBPSChannelKinematics.degree four_distinct=2:=by decide
  have P:reduced four_distinct 0 X Y Z=1/2:=(MellinBPSPublishedFlatPolar.four_and_three X Y Z).1
  unfold numerator;rw [D];norm_num only [Nat.reduceLT,Nat.reduceSub,if_false];rw [P]
  unfold MellinBPSPublishedFlatPolar.theta MellinBPS2345FlatTensor.theta;ring

theorem matched {N:ℝ} (hN:0<N) {s t u:ℂ} (plane:s+t+u=0)
    (S:s.im≠0) (T:t.im≠0) (U:u.im≠0) (X Y Z:ℂ):
    Tendsto (fun e:ℝ=>(e:ℂ)*full N four_distinct (s/e) (t/e) X Y Z) (𝓝[≠] 0)
      (𝓝 (-16*(unit N:ℂ)*numerator four_distinct s t u X Y Z/(s*t*u))):=by
  rw [target,show -16*(unit N:ℂ)*(MellinBPS2345FlatTensor.theta s t u X Y Z/2)=
    -8*unit N*MellinBPS2345FlatTensor.theta s t u X Y Z by ring]
  exact MellinBPS2345FullFlatLimit.original hN plane S T U X Y Z

theorem actual_ward {N:ℝ} (hN:0<N) {s t u a b:ℂ} (plane:s+t+u=0)
    (S:s.im≠0) (T:t.im≠0) (U:u.im≠0) (root:s*a=s+t ∨ s*b=s+t):
    Tendsto (fun e:ℝ=>(e:ℂ)*full N four_distinct (s/e) (t/e) 1 (a*b) ((1-a)*(1-b)))
      (𝓝[≠] 0) (𝓝 0):=by
  simpa only [ward plane root,mul_zero,zero_div] using matched hN plane S T U 1 (a*b) ((1-a)*(1-b))

#print axioms matched
#print axioms actual_ward
end
end AdS4CFT3.MellinBPS2345IndependentFlatMatching
