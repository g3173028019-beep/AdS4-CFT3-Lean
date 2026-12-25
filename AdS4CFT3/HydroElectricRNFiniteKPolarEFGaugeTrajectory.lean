import AdS4CFT3.HydroElectricRNFiniteKPolarEFGaugeCore
import AdS4CFT3.HydroElectricRNFiniteKPolarEinsteinTrajectory
import AdS4CFT3.HydroElectricRNFiniteKOpticalTip
/-!
# The actual radial derivatives of the EF gauge transformation

The algebraic gauge generators are actual functions of the true
original component profile. Their radial derivatives after
multiplication by inverse optical phase are exactly the shifted
slopes in the EF algebra. This establishes that the transformed
component formulas use actual diffeomorphisms (linear order) and
not independently assigned gauge jets.
-/
noncomputable section
set_option maxHeartbeats 800000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def Profile.waveS (A:Profile) (k:ℂ):ℂ:= -k*A.w/A.q
def radialGauge (A:Profile) (u:ℝ):ℂ:=shiftRadial (A.b u) (A.p u)
def longGauge (A:Profile) (k:ℂ) (u:ℝ):ℂ:=shiftLong (A.b u) (A.p u) k
def timeGauge (A:Profile) (k:ℂ) (u:ℝ):ℂ:=shiftTime (A.b u) (A.p u) k

def shiftedLongSlope (b:Background) (p:State) (k:ℂ):ℂ:=
  let d:=first b p;
  -k/b.K*(d.Y-d.S/2)+efFrequency b k/b.f*shiftLong b p k

lemma ActualJet.bare_radial_gauge {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (radialGauge A) (((A.d u).Y*(u:ℂ)+A.Y u)/2) u:=by
  apply (((clockD u).mul J.Yd).div_const 2).congr_deriv
  ring

lemma ActualJet.bare_long_gauge {A:Profile} {u:ℝ} (J:ActualJet A u) (k:ℂ):
    HasDerivAt (longGauge A k) (-k/(A.a*A.q^2)*((A.d u).Y-(A.d u).S/2)) u:=by
  change HasDerivAt (fun x=> -k/(A.a*A.q^2)*(A.Y x-A.S x/2)) _ u
  exact (J.Yd.sub (J.Sd.div_const 2)).const_mul _

lemma ActualJet.bare_time_gauge {A:Profile} {u:ℝ} (J:ActualJet A u) (k:ℂ):
    HasDerivAt (timeGauge A k)
      (shiftedTimeSlope (A.b u) (A.p u) k-A.waveS k/A.f u*timeGauge A k u) u:=by
  have N:A.f u≠0:=J.regular.f
  let K:=A.a*A.q^2
  have T:HasDerivAt (fun r=>A.X r/A.f r)
      (((A.d u).X*A.f u-A.X u*(A.b u).fp)/(A.f u)^2) u:=
    J.Xd.fun_div J.fd N
  have W:=J.Wd.fun_div J.fd N
  have R:= (J.Yd.sub (J.Sd.div_const 2)).fun_div J.fd N
  have H:=(T.const_mul (-k/K)).sub
    ((((J.vdd.div_const A.a).add (W.const_mul A.q)).add
      (R.const_mul (A.waveS k))).div_const K)
  have E:∀r:ℝ,timeGauge A k r= -k/K*(A.X r/A.f r)-
      (A.Vd r/A.a+A.q*((A.p r).W (A.b r)/A.f r)+
        A.waveS k*((A.Y r-A.S r/2)/A.f r))/K:=by
    intro r
    unfold timeGauge shiftTime Profile.waveS K
    simp only [Profile.b,Profile.p,Background.K,efFrequency,transverseDifference]
    ring
  apply (H.congr_of_eventuallyEq (Eventually.of_forall E)).congr_deriv
  change _= -k/K*((A.d u).X/A.f u-A.X u*(A.b u).fp/(A.f u)^2)-
    ((A.d u).Vd/A.a+A.q*((A.d u).W (A.b u)/A.f u-(A.p u).W (A.b u)*(A.b u).fp/(A.f u)^2)+
      A.waveS k*(((A.d u).Y-(A.d u).S/2)/A.f u-(A.Y u-A.S u/2)*(A.b u).fp/(A.f u)^2))/K+
        A.waveS k/A.f u*shiftTime (A.b u) (A.p u) k-
          A.waveS k/A.f u*shiftTime (A.b u) (A.p u) k
  simp only [Pi.sub_apply]
  field_simp [N]
  ring

def inversePhase (a:ℝ) (s:ℂ) (u:ℝ):ℂ:=(phase a s u)⁻¹

lemma inversePhaseD {a:ℝ} {s:ℂ} {u:ℝ} (ha:0≤a) (hot:a<3) (U:u∈Ico 0 1):
    HasDerivAt (inversePhase a s) (inversePhase a s u*s/(f a u:ℂ)) u:=by
  have n:phase a s u≠0:=Complex.exp_ne_zero _
  apply ((phaseD ha hot U s).inv n).congr_deriv
  unfold inversePhase
  push_cast
  field_simp [n] <;>ring

/-- The actual inverse phase reweighting adds precisely s/f
to the original radial derivative. -/
theorem actual_EF_gauge_radial {a:ℝ} {A:Profile} {u:ℝ} (ha:0≤a) (hot:a<3)
    (U:u∈Ico 0 1) (F:A.f u=(f a u:ℂ)) (J:ActualJet A u) (k:ℂ):
    HasDerivAt (fun x=>inversePhase a (A.waveS k) x*radialGauge A x)
      (inversePhase a (A.waveS k) u*shiftedRadialSlope (A.b u) (A.p u) k) u:=by
  apply ((inversePhaseD ha hot U).mul J.bare_radial_gauge).congr_deriv
  rw [←F]
  change _=inversePhase a (A.waveS k) u*((A.Y u+(u:ℂ)*(A.d u).Y)/2+
    A.waveS k/A.f u*((u:ℂ)*A.Y u/2))
  unfold radialGauge shiftRadial
  simp only [Profile.b,Profile.p]
  ring

theorem actual_EF_gauge_long {a:ℝ} {A:Profile} {u:ℝ} (ha:0≤a) (hot:a<3)
    (U:u∈Ico 0 1) (F:A.f u=(f a u:ℂ)) (J:ActualJet A u) (k:ℂ):
    HasDerivAt (fun x=>inversePhase a (A.waveS k) x*longGauge A k x)
      (inversePhase a (A.waveS k) u*shiftedLongSlope (A.b u) (A.p u) k) u:=by
  apply ((inversePhaseD ha hot U).mul (J.bare_long_gauge k)).congr_deriv
  rw [←F]
  change _=inversePhase a (A.waveS k) u*(-k/(A.a*A.q^2)*((A.d u).Y-(A.d u).S/2)+
    A.waveS k/A.f u*longGauge A k u)
  ring

theorem actual_EF_gauge_time {a:ℝ} {A:Profile} {u:ℝ} (ha:0≤a) (hot:a<3)
    (U:u∈Ico 0 1) (F:A.f u=(f a u:ℂ)) (J:ActualJet A u) (k:ℂ):
    HasDerivAt (fun x=>inversePhase a (A.waveS k) x*timeGauge A k x)
      (inversePhase a (A.waveS k) u*shiftedTimeSlope (A.b u) (A.p u) k) u:=by
  apply ((inversePhaseD ha hot U).mul (J.bare_time_gauge k)).congr_deriv
  rw [←F]
  ring

/-- The actual gauge targets hyy,hzz,huz vanish under the
Fourier-vector transformation with k²=−K. -/
theorem killed_spatial_components (b:Background) (p:State) (N:Nonzero b) (k:ℂ)
    (K:k^2= -b.K):
    p.Y-2*shiftRadial b p/b.x=0 ∧
    p.S-p.Y-2*shiftRadial b p/b.x+2*k*shiftLong b p k=0 ∧
    p.X/b.f+shiftedLongSlope b p k-k*shiftTime b p k=0:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [shiftRadial,shiftLong,shiftedLongSlope,shiftTime,transverseDifference,
    Background.K,efFrequency,first] at *
  refine ⟨?_,?_,?_⟩
  · field_simp [x0] <;>ring
  · field_simp [a0,q0,x0]
    ring_nf
    rw [K]
    ring
  · field_simp [a0,q0,f0]
    ring_nf
    rw [K]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
