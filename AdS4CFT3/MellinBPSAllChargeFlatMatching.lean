import AdS4CFT3.MellinBPSFlatSpinSummedChannel
import AdS4CFT3.MellinBPSFlatExtremalBoundary
/-!
# Arbitrary half-BPS external charges: match the complete d=3 tree to the published flat tensor

Independent target: Alday–Zhou §5 polarization tensor ΘP/(stu),
whose exterior normalization is written there as charge-dependent.
This proof uses the original d=3 pole heads to fix that number.
The three complex ray directions must be nonreal (the Mellin
poles lie along the real rays); no analogous claim on a ray
through an unsmeared sequence of poles is inferred.
-/
namespace AdS4CFT3.MellinBPSAllChargeFlatMatching
open Filter
open scoped Topology
open MellinAllBPSExchangeSupport (Weights Chan allowed pair E)
open MellinAllBPSExchangeResidue (scale total)
open MellinAllBPSChannelKinematics (degree degree_physical)
open MellinAllBPSPhysicalFlatPlane (direct leading)
open MellinBPSPublishedFlatPolar (reduced theta numerator cross_t cross_u)
open MellinBPSFlatFactorialResidue (common)
open MellinAllBPSComplexShell (full)
noncomputable section

theorem total_pair (k:Weights) (x:Chan):total (pair k x)=total k:=by
  cases x <;> simp [total,pair] <;> omega

theorem scale_pair (N:ℝ) (k:Weights) (x:Chan):scale N (pair k x)=scale N k:=by
  unfold scale;rw [total_pair];cases x <;> dsimp only [pair] <;> ring

def coefficient (N:ℝ) (k:Weights):ℝ:=
  -4*scale N k*common (total k)/(((total k/2-1).factorial:ℝ)*(E k-2).factorial)

theorem channel {k:Weights} (h:allowed k) (e:2≤E k) (x:Chan) (N:ℝ)
    {s t u:ℂ} (plane:s+t+u=0) (X Y Z:ℂ):
    direct N (pair k x) s t u X Y Z=(coefficient N k:ℂ)*
      X*(t*u*X+s*t*Y+s*u*Z)*reduced (pair k x) (E k-2) X Y Z/s:=by
  have H:(total (pair k x))%2=0:=by rw [total_pair];exact h.2.2.2.2.2
  have D:=degree_physical h x
  rw [MellinBPSFlatSpinSummedChannel.actual (MellinBPSFlatPhysicalReindex.crossed_width h x) H
    (by omega) N plane,D]
  unfold MellinBPSFlatOnePolarSpectrum.strength coefficient
  rw [total_pair,scale_pair];push_cast;simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem all_polar {k:Weights} (h:allowed k) (e:2≤E k) (N:ℝ)
    {s t u:ℂ} (plane:s+t+u=0) (S:s≠0) (T:t≠0) (U:u≠0) (X Y Z:ℂ):
    leading N k s t u X Y Z=(coefficient N k:ℂ)*numerator k s t u X Y Z/(s*t*u):=by
  change direct N (pair k .s) s t u X Y Z+direct N (pair k .t) t u s Z X Y+
    direct N (pair k .u) u t s Y X Z=_
  rw [channel h e .s N plane,channel h e .t N (by linear_combination plane:t+u+s=0),
    channel h e .u N (by linear_combination plane:u+t+s=0),cross_t,cross_u]
  have D:degree k=E k:=degree_physical h .s
  unfold numerator;rw [D,ite_eq_right (by omega)]
  change (coefficient N k:ℂ)*X*(t*u*X+s*t*Y+s*u*Z)*reduced k (E k-2) X Y Z/s+_+_=_
  unfold theta;field_simp [S,T,U];ring

theorem matched {k:Weights} (h:allowed k) (N:ℝ) {s t u:ℂ} (plane:s+t+u=0)
    (S:s.im≠0) (T:t.im≠0) (U:u.im≠0) (X Y Z:ℂ):
    Tendsto (fun e:ℝ=>(e:ℂ)*full N k (s/e) (t/e) X Y Z) (𝓝[≠] 0)
      (𝓝 ((coefficient N k:ℂ)*numerator k s t u X Y Z/(s*t*u))):=by
  by_cases H:2≤E k
  · rw [←all_polar h H N plane (fun q=>S (by rw [q];rfl)) (fun q=>T (by rw [q];rfl))
      (fun q=>U (by rw [q];rfl))]
    exact MellinAllBPSPhysicalFlatPlane.original N k plane S T U X Y Z
  · rw [MellinBPSFlatExtremalBoundary.target h (by omega),mul_zero,zero_div]
    exact MellinBPSFlatExtremalBoundary.limit h (by omega) N s t X Y Z

#print axioms all_polar
#print axioms matched
end
end AdS4CFT3.MellinBPSAllChargeFlatMatching
