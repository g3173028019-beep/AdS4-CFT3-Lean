import AdS4CFT3.MellinBPS3333FlatExchangeSum
/-!
# 3333: the complete complex AdS tree sum tends to the independent 11d answer

Unlike a single stress-tensor pole, the positive infinitely long
p=4 trajectory contributes at leading order. The common angular
target contains the nonconstant SO(8) factor X+Y+Z. Neither
kinematics nor polarization is specialized to a few angular samples.
-/
namespace AdS4CFT3.MellinBPS3333IndependentFlatMatching
open Filter
open scoped Topology
open MellinAllBPSExchangeSupport (triple)
open MellinAllBPSComplexShell (full)
open MellinAllBPSPhysicalFlatPlane (leading)
open MellinBPS3333FlatExchangeSum (channel)
open MellinBPS3333IntegratedCouplings (unit)
open MellinBPS3333FlatFactorization (direct symbol)
open MellinBPSPublishedFlatPolar (numerator ward)
noncomputable section

theorem absolute {N:ℝ} (hN:0<N) {s t u:ℂ} (plane:s+t+u=0)
    (S:s≠0) (T:t≠0) (U:u≠0) (X Y Z:ℂ):
    leading N triple s t u X Y Z= -36/5*(unit N:ℂ)*numerator triple s t u X Y Z/(s*t*u):=by
  change MellinAllBPSPhysicalFlatPlane.direct N triple s t u X Y Z+
    MellinAllBPSPhysicalFlatPlane.direct N triple t u s Z X Y+
    MellinAllBPSPhysicalFlatPlane.direct N triple u t s Y X Z=_
  rw [channel hN,channel hN,channel hN]
  calc
    _ = (unit N:ℂ)/(s*t*u)*(direct t u X Y Z*t*u+direct u s Z X Y*s*u+direct t s Y X Z*s*t) := by
      field_simp [S,T,U];ring
    _ = _ := by rw [symbol plane];ring

theorem matched {N:ℝ} (hN:0<N) {s t u:ℂ} (plane:s+t+u=0)
    (S:s.im≠0) (T:t.im≠0) (U:u.im≠0) (X Y Z:ℂ):
    Tendsto (fun e:ℝ=>(e:ℂ)*full N triple (s/e) (t/e) X Y Z) (𝓝[≠] 0)
      (𝓝 (-36/5*(unit N:ℂ)*numerator triple s t u X Y Z/(s*t*u))):=by
  rw [←absolute hN plane (fun q=>S (by rw [q];rfl)) (fun q=>T (by rw [q];rfl)) (fun q=>U (by rw [q];rfl))]
  exact MellinAllBPSPhysicalFlatPlane.original N triple plane S T U X Y Z

theorem ward_root {N:ℝ} (hN:0<N) {s t u a b:ℂ} (plane:s+t+u=0)
    (S:s.im≠0) (T:t.im≠0) (U:u.im≠0) (root:s*a=s+t ∨ s*b=s+t):
    Tendsto (fun e:ℝ=>(e:ℂ)*full N triple (s/e) (t/e) 1 (a*b) ((1-a)*(1-b)))
      (𝓝[≠] 0) (𝓝 0):=by
  simpa only [ward plane root,mul_zero,zero_div] using matched hN plane S T U 1 (a*b) ((1-a)*(1-b))

#print axioms matched
#print axioms ward_root
end
end AdS4CFT3.MellinBPS3333IndependentFlatMatching
