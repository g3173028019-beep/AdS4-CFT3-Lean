import AdS4CFT3.DistantDiskFLMScalarPhysicalFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial test-function Green identity and unit source

In H₄, s=coshρ, the radial volume measure is
2π²L⁴(s²-1) ds. With curvature-scaled mass M=Δ(Δ-3),
the radial action of (-□+M/L²) times that measure is the
weight 2π²L²[-((s²-1)² f')'+M(s²-1)f].
The exact normalized propagator satisfies the Green identity
on each finite shell, and as the inner shell shrinks its
pairing with every smooth radial test vanishing with its
first derivative at the outer shell tends to f(1).
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

def normalizedD (d L s : ℝ) := greenNormalization d L*invariantGreenD d s
def normalizedDD (d L s : ℝ) := greenNormalization d L*invariantGreenDD d s

theorem normalized_radial_equation {d L s : ℝ} (D : 1/2<d) (S : 1<s) :
    (s^2-1)*normalizedDD d L s+4*s*normalizedD d L s-
      d*(d-3)*normalizedGreen d L s=0 := by
  unfold normalizedD normalizedDD normalizedGreen
  linear_combination greenNormalization d L*invariant_green_equation D S

def fluxWeight (s : ℝ) := (s^2-1)^2

theorem flux_weight_d (s : ℝ) : HasDerivAt fluxWeight (4*s*(s^2-1)) s := by
  unfold fluxWeight
  apply ((((hasDerivAt_id' s).fun_pow 2).sub_const 1).fun_pow 2).congr_deriv
  ring

def radialPairingDensity (d L : ℝ) (f f1 f2 : ℝ→ℝ) (s : ℝ) :=
  2*π^2*L^2*normalizedGreen d L s*
    (-fluxWeight s*f2 s-4*s*(s^2-1)*f1 s+d*(d-3)*(s^2-1)*f s)

def radialWronskian (d L : ℝ) (f f1 : ℝ→ℝ) (s : ℝ) :=
  2*π^2*L^2*(fluxWeight s*(normalizedD d L s*f s-normalizedGreen d L s*f1 s))

structure RadialTestJets (f f1 f2 : ℝ→ℝ) : Prop where
  value : ∀s>1,HasDerivAt f (f1 s) s
  slope : ∀s>1,HasDerivAt f1 (f2 s) s
  curvature : ContinuousOn f2 (Ioi 1)
  center : ContinuousAt f 1
  slopeCenter : ContinuousAt f1 1

theorem radial_wronskian_d {d L s : ℝ} (D : 1/2<d) (S : 1<s)
    {f f1 f2 : ℝ→ℝ} (T : RadialTestJets f f1 f2) :
    HasDerivAt (radialWronskian d L f f1) (radialPairingDensity d L f f1 f2 s) s := by
  have G:HasDerivAt (normalizedGreen d L) (normalizedD d L s) s :=
    (normalized_green_jets D).value s S
  have H:HasDerivAt (normalizedD d L) (normalizedDD d L s) s :=
    (normalized_green_jets D).slope s S
  have K:=(H.fun_mul (T.value s S)).fun_sub (G.fun_mul (T.slope s S))
  have J:=((flux_weight_d s).fun_mul K).const_mul (2*π^2*L^2)
  unfold radialWronskian radialPairingDensity
  apply J.congr_deriv
  unfold fluxWeight
  linear_combination (2*π^2*L^2*(s^2-1)*f s)*normalized_radial_equation (L:=L) D S

theorem radial_pairing_continuous {d L : ℝ} (D : 1/2<d)
    {f f1 f2 : ℝ→ℝ} (T : RadialTestJets f f1 f2) :
    ContinuousOn (radialPairingDensity d L f f1 f2) (Ioi 1) := by
  have G : ContinuousOn (normalizedGreen d L) (Ioi 1):=
    fun s S=>((normalized_green_jets D).value s S).continuousAt.continuousWithinAt
  have F : ContinuousOn f (Ioi 1):=fun s S=>(T.value s S).continuousAt.continuousWithinAt
  have F1 : ContinuousOn f1 (Ioi 1):=fun s S=>(T.slope s S).continuousAt.continuousWithinAt
  have F2:=T.curvature
  unfold radialPairingDensity fluxWeight
  fun_prop

theorem finite_shell_green_identity {d L a b : ℝ} (D : 1/2<d) (A : 1<a) (B : a≤b)
    {f f1 f2 : ℝ→ℝ} (T : RadialTestJets f f1 f2) :
    (∫s in a..b,radialPairingDensity d L f f1 f2 s)=
      radialWronskian d L f f1 b-radialWronskian d L f f1 a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s S
    rw [uIcc_of_le B] at S
    exact radial_wronskian_d D (A.trans_le S.1) T
  · apply ContinuousOn.intervalIntegrable
    apply (radial_pairing_continuous (L:=L) D T).mono
    intro s S;rw [uIcc_of_le B] at S
    exact A.trans_le S.1

theorem green_weight_zero {d L : ℝ} (D : 1/2<d) (P : 0<L) :
    Tendsto (fun s:ℝ=>fluxWeight s*normalizedGreen d L s)
      (𝓝[>] (1:ℝ)) (𝓝 0) := by
  have C:Continuous (fun s:ℝ=>(s-1)*(s+1)^2):=by fun_prop
  have H:=C.continuousAt.continuousWithinAt.tendsto (x:=(1:ℝ)) (s:=Ioi (1:ℝ))
  norm_num at H
  have J:=H.mul (exact_normalized_invariant_pole D P)
  rw [zero_mul] at J
  apply J.congr
  intro s;unfold fluxWeight;ring

theorem normalized_flux_limit {d L : ℝ} (D : 1/2<d) (P : 0<L):
    Tendsto (fun s:ℝ=>2*π^2*L^2*fluxWeight s*normalizedD d L s)
      (𝓝[>] (1:ℝ)) (𝓝 (-1)) := by
  apply (exact_outgoing_small_sphere_flux D P).congr'
  filter_upwards [self_mem_nhdsWithin] with s (S:1<s)
  unfold outwardGreenFlux fluxWeight normalizedD
  rw [((normalized_green_jets D).value s S).deriv]

theorem inner_radial_wronskian {d L : ℝ} (D : 1/2<d) (P : 0<L)
    {f f1 f2 : ℝ→ℝ} (T : RadialTestJets f f1 f2) :
    Tendsto (radialWronskian d L f f1) (𝓝[>] (1:ℝ)) (𝓝 (-f 1)) := by
  have F:=T.center.continuousWithinAt.tendsto (s:=Ioi (1:ℝ))
  have F1:=T.slopeCenter.continuousWithinAt.tendsto (s:=Ioi (1:ℝ))
  have H:=(normalized_flux_limit D P).mul F
  have J:=((green_weight_zero D P).mul F1).const_mul (2*π^2*L^2)
  rw [zero_mul,mul_zero] at J
  have K:=H.sub J;rw [neg_one_mul,sub_zero] at K
  apply K.congr;intro s;unfold radialWronskian;ring

theorem actual_radial_delta_pairing {d L b : ℝ} (D : 1/2<d) (P : 0<L) (B : 1<b)
    {f f1 f2 : ℝ→ℝ} (T : RadialTestJets f f1 f2) (F : f b=0) (F1 : f1 b=0) :
    Tendsto (fun a:ℝ=>∫s in a..b,radialPairingDensity d L f f1 f2 s)
      (𝓝[>] (1:ℝ)) (𝓝 (f 1)) := by
  have R:radialWronskian d L f f1 b=0:=by unfold radialWronskian;rw [F,F1];ring
  have H:=(inner_radial_wronskian D P T).const_sub (radialWronskian d L f f1 b)
  rw [R,zero_sub,neg_neg] at H
  have U:∀ᶠ a in 𝓝[>] (1:ℝ),a<b:=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds B)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,U] with a (A:1<a) C
  simpa only [R] using (finite_shell_green_identity (L:=L) D A C.le T).symm

#print axioms actual_radial_delta_pairing
end AdS4CFT3.DistantDiskFLM.ScalarGreen
