import AdS4CFT3.HydroElectricRNFiniteKHotSoundDarbouxLimitsCore
import AdS4CFT3.HydroElectricRNFiniteKHotTransverseHydroMatrixCore
import AdS4CFT3.HydroElectricRNFiniteKHotDarbouxGreenIdentity
import AdS4CFT3.HydroElectricRNFiniteKHotShearFrequencyDominant
import AdS4CFT3.HydroElectricRNFiniteKHotPhotonHydroJoint
import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinalAnalytic
/-!
# Genuine hot longitudinal Robin sound scaling

Use the exact physical hot Dirichlet/Robin partner relation,
the actual frequency-dominant positive axial master and
the actual jointly regular photon branch. For s²/K→z
with z≠0 and z+1/2≠0 the true two polar unit-source traces
have K² G₊→−c₀/(z+1/2) and K G₋→0 in the EJL trace
convention. The factor z+1/2 is the conformal sound
denominator. The statement concerns fixed nonsingular
causal scaling rays, not a QNM at a singular sound ray.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open Polar HotDarboux HomogeneousStatic

def trueHotPolarPlusTrace (a K:ℝ) (ha:0≤a) (hot:a<3) (K0:0<K) (s:ℂ):ℂ:=
  -(plusFamily a K ha hot K0).greenCurve s
def trueHotPolarMinusTrace (a K:ℝ) (ha:0≤a) (hot:a<3) (K0:0<K) (s:ℂ):ℂ:=
  -(minusFamily a K ha hot K0).greenCurve s

lemma true_hot_plus_trace_identity {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {s:ℂ} (S:s∈closedRight):
    let G:=FiniteKStability.greenCurve a K (rootP a K) ha.le hot s
    ((b K (rootP a K):ℂ)*G-(K:ℂ)/2-s^2)*trueHotPolarPlusTrace a K ha.le hot K0 s=
      (b K (rootP a K):ℂ)+(rootP a K/K:ℝ)-G:=by
  let F:=plusFamily a K ha.le hot K0
  let G:=FiniteKStability.greenCurve a K (rootP a K) ha.le hot s
  have H:partnerDen K (rootP a K) s G*F.greenCurve s= -partnerNum K (rootP a K) G:=
    actual_hot_Darboux_curve_identity F ha S
  rw [partnerDen_reduced ha K0 (roots ha.le K0.le).1] at H
  unfold partnerNum at H
  change ((b K (rootP a K):ℂ)*G-(K:ℂ)/2-s^2)*(-F.greenCurve s)=_
  rw [mul_neg,H,neg_neg]

lemma true_hot_minus_trace_identity {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {s:ℂ} (S:s∈closedRight):
    let G:=FiniteKStability.greenCurve a K (rootM a K) ha.le hot s
    ((b K (rootM a K):ℂ)*G-(K:ℂ)/2-s^2)*trueHotPolarMinusTrace a K ha.le hot K0 s=
      (b K (rootM a K):ℂ)+(rootM a K/K:ℝ)-G:=by
  let F:=minusFamily a K ha.le hot K0
  let G:=FiniteKStability.greenCurve a K (rootM a K) ha.le hot s
  have H:partnerDen K (rootM a K) s G*F.greenCurve s= -partnerNum K (rootM a K) G:=
    actual_hot_Darboux_curve_identity F ha S
  rw [partnerDen_reduced ha K0 (roots ha.le K0.le).2] at H
  unfold partnerNum at H
  change ((b K (rootM a K):ℂ)*G-(K:ℂ)/2-s^2)*(-F.greenCurve s)=_
  rw [mul_neg,H,neg_neg]

theorem actual_hot_polar_sound_scaling {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0<a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} {z:ℂ} (Kpos:∀i,0<K i) (z0:z≠0) (sound0:z+1/2≠0)
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (SN:∀ᶠ i in l,s i≠0)
    (ratio:Tendsto (fun i=>(K i:ℂ)/s i) l (𝓝 0))
    (square:Tendsto (fun i=>s i^2/(K i:ℂ)) l (𝓝 z)):
    Tendsto (fun i=>(K i:ℂ)^2*trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i)) l
      (𝓝 (-(c0 a:ℂ)/(z+1/2)))∧
    Tendsto (fun i=>(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)) l (𝓝 0):=by
  let P:=fun i=>FiniteKStability.greenCurve a (K i) (rootP a (K i)) ha.le hot (s i)
  let M:=fun i=>FiniteKStability.greenCurve a (K i) (rootM a (K i)) ha.le hot (s i)
  let Rp:=fun i=>(rootP a (K i):ℂ)
  let A:=fun i=>(plusFamily a (K i) ha.le hot (Kpos i)).greenCurve (s i)
  let B:=fun i=>(minusFamily a (K i) ha.le hot (Kpos i)).greenCurve (s i)
  have RP:Tendsto Rp l (𝓝 (c0 a:ℂ)):=by
    simpa only [Rp,Function.comp_def,rootP_zero ha.le] using
      (Complex.continuous_ofReal.tendsto (rootP a 0)).comp (((rootP_cont a).tendsto 0).comp KL)
  have Sp:Tendsto (fun i=>s i*P i) l (𝓝 1):=
    actual_hot_frequency_dominant_green ha.le hot KL SL (Eventually.of_forall Kpos) S SN ratio
  have Kp:Tendsto (fun i=>(K i:ℂ)*P i) l (𝓝 0):=by
    have T:=ratio.mul Sp
    rw [zero_mul] at T
    apply T.congr'
    filter_upwards [SN] with i I
    change ((K i:ℂ)/s i)*(s i*P i)=(K i:ℂ)*P i
    field_simp [I]
  have Mp:Tendsto M l (𝓝 (-(4*(a:ℂ)/(c0 a:ℂ)))):=by
    have H:=actual_hot_photon_joint_green ha.le hot KL SL S
    change Tendsto M l (𝓝 (-(gamma a:ℂ))) at H
    rw [gamma_eq_root] at H
    exact H
  have E:∀ᶠ i in l,((b (K i) (rootP a (K i)):ℂ)*P i-(K i:ℂ)/2-s i^2)*A i=
      -((b (K i) (rootP a (K i)):ℂ)+(rootP a (K i)/K i:ℝ)-P i):=by
    filter_upwards [S] with i I
    have H:=true_hot_plus_trace_identity ha hot (Kpos i) I
    change ((b (K i) (rootP a (K i)):ℂ)*P i-(K i:ℂ)/2-s i^2)*(-A i)=
      (b (K i) (rootP a (K i)):ℂ)+(rootP a (K i)/K i:ℝ)-P i at H
    have T:=congrArg Neg.neg H
    simpa only [mul_neg,neg_neg] using T
  have F:∀ᶠ i in l,((b (K i) (rootM a (K i)):ℂ)*M i-(K i:ℂ)/2-s i^2)*B i=
      -((b (K i) (rootM a (K i)):ℂ)+(rootM a (K i)/K i:ℝ)-M i):=by
    filter_upwards [S] with i I
    have H:=true_hot_minus_trace_identity ha hot (Kpos i) I
    change ((b (K i) (rootM a (K i)):ℂ)*M i-(K i:ℂ)/2-s i^2)*(-B i)=
      (b (K i) (rootM a (K i)):ℂ)+(rootM a (K i)/K i:ℝ)-M i at H
    have T:=congrArg Neg.neg H
    simpa only [mul_neg,neg_neg] using T
  have L:=sound_plus_scaled_partner_limit ha sound0 (Eventually.of_forall Kpos) KL RP Kp square E
  have N:=sound_minus_scaled_partner_limit ha z0 (Eventually.of_forall Kpos) KL RP Mp square F
  constructor
  · have T: Tendsto (fun i=> -((K i:ℂ)^2*A i)) l (𝓝 (-(c0 a:ℂ)/(z+1/2))) :=by
      simpa only [neg_div] using L.neg
    exact T.congr' (Eventually.of_forall (fun i=>by
      change -((K i:ℂ)^2*A i)=(K i:ℂ)^2*(-A i)
      exact (mul_neg _ _).symm))
  · have T: Tendsto (fun i=> -((K i:ℂ)*B i)) l (𝓝 0):=by simpa only [neg_zero] using N.neg
    exact T.congr' (Eventually.of_forall (fun i=>by
      change -((K i:ℂ)*B i)=(K i:ℂ)*(-B i)
      exact (mul_neg _ _).symm))

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
