import AdS4CFT3.HydroElectricRNFiniteKHotPolynomialWronskian
import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroScale
/-!
# Genuine near-static positive branch gap identity
For the selected actual horizon-unit positive axial field,
let U be its source, I=∫Y and B=2[K+c₊(1−I)]−KU.
Then H=G₊−c₊/K obeys
H=−[I+(s/K²) B]/(U/K).
This retains the subleading cancellation information absent
from the first-order shear-pole limit. At s/K→0, I→1/2,
B→c₀ and U/K→1/c₀.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotJoint

def positiveGap (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  greenCurve a K (rootP a K) ha hot s-(rootP a K:ℂ)/(K:ℂ)
def positiveMoment0 (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  shearMoment 0 (jointPhysicalField a ha hot (plusParam a K s))
def positiveGapWeight (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  2*((K:ℂ)+(rootP a K:ℂ)*(1-positiveMoment0 a K ha hot s))-
    (K:ℂ)*sourceCurve a K (rootP a K) ha hot s

theorem actual_positive_gap_Wronskian {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {s:ℂ} (S:s∈closedRight):
    positiveGap a K ha.le hot s=
      -(positiveMoment0 a K ha.le hot s+s/(K:ℂ)^2*positiveGapWeight a K ha.le hot s)/
      (sourceCurve a K (rootP a K) ha.le hot s/(K:ℂ)):=by
  let M:=vCap a K (rootP a K)
  let Y:=incomingField (K:=K) (c:=rootP a K) ha.le hot S 1
  let D:=incomingSlope (K:=K) (c:=rootP a K) ha.le hot S 1
  have Z:plusParam a K s∈domain a M:=⟨le_rfl,S⟩
  obtain ⟨A,H,_⟩:=incoming_spec (K:=K) (c:=rootP a K) ha.le hot S 1
  have W:=actual_polynomial_canonical_gap (roots ha.le K0.le).1 A H
  have UC:= (actual_readouts (K:=K) (c:=rootP a K) ha.le hot S).1
  have DC:= (actual_readouts (K:=K) (c:=rootP a K) ha.le hot S).2
  have UF:sourceCurve a K (rootP a K) ha.le hot s=Y 0:=UC
  have DF:slopeCurve a K (rootP a K) ha.le hot s=D 0:=DC
  have I:positiveMoment0 a K ha.le hot s=shearMoment 0 Y:=by
    unfold positiveMoment0
    rw [joint_physical_field_actual ha.le hot Z]
    rfl
  have W':(K:ℂ)*(D 0-s*Y 0)-(rootP a K:ℂ)*Y 0=
      -((K:ℂ)^2*shearMoment 0 Y+s*(2*((K:ℂ)+(rootP a K:ℂ)*(1-shearMoment 0 Y))-(K:ℂ)*Y 0)):=W
  have k:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  have u:Y 0≠0:=by rw [←UF];exact curve_nonzero ha.le hot K0 (roots ha.le K0.le).1 S
  unfold positiveGap greenCurve positiveGapWeight
  rw [I,UF,DF]
  field_simp [k,u]
  linear_combination (norm:=ring) W'

theorem positive_gap_moments_limit {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0<a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 0)):
    Tendsto (fun i=>positiveMoment0 a (K i) ha.le hot (s i)) l (𝓝 (1/2))∧
    Tendsto (fun i=>positiveGapWeight a (K i) ha.le hot (s i)) l (𝓝 (c0 a:ℂ))∧
    Tendsto (fun i=>sourceCurve a (K i) (rootP a (K i)) ha.le hot (s i)/(K i:ℂ)) l
      (𝓝 (shearD a:ℂ)):=by
  have I:Tendsto (fun i=>positiveMoment0 a (K i) ha.le hot (s i)) l (𝓝 (1/2)):=by
    simpa only [positiveMoment0,Nat.cast_zero,zero_add] using joint_shear_moment_limit ha.le hot KL SL S 0
  have KC:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have Rp:Tendsto (fun i=>(rootP a (K i):ℂ)) l (𝓝 (c0 a:ℂ)):=by
    have H:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha.le] at H
    exact (Complex.continuous_ofReal.tendsto _).comp H
  have U:Tendsto (fun i=>sourceCurve a (K i) (rootP a (K i)) ha.le hot (s i)/(K i:ℂ)) l
      (𝓝 (shearD a:ℂ)):=by
    simpa only [zero_add] using actual_hot_shear_scaled_source ha.le hot KL SL
      (Eventually.of_forall Kpos) S R
  have K2U:Tendsto (fun i=>(K i:ℂ)*sourceCurve a (K i) (rootP a (K i)) ha.le hot (s i)) l (𝓝 0):=by
    have T:=(KC.pow 2).mul U
    simp only [zero_pow (by norm_num:2≠0),zero_mul] at T
    apply T.congr'
    exact Eventually.of_forall (fun i=>by
      have Z:(K i:ℂ)≠0:=ofReal_ne_zero.mpr (Kpos i).ne'
      change (K i:ℂ)^2*(sourceCurve a (K i) (rootP a (K i)) ha.le hot (s i)/(K i:ℂ))=_
      field_simp [Z])
  have J:Tendsto (fun i=>1-positiveMoment0 a (K i) ha.le hot (s i)) l (𝓝 (1-1/2)):=
    tendsto_const_nhds.sub I
  have B:=((KC.add (Rp.mul J)).const_mul 2).sub K2U
  have E:2*(0+(c0 a:ℂ)*(1-1/2))-0=(c0 a:ℂ):=by ring
  rw [E] at B
  exact ⟨I,B,U⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
