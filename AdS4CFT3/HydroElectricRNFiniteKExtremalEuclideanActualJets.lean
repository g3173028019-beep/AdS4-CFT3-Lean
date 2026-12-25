import AdS4CFT3.HydroElectricRNFiniteKExtremalEuclideanWronskianMatching
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticBVP
import AdS4CFT3.HydroElectricRNFiniteKPolarEFClosedC2
/-!
# Actual real radial jets arising from the complex physical masters

Extract the real part of the genuine regular nonzero
Euclidean field and of the genuine decaying static wave.
Only the static field is filled continuously at the horizon;
its slope may diverge. The exact true physical complex
momentum remains the one used for the Wronskian boundary
estimate.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

def RNActualSecond (K c r:ℝ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  ((V 3 K c u:ℂ)*Y u-((fp 3 u:ℂ)-2*(r:ℂ))*D u)/(f 3 u:ℂ)

lemma actual_Euclidean_second {K c r:ℝ} {Y D:ℝ→ℂ}
    (A:RegularEF 3 K c (r:ℂ) Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt D (RNActualSecond K c r Y D u) u:=by
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
  apply Q.congr_deriv
  unfold RNActualSecond
  apply (eq_div_iff f0).mpr
  linear_combination (norm:=ring) E

lemma actual_Euclidean_real_wave {K c r:ℝ} {Y D:ℝ→ℂ}
    (A:RegularEF 3 K c (r:ℂ) Y D):
    RealExteriorWave K c r (fun u=>(Y u).re) (fun u=>(D u).re)
      (fun u=>(RNActualSecond K c r Y D u).re):=by
  refine ⟨Complex.continuous_re.comp_continuousOn A.fieldC,?_,?_,?_⟩
  · intro u U
    obtain ⟨_,P,_,_⟩:=A.equation u U
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u P
  · intro u U
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (actual_Euclidean_second A U)
  · intro u U
    obtain ⟨Z,P,Q,H⟩:=A.equation u U
    rw [Q.unique (actual_Euclidean_second A U)] at H
    have E:=congrArg Complex.re H
    simpa [RNRealOp,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.add_re,
      Complex.ofReal_re,Complex.ofReal_im] using E

lemma actual_Euclidean_real_horizon {K c r:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    (r0:0<r) {Y D:ℝ→ℂ} (A:RegularEF 3 K c (r:ℂ) Y D) (src:Y 0=1):
    (actual_Euclidean_real_wave A).endpoint:=by
  have S:0≤(r:ℂ).re:=by simpa using r0.le
  have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
  obtain ⟨H,X,E,B,x0,HX,HE⟩:=axial_extremal_strong_dirichlet K0.le rt S s0 1
  have eq:=axial_arbitrary_regular_unique K0.le rt S s0 A B (src.trans x0.symm)
  have U:(1:ℝ)∈Icc 0 1:=by norm_num
  have D1:=slope_eqOn A B eq U
  have Y1:=eq U
  have T:2*(r:ℂ)*D 1+(V 3 K c 1:ℂ)*Y 1=0:=by
    rw [D1,Y1,HX,HE]
    field_simp [s0]
    ring
  have YD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u:=by
    intro u U;obtain ⟨_,P,_,_⟩:=A.equation u U;exact P
  refine Or.inr ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 1
    (Polar.ComponentCompat.horizon_derivative (A.fieldC.mono Ioc_subset_Icc_self)
      (A.slopeC.mono Ioc_subset_Icc_self) YD),?_⟩
  have R:=congrArg Complex.re T
  simpa [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im] using R

def staticFilled (Y:ℝ→ℂ) (u:ℝ):ℂ:=if u=1 then 0 else Y u
lemma staticFilled_exterior (Y:ℝ→ℂ) {u:ℝ} (U:u∈Ico 0 1):staticFilled Y u=Y u:=by
  simp [staticFilled,U.2.ne]
lemma staticFilled_local (Y:ℝ→ℂ) {u:ℝ} (U:u∈Ioo 0 1):staticFilled Y=ᶠ[𝓝 u]Y:=by
  filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
  exact staticFilled_exterior Y ⟨V.1.le,V.2⟩

lemma actual_static_second {K c:ℝ} {Y D P:ℝ→ℂ} (A:AxialStaticRegular K c Y D P)
    {u:ℝ} (U:u∈Ioo 0 1):HasDerivAt D (RNActualSecond K c 0 Y D u) u:=by
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have M:=A.wave.equation u U
  have T:HasDerivAt P ((V 3 K c u:ℂ)*Y u) u:=by simpa using M
  have W:HasDerivAt (fun v=>P v/(f 3 v:ℂ)) (RNActualSecond K c 0 Y D u) u:=by
    apply (T.fun_div (fp_is_deriv 3 u).ofReal_comp f0).congr_deriv
    rw [A.wave.momentum u U]
    unfold RNActualSecond
    push_cast
    field_simp [f0] <;>ring
  apply W.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds U.1 U.2] with v V
  have f0':(f 3 v:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨V.1.le,V.2⟩).ne'
  rw [A.wave.momentum v V]
  field_simp [f0']

lemma actual_static_real_wave {K c:ℝ} {Y D P:ℝ→ℂ} (A:AxialStaticRegular K c Y D P):
    RealExteriorWave K c 0 (fun u=>(staticFilled Y u).re) (fun u=>(D u).re)
      (fun u=>(RNActualSecond K c 0 Y D u).re):=by
  have T:Tendsto (staticFilled Y) (𝓝[<](1:ℝ)) (𝓝 (staticFilled Y 1)):=by
    simp only [staticFilled,ite_true]
    apply A.irY.congr'
    filter_upwards [self_mem_nhdsWithin] with v V
    have h:v<1:=V
    simp [staticFilled,h.ne]
  have C:ContinuousOn (staticFilled Y) (Icc 0 1):=
    right_endpoint_filled_cont (fun u U=>staticFilled_exterior Y U) T A.fieldC
  refine ⟨Complex.continuous_re.comp_continuousOn C,?_,?_,?_⟩
  · intro u U
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      ((A.wave.field u U).congr_of_eventuallyEq (staticFilled_local Y U))
  · intro u U
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (actual_static_second A U)
  · intro u U
    have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
    have H:(f 3 u:ℂ)*RNActualSecond K c 0 Y D u+(fp 3 u:ℂ)*D u-(V 3 K c u:ℂ)*Y u=0:=by
      unfold RNActualSecond;push_cast;field_simp [f0] <;>ring
    have R:=congrArg Complex.re H
    simpa [RNRealOp,staticFilled_exterior Y (show u∈Ico 0 1 from ⟨U.1.le,U.2⟩),
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im] using R

lemma actual_static_real_horizon {K c:ℝ} {Y D P:ℝ→ℂ} (A:AxialStaticRegular K c Y D P):
    (actual_static_real_wave A).endpoint:=Or.inl (by simp [staticFilled])

lemma actual_static_slopeFlux_limit {K c:ℝ} {Y D P:ℝ→ℂ} (A:AxialStaticRegular K c Y D P):
    Tendsto (staticSlopeFlux (fun u=>(staticFilled Y u).re) (fun u=>(D u).re))
      (𝓝[<](1:ℝ)) (𝓝 0):=by
  have x:Tendsto (fun u:ℝ=>u) (𝓝[<](1:ℝ)) (𝓝 1):=nhdsWithin_le_nhds
  have p:Tendsto (fun u=>(P u).re) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (Complex.re ∘ P) _ (𝓝 ((0:ℂ).re))
    exact (Complex.continuous_re.tendsto (0:ℂ)).comp A.irP
  have y:Tendsto (fun u=>(Y u).re) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (Complex.re ∘ Y) _ (𝓝 ((0:ℂ).re))
    exact (Complex.continuous_re.tendsto (0:ℂ)).comp A.irY
  have F:Tendsto (f 3) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa [f] using (fp_is_deriv 3 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have L:Tendsto (fun u=>u*(P u).re-f 3 u*(Y u).re) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa using (x.mul p).sub (F.mul y)
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
  unfold staticSlopeFlux
  dsimp only
  rw [A.wave.momentum u U,staticFilled_exterior Y ⟨U.1.le,U.2⟩]
  simp [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
