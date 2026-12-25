import AdS4CFT3.HydroElectricRNFiniteKExtremalEuclideanActualJets
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticResponse
/-!
# Actual Euclidean static matching for both finite-K extremal axial roots

The positive-real-frequency family is matched directly to
the decaying static solution by the deformed boundedness
and the true Wronskian endpoint estimate. The plus root
when 0<K<24 may have divergent ordinary static tip slope;
only a one-sided upper slope bound enters the proof.
The two physical master UV Dirichlet-to-Neumann maps thus
converge with O(r) Euclidean error, without a formal throat
matching ansatz or an assumed smooth frequency extension.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma actual_static_real_slope_upper {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {X E P:ℝ→ℂ} (A:AxialStaticRegular K c X E P) (src:X 0=1):
    ∃B:ℝ,0≤B∧∀u∈Ioo (0:ℝ) 1,(E u).re≤B:=by
  let J:=actual_static_real_wave A
  have E0:(staticFilled X 0).re=1:=by simp [staticFilled,src]
  have P0:=real_euclidean_nonnegative K0 rt (show 0≤(0:ℝ) by norm_num) J
    (actual_static_real_horizon A) (by rw [E0];norm_num)
  have M0:=real_euclidean_bounded K0 rt (show 0≤(0:ℝ) by norm_num) J (actual_static_real_horizon A) E0
  let M:=1+EuclideanBarrierA K c
  have Mpos:0≤M:=by dsimp [M];nlinarith [euclidean_barrierA_nonneg K0 rt]
  have C:ContinuousOn (fun u=>(E u).re) (Icc 0 (1/2)):=Complex.continuous_re.comp_continuousOn
    (A.slopeC.mono (fun u U=>⟨U.1,U.2.trans_lt (by norm_num)⟩))
  obtain ⟨v,V,L⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) (1/2)).Nonempty from ⟨0,by norm_num⟩) C
  let B:=max (2*M) ((E v).re)
  have B0:0≤B:=(show 0≤2*M by positivity).trans (le_max_left _ _)
  refine ⟨B,B0,?_⟩
  intro u U
  by_cases H:u≤1/2
  · exact (L ⟨U.1.le,H⟩).trans (le_max_right _ _)
  · have d:=static_slope_upper K0 rt J P0 (actual_static_slopeFlux_limit A) U
    have H1:1/2≤u:=le_of_not_ge H
    have Xb:=M0 u ⟨U.1.le,U.2.le⟩
    have W:(E u).re≤2*M:=by
      refine d.trans ((div_le_iff₀ U.1).mpr ?_)
      have T:=mul_le_mul_of_nonneg_left H1 (show 0≤2*M by positivity)
      dsimp [M] at *
      linarith
    exact W.trans (le_max_left _ _)

/-- Uniform in all actual source-normalized dynamic waves
at every r>0, with a constant determined only by the fixed
actual normalized static branch. -/
theorem actual_all_root_Euclidean_UV_match {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {X E P:ℝ→ℂ} (A:AxialStaticRegular K c X E P) (src:X 0=1):
    ∃C:ℝ,0≤C∧∀r:ℝ,0<r→∀Y D:ℝ→ℂ,RegularEF 3 K c (r:ℂ) Y D→Y 0=1→
      |(D 0).re-(E 0).re|≤C*r:=by
  obtain ⟨B,B0,EB⟩:=actual_static_real_slope_upper K0 rt A src
  let M:=1+EuclideanBarrierA K c
  have M0:0≤M:=by dsimp [M];nlinarith [euclidean_barrierA_nonneg K0 rt]
  let C:=2*(1+M*(1+B))
  have C0:0≤C:=by dsimp [C];positivity
  refine ⟨C,C0,?_⟩
  intro r r0 Y D J y0
  have X0:(staticFilled X 0).re=1:=by simp [staticFilled,src]
  have X1:(staticFilled X 1).re=0:=by simp [staticFilled]
  have Y0:(Y 0).re=1:=by simp [y0]
  let S:=actual_static_real_wave A
  let T:=actual_Euclidean_real_wave J
  have horizon:=actual_Euclidean_real_horizon K0 rt r0 J y0
  have Ypos:=real_euclidean_nonnegative K0 rt r0.le T horizon (by rw [Y0];norm_num)
  have Ymax:=real_euclidean_bounded K0 rt r0.le T horizon Y0
  have Pd:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun v=>(P v).re)
      (V 3 K c u*(staticFilled X u).re) u:=by
    intro u U
    have H:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (A.wave.equation u U)
    apply H.congr_deriv
    rw [staticFilled_exterior X ⟨U.1.le,U.2⟩]
    simp [Complex.mul_re]
  have Pe:∀u∈Ioo (0:ℝ) 1,(P u).re=f 3 u*(E u).re:=by
    intro u U
    rw [A.wave.momentum u U]
    simp [Complex.mul_re]
  have Pl:Tendsto (fun u=>(P u).re) (𝓝[>](0:ℝ)) (𝓝 (P 0).re):=
    (Complex.continuous_re.tendsto (P 0)).comp A.uvP
  have Pr:Tendsto (fun u=>(P u).re) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (Complex.re ∘ P) _ (𝓝 ((0:ℂ).re))
    exact (Complex.continuous_re.tendsto (0:ℂ)).comp A.irP
  have W:=actual_wronskian_UV_match r0 B0 M0 S T X0 Y0 X1
    (Complex.continuous_re.comp_continuousOn J.slopeC) Pd Pe Pl Pr EB
    (fun u U=>⟨Ypos u ⟨U.1.le,U.2.le⟩,Ymax u ⟨U.1.le,U.2.le⟩⟩)
  rw [axial_static_uvP_eq A] at W
  exact W

lemma actual_Euclidean_root_conjugate {K c r:ℝ} {Y D:ℝ→ℂ} (A:RegularEF 3 K c (r:ℂ) Y D):
    RegularEF 3 K c (r:ℂ) (fun u=>conj (Y u)) (fun u=>conj (D u)):=by
  refine ⟨Complex.continuous_conj.comp_continuousOn A.fieldC,
    Complex.continuous_conj.comp_continuousOn A.slopeC,?_⟩
  intro u U
  obtain ⟨Z,P,Q,H⟩:=A.equation u U
  refine ⟨conj Z,Polar.Extremal.static_conj_jet P,Polar.Extremal.static_conj_jet Q,?_⟩
  have E:=congrArg (fun z:ℂ=>conj z) H
  simpa only [map_zero,map_mul,map_add,map_sub,map_ofNat,Complex.conj_ofReal] using E

lemma actual_Euclidean_root_slope_real {K c r:ℝ} (K0:0<K) (rt:rootEq 3 K c) (r0:0<r)
    {Y D:ℝ→ℂ} (A:RegularEF 3 K c (r:ℂ) Y D) (src:Y 0=1):(D 0).im=0:=by
  have S:0≤(r:ℂ).re:=by simpa using r0.le
  have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
  have e:conj (Y 0)=Y 0:=by rw [src,map_one]
  have E:=axial_arbitrary_regular_unique K0.le rt S s0 (actual_Euclidean_root_conjugate A) A e
  have D0:conj (D 0)=D 0:=slope_eqOn (actual_Euclidean_root_conjugate A) A E (by norm_num)
  have H:=congrArg Complex.im D0
  simp only [Complex.conj_im] at H
  linarith

lemma actual_static_root_slope_real {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {X E P:ℝ→ℂ} (A:AxialStaticRegular K c X E P) (src:X 0=1):(E 0).im=0:=by
  have z:conj (X 0)=X 0:=by rw [src,map_one]
  have eq:conj (E 0)=E 0:=(axial_static_unique K0 rt A.conjugate A z).2.1 (by norm_num)
  have H:=congrArg Complex.im eq
  simp only [Complex.conj_im] at H
  linarith

theorem actual_all_root_Euclidean_complex_UV_match {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {X E P:ℝ→ℂ} (A:AxialStaticRegular K c X E P) (src:X 0=1):
    ∃C:ℝ,0≤C∧∀r:ℝ,0<r→∀Y D:ℝ→ℂ,RegularEF 3 K c (r:ℂ) Y D→Y 0=1→
      ‖D 0-E 0‖≤C*r:=by
  obtain ⟨C,C0,H⟩:=actual_all_root_Euclidean_UV_match K0 rt A src
  refine ⟨C,C0,?_⟩
  intro r r0 Y D J srcY
  have d:=actual_Euclidean_root_slope_real K0 rt r0 J srcY
  have e:=actual_static_root_slope_real K0 rt A src
  have eq:D 0-E 0=(((D 0).re-(E 0).re:ℝ):ℂ):=by apply Complex.ext <;>simp [d,e]
  rw [eq,Complex.norm_real,Real.norm_eq_abs]
  exact H r r0 Y D J srcY

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
