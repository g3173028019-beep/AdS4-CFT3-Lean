import AdS4CFT3.HydroElectricRNFiniteKExtremalPositiveEuclideanCompare
import AdS4CFT3.HydroElectricRNFiniteKExtremalMinusStaticStrong
import AdS4CFT3.HydroElectricRNFiniteKPolarEFClosedC2
/-!
# Genuine finite-K extremal minus-root Euclidean UV matching

The physical minus eigenpotential is bounded below by K>0.
Its actual uniquely normalized static outer solution has
a continuous ordinary radial slope vanishing at the throat.
The positive-load comparison therefore proves O(r) matching
of the actual nonzero-frequency unit profile and the real
part of its UV ordinary slope to the true static branch at
every positive finite K. The small-power plus-root case
remains separate.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open ExtremeOuter

def actualRealMasterSecond (K c r:ℝ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  ((V 3 K c u:ℂ)*Y u-((fp 3 u:ℂ)-2*(r:ℂ))*D u)/(f 3 u:ℂ)

lemma actual_master_second_derivative {K c r:ℝ} {Y D:ℝ→ℂ}
    (A:RegularEF 3 K c (r:ℂ) Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt D (actualRealMasterSecond K c r Y D u) u:=by
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  have f0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (Polar.Extremal.ext_f_pos ⟨U.1.le,U.2⟩).ne'
  apply Q.congr_deriv
  unfold actualRealMasterSecond
  apply (eq_div_iff f0).mpr
  linear_combination (norm:=ring) E

lemma actual_master_real_jet {K c r:ℝ} {Y D:ℝ→ℂ}
    (A:RegularEF 3 K c (r:ℂ) Y D):
    RealExtremalRadialJet (fun u=>(Y u).re) (fun u=>(D u).re)
      (fun u=>(actualRealMasterSecond K c r Y D u).re):=by
  have YD:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u:=by
    intro u U;obtain ⟨_,P,_,_⟩:=A.equation u U;exact P
  exact ⟨Complex.continuous_re.comp_continuousOn A.fieldC,
    Complex.continuous_re.comp_continuousOn A.slopeC,
    fun u U=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (YD u U),
    fun u U=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (actual_master_second_derivative A U),
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0
      (Polar.ComponentCompat.boundary_derivative (A.fieldC.mono Ico_subset_Icc_self)
        (A.slopeC.mono Ico_subset_Icc_self) YD),
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 1
      (Polar.ComponentCompat.horizon_derivative (A.fieldC.mono Ioc_subset_Icc_self)
        (A.slopeC.mono Ioc_subset_Icc_self) YD)⟩

lemma actual_master_real_equation {K c r:ℝ} {Y D:ℝ→ℂ}
    (A:RegularEF 3 K c (r:ℂ) Y D) {u:ℝ} (U:u∈Ioo 0 1):
    positiveEuclideanOp (V 3 K c) r (fun u=>(Y u).re) (fun u=>(D u).re)
      (fun u=>(actualRealMasterSecond K c r Y D u).re) u=0:=by
  obtain ⟨Z,P,Q,H⟩:=A.equation u U
  rw [Q.unique (actual_master_second_derivative A U)] at H
  have E:=congrArg Complex.re H
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im] at E
  exact E

lemma real_minus_load_positive {K u:ℝ} (K0:0<K) (U:u∈Icc 0 1):
    K≤V 3 K (rootM 3 K) u:=by
  have H:rootM 3 K≤0:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).1
  unfold V
  nlinarith [mul_nonpos_of_nonpos_of_nonneg H U.1,sq_nonneg u]

lemma actual_master_real_tip {K c r:ℝ} (r0:0<r) (K0:0≤K) (rt:rootEq 3 K c)
    {Y D:ℝ→ℂ} (A:RegularEF 3 K c (r:ℂ) Y D) (src:Y 0=1):
    2*r*(D 1).re+V 3 K c 1*(Y 1).re=0:=by
  have S:0≤(r:ℂ).re:=by simpa using r0.le
  have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
  obtain ⟨H,X,E,B,x0,HX,HE⟩:=axial_extremal_strong_dirichlet K0 rt S s0 1
  have e:=axial_arbitrary_regular_unique K0 rt S s0 A B (src.trans x0.symm)
  have U:(1:ℝ)∈Icc 0 1:=by norm_num
  have D1:=slope_eqOn A B e U
  have Y1:=e U
  have T:2*(r:ℂ)*D 1+(V 3 K c 1:ℂ)*Y 1=0:=by
    rw [D1,Y1,HX,HE]
    field_simp [s0]
    ring
  have R:=congrArg Complex.re T
  simpa [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im] using R

theorem actual_finiteK_minus_euclidean_matching {K:ℝ} (K0:0<K):
    ∃C:ℝ,0≤C∧
      ∀r:ℝ,0<r→∀Y D:ℝ→ℂ,RegularEF 3 K (rootM 3 K) (r:ℂ) Y D→Y 0=1→
        (∀u∈Icc (0:ℝ) 1,
          (sourceY (c:=rootM 3 K) (lm_pos K0).le u).re-C*r*opticalBarrier u≤(Y u).re∧
          (Y u).re≤(sourceY (c:=rootM 3 K) (lm_pos K0).le u).re+C*r*opticalBarrier u)∧
        (staticGreen (c:=rootM 3 K) (lm_pos K0).le).re-C*r≤(D 0).re ∧
        (D 0).re≤(staticGreen (c:=rootM 3 K) (lm_pos K0).le).re+C*r:=by
  let X:=sourceY (c:=rootM 3 K) (lm_pos K0).le
  let E:=sourceD (c:=rootM 3 K) (lm_pos K0).le
  obtain ⟨A,src,X1,E1⟩:=static_extremal_minus_strong K K0
  let Dabs:=fun u=>|(E u).re|
  have DC:ContinuousOn Dabs (Icc 0 1):=(Complex.continuous_re.comp_continuousOn A.slopeC).abs
  obtain ⟨u,U,M⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) DC
  let B:ℝ:=Dabs u
  have B0:0≤B:=abs_nonneg _
  have n:0<min (1:ℝ) K:=lt_min (by norm_num) K0
  let C:=8*B/min 1 K
  have C0:0≤C:=by dsimp [C];positivity
  refine ⟨C,C0,?_⟩
  intro r r0 Y D J hY
  have rt:rootEq 3 K (rootM 3 K):=(roots (by norm_num:0≤(3:ℝ)) K0.le).2
  have H:=positive_euclidean_matching r0 K0 B0 (fun u U=>real_minus_load_positive K0 U)
    (actual_master_real_jet J) (actual_master_real_jet A)
    (fun u U=>actual_master_real_equation J U) (fun u U=>actual_master_real_equation A U)
    (by rw [hY,src]) (actual_master_real_tip r0 K0.le rt J hY)
    (by rw [X1,Complex.zero_re]) (by rw [E1,Complex.zero_re]) (fun v V=>M V)
  exact H

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
