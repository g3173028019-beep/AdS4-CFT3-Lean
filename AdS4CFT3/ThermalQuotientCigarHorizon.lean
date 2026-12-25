import AdS4CFT3.ThermalQuotientCigar

/-! Global exterior regularity of the matched family, and actual conical
slope of its exactly constrained metric by a one-sided endpoint limit. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

theorem small_seed_no_extra_horizon (g γ:ℝ)(G:0≤γ):∀ᶠ a:ℝ in 𝓝 0,∀u∈Ioo (0:ℝ) 1,
    0<qBlack (1/sqrt u) (qSolvedMass g γ (qTaylorScalar g γ a) u):=by
  obtain ⟨M,H⟩:=isCompact_Icc.exists_bound_of_continuousOn qSeed_static.trace
  obtain ⟨N,J⟩:=isCompact_Icc.exists_bound_of_continuousOn (qCorrection_seed (qEffective_cont g γ)).trace
  let K:=|M|+|N|
  have A:∀ᶠ a:ℝ in 𝓝 0,|a|<1:=by
    exact (continuous_abs.continuousAt (x:=(0:ℝ))).eventually_lt continuousAt_const (by norm_num)
  have B:∀ᶠ a:ℝ in 𝓝 0,2*|g| *(|a| *K)^2<9:=by
    have Z:Continuous (fun a:ℝ=>2*|g| *(|a| *K)^2):=by fun_prop
    exact (Z.continuousAt (x:=(0:ℝ))).eventually_lt continuousAt_const (by norm_num)
  filter_upwards[A,B] with a A B u U
  apply no_extra_euclidean_horizon g γ G (qTaylor_seed g γ a) _ U
  intro x X
  have C:|a|^3≤|a|:=by calc
    |a|^3=|a|^2*|a|:=by ring
    _≤1^2*|a|:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) A.le 2) (abs_nonneg _)
    _=|a|:=by ring
  have V:|qTaylorScalar g γ a x|≤|a| *K:=by
    calc |qTaylorScalar g γ a x|≤ |a*qStatic x|+|a^3*qThird g γ x|:=abs_add_le _ _
         _≤|a| *|M|+|a| *|N|:=by
           simp only[abs_mul,abs_pow]
           exact add_le_add (mul_le_mul_of_nonneg_left ((H x X).trans (le_abs_self _)) (abs_nonneg _)) (mul_le_mul C ((J x X).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _))
         _=|a| *K:=by unfold K;ring
  have T:(qTaylorScalar g γ a x)^2≤(|a| *K)^2:=by simpa only[sq_abs] using pow_le_pow_left₀ (abs_nonneg _) V 2
  have S:2*g*(qTaylorScalar g γ a x)^2≤9:=by
    calc _≤2*|g| *(qTaylorScalar g γ a x)^2:=mul_le_mul_of_nonneg_right (by linarith[le_abs_self g]) (sq_nonneg _)
         _≤2*|g| *(|a| *K)^2:=mul_le_mul_of_nonneg_left T (by positivity)
         _≤9:=B.le
  unfold qPotential;have R:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (qTaylorScalar g γ a x)) (show (g/4)*(qTaylorScalar g γ a x)^2-9/8≤0 by linarith)
  nlinarith

theorem cigar_density_endpoint (g γ:ℝ){v:ℝ→ℝ}(V:QGravitySeed v):
    Tendsto (fun u=>qCigar g γ v u/(1-u)) (𝓝[<](1:ℝ)) (𝓝 (qCigarDensity g γ v 1)):=by
  let d:=fun x=>qCigarDensity g γ v (qSlabClamp (1/2) x)
  have C:Continuous d:=(qCigarDensity_cont g γ V).comp_continuous (qSlabClamp_cont _) (qSlabClamp_mem (by constructor <;> norm_num))
  have L:Tendsto (qTailAvg d) (𝓝[<](1:ℝ)) (𝓝 (qCigarDensity g γ v 1)):=by
    have Z:qTailAvg d 1=qCigarDensity g γ v 1:=by rw[qTailAvg_one C.continuousOn];unfold d;rw[qSlabClamp_eq (by constructor <;> norm_num)]
    rw[←Z];exact (qTailAvg_cont C.continuousOn).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply L.congr'
  filter_upwards[Ioo_mem_nhdsLT (show (1/2:ℝ)<1 by norm_num)] with u U
  have A:qTail d u=qCigar g γ v u:=by
    rw[exact_cigar_integral g γ V ⟨lt_trans (by norm_num) U.1,U.2.le⟩,qTail]
    apply intervalIntegral.integral_congr;intro x X;rw[uIcc_of_le U.2.le] at X
    unfold qLoad d;rw[qClamp_eq ⟨by linarith [X.1,U.1],X.2⟩,qSlabClamp_eq ⟨U.1.le.trans X.1,X.2⟩]
  apply (eq_div_iff (sub_ne_zero.mpr U.2.ne')).mpr
  rw[mul_comm,qTailAvg_eq,A]

/-- Four times pi times the smooth Euclidean temperature read from the true
near-horizon lapse times blackening factor, normalized in areal radius. -/
def qConicalTemperature (g γ:ℝ)(v:ℝ→ℝ):ℝ:=2*Real.exp (-(qSolvedLapse γ v 1))*(1-γ*qPotential g (v 1))
theorem conical_temperature_of_constraint_metric (g γ:ℝ){v:ℝ→ℝ}(V:QGravitySeed v):
    Tendsto (fun u:ℝ=>Real.exp (-(qSolvedLapse γ v u))*qBlack (1/sqrt u) (qSolvedMass g γ v u)/(1/sqrt u-1))
      (𝓝[<](1:ℝ)) (𝓝 (qConicalTemperature g γ v)):=by
  have K:Continuous (fun u:ℝ=>u*(1+sqrt u)):=by fun_prop
  have T: Tendsto (fun u:ℝ=>u*(1+sqrt u)) (𝓝[<]1) (𝓝 2):=by
    convert (K.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1)) using 1 <;> norm_num
  have B:qCigarDensity g γ v 1*2=qConicalTemperature g γ v:=by unfold qCigarDensity qConicalTemperature;norm_num;ring
  rw[←B];apply ((cigar_density_endpoint g γ V).mul T).congr'
  filter_upwards[Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
  have H:=Real.sqrt_pos.mpr U.1;have S:=Real.sq_sqrt U.1.le
  have Vv:sqrt u<1:=by nlinarith [U.2]
  have N:1/sqrt u-1≠0:=by intro E;have :=(div_eq_iff H.ne').mp (sub_eq_zero.mp E);linarith
  rw[qCigar_metric U.1];change _*_=_;field_simp[H.ne',N,sub_ne_zero.mpr U.2.ne']
  ring_nf;rw[S];ring
#print axioms small_seed_no_extra_horizon
#print axioms conical_temperature_of_constraint_metric
end
end AdS4CFT3.Scalar.Thermal
