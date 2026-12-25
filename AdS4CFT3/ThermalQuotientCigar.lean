import AdS4CFT3.ThermalQuotientExactCoupled

/-! A useful constraint combination checks the entire constrained exterior
for extra horizons, without assuming a small-mass expansion is uniformly
valid near the BF boundary. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qPotential (g x:ℝ):ℝ:= -(9/8)*x^2+g/4*x^4
def qCigarA (u:ℝ):ℝ:=(1-u)*u^(-(3/2):ℝ)
def qCigar (g γ:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=Real.exp (-(qSolvedLapse γ v u))*qCigarA u-2*γ*qSeedTail g γ v u
def qCigarDensity (g γ:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=
  Real.exp (-(qSolvedLapse γ v u))*u^(-(5/2):ℝ)*((3-u)/2-γ*qPotential g (v u))
lemma qCigarA_jet {u:ℝ}(U:0<u):HasDerivAt qCigarA (-((3-u)/2)*u^(-(5/2):ℝ)) u:=by
  apply (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).fun_mul (Real.hasDerivAt_rpow_const (x:=u) (p:=(-(3/2):ℝ)) (Or.inl U.ne'))).congr_deriv
  rw[show (-(3/2):ℝ)-1= -(5/2) by norm_num,show u^(-(3/2):ℝ)=u^(-(5/2):ℝ)*u by rw[←Real.rpow_add_one U.ne'];norm_num];dsimp;ring
lemma qCigarA_flux {u:ℝ}(U:0<u):u*qCigarA u=qP u:=by
  unfold qCigarA qP;rw[show u^(-(1/2):ℝ)=u^(-(3/2):ℝ)*u by rw[←Real.rpow_add_one U.ne'];norm_num];ring
lemma qCigar_metric {u:ℝ}(U:0<u)(g γ:ℝ)(v:ℝ→ℝ):
    qCigar g γ v u=Real.exp (-(qSolvedLapse γ v u))*(1/sqrt u)*qBlack (1/sqrt u) (qSolvedMass g γ v u):=by
  have H:0<sqrt u:=Real.sqrt_pos.mpr U
  have A:qCigarA u=(1-u)/(u*sqrt u):=by rw[qCigarA,Real.rpow_neg U.le,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add U,Real.rpow_one,←Real.sqrt_eq_rpow];ring
  rw[qCigar,A,qBlack,one_div_pow,Real.sq_sqrt U.le,qSolvedMass,Real.exp_neg];field_simp[Real.exp_ne_zero _,U.ne',H.ne'] <;> ring
lemma qCigar_zero (g γ:ℝ)(v:ℝ→ℝ):qCigar g γ v 1=0:=by simp[qCigar,qCigarA,qSeedTail]
lemma qCigar_jet (g γ:ℝ){v:ℝ→ℝ}(V:QGravitySeed v){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (qCigar g γ v) (-qCigarDensity g γ v u) u:=by
  apply (((qSolvedLapse_jet V γ U).neg.exp.fun_mul (qCigarA_jet U.1)).sub ((qSeedTail_jet V g γ U).const_mul (2*γ))).congr_deriv
  simp only[Pi.neg_apply];unfold qSeedWeight qSeedLoad qCigarDensity qSeedNorm qPotential
  linear_combination (-2*γ*Real.exp (-(qSolvedLapse γ v u))*(deriv v u)^2)*(qCigarA_flux U.1)
lemma qCigarDensity_cont (g γ:ℝ){v:ℝ→ℝ}(V:QGravitySeed v):ContinuousOn (qCigarDensity g γ v) (Ioc 0 1):=by
  have E:=Real.continuous_exp.comp_continuousOn ((qSolvedLapse_cont V γ).mono Ioc_subset_Icc_self).neg
  have R:ContinuousOn (fun u:ℝ=>u^(-(5/2):ℝ)) (Ioc 0 1):=fun x X=>(Real.continuousAt_rpow_const _ _ (Or.inl X.1.ne')).continuousWithinAt
  have Q:=V.trace.mono Ioc_subset_Icc_self
  exact (E.mul R).mul (((continuousOn_const.sub continuousOn_id).div_const _).sub (continuousOn_const.mul ((continuousOn_const.mul (Q.pow 2)).add (continuousOn_const.mul (Q.pow 4)))))
lemma qSeedTail_slab_cont (g γ:ℝ){v:ℝ→ℝ}(V:QGravitySeed v){u:ℝ}(U:u∈Ioc (0:ℝ) 1):ContinuousOn (qSeedTail g γ v) (Icc u 1):=by
  let f:=fun x=>qSeedWeight g γ v (qSlabClamp u x)
  have C:Continuous f:=(qSeedWeight_cont V g γ).comp_continuous (qSlabClamp_cont u) (qSlabClamp_mem U)
  have D:Continuous (fun x=>∫t in x..1,f t):=continuous_iff_continuousAt.mpr fun x=>(intervalIntegral.integral_hasDerivAt_left (C.intervalIntegrable x 1) C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).continuousAt
  apply D.continuousOn.congr;intro x X;unfold qSeedTail;apply intervalIntegral.integral_congr;intro y Y;rw[uIcc_of_le X.2] at Y
  unfold f;rw[qSlabClamp_eq (show y∈Icc u 1 from ⟨X.1.trans Y.1,Y.2⟩)]
theorem exact_cigar_integral (g γ:ℝ){v:ℝ→ℝ}(V:QGravitySeed v){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    qCigar g γ v u=∫x in u..1,qCigarDensity g γ v x:=by
  have M:Icc u 1⊆Ioc (0:ℝ) 1:=fun _ X=>⟨U.1.trans_le X.1,X.2⟩
  have C:ContinuousOn (qCigar g γ v) (Icc u 1):=by
    have A:ContinuousOn qCigarA (Icc u 1):=fun x X=>(qCigarA_jet (M X).1).continuousAt.continuousWithinAt
    exact ((Real.continuous_exp.comp_continuousOn ((qSolvedLapse_cont V γ).mono (M.trans Ioc_subset_Icc_self)).neg).mul A).sub (continuousOn_const.mul (qSeedTail_slab_cont g γ V U))
  have I:IntervalIntegrable (qCigarDensity g γ v) volume u 1:=((qCigarDensity_cont g γ V).mono M).intervalIntegrable_of_Icc U.2
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le U.2 C (fun x X=>qCigar_jet g γ V ⟨U.1.trans X.1,X.2⟩) I.neg
  rw[intervalIntegral.integral_neg,qCigar_zero] at F;linarith
theorem no_extra_euclidean_horizon (g γ:ℝ)(G:0≤γ){v:ℝ→ℝ}(V:QGravitySeed v)(P:∀x∈Icc (0:ℝ) 1,qPotential g (v x)≤0){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    0<qBlack (1/sqrt u) (qSolvedMass g γ v u):=by
  have M:Icc u 1⊆Ioc (0:ℝ) 1:=fun _ X=>⟨U.1.trans_le X.1,X.2⟩
  have C:ContinuousOn (qCigarDensity g γ v) (Icc u 1):=(qCigarDensity_cont g γ V).mono M
  have D(x:ℝ)(X:x∈Icc u 1):0<qCigarDensity g γ v x:=by
    have S:=mul_nonpos_of_nonneg_of_nonpos G (P x ((M.trans Ioc_subset_Icc_self) X))
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (M X).1 _)) (by linarith [X.2])
  have I:0<∫x in u..1,qCigarDensity g γ v x:=by
    rw[intervalIntegral.integral_of_le U.2.le,integral_Ioc_eq_integral_Ioo]
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_mem (μ:=volume) measurableSet_Ioo |>.mono fun x X=>(D x (Ioo_subset_Icc_self X)).le) (C.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mpr
    apply lt_of_lt_of_le (show 0<volume (Ioo u 1) by simpa only[Real.volume_Ioo,ENNReal.ofReal_pos] using sub_pos.mpr U.2) (measure_mono ?_)
    exact fun x X=>⟨(D x (Ioo_subset_Icc_self X)).ne',X⟩
  rw[←exact_cigar_integral g γ V ⟨U.1,U.2.le⟩,qCigar_metric U.1] at I
  exact pos_of_mul_pos_right I (mul_nonneg (Real.exp_pos _).le (by positivity))
#print axioms exact_cigar_integral
#print axioms no_extra_euclidean_horizon
end
end AdS4CFT3.Scalar.Thermal
