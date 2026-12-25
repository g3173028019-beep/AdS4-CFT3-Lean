import AdS4CFT3.ThermalQuotientAreaConstraints

/-! Exact fixed-temperature elimination of the horizon radius for a
prescribed scale-coordinate scalar profile. This is an Einstein-constrained
canonical metric, not a presupposed full nonlinear scalar saddle. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qLocalTail_endpoint {f:ℝ→ℝ}(F:ContinuousOn f (Ioc 0 1)):
    Tendsto (fun u:ℝ=>(∫x in u..1,f x)/(1-u)) (𝓝[<](1:ℝ)) (𝓝 (f 1)):=by
  let d:=fun x=>f (qSlabClamp (1/2) x)
  have C:Continuous d:=F.comp_continuous (qSlabClamp_cont _) (qSlabClamp_mem (by constructor <;> norm_num))
  have E:qTailAvg d 1=f 1:=by rw[qTailAvg_one C.continuousOn];unfold d;rw[qSlabClamp_eq (by constructor <;> norm_num)]
  rw[←E];apply ((qTailAvg_cont C.continuousOn).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards[Ioo_mem_nhdsLT (show (1/2:ℝ)<1 by norm_num)] with u U
  apply (eq_div_iff (sub_ne_zero.mpr U.2.ne')).mpr;rw[mul_comm,qTailAvg_eq,qTail]
  apply intervalIntegral.integral_congr;intro x X;rw[uIcc_of_le U.2.le] at X
  unfold qLoad d;rw[qClamp_eq ⟨by linarith[X.1,U.1],X.2⟩,qSlabClamp_eq ⟨U.1.le.trans X.1,X.2⟩]
def qAreaTemperature (g γ R:ℝ)(v:ℝ→ℝ):ℝ:=Real.exp (-(qSolvedLapse γ v 1))*((3-2*γ*qPotential g (v 1))*R-1/R)
def qConeReading (g γ R:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=Real.exp (-(qSolvedLapse γ v u))*qBlack (R/sqrt u) (qVacMass R+R^3*qAreaMass g γ (qShapeShift R) v u)/(R/sqrt u-R)
theorem actual_areal_temperature (g γ:ℝ){R:ℝ}(A:0<R){v:ℝ→ℝ}(V:QGravitySeed v):
    Tendsto (qConeReading g γ R v) (𝓝[<](1:ℝ)) (𝓝 (qAreaTemperature g γ R v)):=by
  have C:=qLocalTail_endpoint (qAreaDensity_cont g γ (qShapeShift R) V)
  have J:Tendsto (fun u:ℝ=>R*u*(1+sqrt u)) (𝓝[<]1) (𝓝 (2*R)):=by
    have K:Continuous (fun u:ℝ=>R*u*(1+sqrt u)):=by fun_prop
    convert (K.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1)) using 1 <;> norm_num <;> ring
  have S:qAreaDensity g γ (qShapeShift R) v 1*(2*R)=qAreaTemperature g γ R v:=by
    unfold qAreaDensity qAreaTemperature qShapeShift;norm_num;field_simp[A.ne'] <;> ring
  rw[←S];apply (C.mul J).congr'
  filter_upwards[Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
  have H:=Real.sqrt_pos.mpr U.1;have Sq:=Real.sq_sqrt U.1.le
  have B:R/sqrt u-R≠0:=by
    intro E;have K: 1=sqrt u:=by apply mul_left_cancel₀ A.ne';nlinarith [(div_eq_iff H.ne').mp (sub_eq_zero.mp E)]
    nlinarith [Sq,U.2]
  unfold qConeReading;rw[qAreaBlack_metric g γ A U.1,Real.exp_neg]
  change qAreaTail g γ (qShapeShift R) v u/(1-u)*(R*u*(1+sqrt u))=_
  have K:1-sqrt u≠0:=by intro e;nlinarith [sub_eq_zero.mp e,Sq,U.2]
  field_simp[B,A.ne',H.ne',Real.exp_ne_zero _,sub_ne_zero.mpr U.2.ne'];ring_nf;rw[Sq];field_simp[K] <;> ring_nf <;> rw[Sq] <;> ring
def qHorizonRoot (c b:ℝ):ℝ:=(b+sqrt (b^2+4*c))/(2*c)
lemma qHorizonRoot_pos {c b:ℝ}(C:0<c):0<qHorizonRoot c b:=by
  unfold qHorizonRoot;apply div_pos _ (by positivity)
  have S:=Real.sq_sqrt (show 0≤b^2+4*c by positivity);have P:=Real.sqrt_nonneg (b^2+4*c)
  by_contra! N;nlinarith [mul_nonneg_of_nonpos_of_nonpos N (show b-sqrt (b^2+4*c)≤0 by linarith)]
lemma qHorizonRoot_law {c b:ℝ}(C:0<c):c*qHorizonRoot c b-1/qHorizonRoot c b=b:=by
  let r:=qHorizonRoot c b
  have P:r≠0:=(qHorizonRoot_pos C).ne'
  have A:2*c*r-b=sqrt (b^2+4*c):=by unfold r qHorizonRoot;field_simp[C.ne'] <;> ring
  have E:(2*c*r-b)^2=b^2+4*c:=by rw[A,Real.sq_sqrt (show 0≤b^2+4*c by positivity)]
  have Z:(4*c)*(c*r^2-b*r-1)=0:=by nlinarith[E]
  have K: c*r^2-b*r-1=0:=(mul_eq_zero.mp Z).resolve_left (by positivity)
  change c*r-1/r=b;field_simp[P];nlinarith[K]
lemma qHorizonRoot_unique {c b R:ℝ}(C:0<c)(P:0<R)(E:c*R-1/R=b):R=qHorizonRoot c b:=by
  have Q:=qHorizonRoot_pos (b:=b) C;have L:=qHorizonRoot_law (b:=b) C
  have A: (R-qHorizonRoot c b)*(c*R*qHorizonRoot c b+1)=0:=by
    field_simp[P.ne'] at E;field_simp[Q.ne'] at L;linear_combination (qHorizonRoot c b)*E-R*L
  exact sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_right (by positivity))
def qIsothermalRadius (g γ τ:ℝ)(v:ℝ→ℝ):ℝ:=qHorizonRoot (3-2*γ*qPotential g (v 1)) (τ*Real.exp (qSolvedLapse γ v 1))
theorem exact_fixed_temperature_radius (g γ τ:ℝ){v:ℝ→ℝ}(V:QGravitySeed v)(C:0<3-2*γ*qPotential g (v 1)):
    let R:=qIsothermalRadius g γ τ v
    0<R ∧ Tendsto (qConeReading g γ R v) (𝓝[<](1:ℝ)) (𝓝 τ) ∧
      ∀R':ℝ,0<R'→qAreaTemperature g γ R' v=τ→R'=R:=by
  dsimp only;have A:0<qIsothermalRadius g γ τ v:=qHorizonRoot_pos C
  have E:qAreaTemperature g γ (qIsothermalRadius g γ τ v) v=τ:=by
    unfold qAreaTemperature qIsothermalRadius;rw[qHorizonRoot_law C,Real.exp_neg];field_simp[Real.exp_ne_zero _]
  have H:=actual_areal_temperature g γ A V;rw[E] at H;refine ⟨A,H,?_⟩
  intro R P F;apply qHorizonRoot_unique C P
  calc _=Real.exp (qSolvedLapse γ v 1)*qAreaTemperature g γ R v:=by unfold qAreaTemperature;rw[Real.exp_neg];field_simp[Real.exp_ne_zero _]
       _=_:=by rw[F];ring
#print axioms actual_areal_temperature
#print axioms exact_fixed_temperature_radius
end
end AdS4CFT3.Scalar.Thermal
