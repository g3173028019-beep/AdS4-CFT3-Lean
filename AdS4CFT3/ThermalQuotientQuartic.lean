import AdS4CFT3.ThermalQuotientThreshold
import AdS4CFT3.ThermalCFTHarmonic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Positive real BF zero mode in the angularly homogeneous sector. The
genuine quartic bulk overlap is finite despite boundary logarithms: after
its exact volume Jacobian the density tends to zero at the UV endpoint.
No claim that the static bulk mode itself is L² in the horizon KG norm. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

lemma quotient_constant_angular (x y:ℝ):halfPlaneLaplace (fun _ _=>1) x y=0:=by simp [halfPlaneLaplace]
lemma quotient_constant_norm {X:Type*}[MeasurableSpace X](μ:Measure X)[IsFiniteMeasure μ]:
   (MemLp (fun _:X=>(1:ℂ)) 2 μ) ∧ (∫_x:X,‖(1:ℂ)‖^2∂μ)=μ.real univ:=by
  exact ⟨memLp_const _,by simp⟩
def qRed (u:ℝ):ℝ:=(eulerMode (1/4) (3/4) 0 u).re/2
def qStatic (u:ℝ):ℝ:=u^(3/4:ℝ)*qRed u
def qQuarticDensity (u:ℝ):ℝ:=(u^(1/8:ℝ)*qRed u)^4/2
def qQuarticOverlap:ℝ:=∫u in Ioo (0:ℝ) 1,qQuarticDensity u
lemma qTest_eq (u y:ℝ)(U:0<u)(Y:0<y):
    thermalJet (1/4) (3/4) 0 0 u y=((y^(-(3/4):ℝ)*(1+y)^(-(3/4):ℝ)*(y+u)^(-(1/4):ℝ):ℝ):ℂ):=by
  unfold thermalJet
  rw[show (1/4:ℂ)+((0:ℝ):ℂ)-1=((-(3/4):ℝ):ℂ) by norm_num,show -((3/4:ℂ)+((0:ℝ):ℂ))=((-(3/4):ℝ):ℂ) by norm_num,show -((1/4:ℂ)+((0:ℕ):ℂ))=((-(1/4):ℝ):ℂ) by norm_num,posPower_real _ Y,posPower_real _ (by linarith),posPower_real _ (by linarith)];push_cast;rfl
lemma qRed_positive {u:ℝ}(U:0<u):0<qRed u:=by
  have J:=bfJet_int (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U 0
  have G(y:ℝ)(Y:0<y):0<(thermalJet (1/4) (3/4) 0 0 u y).re:=by rw[qTest_eq u y U Y,Complex.ofReal_re];positivity
  unfold qRed eulerMode moment;apply div_pos _ (by norm_num)
  rw[←show (∫y in Ioi (0:ℝ),(thermalJet (1/4) (3/4) 0 0 u y).re)=(∫y in Ioi (0:ℝ),thermalJet (1/4) (3/4) 0 0 u y).re from integral_re J]
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))) |>.mono fun y Y=>(G y Y).le) J.re).mpr
  apply lt_of_lt_of_le (show 0<volume (Ioo (0:ℝ) 1) by simp [Real.volume_Ioo]) (measure_mono ?_);exact fun y Y=>⟨(G y Y.1).ne',Y.1⟩
lemma qEuler_real {u:ℝ}(U:0<u):eulerMode (1/4) (3/4) 0 u=((2*qRed u:ℝ):ℂ):=by
  have J:=bfJet_int (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U 0
  have Z:(eulerMode (1/4) (3/4) 0 u).im=0:=by
    unfold eulerMode moment;rw[← show (∫y in Ioi (0:ℝ),(thermalJet (1/4) (3/4) 0 0 u y).im)=(∫y in Ioi (0:ℝ),thermalJet (1/4) (3/4) 0 0 u y).im from integral_im J];apply integral_eq_zero_of_ae
    filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y Y;rw[qTest_eq u y U Y,Complex.ofReal_im];rfl
  apply Complex.ext
  · rw[Complex.ofReal_re,qRed];ring
  · rw[Complex.ofReal_im,Z]
lemma qStatic_actual {u:ℝ}(U:0<u):quotientBF (1/2) 0 u=2*(qStatic u:ℂ):=by
  have P:radialWeight (horizonExp 0) (betaMinus 0) u=((u^(3/4:ℝ):ℝ):ℂ):=by
    unfold radialWeight horizonExp;rw[show -I*(0:ℂ)/2=0 by ring];simp only[posPower,zero_mul,Complex.exp_zero,one_mul]
    change posPower ((betaMinus 0:ℝ):ℂ) u=_;rw[posPower_real _ U];norm_num [betaMinus]
  unfold quotientBF;rw[P,show quotientA (1/2) 0=1/4 by norm_num [quotientA,horizonExp],show quotientB (1/2) 0=3/4 by norm_num [quotientB,horizonExp],qEuler_real U,qStatic];push_cast;ring
lemma qRed_cont {u:ℝ}(U:0<u):ContinuousAt qRed u:=by
  have E:=(bfEuler_jets (a:=1/4) (b:=3/4) (by norm_num) (by norm_num) U).1.continuousAt
  exact (Complex.continuous_re.continuousAt.comp E).div_const 2
lemma qRed_trace:Tendsto (fun u:ℝ=>qRed u+Real.log u/2) (𝓝[>]0) (𝓝 (3*Real.log 2)):=by
  have J:=quotient_source_trace (σ:=1/2) (μ:=1) (w:=0) (by constructor <;> norm_num) (by norm_num) one_pos
  have E:quotientScheme (1/2) 0 1=((3*Real.log 2:ℝ):ℂ):=by simpa [homogeneousScheme] using homogeneous_static 1
  rw[E] at J;have T:=Complex.continuous_re.continuousAt.tendsto.comp J
  apply (show Tendsto (fun u:ℝ=>(quotientBF (1/2) 0 u/(2*posPower ((betaMinus 0:ℝ):ℂ) u)+(Real.log (1*Real.sqrt u):ℂ)).re) (𝓝[>]0) (𝓝 (3*Real.log 2)) from T).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;have X:0<u:=U
  rw[qStatic_actual X,posPower_real _ X,one_mul,Real.log_sqrt X.le,qStatic]
  have A:betaMinus 0=3/4:=by norm_num [betaMinus]
  rw[A,show (2:ℂ)*((u^(3/4:ℝ)*qRed u:ℝ):ℂ)/(2*((u^(3/4:ℝ):ℝ):ℂ))=(qRed u:ℂ) by push_cast;field_simp[Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos X (3/4:ℝ)).ne']];simp
lemma qScaled_zero:Tendsto (fun u:ℝ=>u^(1/8:ℝ)*qRed u) (𝓝[>]0) (𝓝 0):=by
  have P:Tendsto (fun u:ℝ=>u^(1/8:ℝ)) (𝓝[>]0) (𝓝 0):=by simpa using ((Real.continuousAt_rpow_const 0 (1/8) (Or.inr (by norm_num))).continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  have L:=((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num:0<(1/8:ℝ))).div_const 2)
  apply (show Tendsto (fun u:ℝ=>u^(1/8:ℝ)*(qRed u+Real.log u/2)-Real.log u*u^(1/8:ℝ)/2) (𝓝[>]0) (𝓝 0) by simpa [Pi.sub_def,Pi.mul_def] using (P.mul qRed_trace).sub L).congr'
  exact Eventually.of_forall fun u=>by dsimp;ring
lemma qQuartic_weight {u:ℝ}(U:0<u):qQuarticDensity u=(1/2:ℝ)*u^(-(5/2):ℝ)*qStatic u^4:=by
  unfold qQuarticDensity qStatic;rw[mul_pow,mul_pow,←Real.rpow_mul_natCast U.le,←Real.rpow_mul_natCast U.le]
  rw[show (1/2:ℝ)*u^(-(5/2):ℝ)*(u^((3/4:ℝ)*(4:ℕ))*qRed u^4)=(1/2:ℝ)*(u^(-(5/2):ℝ)*u^((3/4:ℝ)*(4:ℕ)))*qRed u^4 by ring,←Real.rpow_add U];norm_num;ring
lemma qQuartic_cont:ContinuousOn qQuarticDensity (Icc 0 1):=by
  intro u U;rcases U.1.eq_or_lt with E|V
  · subst u;have T:=((qScaled_zero.pow 4).div_const 2)
    have Z:ContinuousWithinAt qQuarticDensity (Ioi 0) 0:=by rw[ContinuousWithinAt,show qQuarticDensity 0=0 by norm_num [qQuarticDensity]];unfold qQuarticDensity;simpa using T
    exact (continuousWithinAt_Ioi_iff_Ici.mp Z).mono Icc_subset_Ici_self
  · exact (((Real.continuousAt_rpow_const u (1/8) (Or.inl V.ne')).mul (qRed_cont V)).pow 4 |>.div_const 2).continuousWithinAt
theorem qQuartic_integrable:IntegrableOn qQuarticDensity (Ioo 0 1):=qQuartic_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
theorem qQuartic_positive:0<qQuarticOverlap:=by
  have G(u:ℝ)(U:u∈Ioo (0:ℝ) 1):0<qQuarticDensity u:=by unfold qQuarticDensity;positivity [qRed_positive U.1,Real.rpow_pos_of_pos U.1 (1/8:ℝ)]
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_mem (μ:=volume) measurableSet_Ioo |>.mono fun u U=>(G u U).le) qQuartic_integrable).mpr
  apply lt_of_lt_of_le (show 0<volume (Ioo (0:ℝ) 1) by simp [Real.volume_Ioo]) (measure_mono ?_);exact fun u U=>⟨(G u U).ne',U⟩
#print axioms qStatic_actual
#print axioms qQuartic_positive
end
end AdS4CFT3.Scalar.Thermal
