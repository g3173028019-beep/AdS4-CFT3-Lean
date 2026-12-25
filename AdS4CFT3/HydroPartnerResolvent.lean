import AdS4CFT3.HydroShearResponse
/-! # The second ingoing master field at zero frequency is regular and sourced
Both spectral roots use the same exact radial operator. A genuine sup-norm
bound at the second root guarantees holomorphy when both physical sources
are driven, not just along a single quasinormal-mode curve. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Double
open Hor.RN.JointGreen
def other(a:ℝ)(p:E):E:=(-c0 a-p.1,p.2)
def zeroO(a:ℝ):E:=other a 0
lemma sameK(a:ℝ)(p:E):K a (other a p).1=K a p.1:=by unfold K other;ring
lemma othermix(a:ℝ)(p:E):mix a (other a p).1= -p.1:=by unfold mix other;ring
lemma opA(a:ℝ)(p:E):AnalyticAt ℂ (other a) p:=(analyticAt_const.fun_sub analyticAt_fst).prod analyticAt_snd
lemma Vhalf(a:ℝ):DC.lift (V a 0) (1/2)=((-(3+a)/2:ℝ):ℂ):=by
 rw[vE (a:=a) (u:=1/2) (0:E) (by norm_num)];unfold K mix c0;push_cast;change (0:ℂ)*(3*(1+(a:ℂ))+0)/(4*(a:ℂ))-(3*(1+(a:ℂ))+0)*(1/2)+4*(a:ℂ)*(1/2)^2= -((3:ℂ)+(a:ℂ))/2;ring
lemma V0lower{a:ℝ}(h:0<a):(3+a)/2≤‖V a 0‖:=by
 have b:=DC.lift_bound (V a 0) (1/2);rw[Vhalf,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith: -(3+a)/2≤0)] at b;linarith
lemma vpartner(a:ℝ){u:ℝ}(hu:u∈Icc (0:ℝ) 1):DC.lift (V a (zeroO a)) u=4*(a:ℂ)*(u:ℂ)^2:=by
 rw[vE _ hu];unfold zeroO;rw[sameK,othermix];simp[K]
lemma V1upper{a:ℝ}(h:0<a):‖V a (zeroO a)‖≤4*a:=by
 apply (ContinuousMap.norm_le _ (by positivity)).mpr;intro u
 rw[←lift_id,vpartner a u.property]
 have eq:4*(a:ℂ)*((u:ℝ):ℂ)^2=((4*a*(u:ℝ)^2:ℝ):ℂ):=by push_cast;rfl
 rw[eq,Complex.norm_real,Real.norm_of_nonneg (by positivity)];have s:=pow_le_one₀ u.property.1 u.property.2 (n:=2)
 nlinarith[mul_nonneg h.le (sub_nonneg.mpr s)]
lemma opbound{a:ℝ}(ha:a<3)(p:E):‖B ha p‖≤(‖V a p‖/ComplexMode.slope a)/lam a:=by
 have mt:‖mult (V a p)‖≤‖V a p‖:=(mult _).opNorm_le_bound (norm_nonneg _) (fun Y=>norm_mul_le _ Y)
 have b1:‖(J0 ha).comp (mult (V a p))‖≤(1/ComplexMode.slope a)*‖V a p‖:=
   ((J0 ha).opNorm_comp_le _).trans (mul_le_mul (Jnorm ha (lamP ha)) mt (norm_nonneg _) (one_div_nonneg.mpr (ComplexMode.slope_pos ha).le))
 calc _≤((1/ComplexMode.slope a)*‖V a p‖)*(1/lam a):=(ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul b1 (Tnorm (lamP ha)) (norm_nonneg _) (mul_nonneg (one_div_nonneg.mpr (ComplexMode.slope_pos ha).le) (norm_nonneg _)))
      _=_:=by ring
private theorem neum{Z:Type*}[NormedAddCommGroup Z][NormedSpace ℂ Z][CompleteSpace Z]{x:Z→L[ℂ]Z}(h:‖x‖<1):IsUnit (1-x):=isUnit_one_sub_of_norm_lt_one (R:=Z→L[ℂ]Z) h
private theorem openOp{Z:Type*}[NormedAddCommGroup Z][NormedSpace ℂ Z][CompleteSpace Z]:IsOpen {i:Z→L[ℂ]Z|IsUnit i}:=Units.isOpen
private theorem invA{Z:Type*}[NormedAddCommGroup Z][NormedSpace ℂ Z][CompleteSpace Z]{o:Z→L[ℂ]Z}(h:IsUnit o):AnalyticAt ℂ Ring.inverse o:=by obtain ⟨u,e⟩:=h;rw[←e];exact analyticAt_inverse (𝕜:=ℂ) u
theorem complementary_unit{a:ℝ}(h:0<a)(ha:a<3):IsUnit (S ha (zeroO a)):=by
 have b:‖B ha (zeroO a)‖<1:=by
   apply (opbound ha _).trans_lt;rw[div_lt_one (lamP ha)];unfold lam
   exact (div_lt_div_iff_of_pos_right (ComplexMode.slope_pos ha)).mpr (by linarith[V0lower h,V1upper h])
 have e:S ha (zeroO a)=1-B ha (zeroO a):=by
   ext W u;change _+(2*(0:ℂ))*_=_;ring <;> rfl
 rw[e];exact neum b
theorem local_fields{a:ℝ}(ha:a<3){p:E}(unit:IsUnit (S ha p)):AnalyticAt ℂ (Y ha) p ∧ AnalyticAt ℂ (P ha) p:=by
 have ra:AnalyticAt ℂ (rhs ha) p:=((J0 ha).analyticAt _ |>.comp ((VA a).fun_mul analyticAt_const)).neg
 have pw:AnalyticAt ℂ (Pw ha) p:=appA ((invA unit).comp (SA ha)) ra
 have yw:AnalyticAt ℂ (Yw ha) p:=analyticAt_const.fun_sub (((T0 ha).analyticAt _).comp pw)
 exact ⟨analyticAt_const.fun_mul yw,analyticAt_const.fun_mul pw⟩
lemma local_unit{a:ℝ}(ha:a<3){p:E}(unit:IsUnit (S ha p)):∀ᶠq in 𝓝 p,IsUnit (S ha q):=
 (SA ha).continuousAt.preimage_mem_nhds ((show IsOpen {i:EndR|IsUnit i} from openOp (Z:=X)).mem_nhds unit)
lemma both{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),IsUnit (S ha p) ∧ IsUnit (S ha (other a p)):=by
 have otherUnit:=local_unit ha (complementary_unit h ha)
 exact (good ha).and ((opA a 0).continuousAt.tendsto.eventually otherUnit)
def Jsrc{a:ℝ}(ha:a<3)(p:E):=derivUV ha p-p.2*src ha p
lemma sourceA{a:ℝ}(ha:a<3){p:E}(unit:IsUnit (S ha p)):AnalyticAt ℂ (src ha) p:=
 ((ContinuousMap.evalCLM ℂ (DC.clip 0):X→L[ℂ]ℂ).analyticAt _).comp (local_fields ha unit).1
lemma normalA{a:ℝ}(ha:a<3){p:E}(unit:IsUnit (S ha p)):AnalyticAt ℂ (Jsrc ha) p:=
 (((ContinuousMap.evalCLM ℂ (DC.clip 0):X→L[ℂ]ℂ).analyticAt _).comp (local_fields ha unit).2).fun_sub (analyticAt_snd.fun_mul (sourceA ha unit))
lemma normalUV{a:ℝ}(ha:a<3){p:E}(unit:IsUnit (S ha p)):HasDerivAt (Axial.phi ha p) (Jsrc ha p) 0:=by
 apply (Axial.wave ha unit (u:=0) (by norm_num)).1.congr_deriv
 have ef:=flux_eq ha unit (u:=0) (by norm_num);simp only[f0,Complex.ofReal_one,one_mul] at ef
 have fy:=fld_eq ha p (u:=0) (by norm_num)
 simp[Axial.piF,Hor.RN.Sch.E,DC.depth,ef.symm,←fy,Jsrc,src,derivUV]
end AdS4CFT3.Planar.Hydro.Double
