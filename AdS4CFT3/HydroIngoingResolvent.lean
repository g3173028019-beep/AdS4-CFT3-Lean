import AdS4CFT3.HydroRadialOperators
import AdS4CFT3.HorizonRNPerturbation
/-! # A genuine holomorphic ingoing charged-shear bulk solution through ω=0
The momentum and master mixing eigenvalue parametrize the exact spectral
cover together; its hydrodynamic sheet has nonzero central eigenvalue.
The full mix([0,1]) radial derivative, not a formal series, is solved for. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro
open Hor.RN.JointGreen
abbrev E:=ℂ × ℂ
def c0(a:ℝ):ℂ:=3*(1+(a:ℂ))
def K(a:ℝ)(t:ℂ):=t*(c0 a+t)/(4*(a:ℂ))
def mix(a:ℝ)(t:ℂ):=c0 a+t
theorem spectral{a:ℝ}(ha:0<a)(t:ℂ):(mix a t)^2=c0 a*mix a t+4*(a:ℂ)*K a t:=by
 unfold mix K;field_simp[Complex.ofReal_ne_zero.mpr ha.ne'] <;> ring
def V(a:ℝ)(p:E):X:=K a p.1 • (1:X)-mix a p.1 • Hor.RN.Mode.U+(4*(a:ℂ)) • Hor.RN.Mode.U^2
lemma KA(a:ℝ){p:E}:AnalyticAt ℂ (fun q:E=>K a q.1) p:=by
 unfold K;rw[show (fun q:E=>q.1*(c0 a+q.1)/(4*(a:ℂ)))=fun q:E=>(q.1*(c0 a+q.1))*(4*(a:ℂ))⁻¹ by funext q;ring]
 exact (analyticAt_fst.fun_mul (analyticAt_const.fun_add analyticAt_fst)).fun_mul analyticAt_const
lemma VA(a:ℝ){p:E}:AnalyticAt ℂ (V a) p:=
 (((KA a).fun_smul analyticAt_const).fun_sub ((analyticAt_const.fun_add analyticAt_fst).fun_smul analyticAt_const)).fun_add analyticAt_const
def lam(a:ℝ):=4*(1+‖V a 0‖)/ComplexMode.slope a
lemma lamP{a:ℝ}(ha:a<3):0<lam a:=by unfold lam;exact div_pos (by positivity) (ComplexMode.slope_pos ha)
def ew(l:ℝ):X:=⟨fun u=>(Real.exp (l*(u:ℝ)):ℝ),Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))⟩
def J0{a:ℝ}(ha:a<3):EndR:=J ha (lamP ha)
def T0{a:ℝ}(ha:a<3):EndR:=T (lamP ha)
def B{a:ℝ}(ha:a<3)(p:E):EndR:=((J0 ha).comp (mult (V a p))).comp (T0 ha)
def S{a:ℝ}(ha:a<3)(p:E):EndR:=1-B ha p+(2*p.2) • J0 ha
def rhs{a:ℝ}(ha:a<3)(p:E):X:= -(J0 ha (V a p*ew (lam a)))
def Pw{a:ℝ}(ha:a<3)(p:E):X:=(Ring.inverse (S ha p)) (rhs ha p)
def Yw{a:ℝ}(ha:a<3)(p:E):X:=ew (lam a)-T0 ha (Pw ha p)
def P{a:ℝ}(ha:a<3)(p:E):X:=ew (-lam a)*Pw ha p
def Y{a:ℝ}(ha:a<3)(p:E):X:=ew (-lam a)*Yw ha p
lemma Bnorm{a:ℝ}(ha:a<3):‖B ha 0‖<1:=by
 let v:=V a 0
 have mt:‖mult v‖≤‖v‖:=(mult v).opNorm_le_bound (norm_nonneg v) (fun h=>norm_mul_le v h)
 have jt:=Jnorm ha (lamP ha);have tt:=Tnorm (lamP ha)
 have b1:‖(J0 ha).comp (mult v)‖≤(1/ComplexMode.slope a)*‖v‖:=
   ((J0 ha).opNorm_comp_le _).trans (mul_le_mul jt mt (norm_nonneg _) (one_div_nonneg.mpr (ComplexMode.slope_pos ha).le))
 have b2:‖B ha 0‖≤((1/ComplexMode.slope a)*‖v‖)*(1/lam a):=
   (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul b1 tt (norm_nonneg _) (mul_nonneg (one_div_nonneg.mpr (ComplexMode.slope_pos ha).le) (norm_nonneg _)))
 apply b2.trans_lt
 rw[mul_one_div,div_lt_one (lamP ha)]
 unfold lam;rw[one_div_mul_eq_div,div_lt_div_iff_of_pos_right (ComplexMode.slope_pos ha)];change ‖v‖<4*(1+‖v‖);linarith[norm_nonneg v]
private theorem neumann{Z:Type*}[NormedAddCommGroup Z][NormedSpace ℂ Z][CompleteSpace Z] {x:Z→L[ℂ]Z}(h:‖x‖<1):IsUnit (1-x):=isUnit_one_sub_of_norm_lt_one (R:=Z→L[ℂ]Z) h
private theorem openOp{Z:Type*}[NormedAddCommGroup Z][NormedSpace ℂ Z][CompleteSpace Z]:IsOpen {i:Z→L[ℂ]Z|IsUnit i}:=Units.isOpen
lemma Sunit0{a:ℝ}(ha:a<3):IsUnit (S ha 0):=by
 change IsUnit ((1-B ha 0)+(2*(0:ℂ)) • J0 ha)
 have e:(1-B ha 0)+(2*(0:ℂ)) • J0 ha=1-B ha 0:=by
   ext W u;change _+(2*(0:ℂ))*_=_;ring <;> rfl
 rw[e];exact neumann (Bnorm ha)
lemma SA{a:ℝ}(ha:a<3){p:E}:AnalyticAt ℂ (S ha) p:=
 (analyticAt_const.fun_sub (compA (compA analyticAt_const (multA (VA a))) analyticAt_const)).fun_add
   ((analyticAt_const.fun_mul analyticAt_snd).fun_smul analyticAt_const)
lemma good{a:ℝ}(ha:a<3):∀ᶠp in 𝓝 (0:E),IsUnit (S ha p):=
 (SA ha).continuousAt.preimage_mem_nhds ((show IsOpen {i:EndR|IsUnit i} from openOp (Z:=X)).mem_nhds (Sunit0 ha))
private theorem invAnalytic{Z:Type*}[NormedAddCommGroup Z][NormedSpace ℂ Z][CompleteSpace Z]
 {o:Z→L[ℂ]Z}(h:IsUnit o):AnalyticAt ℂ Ring.inverse o:=by obtain ⟨u,e⟩:=h;rw[←e];exact analyticAt_inverse (𝕜:=ℂ) u
lemma PwA{a:ℝ}(ha:a<3):AnalyticAt ℂ (Pw ha) 0:=by
 have ra:AnalyticAt ℂ (rhs ha) 0:=((J0 ha).analyticAt _ |>.comp ((VA a).fun_mul analyticAt_const)).neg
 exact appA ((invAnalytic (Sunit0 ha)).comp (SA ha)) ra
theorem regular_solution_analytic{a:ℝ}(ha:a<3):AnalyticAt ℂ (Y ha) 0 ∧ AnalyticAt ℂ (P ha) 0:=by
 have yw:AnalyticAt ℂ (Yw ha) 0:=analyticAt_const.fun_sub (((T0 ha).analyticAt _).comp (PwA ha))
 exact ⟨analyticAt_const.fun_mul yw,analyticAt_const.fun_mul (PwA ha)⟩
lemma solves{a:ℝ}(ha:a<3){p:E}(h:IsUnit (S ha p)):S ha p (Pw ha p)=rhs ha p:=by
 change (S ha p*Ring.inverse (S ha p)) (rhs ha p)=_;rw[Ring.mul_inverse_cancel _ h];rfl
theorem regular_integral_equations{a:ℝ}(ha:a<3){p:E}(h:IsUnit (S ha p)):
 Pw ha p= -(J0 ha ((2*p.2) • Pw ha p+V a p*Yw ha p)) ∧ Yw ha p=ew (lam a)-T0 ha (Pw ha p):=by
 constructor
 · have e:=solves ha h
   change Pw ha p-J0 ha (V a p*T0 ha (Pw ha p))+(2*p.2) • J0 ha (Pw ha p) = -(J0 ha (V a p*ew (lam a))) at e
   unfold Yw;rw[mul_sub,map_add,map_smul,map_sub]
   have hh:=congrArg (fun q:X=>q+J0 ha (V a p*T0 ha (Pw ha p))-(2*p.2) • J0 ha (Pw ha p)) e
   convert hh using 1 <;> change _ = _ <;> abel
 · rfl
theorem fixed_unique{a:ℝ}(ha:a<3){p:E}(h:IsUnit (S ha p))(w:X)(eq:S ha p w=rhs ha p):w=Pw ha p:=by
 unfold Pw;rw[←eq];change w=(Ring.inverse (S ha p)*S ha p) w
 rw[Ring.inverse_mul_cancel _ h];rfl
end AdS4CFT3.Planar.Hydro
