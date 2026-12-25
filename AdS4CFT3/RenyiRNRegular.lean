import AdS4CFT3.RenyiRNSlope
import AdS4CFT3.RenyiShapeModeLift
/-! # The actual regular Frobenius branch for every simple charged outer bolt
v∈[H²,r²] forces the *exact* indicial exponent σ=1/f′(H): after removing
σ log(r−H), the logarithmic derivative lies between two rational functions
which extend to H. Thus a finite strictly positive horizon amplitude exists. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.RN
open General Filter Real Set MeasureTheory
open scoped Topology
def data {H M Q:ℝ}(b:Bolt H M Q):Lift.Data H M Q:=⟨b.toExterior,v b,vM b,fun r=>v_range b,fun r=>vD b⟩
abbrev mode {H M Q:ℝ}(b:Bolt H M Q):ℝ→ℝ:=Lift.mode (data b)
def σ(H M:ℝ):=H^2/cubic H M H
lemma sigma_eq {H M Q:ℝ}(b:Bolt H M Q):σ H M=1/fp M Q H:=by
  unfold σ;rw [cubic_bolt b];field_simp [b.positive.ne',b.simple.ne']
def numerator(H M r:ℝ):= -(σ H M)*(r^2+2*H*r+3*H^2-1)
def lo(H M r:ℝ):=numerator H M r/cubic H M r
def hi(H M r:ℝ):=(numerator H M r+(r+H))/cubic H M r
def res {H M Q:ℝ}(b:Bolt H M Q)(r:ℝ):=v b r/(r^2*f M Q r)-σ H M/(r-H)
lemma bracket {H M Q r:ℝ}(b:Bolt H M Q)(hr:H<r):lo H M r≤res b r ∧ res b r≤hi H M r:=by
  have rp:=b.positive.trans hr;have dp:=sub_pos.mpr hr;have p:=cubic_pos b hr.le
  have id:σ H M*cubic H M r-H^2= -(r-H)*numerator H M r:=by
    have c:σ H M*cubic H M H=H^2:=div_mul_cancel₀ _ (cubic_pos b le_rfl).ne'
    unfold numerator;calc
      σ H M*cubic H M r-H^2=σ H M*(cubic H M r-cubic H M H):=by rw [←c];ring
      _=_:=by unfold cubic;ring
  have e:res b r=(v b r-σ H M*cubic H M r)/((r-H)*cubic H M r):=by
    unfold res;rw [factor b rp];field_simp [dp.ne',p.ne'] <;> ring
  rw [e];have l:lo H M r=((r-H)*numerator H M r)/((r-H)*cubic H M r):=by unfold lo;field_simp [dp.ne',p.ne'] <;> ring
  have u:hi H M r=((r-H)*(numerator H M r+(r+H)))/((r-H)*cubic H M r):=by unfold hi;field_simp [dp.ne',p.ne'] <;> ring
  rw [l,u];constructor
  · apply div_le_div_of_nonneg_right _ (mul_pos dp p).le;linarith [(v_range b hr).1]
  · apply div_le_div_of_nonneg_right _ (mul_pos dp p).le;nlinarith [(v_range b hr).2]
lemma resM {H M Q:ℝ}(b:Bolt H M Q):Measurable (res b):=by have v:=vM b;unfold res f;fun_prop
lemma resC {H M Q r:ℝ}(b:Bolt H M Q)(hr:H<r):ContinuousAt (res b) r:=by
  have d:=(vD b hr).continuousAt;have h:=(b.positive.trans hr).ne';have c:=(f_deriv M Q h).continuousAt
  unfold res;fun_prop (disch:=first | exact (sub_pos.mpr hr).ne' | exact mul_ne_zero (pow_ne_zero 2 h) (b.outside _ hr).ne')
lemma resI {H M Q R:ℝ}(b:Bolt H M Q)(hr:H≤R):IntervalIntegrable (res b) volume H R:=by
  have d:ContinuousOn (fun r=>|lo H M r|+|hi H M r|) (uIcc H R):=by
    intro t ht;rw [uIcc_of_le hr] at ht
    have c:=cubicC H M;unfold lo hi numerator;fun_prop (disch:=exact (cubic_pos b ht.1).ne')
  have k:=d.intervalIntegrable (μ:=volume);rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr] at k ⊢
  apply k.mono' (resM b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨l,r⟩:=bracket b ht.1
  change ‖res b t‖≤|lo H M t|+|hi H M t|
  rw [Real.norm_eq_abs,abs_le];constructor <;> linarith [abs_nonneg (lo H M t),abs_nonneg (hi H M t),neg_le_abs (lo H M t),le_abs_self (hi H M t)]
def rem {H M Q:ℝ}(b:Bolt H M Q)(r:ℝ):=log (mode b r)-σ H M*log (r-H)
def prim {H M Q:ℝ}(b:Bolt H M Q)(r:ℝ):=∫s in H..r,res b s
lemma remD {H M Q r:ℝ}(b:Bolt H M Q)(hr:H<r):HasDerivAt (rem b) (res b r) r:=by
  have d:=((Lift.modeD (data b) hr).log (Lift.positive (data b) r).ne').fun_sub ((((hasDerivAt_id' r).sub_const H).log (sub_pos.mpr hr).ne').const_mul (σ H M))
  apply d.congr_deriv;unfold res
  change (v b r/(r^2*f M Q r)*mode b r)/(mode b r)-σ H M*(1/(r-H))=_
  field_simp [(Lift.positive (data b) r).ne',(sub_pos.mpr hr).ne'] <;> ring
lemma primD {H M Q r:ℝ}(b:Bolt H M Q)(hr:H<r):HasDerivAt (prim b) (res b r) r:=
  intervalIntegral.integral_hasDerivAt_right (resI b hr.le) (resM b).stronglyMeasurable.stronglyMeasurableAtFilter (resC b hr)
theorem frobenius {H M Q:ℝ}(b:Bolt H M Q):∃C:ℝ,0<C ∧
    Tendsto (fun r=>mode b r/(r-H)^(1/fp M Q H)) (𝓝[>] H) (𝓝 C):=by
  rw [←sigma_eq b]
  obtain ⟨c,id⟩:=Shape.const_on (H:=H) (F:=fun r=>rem b r-prim b r) (fun r hr=>by apply ((remD b hr).fun_sub (primD b hr)).congr_deriv;ring)
  have atH:ContinuousWithinAt (prim b) (uIcc H (H+1)) H:=intervalIntegral.continuousOn_primitive_interval' (resI b (R:=H+1) (by linarith)) left_mem_uIcc H left_mem_uIcc
  have near:Tendsto (fun r:ℝ=>r) (𝓝[>] H) (𝓝[uIcc H (H+1)] H):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show H<H+1 by linarith))] with t h a
    rw [uIcc_of_le (by linarith:H≤H+1)];exact ⟨le_of_lt h,le_of_lt a⟩
  have z:Tendsto (prim b) (𝓝[>] H) (𝓝 0):=by
    have c0:prim b H=0:=by simp [prim]
    have zz:Tendsto (prim b) (𝓝[>] H) (𝓝 (prim b H)):=atH.tendsto.comp near
    rwa [c0] at zz
  have h:Tendsto (rem b) (𝓝[>] H) (𝓝 c):=by
    have l:=z.const_add c;rw [add_zero] at l;apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr;have t:=id r hr;linarith
  refine ⟨exp c,exp_pos _,(continuous_exp.continuousAt.tendsto.comp h).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change exp (rem b r)=_;have pos:0<r-H:=sub_pos.mpr (show H<r from hr)
  rw [rem,exp_sub,exp_log (Lift.positive (data b) r),rpow_def_of_pos pos];ring_nf
theorem physical {H M Q:ℝ}(b:Bolt H M Q):Dirichlet H M Q (mode b):=by
  refine ⟨fun _ h=>(Lift.modeD (data b) h).differentiableAt,fun _ h=>Lift.equation (data b) h,?_,Lift.uv (data b)⟩
  obtain ⟨C,_,l⟩:=frobenius b
  have h:=one_div_pos.mpr b.simple
  have pc:ContinuousAt (fun r:ℝ=>(r-H)^(1/fp M Q H)) H:=(continuousAt_id.sub_const H).rpow_const (Or.inr h.le)
  have p:Tendsto (fun r:ℝ=>(r-H)^(1/fp M Q H)) (𝓝[>] H) (𝓝 0):=by simpa only [sub_self,zero_rpow h.ne'] using pc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have t:=l.mul p;rw [mul_zero] at t
  apply t.congr';filter_upwards [self_mem_nhdsWithin] with r hr;exact div_mul_cancel₀ _ (rpow_pos_of_pos (sub_pos.mpr (show H<r from hr)) _).ne'
end AdS4CFT3.Renyi.Shape.RN
