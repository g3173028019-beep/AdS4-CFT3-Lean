import AdS4CFT3.HorizonRNOddSolution
import AdS4CFT3.HorizonRNRadial
/-! # Exact boundary traces of the retarded charged sound channel
At the future horizon the radial primitive is fixed by w(1)=−(s+b)(K+c);
integrating its genuine differential gives the nonsingular two-parameter
factorization of the boundary coefficients. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Mode
def w{a:ℝ}(ha:a<3)(p:Pm)(b:ℂ)(u:ℝ):=even a p.1 p.2.1 b p.2.2 u (fld ha p u) (mom ha p u)
def wp{a:ℝ}(ha:a<3)(p:Pm)(b:ℂ)(u:ℝ):=one p.1 p.2.1 b p.2.2 u (fld ha p u) (mom ha p u)
def wpp{a:ℝ}(ha:a<3)(p:Pm)(b:ℂ)(u:ℝ):=two p.1 p.2.1 b p.2.2 u (second ha p u)
theorem equation{a:ℝ}(ha:a<3){p:Pm}{b:ℂ}(hh:ok ha p)(sc:Sector a p.1 p.2.1 b):Radial.Wave a p.1 p.2.1 b p.2.2 (w ha p b) (wp ha p b) (wpp ha p b):=
 Radial.transform sc (fun _ h=>fieldD ha hh h) (fun _ h=>(true_odd ha hh h).1) (fun _ h=>(true_odd ha hh h).2)
lemma fldC{a:ℝ}(ha:a<3){p:Pm}(hh:ok ha p):Continuous (fld ha p):=(Core.modeC ha).ofReal.mul (Kernel.yC ha hh.1 _ _)
@[simp] lemma fld1{a:ℝ}(ha:a<3)(p:Pm):fld ha p 1=1:=by simp [fld,z]
lemma left_interval:∀ᶠu:ℝ in 𝓝[<]1,u∈Ico (0:ℝ) 1:=
 SoundK.left_dom.mono fun _ h=>⟨h.1.le,h.2⟩
lemma limit_flux{a:ℝ}(ha:a<3){p:Pm}(hh:ok ha p):Tendsto (Iflux ha p) (𝓝[<]1) (𝓝 0):=by
 apply tendsto_zero_iff_norm_tendsto_zero.mpr
 apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) (left_interval.mono fun u h=>Kernel.fluxB ha hh.1 (W ha p*sol ha p) h)
 have t:Tendsto (fun u:ℝ=>‖W ha p*sol ha p‖*(1-u)) (𝓝[<]1) (𝓝 (‖W ha p*sol ha p‖*(1-1))):=(continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 simpa only [sub_self,mul_zero] using t
lemma limit_R{a:ℝ}(ha:a<3){p:Pm}(hh:ok ha p):Tendsto (R ha p) (𝓝[<]1) (𝓝 0):=by
 have f:=((Planar.fD a 1).ofReal_comp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1)))
 have q:=(Core.PD ha (u:=1) (by norm_num)).ofReal_comp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
 have zt:=(Kernel.yC ha hh.1 (invSeed ha) (W ha p)).continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
 have m:=((Core.modeC ha).ofReal (K:=ℂ)).continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
 have g:=((f.mul q).mul zt).sub ((limit_flux ha hh).div m (nseed a 1))
 simp only [Pi.div_apply,Planar.f1,Complex.ofReal_zero,zero_mul,zero_div,sub_zero] at g
 apply g.congr;intro u;rfl
lemma endw{a:ℝ}(ha:a<3){p:Pm}(b:ℂ)(hh:ok ha p):Tendsto (w ha p b) (𝓝[<]1) (𝓝 (-(p.2.2+b)*(p.1+p.2.1))):=by
 have dd:Continuous (fun u:ℝ=>d p.1 p.2.1 u):=by unfold d;fun_prop
 have f:Continuous (fun u:ℝ=>RN.f a u):=by unfold RN.f;fun_prop
 have l:=dd.continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
 have v:=f.continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
 have zt:=(fldC ha hh).continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
 have t:=(l.mul (limit_R ha hh)).sub ((((tendsto_const_nhds (x:=p.2.2+b)).mul l).add ((tendsto_const_nhds (x:=p.2.1)).mul v)).mul zt)
 have e:RN.f a (1:ℝ)=0:=by simp[RN.f] <;> ring
 rw[e,fld1,show d p.1 p.2.1 (1:ℝ)=p.1+p.2.1 by simp[d] ] at t
 simp only [mul_zero,add_zero,mul_one,zero_sub,neg_mul] at t ⊢
 apply t.congr';filter_upwards [left_interval] with u hu
 unfold w even mom;rw[Radial.fE];field_simp [nf ha hu]
def average (Y:Kernel.X):ℂ:=∫u in (0:ℝ)..1,DC.lift Y u
lemma avg_cont:Continuous average:=by
 apply LipschitzWith.continuous (K:=1);apply LipschitzWith.of_dist_le_mul;intro Y Z
 rw[dist_eq_norm,dist_eq_norm];unfold average;rw[←intervalIntegral.integral_sub ((DC.liftC Y).intervalIntegrable ..) ((DC.liftC Z).intervalIntegrable ..)]
 have b:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun u=>DC.lift Y u-DC.lift Z u) (a:=(0:ℝ)) (b:=1) (C:=‖Y-Z‖) (fun u _=>(Y-Z).norm_coe_le_norm (DC.clip u))
 simpa using b
def A{a:ℝ}(ha:a<3)(p:Pm)(b:ℂ):=w ha p b 0
def B{a:ℝ}(ha:a<3)(p:Pm)(b:ℂ):=wp ha p b 0
def L{a:ℝ}(ha:a<3)(p:Pm):=p.1*fld ha p 0+2*p.2.1*average (rad ha p)
def M{a:ℝ}(ha:a<3)(p:Pm):=p.1*mom ha p 0-p.2.1*fld ha p 0
theorem trace{a:ℝ}(ha:a<3){p:Pm}{b:ℂ}(hh:ok ha p)(sc:Sector a p.1 p.2.1 b):
 A ha p b= -2*p.2.2*(p.1+p.2.1)+(p.2.2-b)*L ha p ∧ B ha p b=(p.2.2-b)*M ha p:=by
 constructor
 · let x:=p.2.2-b
   let J:=fun u:ℝ=>∫v in (0:ℝ)..u,DC.lift (rad ha p) v
   let c:=DC.liftC (rad ha p)
   let Q:=fun u:ℝ=>w ha p b u-x*d p.1 p.2.1 u*fld ha p u+2*p.2.1*x*J u
   have D(u:ℝ)(h:u∈Ico (0:ℝ) 1):HasDerivAt Q 0 u:=by
     have jd:HasDerivAt J (fld ha p u) u:=by rw[←chart ha hh ⟨h.1,h.2.le⟩];exact (c.integral_hasStrictDerivAt 0 u).hasDerivAt
     apply ((((equation ha hh sc).yd u h).fun_sub ((((dd p.1 p.2.1 (u:ℂ)).comp_ofReal).const_mul x).fun_mul (fieldD ha hh h))).fun_add (jd.const_mul _)).congr_deriv
     unfold wp one x;ring
   have tt:Continuous (fun u:ℝ=>x*d p.1 p.2.1 u*fld ha p u):=by have z:=fldC ha hh;unfold d;fun_prop
   have jt:Continuous J:=continuous_iff_continuousAt.mpr (fun u=>(c.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt)
   have t:=(endw ha b hh).sub (tt.continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))) |>.add
      ((jt.continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))).const_mul (2*p.2.1*x))
   have t0:Tendsto (fun _:ℝ=>Q 0) (𝓝[<]1) _ := t.congr' (left_interval.mono fun u hu=>Radial.constant (convex_Ico 0 1) D hu (by norm_num))
   have e:=tendsto_nhds_unique tendsto_const_nhds t0
   have j0:J 0=0:=by simp[J]
   change Q 0=_ at e;unfold Q at e;rw[j0,fld1,show d p.1 p.2.1 (1:ℝ)=p.1+p.2.1 by simp[d] ,show d p.1 p.2.1 (0:ℝ)=p.1 by simp[d] ] at e
   unfold A L average x J at *;linear_combination (norm:=ring) e
 · unfold B wp one M;simp[d]
end AdS4CFT3.Planar.Hor.RN.Mode
