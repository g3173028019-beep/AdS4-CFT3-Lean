import AdS4CFT3.HydroChargeMoment
import AdS4CFT3.HydroSoundExterior
/-! # The exceptional Darboux zero is identically the zero polar field
A homogeneous endpoint Wronskian satisfies f e' = 2s e in flux form.
The actual regular axial horizon derivative is bounded. A strict uniform
Volterra estimate then rules out the extra fractional horizon solution:
the transformed field vanishes on the whole exterior, not merely at u=1. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 595000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Special
open Sound
open Hor.RN.Mode (U)
def err{a:ℝ}(ha:a<3)(p:E):X:=(K a p.1 • (1:X)+mix a p.1 • U)*P ha p-mix a p.1 • Y ha p
def wr{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=Charge.wrM ha p u+2*p.2*Hor.RN.d (K a p.1) (mix a p.1) u*fld ha p u
lemma errE{a u:ℝ}(ha:a<3)(p:E)(hu:u∈Icc (0:ℝ) 1):
 DC.lift (err ha p) u=Hor.RN.d (K a p.1) (mix a p.1) u*DC.lift (P ha p) u-mix a p.1*fld ha p u:=by
 change (K a p.1*1+mix a p.1*((DC.clip u:ℝ):ℂ))*DC.lift (P ha p) u-mix a p.1*DC.lift (Y ha p) u=_
 rw[DC.clip_val hu,fld_eq ha p hu,mul_one];rfl
lemma wrE{a u:ℝ}(ha:a<3){p:E}(unit:IsUnit (S ha p))(hu:u∈Icc (0:ℝ) 1):wr ha p u=(f a u:ℂ)*DC.lift (err ha p) u:=by
 unfold wr Charge.wrM;rw[errE ha p hu,←flux_eq ha unit hu];ring
lemma wD{a u:ℝ}(h:0<a)(ha:a<3){p:E}(unit:IsUnit (S ha p))(cn:mix a p.1≠0)(alg:p.2= -beta a p)(hu:u∈Icc (0:ℝ) 1):
 HasDerivAt (wr ha p) (2*p.2*DC.lift (err ha p) u) u:=by
 have sp:=(fst_sector h p cn).2
 have dd:=(Hor.RN.dd (K a p.1) (mix a p.1) (u:ℂ)).comp_ofReal
 apply ((Charge.wrMD h ha unit cn hu).fun_add ((dd.const_mul (2*p.2)).fun_mul (fldD ha p u))).congr_deriv
 rw[errE ha p hu,fld_eq ha p hu,alg];linear_combination (norm:=ring) -(fld ha p u)*sp
lemma exact_tail{a u:ℝ}(h:0<a)(ha:a<3){p:E}(unit:IsUnit (S ha p))(cn:mix a p.1≠0)(alg:p.2= -beta a p)(hu:u∈Icc (0:ℝ) 1):
 (f a u:ℂ)*DC.lift (err ha p) u= -(2*p.2)*prim (err ha p) u:=by
 have ct:Continuous (fun v:ℝ=>2*p.2*DC.lift (err ha p) v):=continuous_const.mul (DC.liftC _)
 have integral:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=u) (b:=1) (fun v hv=>wD h ha unit cn alg (by
   rw[uIcc_of_le hu.2] at hv;exact ⟨hu.1.trans hv.1,hv.2⟩)) (ct.intervalIntegrable ..)
 rw[intervalIntegral.integral_const_mul,wrE ha unit (u:=1) (by norm_num),wrE ha unit hu,f1,Complex.ofReal_zero,zero_mul,zero_sub] at integral
 unfold prim;linear_combination integral
theorem zero_error{a:ℝ}(h:0<a)(ha:a<3){p:E}(unit:IsUnit (S ha p))(cn:mix a p.1≠0)(alg:p.2= -beta a p)(small:2*‖p.2‖<ComplexMode.slope a):err ha p=0:=by
 let W:=err ha p;let g:=ComplexMode.slope a
 have gp:0<g:=ComplexMode.slope_pos ha
 have bound(u:ℝ)(hu:u∈Ico (0:ℝ) 1):g*‖DC.lift W u‖≤(2*‖p.2‖)*‖W‖:=by
   have eq:=congrArg norm (exact_tail h ha unit cn alg ⟨hu.1,hu.2.le⟩)
   simp only[norm_mul,norm_neg,Complex.norm_two,Complex.norm_real,Real.norm_of_nonneg (positive ha hu.1 hu.2).le] at eq
   have int:‖prim W u‖≤‖W‖*(1-u):=by
     have r:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>DC.lift W v) (a:=u) (b:=1) (C:=‖W‖) (fun v _=>DC.lift_bound _ _)
     simpa only[prim,abs_of_nonneg (sub_nonneg.mpr hu.2.le),mul_comm] using r
   apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hu.2)).mp
   calc g*‖DC.lift W u‖*(1-u)=(g*(1-u))*‖DC.lift W u‖:=by ring
        _≤(f a u)*‖DC.lift W u‖:=mul_le_mul_of_nonneg_right (ComplexMode.lowerf ha hu) (norm_nonneg _)
        _=(2*‖p.2‖)*‖prim W u‖:=eq
        _≤_:=by have v:=mul_le_mul_of_nonneg_left int (show 0≤2*‖p.2‖ by positivity);nlinarith only[v]
 have cl:IsClosed {u:ℝ|g*‖DC.lift W u‖≤(2*‖p.2‖)*‖W‖}:=isClosed_le (continuous_const.mul (DC.liftC W).norm) continuous_const
 have all:=closure_minimal (s:=Ico (0:ℝ) 1) (t:={u:ℝ|g*‖DC.lift W u‖≤(2*‖p.2‖)*‖W‖}) (fun u hu=>bound u hu) cl
 rw[closure_Ico zero_ne_one] at all
 have op:‖W‖≤(2*‖p.2‖)*‖W‖/g:=by
   apply (ContinuousMap.norm_le W (by positivity)).mpr;intro u;apply (le_div_iff₀ gp).mpr
   rw[mul_comm,←lift_id];exact all u.property
 have z:‖W‖=0:=by
   by_contra nz;have wP:0<‖W‖:=(norm_nonneg W).lt_of_ne (fun e=>nz e.symm)
   have r:=(le_div_iff₀ gp).mp op;have q:=mul_lt_mul_of_pos_right small wP
   change 2*‖p.2‖*‖W‖<g*‖W‖ at q;nlinarith only[r,q]
 exact norm_eq_zero.mp z
theorem null_polar{a:ℝ}(h:0<a)(ha:a<3){p:E}(unit:IsUnit (S ha p))(cn:mix a p.1≠0)(alg:p.2= -beta a p)(small:2*‖p.2‖<ComplexMode.slope a):
 (∀u∈Icc (0:ℝ) 1,W ha p u=0) ∧ ev ha p=0:=by
 have er:=zero_error h ha unit cn alg small
 have eq(u:ℝ)(hu:u∈Icc (0:ℝ) 1):DC.lift (err ha p) u=0:=by rw[er];rfl
 constructor
 · intro u hu;rw[extension_eq ha p hu];unfold extension
   have id:=wrE ha unit hu;unfold wr Charge.wrM at id;rw[eq u hu,mul_zero] at id
   rw[alg] at id ⊢;rw[Hor.RN.Radial.fE];linear_combination (norm:=ring) id
 · have v:=errE ha p (u:=0) (by norm_num);rw[eq 0 (by norm_num),←fld_eq ha p (u:=0) (by norm_num)] at v
   change 0=Hor.RN.d (K a p.1) (mix a p.1) 0*derivUV ha p-mix a p.1*src ha p at v
   simp only[Hor.RN.d,mul_zero,add_zero] at v
   by_cases k:K a p.1=0
   · have b:beta a p=0:=by simp[beta,k]
     have ss:p.2=0:=alg.trans (by rw[b,neg_zero])
     simp[ev,ss,k,b]
   · unfold ev Double.Jsrc;rw[alg];have sp:=(fst_sector h p cn).2
     apply mul_left_cancel₀ k;rw[mul_zero]
     linear_combination (norm:=ring) (beta a p)*v-(src ha p/2)*sp
end AdS4CFT3.Planar.Hydro.Special
