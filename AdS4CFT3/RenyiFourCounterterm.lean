import AdS4CFT3.RenyiFourBulk
/-! # Renormalized four-source STU action from its cutoff
No black-hole answer is substituted for the sum of the bulk integral,
GHY term and local superpotential / intrinsic-curvature counterterm. -/
noncomputable section
namespace AdS4CFT3.Renyi.Four
open Real Filter Set
open scoped Topology
def W(b:V)(u:ℝ):=shape b u
def Vp(b:V)(u:ℝ):=4+3*sum4 b*u+2*e2 b*u^2+e3 b*u^3
def shr(b:V)(u:ℝ):=sqrt (1-u^2/W b u)
def fourth(b:V)(u:ℝ):=sqrt (sqrt (W b u))
def numerator(b:V)(u:ℝ):=2-Vp b u/(2*W b u*(shr b u+1))-fourth b u*shr b u
lemma W0(b:V):W b 0=1:=by simp [W,shape,prod4]
lemma S0(b:V):shr b 0=1:=by simp [shr]
lemma V0(b:V):Vp b 0=4:=by simp [Vp]
lemma A0(b:V):fourth b 0=1:=by simp [fourth,W0]
lemma N0(b:V):numerator b 0=0:=by norm_num [numerator,W0,S0,V0,A0]
lemma Wdot(b:V):HasDerivAt (W b) (sum4 b) 0:=by
  have l(i:Fin 4):=((hasDerivAt_id' (0:ℝ)).mul_const (b i)).const_add 1
  apply ((((l 0).fun_mul (l 1)).fun_mul (l 2)).fun_mul (l 3)).congr_deriv;simp [sum4]
lemma Vdot(b:V):HasDerivAt (Vp b) (3*sum4 b) 0:=by
  have h:=hasDerivAt_id' (0:ℝ)
  apply ((((h.const_mul (3*sum4 b)).const_add 4).fun_add ((h.fun_pow 2).const_mul (2*e2 b))).fun_add ((h.fun_pow 3).const_mul (e3 b))).congr_deriv;norm_num
lemma Ndot(b:V):HasDerivAt (numerator b) 0 0:=by
  have w:=Wdot b
  have a:HasDerivAt (fourth b) (sum4 b/4) 0:=by
    apply ((w.sqrt (by rw [W0];norm_num)).sqrt (by rw [W0];norm_num)).congr_deriv
    rw [W0];norm_num;ring
  have s:HasDerivAt (shr b) 0 0:=by
    apply (((((hasDerivAt_id' (0:ℝ)).fun_pow 2).fun_div w (by rw [W0];norm_num)).const_sub 1).sqrt (by simp)).congr_deriv
    simp [W0]
  have d:=(w.const_mul 2).fun_mul (s.add_const 1)
  apply ((((Vdot b).fun_div d (by rw [W0,S0];norm_num)).const_sub 2).fun_sub (a.fun_mul s)).congr_deriv
  rw [W0,S0,V0,A0];ring
lemma slope_limit(b:V):Tendsto (fun r:ℝ=>numerator b r⁻¹/r⁻¹) atTop (𝓝 0):=by
  have h:=(hasDerivAt_iff_tendsto_slope_left_right.mp (Ndot b)).2
  have eq:_root_.slope (numerator b) 0=(fun u=>numerator b u/u):=by funext u;rw [_root_.slope_def_field,N0];simp
  rw [eq] at h;exact h.comp tendsto_inv_atTop_nhdsGT_zero
lemma scales(b:V){r:ℝ}(hr:0<r):
    P b r=r^4*W b r⁻¹ ∧ dP b r=r^3*Vp b r⁻¹:=by
  constructor <;> simp only [P,W,shape,prod4,dP,Vp,sum4,e2,e3] <;> field_simp [hr.ne'] <;> ring
lemma scaled_action {x:V}(hx:∀i,0<x i){r:ℝ}(hr:bolt x≤r)(hu:0<lapse (params x) r):
    rawBulk (params x) (bolt x) r+GHY (params x) r+ct (params x) r=
    -bolt x+numerator (params x) r⁻¹/r⁻¹:=by
  let b:=params x
  have hp:0<r:=(hpos hx).trans_le hr
  have pos:0<P b r:=poly_pos hx hr
  have scale:=scales b hp
  have w:0<W b r⁻¹:=pos_of_mul_pos_right (by rw [←scale.1];exact pos) (by positivity)
  have hf:0<1-r^2/P b r:=by
    have h:0<P b r-r^2:=(div_pos_iff_of_pos_right (sqrt_pos.mpr pos)).mp hu
    have e:1-r^2/P b r=(P b r-r^2)/P b r:=by field_simp [pos.ne']
    rw [e];exact div_pos h pos
  have ee:1-r^2/P b r=1-(r⁻¹)^2/W b r⁻¹:=by rw [scale.1];field_simp [hp.ne',w.ne'] <;> ring
  have sq:(shr b r⁻¹)^2=1-(r⁻¹)^2/W b r⁻¹:=sq_sqrt ((ee ▸ hf).le)
  have ps:0<shr b r⁻¹:=sqrt_pos.mpr (ee ▸ hf)
  have hs:shrink b r=shr b r⁻¹:=by rw [shrink,ee];rfl
  have ha:area b r=r^2*sqrt (W b r⁻¹):=by
    rw [area,scale.1,show r^4=(r^2)^2 by ring,sqrt_mul (sq_nonneg _),sqrt_sq (sq_nonneg _)]
  have h4:sqrt (area b r)=r*fourth b r⁻¹:=by rw [ha,sqrt_mul (sq_nonneg _),sqrt_sq hp.le];rfl
  rw [bulk_GHY hx hr hu,ct_eq _ (line_pos hx hr) hu]
  change 2*r-dP b r/2-bolt x+(dP b r/2-sqrt (area b r))*shrink b r=_
  rw [hs,h4,scale.2];unfold numerator
  let s:=shr b r⁻¹;let v:=Vp b r⁻¹;let z:=fourth b r⁻¹;let p:=W b r⁻¹
  have sp:0<s:=ps
  have pn:p≠0:=w.ne'
  have he:s-1= -(r⁻¹)^2/(p*(s+1)):=by
    have hd:s+1≠0:=(by linarith:0<s+1).ne'
    apply (eq_div_iff (mul_ne_zero w.ne' hd)).2
    have sc:s^2=1-(r⁻¹)^2/p:=sq
    have sc':s^2*p=p-(r⁻¹)^2:=by rw [sc];field_simp [pn] <;> ring
    linear_combination sc'
  change 2*r-r^3*v/2-bolt x+(r^3*v/2-r*z)*s= -bolt x+(2-v/(2*p*(s+1))-z*s)/r⁻¹
  calc _= -bolt x+2*r+r^3*v/2*(s-1)-r*z*s:=by ring
       _=_:=by rw [he];field_simp [hp.ne',pn,show s+1≠0 by linarith] <;> ring
def total(x:V)(r:ℝ):=rawBulk (params x) (bolt x) r+GHY (params x) r+ct (params x) r
theorem action_limit {x:V}(hx:∀i,0<x i)(hs:2<sum4 x)(h₂:1≤e2 x):
    Tendsto (total x) atTop (𝓝 (-bolt x)):=by
  have lim:=(slope_limit (params x)).const_add (-bolt x)
  simp only [add_zero] at lim
  apply lim.congr';filter_upwards [eventually_gt_atTop (bolt x)] with r hr
  exact (scaled_action hx hr.le (outer hx hs h₂ hr)).symm
end AdS4CFT3.Renyi.Four
