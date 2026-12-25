import AdS4CFT3.STUBallUV
/-! # Renormalized outward scalar canonical momenta on the FG collar
The kinetic normal term and quadratic+cubic supersymmetric counterterm are
combined *before* taking the boundary limit. The unit S³ volume is included,
with overall action unit πL²/(2G₄). -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set
open scoped Topology

def duv (p q:ℝ) := 4*(1+p)*(1-q^2)/den p q^2
def lapse (p q:ℝ) := sqrt (1+p*uv p q^2)
def uc (p q:ℝ) := 4/den p q
def frc (p q:ℝ) := 4*(2*(1-p)+2*(1+p)*q)/den p q^2
def poly4 (s:ℝ) := 1+s+s^2+s^3+s^4
def normalCoeff (p q:ℝ) := (uv p q-q*duv p q/(lapse p q)^5)/q^2
def scaledArea (p q:ℝ) := (1-q^2)^3*lapse p q^3/16
def Pcut (p:ℝ) (v w:Triple) (i:Fin 3) (q:ℝ) : ℂ :=
  (scaledArea p q:ℝ)*(w i*(normalCoeff p q:ℝ)+cof v i*(uv p q/q:ℝ)^2)
def momentum (u:ℝ) : Triple := fun i=>(cof (alpha u) i-betat u i)/16
def momentumT (u:ℝ) : Triple := fun i=>(cof (alphat u) i-beta u i)/16
lemma uv_deriv {p q:ℝ} (hd:den p q≠0) : HasDerivAt (uv p) (duv p q) q := by
  have h:=hasDerivAt_id' q
  have hD:=((h.const_mul (2*(1-p))).const_add (1+p)).add ((h.fun_pow 2).const_mul (1+p))
  have H:=(h.const_mul 4).div hD hd
  apply H.congr_deriv;unfold duv den;dsimp;ring
lemma normalized_coef {p q:ℝ} (hq:q≠0) (hd:den p q≠0) (hL:0<1+p*uv p q^2) :
    normalCoeff p q=frc p q+p*q*duv p q*uc p q^2*poly4 (lapse p q)/((lapse p q+1)*lapse p q^5) := by
  let l:=lapse p q
  have hl:0<l:=sqrt_pos.mpr hL
  have hl1:0<l+1:=by positivity
  have hsq:l^2=1+p*uv p q^2:=sq_sqrt hL.le
  have hfr:(uv p q-q*duv p q)/q^2=frc p q := by unfold duv uv frc;field_simp [hd,hq];unfold den;ring
  have huc:uv p q=q*uc p q:=by unfold uv uc;ring
  have hlin:l-1=p*q^2*uc p q^2/(l+1) := by rw [huc] at hsq;apply (eq_div_iff hl1.ne').mpr;nlinarith only [hsq]
  have hid:1-1/l^5=(l-1)*poly4 l/l^5 := by unfold poly4;field_simp <;> ring
  unfold normalCoeff;change (uv p q-q*duv p q/l^5)/q^2=_
  calc _ = (uv p q-q*duv p q)/q^2+duv p q*(1-1/l^5)/q := by field_simp [hq,hl.ne'];ring
       _ = _ := by rw [hfr,hid,hlin];change _=frc p q+p*q*duv p q*uc p q^2*poly4 l/((l+1)*l^5);field_simp <;> ring
lemma momentum_coeff_limit {p:ℝ} (hp:-1<p) :
    Tendsto (normalCoeff p) (𝓝[>] 0) (𝓝 (-B p)) ∧
    Tendsto (fun q:ℝ=>uv p q/q) (𝓝[>] 0) (𝓝 (A p)) ∧
    Tendsto (scaledArea p) (𝓝[>] 0) (𝓝 (1/16)) := by
  have H:0<1+p:=by linarith
  have hd:Continuous (den p):=by unfold den;fun_prop
  have hd0:den p 0≠0:=by simpa [den] using H.ne'
  have Y:ContinuousAt (fun q:ℝ=>q) 0:=continuousAt_id
  have D:ContinuousAt (den p) 0:=hd.continuousAt
  have huc:ContinuousAt (uc p) 0:=continuousAt_const.div D hd0
  have huv:ContinuousAt (uv p) 0:=(continuousAt_const.mul Y).div D hd0
  have hdu:ContinuousAt (duv p) 0:=(continuousAt_const.mul (continuousAt_const.sub (Y.pow 2))).div (D.pow 2) (pow_ne_zero 2 hd0)
  have hl:ContinuousAt (lapse p) 0:=continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_const.mul (huv.pow 2)))
  have hl0:lapse p 0=1:=by simp [lapse,uv]
  have hN:∀ᶠ q:ℝ in 𝓝[>] 0,den p q≠0:=(hd.continuousAt.eventually_ne hd0).filter_mono nhdsWithin_le_nhds
  have hpos:∀ᶠ q:ℝ in 𝓝[>] 0,0<1+p*uv p q^2:=by
    have hC:ContinuousAt (fun q=>1+p*uv p q^2) 0:=continuousAt_const.add (continuousAt_const.mul (huv.pow 2))
    exact nhdsWithin_le_nhds (hC.eventually (Ioi_mem_nhds (by norm_num [uv])))
  have hq:∀ᶠ q:ℝ in 𝓝[>] 0,0<q:=self_mem_nhdsWithin
  refine ⟨?_,?_,?_⟩
  · let g(q:ℝ):=frc p q+p*q*duv p q*uc p q^2*poly4 (lapse p q)/((lapse p q+1)*lapse p q^5)
    have hF:ContinuousAt (frc p) 0:=(continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul Y))).div (D.pow 2) (pow_ne_zero 2 hd0)
    have hP:Continuous (poly4):=by unfold poly4;fun_prop
    have hNum:ContinuousAt (fun q:ℝ=>p*q*duv p q*uc p q^2*poly4 (lapse p q)) 0:=
      ((((continuousAt_const.mul continuousAt_id).mul hdu).mul (huc.pow 2)).mul (hP.continuousAt.comp hl))
    have hDen:ContinuousAt (fun q:ℝ=>(lapse p q+1)*lapse p q^5) 0:=(hl.add continuousAt_const).mul (hl.pow 5)
    have hC:ContinuousAt g 0:=hF.add (hNum.div hDen (by change (lapse p 0+1)*lapse p 0^5≠0;rw [hl0];norm_num))
    have he:g 0= -B p:=by simp [g,frc,den,B];ring
    apply (he ▸ hC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).congr'
    filter_upwards [hq,hN,hpos] with q h hh hp';exact (normalized_coef h.ne' hh hp').symm
  · have he:uc p 0=A p:=by simp [uc,den,A]
    apply (he ▸ huc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).congr';filter_upwards [hq] with q h;unfold uc uv;field_simp
  · have hC:ContinuousAt (scaledArea p) 0:=(((continuousAt_const.sub (Y.pow 2)).pow 3).mul (hl.pow 3)).div_const 16
    simpa [scaledArea,hl0] using hC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
lemma momentum_limits {u:ℝ} (hu:|u|<1) (i:Fin 3) :
  Tendsto (Pcut (parm u) (C u) (Ct u) i) (𝓝[>] 0) (𝓝 (momentum u i)) ∧
  Tendsto (Pcut (parm u) (Ct u) (C u) i) (𝓝[>] 0) (𝓝 (momentumT u i)) := by
  obtain ⟨hN,hU,hA⟩:=momentum_coeff_limit (p_range hu).1
  have HH (v w:Triple) : Tendsto (Pcut (parm u) v w i) (𝓝[>] 0)
      (𝓝 (((1/16:ℝ):ℂ)*(w i*((-B (parm u):ℝ):ℂ)+cof v i*(((A (parm u):ℝ):ℂ)^2)))) :=
    hA.ofReal.mul ((hN.ofReal.const_mul (w i)).add ((hU.ofReal.pow 2).const_mul (cof v i)))
  constructor
  · convert HH (C u) (Ct u) using 2;unfold momentum alpha betat;rw [cof_scal];unfold scal;push_cast;ring
  · convert HH (Ct u) (C u) using 2;unfold momentumT alphat beta;rw [cof_scal];unfold scal;push_cast;ring
end AdS4CFT3.STU
