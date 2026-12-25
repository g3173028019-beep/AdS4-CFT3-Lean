import AdS4CFT3.STUBulkAction
import AdS4CFT3.STUBallBPS
/-! # Supersymmetric holographic renormalization of the smooth filling
Bulk, outward Gibbons–Hawking, intrinsic-curvature and supersymmetric
superpotential counterterms are kept separate until the limit is taken. -/
noncomputable section
namespace AdS4CFT3.STU
open Real MeasureTheory Filter Set
open scoped Topology
def radC (p y:ℝ) := 2*sqrt (y*sig p y)
def jC (p y:ℝ) := 1+y+(1-y)^2*jcorr p y
def eC (p y:ℝ) := sqrt (jC p y^2-(1-y)^2)
def orb (p y:ℝ) := radC p y/(1-y)
def superW (p y:ℝ) := (1+p*f p y^3)*(1-p^2*f p y^3)/sig p y^3
def gh (p y:ℝ) := -3/2*sphereSq p y*slope p y
def intrinsic (p y:ℝ) := 3/2*orb p y
def susy (p y:ℝ) := orb p y^3*sqrt (superW p y)
def cutoff (p y:ℝ) := bulkCut p y+gh p y+intrinsic p y+susy p y
def regular (p y:ℝ) :=
  3/2*drift p y/(radC p y+(1+y))-(drift p y-(1+y)*jcorr p y)/(2*jC p y)-
  (radC p y)^2/(2*jC p y*(jC p y+eC p y)^2)
lemma sqrt_defect {j:ℝ} (hj:1<j) :
    sqrt (j^2-1)-j+1/(2*j)= -1/(2*j*(j+sqrt (j^2-1))^2) := by
  let w:=sqrt (j^2-1)
  have hS:w^2=j^2-1:=sq_sqrt (by nlinarith only [hj,mul_nonneg (by linarith : 0≤j-1) (by linarith : 0≤j+1)])
  have hj':0<j:=by linarith
  have hw:0<j+w:=add_pos_of_pos_of_nonneg hj' (sqrt_nonneg _)
  have h:w-j= -1/(j+w) := (eq_div_iff hw.ne').mpr (by nlinarith only [hS])
  change w-j+_=_
  calc _ = -1/(j+w)+1/(2*j) := by rw [h]
       _ = (w-j)/(2*j*(j+w)) := by field_simp <;> ring
       _ = _ := by rw [h];change _= -1/(2*j*(j+w)^2);field_simp <;> ring
lemma compact_data {p y:ℝ} (hp:-1<p) (hn:p≤0) (hy:0<y) (hy':y<1) :
    0<orb p y ∧ orb p y^2=sphereSq p y ∧ 1<slope p y ∧
    jC p y=(1-y)*slope p y ∧ eC p y=(1-y)*sqrt (slope p y^2-1) := by
  have ht:0<1-y:=sub_pos.mpr hy'
  have ha:=d_pos hp hn hy'.le;have hb:0<d p (y^2):=d_pos hp hn (pow_le_one₀ hy.le hy'.le)
  have hs:=sig_pos hp hn hy.le hy'.le
  have h0:0<orb p y:=by unfold orb radC;positivity
  have hK:orb p y^2=sphereSq p y:=by unfold orb radC sphereSq;rw [warp_factor ha.ne',div_pow,mul_pow,sq_sqrt (mul_nonneg hy.le hs.le)];ring
  have hd:0≤jcorr p y:=by unfold jcorr;exact div_nonneg (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg hn hy.le]) (mul_nonneg ha.le hb.le)
  have hJ:1<slope p y:=by unfold slope;have h:(1:ℝ)<(1+y)/(1-y):=(lt_div_iff₀ ht).2 (by linarith);linarith only [h,mul_nonneg ht.le hd]
  have hJC:jC p y=(1-y)*slope p y:=by unfold jC slope;field_simp <;> ring
  refine ⟨h0,hK,hJ,hJC,?_⟩
  unfold eC;rw [hJC,show ((1-y)*slope p y)^2-(1-y)^2=(1-y)^2*(slope p y^2-1) by ring,sqrt_mul (sq_nonneg _),sqrt_sq ht.le]
lemma susy_exact {p y:ℝ} (hp:-1<p) (hn:p≤0) (hy:0<y) (hy':y<1) :
    susy p y=sphereSq p y*sqrt (slope p y^2-1) := by
  obtain ⟨hO,hK,hJ,_,_⟩:=compact_data hp hn hy hy'
  have H:=(equations hp hn hy.le hy').2.2
  have he:slope p y^2-1=orb p y^2*superW p y := by
    rw [hK];unfold sphereSq superW
    calc _ = y*warp p y*(1+p*f p y^3)*(1-p^2*f p y^3)/sig p y^3 := by linarith only [H]
         _ = _ := by ring
  rw [he,sqrt_mul (sq_nonneg _),sqrt_sq hO.le,←hK];unfold susy;ring
lemma cutoff_identity {p y:ℝ} (hp:-1<p) (hn:p≤0) (hy:0<y) (hy':y<1) :
    cutoff p y=(1-p*y)/d p y+(1-y)*regular p y := by
  obtain ⟨ho,hK,hJ,hjc,hec⟩:=compact_data hp hn hy hy'
  let s:=orb p y;let j:=slope p y;let b:=baseJ y;let w:=sqrt (j^2-1);let k:=sphereSq p y;let t:=1-y
  have ht:0<t:=sub_pos.mpr hy'
  have hj0:0<j:=lt_trans zero_lt_one hJ;have hw:0<j+w:=add_pos_of_pos_of_nonneg hj0 (sqrt_nonneg _)
  have hK0:s^2=k:=hK
  have hbs:0<s+b:=add_pos ho (div_pos (by positivity) ht)
  have hrc:radC p y=t*s:= by unfold s orb t;field_simp [ht.ne']
  have hbc:1+y=t*b:= by unfold b baseJ t;field_simp [ht.ne']
  have hsq:k-b^2=drift p y:=sub_square (d_pos hp hn hy'.le).ne' ht.ne'
  have hs:s-b=t*drift p y/(radC p y+(1+y)) := by
    rw [hrc,hbc,←hsq,←hK0];change s-b=t*(s^2-b^2)/(t*s+t*b);rw [←mul_add];field_simp;ring
  have hj:j-b=t*jcorr p y := by unfold j b slope baseJ t;ring
  have hk':k/j-b=t*(drift p y-(1+y)*jcorr p y)/jC p y := by
    have hA:k-b*j=drift p y-(1+y)*jcorr p y := by rw [←hsq,hbc];linear_combination -b*hj
    calc k/j-b = (k-b*j)/j := by field_simp <;> ring
         _ = _ := by rw [hA,hjc];change _=t*_/ (t*j);field_simp
  have htail:k/(2*j*(j+w)^2)= t*radC p y^2/(2*jC p y*(jC p y+eC p y)^2) := by
    rw [hrc,hjc,hec];change _=t*(t*s)^2/(2*(t*j)*(t*j+t*w)^2)
    rw [←mul_add,←hK0];change s^2/(2*j*(j+w)^2)=_;field_simp <;> ring
  have hroot:=sqrt_defect hJ
  change w-j+1/(2*j)= -1/(2*j*(j+w)^2) at hroot
  have hrat:=rational_remainder (d_pos hp hn hy'.le).ne' (d_pos hp hn (pow_le_one₀ hy.le hy'.le)).ne' ht.ne'
  rw [cutoff,bulk_integral hp hn hy.le hy',susy_exact hp hn hy hy'];unfold gh intrinsic
  change bulkPrimitive p y+(-3/2*k*j)+3/2*s+k*w=_
  unfold regular
  calc _ = (bulkPrimitive p y-k*j/2+b)+(3/2*(s-b)-(k/j-b)/2-k/(2*j*(j+w)^2)) := by
            linear_combination k*hroot
       _ = _ := by rw [hrat,hs,hk',htail];unfold t;ring
theorem dirichlet_limit {p:ℝ} (hp:-1<p) (hn:p≤0) :
    Tendsto (cutoff p) (𝓝[<] 1) (𝓝 ((1-p)/(1+p))) := by
  have hd:1+p≠0:=by linarith
  have hSc:radC p 1=2:=by norm_num [radC,sig,f,d]
  have hjc:jC p 1=2:=by norm_num [jC]
  have hEc:eC p 1=2:=by norm_num [eC,hjc]
  have hQ:ContinuousAt (fun y:ℝ=>(1-p*y)/d p y+(1-y)*regular p y) 1 := by
    have h₁:ContinuousAt (d p) 1:=by unfold d;fun_prop
    have h₂:ContinuousAt (jcorr p) 1:=by unfold jcorr d;fun_prop (disch:=simp [hd])
    have h₃:ContinuousAt (drift p) 1:=by unfold drift d;fun_prop (disch:=simp [hd])
    have h₄:ContinuousAt (radC p) 1:=by unfold radC sig f d;fun_prop (disch:=simp [hd])
    have Y:ContinuousAt (fun y:ℝ=>y) 1:=continuousAt_id
    have T:ContinuousAt (fun y:ℝ=>1-y) 1:=continuousAt_const.sub Y
    have A':ContinuousAt (fun y:ℝ=>1+y) 1:=continuousAt_const.add Y
    have h₅:ContinuousAt (jC p) 1:=A'.add ((T.pow 2).mul h₂)
    have h₆:ContinuousAt (eC p) 1:=continuous_sqrt.continuousAt.comp ((h₅.pow 2).sub (T.pow 2))
    have h₇:ContinuousAt (fun y=>3/2*drift p y/(radC p y+(1+y))) 1:=(continuousAt_const.mul h₃).div (h₄.add A') (by change radC p 1+(1+1)≠0;rw [hSc];norm_num)
    have h₈:ContinuousAt (fun y=>(drift p y-(1+y)*jcorr p y)/(2*jC p y)) 1:=(h₃.sub (A'.mul h₂)).div (continuousAt_const.mul h₅) (by change 2*jC p 1≠0;rw [hjc];norm_num)
    have h₉:ContinuousAt (fun y=>radC p y^2/(2*jC p y*(jC p y+eC p y)^2)) 1:=(h₄.pow 2).div ((continuousAt_const.mul h₅).mul ((h₅.add h₆).pow 2)) (by change 2*jC p 1*(jC p 1+eC p 1)^2≠0;rw [hjc,hEc];norm_num)
    exact ((continuousAt_const.sub (continuousAt_const.mul Y)).div h₁ (by simpa [d] using hd)).add (T.mul ((h₇.sub h₈).sub h₉))
  have H:=hQ.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simp only [mul_one,d,sub_self,zero_mul,add_zero] at H
  apply H.congr'
  have hL:∀ᶠ y:ℝ in 𝓝[<] 1,y<1:=self_mem_nhdsWithin
  have hR:∀ᶠ y:ℝ in 𝓝[<] 1,0<y:=nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [hL,hR] with y hy hy';exact (cutoff_identity hp hn hy' hy).symm
end AdS4CFT3.STU
