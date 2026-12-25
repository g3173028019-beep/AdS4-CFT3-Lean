import AdS4CFT3.RenyiFourGeometry
/-! # Which four-charge bolts are actually outer horizons?
The entire conventional trial-charge box 0<Δᵢ≤1, ∑Δᵢ=2 has positive
exterior for every replica q>0. Positivity and the charge sum *alone* do
not suffice: even at q=1 a rational counterexample has another real zero.
This is a domain test of the stated real Euclidean chart, not a claim that
the complexified SCFT lacks an analytic continuation there. -/
noncomputable section
namespace AdS4CFT3.Renyi.Four
open Real Filter Set
def e2(x:V):=x 0*x 1+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3+x 2*x 3
def e3(x:V):=x 0*x 1*x 2+x 0*x 1*x 3+x 0*x 2*x 3+x 1*x 2*x 3
def shape(x:V)(t:ℝ):=prod4 (fun i=>1+t*x i)
def gap(x:V)(t:ℝ):=shape x t-(1+t)^2
lemma scale_poly {x:V}(hx:∀i,0<x i)(t:ℝ):P (params x) (bolt x*(1+t))=bolt x^2*shape x t:=by
  have h(i:Fin 4):bolt x*(1+t)+params x i=(bolt x+params x i)*(1+t*x i):=by
    rw [offset hx];unfold params;field_simp [(hx i).ne'] <;> ring
  rw [←pbolt hx];unfold P shape prod4;simp only [h];ring
lemma scale_lapse {x:V}(hx:∀i,0<x i)(t:ℝ):
    lapse (params x) (bolt x*(1+t))=bolt x^2*gap x t/area (params x) (bolt x*(1+t)):=by rw [lapse,scale_poly hx,gap];ring
lemma gap_poly(x:V)(t:ℝ):
    gap x t=(sum4 x-2)*t+(e2 x-1)*t^2+e3 x*t^3+prod4 x*t^4:=by unfold gap shape sum4 prod4 e2 e3;ring
lemma gap_pos {x:V}(hx:∀i,0<x i)(hs:2<sum4 x)(h₂:1≤e2 x){t:ℝ}(ht:0<t):0<gap x t:=by
  have a:=hx 0;have b:=hx 1;have c:=hx 2;have d:=hx 3
  have p₂:=sub_nonneg.mpr h₂;have p₁:=sub_pos.mpr hs;rw [gap_poly];unfold e3 prod4;positivity
theorem outer {x:V}(hx:∀i,0<x i)(hs:2<sum4 x)(h₂:1≤e2 x){r:ℝ}(hr:bolt x<r):
    0<lapse (params x) r:=by
  let t:=(r-bolt x)/bolt x
  have ht:0<t:=div_pos (sub_pos.mpr hr) (hpos hx)
  have er:r=bolt x*(1+t):=by dsimp [t];field_simp [(hpos hx).ne'] <;> ring
  have hp:0<area (params x) r:=sqrt_pos.mpr (poly_pos hx hr.le)
  rw [er,scale_lapse hx,←er];exact div_pos (mul_pos (sq_pos_of_pos (hpos hx)) (gap_pos hx hs h₂ ht)) hp
lemma box_e2 {Δ:V}(hd:∀i,0<Δ i)(hu:∀i,Δ i≤1)(hs:sum4 Δ=2):1≤e2 Δ:=by
  have h(i:Fin 4):0≤Δ i*(1-Δ i):=mul_nonneg (hd i).le (sub_nonneg.mpr (hu i))
  have e:(sum4 Δ)^2-2*e2 Δ=(Δ 0)^2+(Δ 1)^2+(Δ 2)^2+(Δ 3)^2:=by unfold sum4 e2;ring
  rw [hs] at e;unfold sum4 at hs;linarith [h 0,h 1,h 2,h 3]
theorem outer_box {q:ℝ}(hq:0<q){Δ:V}(hd:∀i,0<Δ i)(hu:∀i,Δ i≤1)(hs:sum4 Δ=2){r:ℝ}(hr:bolt (flavor q Δ)<r):
    0<lapse (params (flavor q Δ)) r:=by
  have hh:=flavor_sum hq hs
  have hκ:1≤kappa q:=by unfold kappa;apply (le_div_iff₀ hq).2;linarith
  have he:e2 (flavor q Δ)=(kappa q)^2*e2 Δ:=by unfold e2 flavor;ring
  apply outer (flavor_pos hq hd) (by linarith [show 0<2/q by positivity]) _ hr
  rw [he];exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) (box_e2 hd hu hs)
def counter:V:=![125/32,1/32,1/32,1/32]
lemma counter_pos(i:Fin 4):0<counter i:=by fin_cases i <;> norm_num [counter]
theorem nonouter:sum4 counter=4 ∧ lapse (params counter) (5*bolt counter)<0 ∧
    ∃r:ℝ,5*bolt counter≤r ∧ lapse (params counter) r=0:=by
  have h4:gap counter 4<0:=by norm_num [gap,shape,prod4,counter]
  have h128:0<gap counter 128:=by norm_num [gap,shape,prod4,counter]
  have hp:=hpos counter_pos
  have er:5*bolt counter=bolt counter*(1+4):=by ring
  refine ⟨by norm_num [sum4,counter],?_,?_⟩
  · rw [er,scale_lapse counter_pos]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hp) h4)
      (sqrt_pos.mpr (poly_pos counter_pos (by linarith)))
  · have hc:Continuous (gap counter):=by unfold gap shape prod4;fun_prop
    obtain ⟨t,ht,he⟩:=intermediate_value_Icc (by norm_num:(4:ℝ)≤128) hc.continuousOn (show (0:ℝ)∈Icc (gap counter 4) (gap counter 128) from ⟨h4.le,h128.le⟩)
    refine ⟨bolt counter*(1+t),?_,?_⟩
    · nlinarith [mul_nonneg hp.le (sub_nonneg.mpr ht.1)]
    · rw [scale_lapse counter_pos,he];simp
end AdS4CFT3.Renyi.Four
