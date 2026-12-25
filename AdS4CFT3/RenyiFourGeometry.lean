import AdS4CFT3.RenyiChemicalExterior
/-! # Unequal flavor sources and the hyperbolic U(1)⁴ STU bolt
Hosseini–Toldo–Yaakov, arXiv:1912.04868 §3, in unit-AdS coordinates.
This constructs an actual four-field metric/gauge profile, solves its
horizon and temperature conditions, and derives the corresponding boundary
electric potentials. The four-electric-charge BPS ansatz is an input. -/
noncomputable section
namespace AdS4CFT3.Renyi.Four
open Real Filter Set
open scoped Topology
abbrev V:=Fin 4→ℝ
def prod4 (x:V):=x 0*x 1*x 2*x 3
def sum4 (x:V):=x 0+x 1+x 2+x 3
def P (b:V)(r:ℝ):=(r+b 0)*(r+b 1)*(r+b 2)*(r+b 3)
def dP (b:V)(r:ℝ):=(r+b 1)*(r+b 2)*(r+b 3)+(r+b 0)*(r+b 2)*(r+b 3)+
  (r+b 0)*(r+b 1)*(r+b 3)+(r+b 0)*(r+b 1)*(r+b 2)
def area (b:V)(r:ℝ):=sqrt (P b r)
def lapse (b:V)(r:ℝ):=(P b r-r^2)/area b r
def bolt (x:V):=sqrt (prod4 x)
def params (x:V):V:=fun i=>bolt x*(1/x i-1)
def source (x:V):V:=fun i=>(x i-1)/2
def gauge (b:V)(h:ℝ)(i:Fin 4)(r:ℝ):=(b i/(r+b i)-b i/(h+b i))/2
def scalarX (b:V)(i:Fin 4)(r:ℝ):=sqrt (area b r)/(r+b i)
def kappa(q:ℝ):=(q+1)/q
def flavor(q:ℝ)(Δ:V):V:=fun i=>kappa q*Δ i
lemma hpos {x:V}(hx:∀i,0<x i):0<bolt x:=sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)) (hx 3))
lemma hsq {x:V}(hx:∀i,0<x i):(bolt x)^2=prod4 x:=sq_sqrt (mul_pos (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)) (hx 3)).le
lemma offset {x:V}(hx:∀i,0<x i)(i:Fin 4):bolt x+params x i=bolt x/x i:=by unfold params;ring
lemma line_pos {x:V}(hx:∀i,0<x i){r:ℝ}(hr:bolt x≤r)(i:Fin 4):0<r+params x i:=
  (show 0<bolt x+params x i by rw [offset hx];exact div_pos (hpos hx) (hx i)).trans_le (by linarith)
lemma poly_pos {x:V}(hx:∀i,0<x i){r:ℝ}(hr:bolt x≤r):0<P (params x) r:=by
  exact mul_pos (mul_pos (mul_pos (line_pos hx hr 0) (line_pos hx hr 1)) (line_pos hx hr 2)) (line_pos hx hr 3)
lemma pbolt {x:V}(hx:∀i,0<x i):P (params x) (bolt x)=(bolt x)^2:=by
  unfold P;repeat rw [offset hx]
  have hp:=hsq hx;unfold prod4 at hp
  field_simp [(hx 0).ne',(hx 1).ne',(hx 2).ne',(hx 3).ne']
  linear_combination (bolt x)^2*hp
lemma area_bolt {x:V}(hx:∀i,0<x i):area (params x) (bolt x)=bolt x:=by rw [area,pbolt hx,sqrt_sq (hpos hx).le]
lemma dpoly (b:V)(r:ℝ):HasDerivAt (P b) (dP b r) r:=by
  have l(i:Fin 4):= (hasDerivAt_id' r).add_const (b i)
  apply ((((l 0).fun_mul (l 1)).fun_mul (l 2)).fun_mul (l 3)).congr_deriv
  unfold dP;ring
lemma logarithmic (b:V){r:ℝ}(hr:∀i,r+b i≠0):dP b r=P b r*sum4 (fun i=>1/(r+b i)):=by
  unfold dP P sum4;field_simp [hr] <;> ring
lemma dpoly_bolt {x:V}(hx:∀i,0<x i):dP (params x) (bolt x)=bolt x*sum4 x:=by
  have hp:=(hpos hx).ne'
  rw [logarithmic _ (fun i=>(line_pos hx le_rfl i).ne'),pbolt hx]
  unfold sum4;simp only [offset hx];field_simp [hp,(hx 0).ne',(hx 1).ne',(hx 2).ne',(hx 3).ne'] <;> ring
theorem temperature {x:V}(hx:∀i,0<x i):lapse (params x) (bolt x)=0 ∧
    HasDerivAt (lapse (params x)) (sum4 x-2) (bolt x):=by
  refine ⟨by rw [lapse,pbolt hx,sub_self,zero_div],?_⟩
  have h:=(dpoly (params x) (bolt x))
  have a:=h.sqrt (poly_pos hx le_rfl).ne'
  have hd:=(h.fun_sub ((hasDerivAt_id' (bolt x)).fun_pow 2)).fun_div a (sqrt_pos.mpr (poly_pos hx le_rfl)).ne'
  apply hd.congr_deriv
  rw [dpoly_bolt hx,pbolt hx,sqrt_sq (hpos hx).le];norm_num
  field_simp [(hpos hx).ne'] <;> ring
lemma flavor_pos {q:ℝ}(hq:0<q){Δ:V}(hΔ:∀i,0<Δ i)(i:Fin 4):0<flavor q Δ i:=by exact mul_pos (div_pos (by linarith) hq) (hΔ i)
lemma flavor_sum {q:ℝ}(hq:0<q){Δ:V}(hs:sum4 Δ=2):sum4 (flavor q Δ)-2=2/q:=by
  have h:sum4 (flavor q Δ)=kappa q*sum4 Δ:=by unfold sum4 flavor;ring
  rw [h,hs];unfold kappa;field_simp [hq.ne'];ring
theorem replica_period {q:ℝ}(hq:0<q){Δ:V}(hd:∀i,0<Δ i)(hs:sum4 Δ=2):
    4*π/deriv (lapse (params (flavor q Δ))) (bolt (flavor q Δ))=2*π*q:=by
  rw [(temperature (flavor_pos hq hd)).2.deriv,flavor_sum hq hs];field_simp [hq.ne'] <;> norm_num
lemma gauge_horizon(b:V)(h:ℝ)(i:Fin 4):gauge b h i h=0:=by simp [gauge]
theorem holonomy {x:V}(hx:∀i,0<x i)(i:Fin 4):
    Tendsto (gauge (params x) (bolt x) i) atTop (𝓝 (source x i)):=by
  have hi:=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (params x i) tendsto_id)
  have d: Tendsto (fun r:ℝ=>params x i/(r+params x i)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using hi.const_mul (params x i)
  have he:(0-params x i/(bolt x+params x i))/2=source x i:=by rw [offset hx];unfold params source;field_simp [(hx i).ne',(hpos hx).ne'] <;> ring
  rw [←he];exact (d.sub_const _).div_const 2
theorem maxwell_flux {x:V}(hx:∀i,0<x i){r:ℝ}(hr:bolt x≤r)(i:Fin 4):
    area (params x) r/(scalarX (params x) i r)^2*deriv (gauge (params x) (bolt x) i) r= -params x i/2:=by
  have hp:0<area (params x) r:=sqrt_pos.mpr (poly_pos hx hr)
  have hl:=(line_pos hx hr i).ne'
  have hd:=((((hasDerivAt_const r (params x i)).fun_div ((hasDerivAt_id' r).add_const (params x i)) hl).sub_const (params x i/(bolt x+params x i))).div_const 2)
  unfold gauge;rw [hd.deriv];unfold scalarX
  rw [div_pow,sq_sqrt hp.le];field_simp [hp.ne',hl] <;> ring
end AdS4CFT3.Renyi.Four
