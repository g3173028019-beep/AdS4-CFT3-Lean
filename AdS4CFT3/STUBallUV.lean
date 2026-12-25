import AdS4CFT3.STUBallBPS
import Mathlib.Analysis.InnerProductSpace.Calculus
/-! # Smooth center, conformal infinity and scalar source of the STU filling
The radial coordinate used at infinity agrees with Fefferman–Graham gauge
through the two scalar coefficients in alternate quantization. -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set
open scoped Topology ContDiff
abbrev E4:=EuclideanSpace ℝ (Fin 4)
lemma ball_smooth {p:ℝ} (hp:-1<p) (hn:p≤0) :
    ContDiffOn ℝ ∞ (fun x:E4=>warp p (‖x‖^2)) (Metric.ball 0 1) ∧
    ContDiffOn ℝ ∞ (fun x:E4=>f p (‖x‖^2)) (Metric.ball 0 1) ∧
    (∀x:E4,‖x‖<1→0<warp p (‖x‖^2)) ∧ warp p 0=4*(1+p) := by
  have hq (x:E4) (hx:x∈Metric.ball 0 1) : ‖x‖^2<1 := pow_lt_one₀ (norm_nonneg _) (by simpa using hx) (by decide)
  refine ⟨?_,?_,?_,by simp [warp,d]⟩
  · intro x hx;have hy:=hq x hx;have H:=d_pos hp hn hy.le
    have ht:=sub_pos.mpr hy
    have hva:ContDiffAt ℝ ∞ (warp p) (‖x‖^2) := by unfold warp d at *;fun_prop (disch:=positivity)
    exact (hva.comp x (contDiff_norm_sq ℝ).contDiffAt).contDiffWithinAt
  · intro x hx;have H:=d_pos hp hn (hq x hx).le
    have hva:ContDiffAt ℝ ∞ (f p) (‖x‖^2) := by unfold f d at *;fun_prop (disch:=positivity)
    exact (hva.comp x (contDiff_norm_sq ℝ).contDiffAt).contDiffWithinAt
  · intro x hx;have hy:‖x‖^2<1:=pow_lt_one₀ (norm_nonneg _) hx (by decide)
    rw [warp_factor (d_pos hp hn hy.le).ne'];exact div_pos (mul_pos (by norm_num) (sig_pos hp hn (sq_nonneg _) hy.le)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.ne.symm))
lemma infinity_metric {p:ℝ} (hp:-1<p) :
    Tendsto (fun y:ℝ=>((1-y)/2)^2*warp p y) (𝓝[<] 1) (𝓝 1) := by
  have hd:1+p≠0:=by linarith
  have h:ContinuousAt (fun y=> (1+p)*(1+p*y^2)/(d p y)^2) 1:=by unfold d;fun_prop (disch:=simp [hd])
  have H:=h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simp only [one_pow,mul_one,d] at H
  have he:(1+p)*(1+p)/(1+p)^2=1:=by field_simp <;> ring
  rw [he] at H;apply H.congr'
  filter_upwards [show ∀ᶠ y:ℝ in 𝓝[<] 1,y<1 from self_mem_nhdsWithin] with y hy
  unfold warp d;have h1:=sub_ne_zero.mpr hy.ne.symm
  by_cases hh:1+p*y=0
  · simp [hh]
  · field_simp <;> ring
def rad (q:ℝ):=(1-q)/(1+q)
def den (p q:ℝ):=(1+p)+2*(1-p)*q+(1+p)*q^2
def uv (p q:ℝ):=4*q/den p q
def A (p:ℝ):=4/(1+p)
def B (p:ℝ):= -8*(1-p)/(1+p)^2
lemma fg_eq {p q:ℝ} (hq:1+q≠0) (hd:den p q≠0) : f p ((rad q)^2)=uv p q := by
  have hD:(1+p*(rad q)^2)*(1+q)^2=den p q := by unfold rad den;field_simp [hq] <;> ring
  have hN:(1-(rad q)^2)*(1+q)^2=4*q := by unfold rad;field_simp [hq] <;> ring
  have h0:1+p*(rad q)^2≠0 := by intro he;rw [he,zero_mul] at hD;exact hd hD.symm
  unfold f d uv;apply (div_eq_div_iff h0 hd).mpr
  rw [←hD,←hN];ring
lemma uv_coefficients {p:ℝ} (hp:-1<p) :
    Tendsto (fun q:ℝ=>f p ((rad q)^2)/q) (𝓝[>] 0) (𝓝 (A p)) ∧
    Tendsto (fun q:ℝ=>(f p ((rad q)^2)-A p*q)/q^2) (𝓝[>] 0) (𝓝 (B p)) := by
  have h1:0<1+p:=by linarith
  have hc:Continuous (den p):=by unfold den;fun_prop
  have hD:∀ᶠ q:ℝ in 𝓝[>] 0,den p q≠0 := (hc.continuousAt.eventually_ne (x:=0) (by simpa [den] using h1.ne')).filter_mono nhdsWithin_le_nhds
  have hq:∀ᶠ q:ℝ in 𝓝[>] 0,0<q:=self_mem_nhdsWithin
  have H:ContinuousAt (fun q:ℝ=>4/den p q) 0 := by fun_prop (disch:=simp [den,h1.ne'])
  have J:ContinuousAt (fun q:ℝ=> -4*(2*(1-p)+(1+p)*q)/((1+p)*den p q)) 0 := by fun_prop (disch:=simp [den,h1.ne'])
  have he₁:(4/den p 0)=A p := by simp [den,A]
  have he₂:-4*(2*(1-p)+(1+p)*0)/((1+p)*den p 0)=B p := by simp [den,B];ring
  constructor
  · apply (he₁ ▸ H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).congr'
    filter_upwards [hD,hq] with q hd hq';rw [fg_eq (by positivity) hd];unfold uv;field_simp
  · apply (he₂ ▸ J.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).congr'
    filter_upwards [hD,hq] with q hd hq';rw [fg_eq (by positivity) hd];unfold uv A;field_simp;unfold den;ring
def alpha (u:ℝ) := scal (C u) (A (parm u))
def alphat (u:ℝ) := scal (Ct u) (A (parm u))
def beta (u:ℝ) := scal (C u) (B (parm u))
def betat (u:ℝ) := scal (Ct u) (B (parm u))
def charge (u:ℝ) : Triple := fun i=>(alpha u i-alphat u i)/8
lemma physical_sources {u:ℝ} (hu:|u|<1) :
    charge u= ![Complex.I*(source u:ℝ)/4,Complex.I*(source u:ℝ)/4,0] := by
  have h1:0<1-u^2:=sub_pos.mpr (by rw [←sq_abs];exact pow_lt_one₀ (abs_nonneg _) hu (by decide))
  have h2:0<1-u^4:=by have hh := (p_range hu).1;unfold parm at hh;linarith
  have h1c:(1-(u:ℂ)^2)≠0:=by exact_mod_cast h1.ne'
  have h2c:(1-(u:ℂ)^4)≠0:=by exact_mod_cast h2.ne'
  funext i;fin_cases i <;> simp [charge,alpha,alphat,C,Ct,scal,A,parm,source] <;> push_cast <;> field_simp [h1c,h2c] <;> ring_nf <;> field_simp [h1c,h2c] <;> ring
end AdS4CFT3.STU
