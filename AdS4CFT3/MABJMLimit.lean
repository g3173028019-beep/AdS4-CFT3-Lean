import AdS4CFT3.MABJMUnstableRay
import Mathlib.Topology.Order.MonotoneConvergence
/-! Any complete BPS trajectory lying in the closed chamber and touching
its interior has exactly the two AdS endpoints. In particular a
monotone flow cannot terminate at another limiting scalar value. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

theorem convergent_derivative_zero {f g:ℝ→ℝ}{l d:ℝ}
    (hf:∀r,HasDerivAt f (g r) r)(hl:Tendsto f atTop (𝓝 l))
    (hd:Tendsto g atTop (𝓝 d)):d=0:=by
  by_contra h
  have p : 0 < |d|:=abs_pos.mpr h
  obtain ⟨a,ha⟩:=Metric.tendsto_atTop.mp hl (|d|/4) (by positivity)
  obtain ⟨b,hb⟩:=Metric.tendsto_atTop.mp hd (|d|/4) (by positivity)
  let r:=max a b
  have hr:a≤r:=le_max_left _ _
  have hbr:b≤r:=le_max_right _ _
  have c1:=ha r hr
  have c2:=ha (r+1) (by linarith)
  obtain ⟨c,hc,he⟩:=exists_hasDerivAt_eq_slope f g (show r<r+1 by linarith)
    ((continuous_iff_continuousAt.mpr (fun x=> (hf x).continuousAt)).continuousOn) (fun x _=>hf x)
  have c3:=hb c (hbr.trans hc.1.le)
  rw [show r+1-r=1 by ring,div_one] at he
  rw [Real.dist_eq] at c1 c2 c3
  have e1 : |g c| < |d|/2:=by
    rw [he]
    calc
      |f (r+1)-f r|=|(f (r+1)-l)-(f r-l)|:=by ring_nf
      _≤|f (r+1)-l|+|f r-l|:=abs_sub _ _
      _ < |d|/2:=by linarith
  have e2 : |d| ≤ |g c-d|+|g c|:=by
    calc
      |d|=|g c-(g c-d)|:=by ring_nf
      _≤|g c|+|g c-d|:=abs_sub _ _
      _=_:=by ring
  linarith

theorem convergent_derivative_zero_bot {f g:ℝ→ℝ}{l d:ℝ}
    (hf:∀r,HasDerivAt f (g r) r)(hl:Tendsto f atBot (𝓝 l))
    (hd:Tendsto g atBot (𝓝 d)):d=0:=by
  have h:=convergent_derivative_zero (f:=fun x=>f (-x)) (g:=fun x=> -g (-x))
    (fun x=>by
      convert (hf (-x)).comp x ((hasDerivAt_id x).neg) using 1 <;> first | rfl | ring)
    (hl.comp tendsto_neg_atTop_atBot) (hd.comp tendsto_neg_atTop_atBot).neg
  linarith

theorem limit_chamber {α:Type*}{L:Filter α}[NeBot L]{T X:α→ℝ}{t x:ℝ}
    (h:∀r,chamber (T r) (X r))(ht:Tendsto T L (𝓝 t))(hx:Tendsto X L (𝓝 x)):
    chamber t x:=by
  have lo:warner≤t:=le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun r=>(h r).1.1)
  have hi:t≤0:=le_of_tendsto' ht (fun r=>(h r).1.2)
  have nn:0≤x:=le_of_tendsto_of_tendsto' tendsto_const_nhds hx (fun r=>(h r).2.1)
  have hn:ContinuousAt nullcline t:=(nullcline_deriv (by linarith)).continuousAt
  exact ⟨⟨lo,hi⟩,⟨nn,le_of_tendsto_of_tendsto' hx (hn.tendsto.comp ht) (fun r=>(h r).2.2)⟩⟩

theorem flow_limit {α:Type*}{L:Filter α}{T X:α→ℝ}{t x:ℝ}
    (h:chamber t x)(ht:Tendsto T L (𝓝 t))(hx:Tendsto X L (𝓝 x)):
    Tendsto (fun r=>flowT (T r) (X r)) L (𝓝 (flowT t x)) ∧
    Tendsto (fun r=>flowX (T r) (X r)) L (𝓝 (flowX t x)):=by
  have lo: -1<t:=warner_range.1.trans_le h.1.1
  have hi:=h.1.2
  have p:0<1-t^2:=by nlinarith [mul_pos (show 0<1+t by linarith) (show 0<1-t by linarith)]
  have q:1-x≠0:=by linarith [h.2.2,(nullcline_bounds h.1).2]
  have k:ContinuousAt K t:=(K_deriv (abs_lt.mpr ⟨lo,by linarith⟩)).continuousAt
  have kt:=k.tendsto.comp ht
  have one: Tendsto (fun r:α=> (1:ℝ)) L (𝓝 1):=tendsto_const_nhds
  have two: Tendsto (fun r:α=> (2:ℝ)) L (𝓝 2):=tendsto_const_nhds
  unfold flowT flowX F H
  exact ⟨((((one.sub (ht.pow 2)).neg).mul ((kt.div (one.sub hx) q).mul
      ((two.mul (ht.sub (ht.pow 2))).add (hx.mul ((one.sub ht).pow 3))))).div_const 2),
    (two.mul hx).mul (kt.mul ((two.mul ((ht.pow 3).sub one)).add ((one.sub ht).pow 3)))⟩

#print axioms convergent_derivative_zero
#print axioms flow_limit
end AdS4CFT3.MABJM
