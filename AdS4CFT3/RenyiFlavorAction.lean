import AdS4CFT3.RenyiFlavorMoments
import AdS4CFT3.RenyiMatrixModel
/-! # Physical variables and normalized unequal-flavor supersymmetric Rényi functional
The continuum input is the individual chiral interaction polynomials of
Hosseini–Toldo–Yaakov (2.23). The endpoint topology, variational saddle,
probability normalization, and integral yielding its free energy are proved. -/
noncomputable section
namespace AdS4CFT3.Renyi.FlavorMatrix
open Real Filter Set MeasureTheory
def squash(q:ℝ):=sqrt q
def Qs(q:ℝ):=2*Renyi.ω q
def α(k q:ℝ):=k*Qs q/(2*squash q)
def B(q:ℝ):=π^2*squash q*(Qs q)^3/4
def γ(p:Trial)(k q:ℝ):=π*(Qs q)^2*sqrt (2*k)*sqrt (product p)/2
def width(p:Trial)(k q:ℝ):=γ p k q/α k q
def amplitude(p:Trial)(k q:ℝ):=γ p k q/(2*B q)
def pref(p:Trial)(k q:ℝ):=width p k q*γ p k q^2/(4*B q)
def physY(p:Trial)(k q:ℝ)(y:ℝ→ℝ)(t:ℝ):=amplitude p k q*y (t/width p k q)
def physV(p:Trial)(k q:ℝ)(v:ℝ→ℝ)(t:ℝ):=π*squash q*Qs q*v (t/width p k q)
def action(p:Trial)(k q:ℝ)(ρ δ:ℝ→ℝ):=∫t:ℝ,k/(2*π*(squash q)^2)*t*ρ t*δ t+
    (squash q*(Qs q)^3*π^2/16)*(ρ t)^2*(
      poly (p.a+p.d) (p.a-p.d) (δ t/(π*squash q*Qs q))+
      poly (p.b+p.c) (p.b-p.c) (δ t/(π*squash q*Qs q)))
def value(p:Trial)(k q:ℝ):=action p k q (physY p k q (density p)) (physV p k q (phase p))
lemma spos {q:ℝ}(hq:0<q):0<squash q:=sqrt_pos.mpr hq
lemma Qpos {q:ℝ}(hq:0<q):0<Qs q:=mul_pos (by norm_num) (Renyi.ω_pos hq)
lemma αpos {k q:ℝ}(hk:0<k)(hq:0<q):0<α k q:=by unfold α;have h:=spos hq;have t:=Qpos hq;positivity
lemma Bpos {q:ℝ}(hq:0<q):0<B q:=by unfold B;have h:=spos hq;have t:=Qpos hq;positivity
lemma γpos(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q):0<γ p k q:=by unfold γ;have h:=Qpos hq;have t:=Ppos p;positivity
lemma width_pos(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q):0<width p k q:=div_pos (γpos p hk hq) (αpos hk hq)
lemma pref_pos(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q):0<pref p k q:=by unfold pref;have h:=width_pos p hk hq;have g:=γpos p hk hq;have t:=Bpos hq;positivity
lemma normal_scale(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q):width p k q*amplitude p k q*mass p=1:=by
  have Q:=Qpos hq;have b:=spos hq;have h:=Ppos p
  have c:0<2*k:=by positivity
  unfold width amplitude γ α B mass
  field_simp [Q.ne',b.ne',h.ne',pi_ne_zero,hk.ne']
  ring_nf
  <;> simp [mul_pow,sq_sqrt c.le,sq_sqrt h.le,sq_sqrt hk.le,sq_sqrt (show 0≤(2:ℝ) by norm_num)] <;> ring
lemma chart_mass(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q)(y:ℝ→ℝ):
    (∫t,physY p k q y t)=width p k q*amplitude p k q*∫x,y x:=by
  rw [Renyi.Matrix.jacobian (width_pos p hk hq)];unfold physY
  simp_rw [mul_div_cancel_left₀ _ (width_pos p hk hq).ne',←mul_assoc];rw [integral_const_mul]
lemma chart_action(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q)(y v:ℝ→ℝ):
    action p k q (physY p k q y) (physV p k q v)=pref p k q*(∫x,cost p x (y x) (v x)):=by
  have t:=(width_pos p hk hq).ne'
  have g:=(γpos p hk hq).ne';have a:=(αpos hk hq).ne';have b:=(Bpos hq).ne';have Q:=(Qpos hq).ne';have s:=(spos hq).ne'
  unfold action;rw [Renyi.Matrix.jacobian (width_pos p hk hq),←integral_const_mul]
  apply integral_congr_ae;apply Eventually.of_forall;intro x
  simp only [physY,physV,mul_div_cancel_left₀ _ t,show ∀u:ℝ,π*squash q*Qs q*u/(π*squash q*Qs q)=u from fun u=>mul_div_cancel_left₀ u (mul_ne_zero (mul_ne_zero pi_ne_zero s) Q),chirals]
  change _=pref p k q*cost p x (y x) (v x)
  have aa:k/(2*π*squash q^2)*(π*squash q*Qs q)=α k q:=by unfold α;field_simp [s,pi_ne_zero] <;> ring
  have bb:squash q*(Qs q)^3*π^2/16*4=B q:=by unfold B;ring
  calc _=width p k q*((k/(2*π*squash q^2)*(π*squash q*Qs q))*(width p k q*x)*(amplitude p k q*y x)*v x+
    (squash q*(Qs q)^3*π^2/16*4)*(amplitude p k q*y x)^2*D p (v x)):=by ring
       _=_:=by rw [aa,bb];unfold pref cost amplitude width;field_simp [a,b] <;> ring
theorem physical(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q):
    (∫t,physY p k q (density p) t)=1 ∧ value p k q=2*γ p k q/3:=by
  constructor
  · rw [chart_mass p hk hq,normalization,normal_scale p hk hq]
  · rw [value,chart_action p hk hq,saddle_value]
    have h:=normal_scale p hk hq
    unfold pref amplitude at *;have b:=(Bpos hq).ne'
    field_simp [b] at h ⊢
    linear_combination (norm:=ring_nf) (γ p k q)*h
theorem physical_minmax(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q){y v:ℝ→ℝ}(hy:∀x,0≤y x)(hv:∀x,v x∈Icc (-p.b) p.d)
    (hi:Integrable y)(hn:(∫t,physY p k q y t)=1)
    (iv:Integrable (fun x=>cost p x (density p x) (v x)))(iy:Integrable (fun x=>cost p x (y x) (phase p x))):
    action p k q (physY p k q (density p)) (physV p k q v)≤value p k q ∧
    value p k q≤action p k q (physY p k q y) (physV p k q (phase p)):=by
  rw [chart_mass p hk hq] at hn
  have hm:(∫x,y x)=mass p:=by
    have h:=normal_scale p hk hq
    exact mul_left_cancel₀ (mul_ne_zero (width_pos p hk hq).ne' (div_pos (γpos p hk hq) (mul_pos (by norm_num) (Bpos hq))).ne') (hn.trans h.symm)
  have H:=global p hy hv hi hm iv iy
  unfold value;rw [chart_action p hk hq,chart_action p hk hq,chart_action p hk hq,saddle_value]
  exact ⟨mul_le_mul_of_nonneg_left H.1 (pref_pos p hk hq).le,mul_le_mul_of_nonneg_left H.2 (pref_pos p hk hq).le⟩
end AdS4CFT3.Renyi.FlavorMatrix
