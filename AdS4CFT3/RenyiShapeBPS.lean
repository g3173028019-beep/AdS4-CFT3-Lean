import AdS4CFT3.RenyiBrownYork
/-! # Exact regular all-replica BPS shape fluctuation in AdS₄
In arXiv:2203.15028 (58),(60),(62), d=3,L=1, the ODE is
(r²G v′)′=r²v/G. For G=r²−(1+M/r)² and W=(r+M)/r² it factors:
G(W′+2W/r)+W²−1=0. We construct the normalized positive BPS solution,
including its regular singular horizon, without presuming a value of β.
The reduced shape ODE is a physical interface, not the anticipated answer. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape
open Real Filter Set MeasureTheory
open scoped Topology
def m(H:ℝ):=H*(H-1)
def exponent(H:ℝ):=1/(2*(2*H-1))
def W(M r:ℝ):=(r+M)/r^2
def G(H:ℝ):=f (m H) (m H)
def D(M u:ℝ):=1-u^2*(1+M*u)^2
def den(H u:ℝ):=(1+(H-1)*u)*(1+u+m H*u^2)
def reg(H u:ℝ):=(exponent H*H+(2*exponent H*H^2-1)*u-exponent H*H*(H-1)^2*u^2)/den H u
def primitive(H u:ℝ):=∫t in (0:ℝ)..u,reg H t
def V(H u:ℝ):=(1-H*u)^(exponent H)*exp (primitive H u)
def radial(H r:ℝ):=V H (1/r)
def logU(H u:ℝ):= -u*(1+m H*u)/D (m H) u
lemma m_same(H:ℝ):m H=charge H:=rfl
lemma factorizable(M:ℝ){r:ℝ}(hr:0<r):
    f M M r+r^2*(W M r)^2=r^2:=by unfold f W;field_simp [hr.ne'] <;> ring
lemma horizon_exponent {q:ℝ}(hq:0<q):exponent (h q)=q/2:=by unfold exponent h;field_simp [hq.ne'] <;> ring
lemma exp_pos' {H:ℝ}(hH:1/2<H):0<exponent H:=one_div_pos.mpr (mul_pos (by norm_num) (by linarith))
lemma fact(H u:ℝ):D (m H) u=(1-H*u)*den H u:=by unfold D den m;ring
lemma den_pos {H u:ℝ}(hH:1/2<H)(hu:0≤u)(hB:u≤1/H):0<den H u:=by
  have hp:0<H:=by linarith
  have hh:= (le_div_iff₀ hp).mp hB
  have bs:0<1+(H-1)*u:=by
    rcases le_or_gt 1 H with hi|hi
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hi) hu]
    · have e:0≤(1-H)*(1/H-u):=mul_nonneg (by linarith) (sub_nonneg.mpr hB)
      have m:0<1+(H-1)/H:=by field_simp [hp.ne'];linarith
      have lb:=mul_le_mul_of_nonpos_left hB (show H-1≤0 by linarith)
      have eq:(H-1)/H=(H-1)*(1/H):=by ring
      rw [eq] at m;linarith only [m,lb]
  have q:0<1+m H*u:=by
    rcases le_or_gt 1 H with hi|hi
    · unfold m;nlinarith only [mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hi)) hu]
    · have z:=mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr hh);unfold m;nlinarith only [z,hp]
  unfold den;apply mul_pos bs;nlinarith only [mul_nonneg hu q.le]
lemma near_pos {H u:ℝ}(hH:1/2<H)(hu:0≤u)(hB:u<1/H):0<D (m H) u:=by
  rw [fact];apply mul_pos _ (den_pos hH hu hB.le)
  have hp:0<H:=by linarith
  have hz:=(lt_div_iff₀ hp).mp hB
  rw [mul_comm] at hz;exact sub_pos.mpr hz
lemma remove_pole {H u:ℝ}(hH:1/2<H)(hu:0≤u)(hB:u<1/H):
    -exponent H*H/(1-H*u)+reg H u=logU H u:=by
  have t:0<1-H*u:=by have z:=(lt_div_iff₀ (by linarith:0<H)).mp hB;linarith
  have d:=den_pos hH hu hB.le
  have h2:2*H-1≠0:=by linarith
  unfold logU reg;rw [fact];field_simp [t.ne',d.ne'];unfold exponent den m;field_simp [h2] <;> ring
lemma reg_cont {H u:ℝ}(hH:1/2<H)(hu:0≤u)(hB:u≤1/H):ContinuousAt (reg H) u:=by
  have hd:den H u≠0:=(den_pos hH hu hB).ne'
  have hc:Continuous (den H):=by unfold den;fun_prop
  unfold reg;fun_prop (disch:=assumption)
lemma primD {H u:ℝ}(hH:1/2<H)(hu:0≤u)(hB:u≤1/H):HasDerivAt (primitive H) (reg H u) u:=by
  have c:ContinuousOn (reg H) (Icc 0 u):=fun t ht=>(reg_cont hH ht.1 (ht.2.trans hB)).continuousWithinAt
  have hi:IntervalIntegrable (reg H) volume 0 u:=by apply ContinuousOn.intervalIntegrable;simpa only [uIcc_of_le hu] using c
  have hm:Measurable (reg H):=by unfold reg den;fun_prop
  exact intervalIntegral.integral_hasDerivAt_right hi hm.stronglyMeasurable.stronglyMeasurableAtFilter (reg_cont hH hu hB)
lemma Vzero(H:ℝ):V H 0=1:=by simp [V,primitive]
lemma Vpos {H u:ℝ}(hH:1/2<H)(hB:u<1/H):0<V H u:=by
  have h:0<1-H*u:=by have z:=(lt_div_iff₀ (by linarith:0<H)).mp hB;linarith
  exact mul_pos (rpow_pos_of_pos h _) (exp_pos _)
theorem VD {H u:ℝ}(hH:1/2<H)(hu:0≤u)(hB:u<1/H):HasDerivAt (V H) (logU H u*V H u) u:=by
  have h:0<1-H*u:=by have z:=(lt_div_iff₀ (by linarith:0<H)).mp hB;linarith
  have d:=(((hasDerivAt_id' u).const_mul H).const_sub 1).rpow_const (p:=exponent H) (Or.inl h.ne')
  have e:=(primD hH hu hB.le).exp
  apply (d.fun_mul e).congr_deriv
  rw [←remove_pole hH hu hB,V,rpow_sub h _ _,rpow_one];field_simp [h.ne'] <;> ring
lemma cutoff_ratio {H:ℝ}(hH:1/2<H):
    Tendsto (fun u=>V H u/(1-H*u)^(exponent H)) (𝓝[<] (1/H)) (𝓝 (exp (primitive H (1/H)))):=by
  have hp:0<H:=by linarith
  have e:ContinuousAt (fun u=>exp (primitive H u)) (1/H):=Real.continuous_exp.continuousAt.comp (primD hH (one_div_pos.mpr hp).le le_rfl).continuousAt
  apply (e.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  change u<1/H at hu
  have h:0<1-H*u:=by have z:=(lt_div_iff₀ hp).mp hu;rw [mul_comm] at z;exact sub_pos.mpr z
  exact (mul_div_cancel_left₀ _ (rpow_pos_of_pos h (exponent H)).ne').symm
end AdS4CFT3.Renyi.Shape
