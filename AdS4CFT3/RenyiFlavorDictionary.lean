import AdS4CFT3.RenyiFlavorAction
import AdS4CFT3.RenyiFourCounterterm
/-! # Flavored supersymmetric Rényi, from independent four-field cutoffs
and an unequal-charge ABJM matrix saddle
The replica path holds trial charges fixed, not all four boundary potentials.
On the conventional positive trial box, the STU bolt is indeed outer.
The matrix model input is the principal-branch continuum localization
functional; the bulk input is the four-charge BPS STU ansatz. Neither finite-N
equality nor complex saddles outside the real chart is claimed. -/
noncomputable section
namespace AdS4CFT3.Renyi.Flavored
open Real Filter Set Four FlavorMatrix
open scoped Topology
def trials(p:Trial):V:=![p.a,p.b,p.c,p.d]
lemma trials_pos(p:Trial)(i:Fin 4):0<trials p i:=by
  have a:=p.pb.trans p.ab;have b:=p.pb;have c:=p.pd.trans p.cd;have d:=p.pd
  fin_cases i <;> simpa [trials]
lemma trials_sum(p:Trial):sum4 (trials p)=2:=by simpa [sum4,trials] using p.sum
lemma trials_prod(p:Trial):prod4 (trials p)=product p:=by rfl
lemma trials_box(p:Trial)(ha:p.a≤1)(hc:p.c≤1)(i:Fin 4):trials p i≤1:=by
  have b:=p.ab.le.trans ha;have d:=p.cd.le.trans hc;fin_cases i <;> simpa [trials]
def cutoff(q L G:ℝ)(x:V)(c:ℝ×ℝ):=2*π*q*Harea c.2*L^2/(8*π*G)*total x c.1
lemma box_condition {q:ℝ}(hq:0<q){Δ:V}(hd:∀i,0<Δ i)(hu:∀i,Δ i≤1)(hs:sum4 Δ=2):1≤e2 (flavor q Δ):=by
  have hκ:1≤kappa q:=by unfold kappa;apply (le_div_iff₀ hq).2;linarith
  rw [show e2 (flavor q Δ)=(kappa q)^2*e2 Δ by unfold e2 flavor;ring]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) (box_e2 hd hu hs)
lemma action_cut {q:ℝ}(hq:0<q){Δ:V}(hd:∀i,0<Δ i)(hs:sum4 Δ=2)(he:1≤e2 (flavor q Δ))(L G:ℝ):
    Tendsto (cutoff q L G (flavor q Δ)) (atTop ×ˢ atTop) (𝓝 (q*bolt (flavor q Δ)*roundF L G)):=by
  have t:=flavor_sum hq hs
  have hB:=action_limit (flavor_pos hq hd) (by linarith [show 0<2/q by positivity]) he
  have hA:Tendsto (fun c:ℝ×ℝ=>Harea c.2) (atTop ×ˢ atTop) (𝓝 (-2*π)):=Harea_limit.comp tendsto_snd
  have hR:Tendsto (fun c:ℝ×ℝ=>total (flavor q Δ) c.1) (atTop ×ˢ atTop) _:=hB.comp tendsto_fst
  have H:=((hA.const_mul (2*π*q)).mul_const (L^2)).div_const (8*π*G) |>.mul hR
  have e:2*π*q*(-2*π)*L^2/(8*π*G)*(-bolt (flavor q Δ))=q*bolt (flavor q Δ)*roundF L G:=by
    unfold roundF;by_cases h:G=0 <;> simp [h];field_simp [pi_ne_zero,h] <;> ring
  rw [←e];exact H
lemma mapped_bolt {q:ℝ}(hq:0<q)(Δ:V):bolt (flavor q Δ)=(kappa q)^2*sqrt (prod4 Δ):=by
  have e:prod4 (flavor q Δ)=((kappa q)^2)^2*prod4 Δ:=by unfold prod4 flavor;ring
  rw [bolt,e,sqrt_mul (sq_nonneg _),sqrt_sq (sq_nonneg _)]
lemma squashing {q:ℝ}(hq:0<q):Qs q^2=q*(kappa q)^2:=by unfold Qs;rw [mul_pow,ω_sq hq];unfold kappa;field_simp [hq.ne'] <;> ring
lemma field_value(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q):
    value p k q=q*(kappa q)^2*(π*sqrt (2*k)/3)*sqrt (product p):=by
  rw [(physical p hk hq).2,γ,squashing hq];ring
theorem matched(p:Trial){k N:ℕ}(hk:0<k){R ell q:ℝ}(hR:0<R)(he:0<ell)(hq:0<q)
    (hOuter:1≤e2 (flavor q (trials p)))(hflux:(6/R)*(R^7*Gravity.unitLensVolume k)=(2*π*ell)^6*N):
    Tendsto (cutoff q (R/2) (Gravity.reducedNewton ell R k) (flavor q (trials p))) (atTop ×ˢ atTop)
      (𝓝 (((N:ℝ)*sqrt N)*value p k q)):=by
  have h:=action_cut hq (trials_pos p) (trials_sum p) hOuter (R/2) (Gravity.reducedNewton ell R k)
  rw [mapped_bolt hq,trials_prod,m2_scale hk hR he hflux] at h
  rw [field_value p (by exact_mod_cast hk) hq];convert h using 2 <;> ring
theorem matched_box(p:Trial){k N:ℕ}(hk:0<k){R ell q:ℝ}(hR:0<R)(he:0<ell)(hq:0<q)
    (ha:p.a≤1)(hc:p.c≤1)(hflux:(6/R)*(R^7*Gravity.unitLensVolume k)=(2*π*ell)^6*N):
    Tendsto (cutoff q (R/2) (Gravity.reducedNewton ell R k) (flavor q (trials p))) (atTop ×ˢ atTop)
      (𝓝 (((N:ℝ)*sqrt N)*value p k q)):=matched p hk hR he hq (box_condition hq (trials_pos p) (trials_box p ha hc) (trials_sum p)) hflux
theorem flavored_replica(p:Trial){k q:ℝ}(hk:0<k)(hq:0<q)(hu:q≠1):
    renyi (value p k) q=finitePart q (4*sqrt (product p)*(π*sqrt (2*k)/3)):=by
  unfold renyi;rw [field_value p hk hq,field_value p hk (by norm_num:0<(1:ℝ))]
  unfold finitePart kappa;field_simp [hq.ne',sub_ne_zero.mpr hu] <;> ring
end AdS4CFT3.Renyi.Flavored
