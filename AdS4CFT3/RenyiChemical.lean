import AdS4CFT3.OrdinaryRenyi
/-! # Two-source Euclidean RN-AdS₄ family and its physical electric susceptibility
η=Q/r_H is the Euclidean electric potential difference, not a real
Lorentzian chemical potential. q and η can be varied independently. -/
noncomputable section
namespace AdS4CFT3.Renyi.Chemical
open Real Filter Set MeasureTheory
open scoped Topology
def disc(q η:ℝ):=1+3*q^2*(1-η^2)
def R(q η:ℝ):=(1+sqrt (disc q η))/(3*q)
def M(q η:ℝ):=((R q η)^3-(1+η^2)*R q η)/2
def Q(q η:ℝ):=η*R q η
def energy(q η F₁:ℝ):=q*((R q η)^3+(1-η^2)*R q η)/2*F₁
def branch(q:ℝ):=h q-1
lemma R_pos {q:ℝ}(hq:0<q)(η:ℝ):0<R q η:=by unfold R;positivity
lemma regularity {q η:ℝ}(hq:0<q)(hD:0≤disc q η):
    q*(3*(R q η)^2-1+η^2)=2*R q η:=by
  have hs:=sq_sqrt hD
  set b:=sqrt (disc q η)
  unfold R;change q*(3*((1+b)/(3*q))^2-1+η^2)=2*((1+b)/(3*q))
  unfold disc at hs;field_simp [hq.ne'];nlinarith only [hs]
lemma smooth {q η:ℝ}(hq:0<q)(hD:0≤disc q η):
    f (M q η) (Q q η) (R q η)=0 ∧ fp (M q η) (Q q η) (R q η)=2/q ∧ (Q q η)/(R q η)=η:=by
  have hp:=R_pos hq η
  have h:=regularity hq hD
  constructor
  · unfold f M Q;field_simp [hp.ne'] <;> ring
  · constructor
    · unfold fp M Q;field_simp [hq.ne',hp.ne'];linear_combination h
    · unfold Q;field_simp
def fullCut(q η L G:ℝ)(p:ℝ×ℝ):=2*π*q*Harea p.2*L^2/(8*π*G)*regulated (M q η) (Q q η) (R q η) p.1
theorem cutoff_dictionary {q:ℝ}(hq:0<q)(η L G:ℝ):
    Tendsto (fullCut q η L G) (atTop ×ˢ atTop) (𝓝 (energy q η (roundF L G))):=by
  have hp:=R_pos hq η
  have hB:=cutoff_limit (M q η) (Q q η) hp
  have hA:Tendsto (fun p:ℝ×ℝ=>Harea p.2) (atTop ×ˢ atTop) (𝓝 (-2*π)):=Harea_limit.comp tendsto_snd
  have hR:Tendsto (fun p:ℝ×ℝ=>regulated (M q η) (Q q η) (R q η) p.1) (atTop ×ˢ atTop) _:=hB.comp tendsto_fst
  have H:=((hA.const_mul (2*π*q)).mul_const (L^2)).div_const (8*π*G) |>.mul hR
  have eq:2*π*q*(-2*π)*L^2/(8*π*G)*(-(R q η)^3+M q η+(Q q η)^2/R q η)=energy q η (roundF L G):=by
    unfold M Q energy roundF;by_cases hg:G=0 <;> simp [hg];field_simp [pi_ne_zero,hp.ne'] <;> ring
  rw [←eq];exact H
lemma R_unshifted(q:ℝ):R q 0=Ordinary.root q:=by simp [R,disc,Ordinary.root]
lemma neutral(q F₁:ℝ):energy q 0 F₁=Ordinary.F q F₁:=by simp [energy,R_unshifted,Ordinary.F]
lemma branch_height {q:ℝ}(hq:0<q):R q (branch q)=h q:=by
  have e:disc q (branch q)=((3*q+1)/2)^2:=by unfold disc branch h;field_simp [hq.ne'];ring
  rw [R,e,sqrt_sq (by positivity)];unfold h;field_simp;ring
lemma supersymmetric {q:ℝ}(hq:0<q)(F₁:ℝ):energy q (branch q) F₁=factorF q*F₁:=by
  unfold energy;rw [branch_height hq];unfold factorF branch h;field_simp [hq.ne'];ring
lemma discD (q η:ℝ):HasDerivAt (disc q) (-(6*q^2*η)) η:=by
  have hs:=((((hasDerivAt_id' η).fun_pow 2).const_sub 1).const_mul (3*q^2)).const_add 1
  apply hs.congr_deriv;push_cast;ring
lemma radiusD {q η:ℝ}(hq:0<q)(hD:0<disc q η):HasDerivAt (R q) (-(q*η)/sqrt (disc q η)) η:=by
  have H:=(((discD q η).sqrt hD.ne').const_add 1).div_const (3*q)
  apply H.congr_deriv;field_simp [hq.ne',(sqrt_pos.mpr hD).ne'] <;> ring
lemma response {q η:ℝ}(hq:0<q)(hD:0<disc q η)(F₁:ℝ):
    HasDerivAt (fun t=>energy q t F₁) (-2*q*(R q η)*η*F₁) η:=by
  have h:=radiusD hq hD
  have hterm:=(((hasDerivAt_id' η).fun_pow 2).const_sub 1).fun_mul h
  have hd:=((((h.fun_pow 3).fun_add hterm).const_mul q).div_const 2).mul_const F₁
  apply hd.congr_deriv
  have e:=regularity hq hD.le
  have hr:3*q*(R q η)-1=sqrt (disc q η):=by unfold R;field_simp [hq.ne'] <;> ring
  have hs:=sqrt_pos.mpr hD
  set B:=sqrt (disc q η)
  set H:=R q η
  have cancel:q*(3*H^2+1-η^2)=2*H*B:=by linear_combination 2*H*hr-e
  calc
    _ = q*(-(q*(3*H^2+1-η^2))*η/B-2*η*H)/2*F₁:=by ring
    _ = _ :=by rw [cancel];field_simp [hs.ne'] <;> ring
theorem susceptibility(F₁:ℝ):HasDerivAt (deriv (fun η=>energy 1 η F₁)) (-(2*F₁)) 0:=by
  have h0:0<disc 1 0:=by norm_num [disc]
  have hc:Continuous (disc 1):=by unfold disc;fun_prop
  have he:deriv (fun η=>energy 1 η F₁)=ᶠ[𝓝 0] (fun η=> -2*(R 1 η)*η*F₁):=by
    filter_upwards [hc.continuousAt.tendsto.eventually_const_lt h0] with η hη
    simpa only [mul_one] using (response (q:=1) (by norm_num) hη F₁).deriv
  have hR:R 1 0=1:=by rw [R_unshifted,Ordinary.root_one]
  have hd:=((((radiusD (q:=1) (by norm_num) h0).const_mul (-2)).fun_mul (hasDerivAt_id' (0:ℝ))).mul_const F₁)
  apply (hd.congr_of_eventuallyEq he).congr_deriv;rw [hR];ring
end AdS4CFT3.Renyi.Chemical
