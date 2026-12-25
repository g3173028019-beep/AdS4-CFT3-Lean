import AdS4CFT3.RenyiBrownYork
/-! # Canonical energy from an independent two-source action derivative
A q derivative *along the charged supersymmetric path* is not the energy.
We hold the Euclidean electric potential fixed, subtract its work term,
then identify the result with the local Brown–York energy density. -/
noncomputable section
namespace AdS4CFT3.Renyi.BY
open Real Filter Set Chemical
open scoped Topology
def epsilon(L G M:ℝ):=L^2*M/(4*π*G)
def pressure(L G M:ℝ):=L^2*M/(8*π*G)
theorem boundary_tensor(L G M Q:ℝ):
    Tendsto (fun r=>L^2/(8*π*G)*E M Q r) atTop (𝓝 (epsilon L G M)) ∧
    Tendsto (fun r=>L^2/(8*π*G)*P M Q r) atTop (𝓝 (pressure L G M)):=by
  have h:=renormalized M Q
  have e:L^2/(8*π*G)*(2*M)=epsilon L G M:=by
    unfold epsilon;by_cases h:G=0
    · simp [h]
    · field_simp [pi_ne_zero,h] <;> ring
  have p:L^2/(8*π*G)*M=pressure L G M:=by unfold pressure;ring
  rw [←e,←p];exact ⟨h.1.const_mul _,h.2.const_mul _⟩
lemma Rq {q η:ℝ}(hq:0<q)(hD:0<Chemical.disc q η):
    HasDerivAt (fun t=>R t η) (-(R q η)/(q*sqrt (Chemical.disc q η))) q:=by
  have d:HasDerivAt (fun t=>Chemical.disc t η) (6*q*(1-η^2)) q:=by
    apply (((((hasDerivAt_id' q).fun_pow 2).const_mul 3).mul_const (1-η^2)).const_add 1).congr_deriv;ring
  apply (((d.sqrt hD.ne').const_add 1).fun_div ((hasDerivAt_id' q).const_mul 3) (by positivity)).congr_deriv
  set B:=sqrt (Chemical.disc q η)
  have b:0<B:=sqrt_pos.mpr hD
  have eq:3*q^2*(1-η^2)=B^2-1:=by rw [show B^2=Chemical.disc q η from sq_sqrt hD.le];unfold Chemical.disc;ring
  calc _=(3*(3*q^2*(1-η^2))/B-3*(1+B))/(3*q)^2:=by ring
       _=_:=by rw [eq];change _= -((1+B)/(3*q))/(q*B);field_simp [hq.ne',b.ne'] <;> ring
lemma fixed_potential {q η:ℝ}(hq:0<q)(hD:0<Chemical.disc q η)(F₁:ℝ):
    HasDerivAt (fun t=>energy t η F₁) (R q η*(1-η^2-(R q η)^2)*F₁) q:=by
  have d:=Rq hq hD
  have e:=((hasDerivAt_id' q).fun_mul ((d.fun_pow 3).fun_add (d.const_mul (1-η^2)))).div_const 2
  apply (e.mul_const F₁).congr_deriv
  let H:=R q η;let S:=sqrt (Chemical.disc q η)
  have s:0<S:=sqrt_pos.mpr hD
  have h:3*q*H-1=S:=by dsimp [S,H,R];field_simp [hq.ne'] <;> ring
  have reg:q*(3*H^2-1+η^2)=2*H:=Chemical.regularity hq hD.le
  have z:q*(3*H^2+1-η^2)=2*H*S:=by linear_combination 2*H*h-reg
  have z':H^2/q=H*(3*H^2-1+η^2)/2:=by field_simp [hq.ne'];linear_combination -H*reg
  calc _=((H^3+(1-η^2)*H)/2+(q*(3*H^2+1-η^2))*(-H/(q*S))/2)*F₁:=by ring
       _=((H^3+(1-η^2)*H)/2-H^2/q)*F₁:=by rw [z];field_simp [hq.ne',s.ne'] <;> ring
       _=_:=by rw [z'];dsimp [H];ring
theorem independent_energy {q η:ℝ}(hq:0<q)(hD:0<Chemical.disc q η)(L G:ℝ):
    (deriv (fun t=>energy t η (roundF L G)) q-η/q*deriv (fun a=>energy q a (roundF L G)) η)/(2*π)=
      (-2*π)*epsilon L G (M q η):=by
  rw [(fixed_potential hq hD _).deriv,(response hq hD _).deriv]
  unfold M epsilon roundF;by_cases h:G=0 <;> simp [h];field_simp [hq.ne',h,pi_ne_zero] <;> ring
end AdS4CFT3.Renyi.BY
