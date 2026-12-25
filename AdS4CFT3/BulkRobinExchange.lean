import AdS4CFT3.BulkRobinGreen
import AdS4CFT3.Dictionary
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite double-trace exchange of two quartic scalar vertices on Euclidean AdS₄.
External fields are trace-normalized; only the internal propagator is changed. -/
namespace AdS4CFT3.Scalar.BulkRobin
open AdS4CFT3.Dictionary Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

structure IsMixedResponse (Q b f:ℝ)(u:ℝ→ℝ):Prop where
  smooth : Differentiable ℝ u
  smoothSlope : Differentiable ℝ (deriv u)
  uv : deriv u 0=f*u 0
  ir : Tendsto u atTop (𝓝 0)
  sourced : ∀ z:ℝ,0<z → flatOp Q u z=profile b z

def legStep (Q b f:ℝ):ℝ:=1/((Q+f)*(Q+b))
def mixedResponse (Q b f z:ℝ):ℝ:=channelProfile Q b z+legStep Q b f*profile Q z

private theorem dSlope {Q b:ℝ}(hQ:0<Q)(hb:0<b):deriv (channelProfile Q b) 0=1/(Q+b):=by
  change deriv (fun z=>channelProfile Q b z) 0=_
  by_cases h:b=Q
  · subst b
    have H:=(((hasDerivAt_id (0:ℝ)).mul (profile_hasDerivAt Q 0)).div_const (2*Q)).deriv
    simpa [channelProfile,profile,two_mul,Pi.mul_def] using H
  · have H:=(((profile_hasDerivAt b 0).sub (profile_hasDerivAt Q 0)).div_const (Q^2-b^2)).deriv
    have H' : deriv (fun z=>channelProfile Q b z) 0=(-b+Q)/(Q^2-b^2):=by simpa [channelProfile,h,profile,Pi.sub_def] using H
    rw[H'];have hd:Q^2-b^2≠0:=by rw[sq_sub_sq];exact mul_ne_zero (by linarith) (sub_ne_zero.mpr (Ne.symm h))
    field_simp [hd,ne_of_gt (add_pos hQ hb)];ring

/-- Includes b=Q: no nonresonance assumption is hidden in either vertex overlap. -/
theorem mixedResponse_exists {Q b f:ℝ}(hQ:0<Q)(hb:0<b)(hf:Q+f≠0):IsMixedResponse Q b f (mixedResponse Q b f) := by
  let k:=legStep Q b f;let d:=channelProfile Q b
  have D:=channel_exists hQ hb
  have hd:deriv (mixedResponse Q b f)=fun z=>deriv d z+k*(-Q*profile Q z):=funext fun z=>((D.smooth z).hasDerivAt.add ((profile_hasDerivAt Q z).const_mul k)).deriv
  have hs (z:ℝ):HasDerivAt (deriv (mixedResponse Q b f)) (deriv (deriv d) z+k*(-Q*(-Q*profile Q z))) z:=by
    rw[hd];exact (D.smoothSlope z).hasDerivAt.add (((profile_hasDerivAt Q z).const_mul (-Q)).const_mul k)
  refine ⟨(fun z=>((D.smooth z).hasDerivAt.add ((profile_hasDerivAt Q z).const_mul k)).differentiableAt),fun z=>(hs z).differentiableAt,?_,?_,?_⟩
  · rw[hd];change deriv (channelProfile Q b) 0+k*(-Q*profile Q 0)=f*(channelProfile Q b 0+k*profile Q 0)
    rw[dSlope hQ hb,D.uv];simp only[profile,mul_zero,exp_zero,mul_one,zero_add];unfold k legStep;field_simp [hf,ne_of_gt (add_pos hQ hb)];ring
  · change Tendsto (fun z=>channelProfile Q b z+k*profile Q z) atTop (𝓝 0)
    simpa only[mul_zero,add_zero] using D.ir.add ((profile_decay hQ).const_mul k)
  · intro z hz;unfold flatOp;rw[(hs z).deriv];change -(deriv (deriv (channelProfile Q b)) z+k*(-Q*(-Q*profile Q z)))+Q^2*(channelProfile Q b z+k*profile Q z)=_
    linear_combination D.sourced z hz

/-- The homogeneous solution in the regular space has slope −Q times its trace.
The denominator Q+f is exactly what enforces uniqueness, not a cosmetic assumption. -/
theorem mixedResponse_unique {Q b f:ℝ}(hQ:0<Q)(hf:Q+f≠0){u v:ℝ→ℝ}
    (hu:IsMixedResponse Q b f u)(hv:IsMixedResponse Q b f v):∀z:ℝ,0≤z→u z=v z:=by
  let w:=fun z=>u z-v z
  have hd:deriv w=fun z=>deriv u z-deriv v z:=funext fun z=>((hu.smooth z).hasDerivAt.sub (hv.smooth z).hasDerivAt).deriv
  have hc:Differentiable ℝ w:=hu.smooth.sub hv.smooth
  have hd':Differentiable ℝ (deriv w):=by rw[hd];exact hu.smoothSlope.sub hv.smoothSlope
  have Ode (z:ℝ)(hz:0<z):deriv (deriv w) z=Q^2*w z:=by
    rw[hd,show deriv (fun t=>deriv u t-deriv v t) z=deriv (deriv u) z-deriv (deriv v) z from ((hu.smoothSlope z).hasDerivAt.sub (hv.smoothSlope z).hasDerivAt).deriv]
    have U:=hu.sourced z hz;have V:=hv.sourced z hz;unfold flatOp at U V;dsimp[w];linear_combination V-U
  have hIr:Tendsto w atTop (𝓝 0):=by simpa[w] using hu.ir.sub hv.ir
  obtain ⟨A,B⟩:=regular_response_unique hQ hc hd' Ode hIr
  rw[hd] at A;change deriv u 0-deriv v 0= -Q*w 0 at A;rw[hu.uv,hv.uv] at A
  have Z:(Q+f)*w 0=0:=by dsimp[w] at A ⊢;linear_combination A
  have hw:w 0=0:=(mul_eq_zero.mp Z).resolve_left hf
  intro z hz;apply sub_eq_zero.mp;change w z=0;rw[B z hz,hw,zero_mul]

private theorem prod_profile (a b z:ℝ):profile a z*profile b z=profile (a+b) z:=by unfold profile;rw[←exp_add];congr 1;ring
private theorem overlap {a b:ℝ}(h:0<a+b):(∫z in Ioi 0,profile a z*profile b z)=1/(a+b):=by
  simp_rw[prod_profile];let c:=a+b;change (∫z in Ioi 0,profile c z)=1/c
  simpa [profile] using integral_exp_mul_Ioi (a:= -c) (show -c<0 from neg_lt_zero.mpr h) 0

/-- Both terms are genuine bulk overlaps. The extra diagram factorizes into the
mixed boundary two-point response and the left/right contact overlaps. -/
theorem mixed_exchange {a b Q f:ℝ}(ha:0<a)(hb:0<b)(hQ:0<Q)(hf:Q+f≠0){u:ℝ→ℝ}(hu:IsMixedResponse Q b f u):
    (∫z in Ioi 0,profile a z*u z)=1/((a+b)*(a+Q)*(b+Q))+1/((Q+f)*(a+Q)*(b+Q)):=by
  have he:=mixedResponse_unique hQ hf hu (mixedResponse_exists hQ hb hf)
  have D:=stripped_channel_exchange ha hb hQ (channel_exists hQ hb)
  have Dint:IntegrableOn (fun z=>profile a z*channelProfile Q b z) (Ioi 0):=Integrable.of_integral_ne_zero (D ▸ by positivity)
  have P:=overlap (a:=a) (b:=Q) (add_pos ha hQ)
  have PInt:IntegrableOn (fun z=>profile a z*profile Q z) (Ioi 0):=Integrable.of_integral_ne_zero (P ▸ by positivity)
  have E:(∫z in Ioi 0,profile a z*u z)=∫z in Ioi 0,profile a z*channelProfile Q b z+legStep Q b f*(profile a z*profile Q z):=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro z hz;dsimp only;rw[he z (show 0<z from hz).le];unfold mixedResponse;ring
  rw[E,integral_add Dint (PInt.const_mul _),integral_const_mul,D,P];unfold legStep;simp only[one_div,mul_inv_rev];rw[add_comm Q b];ring

/-- Product-space integral of the change of the *internal bulk propagator*.
Both radial positions are integrated independently; no chosen ODE solution appears. -/
theorem mixed_minus_dirichlet_diagram {a b Q f:ℝ}(ha:0<a)(hb:0<b)(hQ:0<Q)(hf:Q+f≠0):
    (∫p in (Ioi (0:ℝ)) ×ˢ (Ioi (0:ℝ)),profile a p.1*(green Q f p.1 p.2-dirichlet Q p.1 p.2)*profile b p.2 ∂volume.prod volume)=1/((Q+f)*(a+Q)*(b+Q)):=by
  have F:(fun p:ℝ×ℝ=>profile a p.1*(green Q f p.1 p.2-dirichlet Q p.1 p.2)*profile b p.2)=fun p=>1/(Q+f)*((profile a p.1*profile Q p.1)*(profile b p.2*profile Q p.2)):=by funext p;rw[krein_formula];ring
  rw[F,integral_const_mul,setIntegral_prod_mul (fun z=>profile a z*profile Q z) (fun z=>profile b z*profile Q z),overlap (add_pos ha hQ),overlap (add_pos hb hQ)];simp only[one_div,mul_inv_rev];ring

private theorem legs (p:Fin 3→Fin 3→ℝ)(z:ℝ):bulkLegs3 p z=z^3*profile (energy3 p) z:=by
  unfold bulkLegs3 energy3;rw[←prod_profile,←prod_profile];ring

/-- One six-point Witten channel with finite double-trace coupling on its internal
line. The measure and the sourced equation are both for the original bulk field.
Coupling, diagram multiplicities, and external source-normalization factors are stripped. -/
theorem sixpoint_mixed_bulk_exchange (l r:Fin 3→Fin 3→ℝ)(f:ℝ)
    (hcons:∀i,sumMomentum3 l i+sumMomentum3 r i=0)(hL:0<energy3 l)(hR:0<energy3 r)
    (hC:0<momentumNorm (sumMomentum3 l))(hf:momentumNorm (sumMomentum3 l)+f≠0):
    let Q:=momentumNorm (sumMomentum3 l)
    Q=momentumNorm (sumMomentum3 r) ∧ ∃u:ℝ→ℝ,IsMixedResponse Q (energy3 r) f u ∧
      (∀z:ℝ,0<z → radialKG (-2) Q (fun t=>t*u t) z= -bulkLegs3 r z) ∧
      (∫z in Ioi 0,bulkLegs3 l z*(z*u z)/z^4)=1/((energy3 l+energy3 r)*(energy3 l+Q)*(energy3 r+Q))+1/((Q+f)*(energy3 l+Q)*(energy3 r+Q)) := by
  dsimp only
  obtain ⟨hm,_⟩:=sixpoint_bulk_exchange l r hcons hL hR hC
  have H:=mixedResponse_exists hC hR hf
  refine ⟨hm,_,H,?_,?_⟩
  · intro z hz;have V:=H.sourced z hz;unfold flatOp at V
    rw[conformal_conjugacy _ z H.smooth (H.smoothSlope z),legs];linear_combination -(z^3)*V
  · refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) (mixed_exchange hL hR hC hf H)
    intro z hz;dsimp only;rw[legs];field_simp [(show 0<z from hz).ne']

#print axioms mixedResponse_unique
#print axioms mixed_minus_dirichlet_diagram
#print axioms sixpoint_mixed_bulk_exchange
end
end AdS4CFT3.Scalar.BulkRobin
