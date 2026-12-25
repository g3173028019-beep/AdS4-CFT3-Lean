import AdS4CFT3.HorizonSoundTrace
/-! # Different fully propagated neutral boundary limits along two exact paths
No matched-asymptotic ansatz: on Ω=0 a constant solves the exact equation;
on K=−3 the global ingoing Volterra resolvent and both UV coefficients are
continuous through s=3/2. In this contact-term convention, the limits are
−6 versus −9 I/(1+3I/2), I a specified strictly positive finite integral. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Paths
open SoundK Master
def star:ℝ:=3/2
lemma low:1≤star:=by norm_num[star]
lemma above:1<star:=by norm_num[star]
lemma constant {J:Set ℝ}(c:Convex ℝ J){F:ℝ→ℝ}(d:∀z∈J,HasDerivAt F 0 z)
    {x y:ℝ}(hx:x∈J)(hy:y∈J):F x=F y:=by
  have h:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=F) (f':=fun _:ℝ=>0) (C:=0)
    (fun z hz=>(d z hz).hasDerivWithinAt) (fun _ _=>by norm_num) c hy hx
  exact sub_eq_zero.mp (by simpa using h)
lemma regular_eq{u:ℝ}(h:u∈Ico (0:ℝ) 1):gg u*d2psi star u=(1-u)*dpsi star u:=by
  have e:reduced (-3) (3/2) u (psi star u) (dpsi star u) (d2psi star u)=0:=(physical low h).2.2
  rw [exceptional] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_pos.mpr h.2).ne')))
lemma transferD {u:ℝ}(h:u∈Ico (0:ℝ) 1):dpsi star u=dpsi star 0*weight u:=by
  have der(x:ℝ)(hx:x∈Ico (0:ℝ) 1):HasDerivAt (fun v=>dpsi star v/weight v) 0 x:=by
    apply (((physical low hx).2.1).fun_div (wtD x) (Real.exp_pos _).ne').congr_deriv
    have eq:d2psi star x=((1-x)*dpsi star x)/gg x:=by apply (eq_div_iff (gg_pos x).ne').2;simpa only [mul_comm (d2psi star x)] using regular_eq hx
    rw [eq];unfold bcoef;ring
  have z:=constant (convex_Ico 0 1) der h (show (0:ℝ)∈Ico 0 1 by norm_num)
  rw [wt0,div_one] at z;exact (div_eq_iff (Real.exp_pos _).ne').mp z
theorem UV :
    psi star 0=total/weight 1 ∧ dpsi star 0= -(1/weight 1):=by
  have w0:0<weight 1:=Real.exp_pos _
  have L:Tendsto (dpsi star) (𝓝[<]1) (𝓝 (dpsi star 0*weight 1)):=by
    have t:=tendsto_const_nhds (x:=dpsi star 0) |>.mul ((wtC.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))))
    exact t.congr' (left_dom.mono (fun u h=>(transferD ⟨h.1.le,h.2⟩).symm))
  have val:=tendsto_nhds_unique L (incoming low).2.1
  have vp:dpsi star 0= -(1/weight 1):=by apply (eq_neg_of_add_eq_zero_left ?_);field_simp [w0.ne'];linarith
  have der(x:ℝ)(h:x∈Ico (0:ℝ) 1):HasDerivAt (fun r=>psi star r-dpsi star 0*transfer r) 0 x:=by
    apply ((physical low h).1.fun_sub ((trD x).const_mul _)).congr_deriv
    rw [transferD h];ring
  have one:transfer 1=0:=by simp[transfer]
  have zero:transfer 0= -total:=by unfold transfer total;rw [intervalIntegral.integral_symm]
  have S:Tendsto (fun r=>psi star r-dpsi star 0*transfer r) (𝓝[<]1) (𝓝 0):=by
    simpa [one] using (incoming low).1.sub (tendsto_const_nhds (x:=dpsi star 0) |>.mul ((trD 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have c:Tendsto (fun _ :ℝ=>psi star 0-dpsi star 0*transfer 0) (𝓝[<]1) (𝓝 0):=
    S.congr' (left_dom.mono fun u h=>constant (convex_Ico 0 1) der ⟨h.1.le,h.2⟩ (by norm_num))
  have z:=tendsto_nhds_unique tendsto_const_nhds c
  rw [zero,vp] at z;exact ⟨by linear_combination z,vp⟩
def vertical(s:ℝ):=response (-3) s (psi s 0) (dpsi s 0)
def algebraic(K:ℝ):=response K (K^2/6) 1 0
lemma algebraic_value{K:ℝ}(h:K≠0):algebraic K= -6:=by unfold algebraic response;field_simp [h] <;> ring
theorem vertical_value:vertical star=response (-3) star (-total) 1:=by
  have p:=total_pos;have q:0<weight 1:=Real.exp_pos _
  unfold vertical response;rw[UV.1,UV.2]
  have d:(1:ℝ)+star*total≠0:=by unfold star;positivity
  have d': -(1/weight 1)-star*(total/weight 1)= -((1+star*total)/weight 1):=by ring
  rw[d'];field_simp [q.ne',d,show (1:ℝ)-star*(-total)=1+star*total by ring] <;> ring
theorem vertical_cont:ContinuousAt vertical star:=by
  have c:ContinuousAt (fun s:ℝ=>psi s 0) star:=by simpa [psi] using boundary_cont above
  have b:=dpsi_cont above
  have n:dpsi star 0-star*psi star 0≠0:=by
    rw [UV.1,UV.2];have p:=total_pos;have q:0<weight 1:=Real.exp_pos _
    unfold star;have t:0<1/weight 1+3/2*(total/weight 1):=by positivity
    linarith
  unfold vertical response;fun_prop (disch:=exact n)
theorem gap : -6<vertical star ∧ vertical star<0:=by rw[vertical_value];exact distinct_values
def pathA(e:ℝ):ℝ×ℝ:=(-3-e,(-3-e)^2/6)
def pathB(e:ℝ):ℝ×ℝ:=(-3,star+e)
/-- Both curves can be approached with positive imaginary frequency and
negative k². Their different limits rule out any punctured two-variable
limit, independently of what is assigned at the special point itself. -/
theorem incompatible(g:ℝ×ℝ→ℝ)
    (ga:∀ᶠ e:ℝ in 𝓝[>]0,g (pathA e)=algebraic (-3-e))
    (gb:∀ᶠ e:ℝ in 𝓝[>]0,g (pathB e)=vertical (star+e)):
    ¬∃L:ℝ,Tendsto g (𝓝[≠]((-3,star):ℝ×ℝ)) (𝓝 L):=by
  have a:Tendsto pathA (𝓝[>]0) (𝓝[≠]((-3,star):ℝ×ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have t:Continuous pathA:=by unfold pathA;fun_prop
      convert (t.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) using 1 <;> norm_num [pathA,star]

    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
      intro z;have q:=congrArg Prod.fst z;change -3-e= -3 at q;change 0<e at he;linarith
  have b:Tendsto pathB (𝓝[>]0) (𝓝[≠]((-3,star):ℝ×ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have t:Continuous pathB:=by unfold pathB;fun_prop
      simpa [pathB] using (t.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
      intro z;have q:=congrArg Prod.snd z;change star+e=star at q;change 0<e at he;linarith
  rintro ⟨L,hL⟩
  have first:Tendsto (fun e=>g (pathA e)) (𝓝[>]0) (𝓝 (-6)):=by
    apply tendsto_const_nhds.congr';filter_upwards [ga,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he hp
    rw[he,algebraic_value (by change 0<e at hp;linarith)]
  have second:Tendsto (fun e=>g (pathB e)) (𝓝[>]0) (𝓝 (vertical star)):=by
    have c:Continuous (fun e:ℝ=>star+e):=by fun_prop
    have t:Tendsto (fun e:ℝ=>star+e) (𝓝[>]0) (𝓝 star):=by simpa using (c.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    exact (vertical_cont.tendsto.comp t).congr' (gb.mono fun _ h=>h.symm)
  have q:=tendsto_nhds_unique first (hL.comp a)
  have r:=tendsto_nhds_unique second (hL.comp b)
  linarith [gap.1]
end AdS4CFT3.Planar.Hor.Paths
