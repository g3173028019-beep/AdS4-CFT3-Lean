import AdS4CFT3.TwistedFlavorWallForce
/-! # Joint concavity in the smaller flavor splitting and the gauge voltage
On the chamber α≤β≤π/2, both outgoing chiral phases belong to the
convex half of the radial dilogarithm. The other two must be combined:
one individual phase may cross π. Their exact node-norm product proves
the tangent bound. Neither the relative gauge angles nor the extremal
domain are fixed while the splitting changes. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Filter Chamber Chamber.Homotopy Independent RadialBethe
theorem node_square (θ t:ℝ):‖node θ t‖^2=1+(exp t)^2-2*exp t*cos θ:=by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,node_re,node_im]
  linear_combination (exp t)^2*(Real.sin_sq_add_cos_sq θ)
private theorem nz_logNode {θ:ℝ}(h:θ∈Ioo 0 (2*π))(t:ℝ):‖node θ t‖≠0:=
  norm_ne_zero_iff.mpr (Complex.mem_slitPlane_iff_arg.mp (nSlit_public h t)).2
theorem upper_log_mono (t:ℝ):MonotoneOn (fun θ=>realLog θ t) (Ioo π (2*π)):=by
  intro x hx y hy xy
  have c:=Real.strictAntiOn_cos.antitoneOn
    (show 2*π-y∈Icc 0 π from ⟨by linarith [hy.2],by linarith [hy.1]⟩)
    (show 2*π-x∈Icc 0 π from ⟨by linarith [hx.2],by linarith [hx.1]⟩) (by linarith)
  have co:cos x≤cos y:=by simpa [Real.cos_sub] using c
  have sq:‖node y t‖^2≤‖node x t‖^2:=by rw [node_square,node_square];nlinarith only [mul_nonneg (exp_pos t).le (sub_nonneg.mpr co)]
  have n:‖node y t‖≤‖node x t‖:=by nlinarith [norm_nonneg (node x t),norm_nonneg (node y t)]
  exact neg_le_neg (Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (nz_logNode ⟨lt_trans Real.pi_pos hy.1,hy.2⟩ t).symm) n)
theorem upper_support {x y:ℝ}(hx:x∈Ioo π (2*π))(hy:y∈Ioo π (2*π))(t:ℝ):
    radial x t+realLog x t*(y-x)≤radial y t:=
  ordered_tangent_support (U:=Ioo π (2*π)) inferInstance (fun z h=>radial_angle ⟨lt_trans Real.pi_pos h.1,h.2⟩ t) (upper_log_mono t) hx hy
def cgroup (β q t:ℝ):ℝ:=radial (π/2-q+β) t+radial (π/2-q-β) t
def csl (β q t:ℝ):ℝ:=realLog (π/2-q+β) t+realLog (π/2-q-β) t
def cprod (β q t:ℝ):ℝ:=‖node (π/2-q+β) t‖*‖node (π/2-q-β) t‖
def cwindow (β:ℝ):Set ℝ:=Ioo (-(π/2)) (π/2-β)
theorem cphase {β q:ℝ}(b:0≤β)(B:β≤π/2)(h:q∈cwindow β):
    π/2-q+β∈Ioo 0 (2*π) ∧ π/2-q-β∈Ioo 0 (2*π):=by
  obtain ⟨l,u⟩:=h;constructor <;>constructor <;>linarith [Real.pi_pos]
theorem cgroup_d {β q:ℝ}(b:0≤β)(B:β≤π/2)(h:q∈cwindow β)(t:ℝ):
    HasDerivAt (fun x=>cgroup β x t) (-csl β q t) q:=by
  have P:=cphase b B h
  have L:HasDerivAt (fun x=>π/2-x+β) (-1) q:=((hasDerivAt_id' q).const_sub _).add_const _
  have R:HasDerivAt (fun x=>π/2-x-β) (-1) q:=((hasDerivAt_id' q).const_sub _).sub_const _
  apply (((radial_angle P.1 t).comp q L).add ((radial_angle P.2 t).comp q R)).congr_deriv
  dsimp [csl];ring
theorem cprod_poly (β q t:ℝ):
    (cprod β q t)^2=(1+(exp t)^2)^2-4*exp t*(1+(exp t)^2)*cos β*sin q+4*(exp t)^2*((sin q)^2-(sin β)^2):=by
  unfold cprod;rw [mul_pow,node_square,node_square,Real.cos_add,Real.cos_sub (π/2-q),Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub]
  linear_combination 4*(exp t)^2*((sin q)^2*(Real.sin_sq_add_cos_sq β)-(sin β)^2*(Real.sin_sq_add_cos_sq q))
theorem csl_mono {β:ℝ}(b:0≤β)(B:β≤π/2)(t:ℝ):MonotoneOn (fun q=>csl β q t) (cwindow β):=by
  intro x hx y hy xy;have P:=cphase b B hx;have Q:=cphase b B hy
  have r(q:ℝ)(h:q∈cwindow β):q∈Icc (-(π/2)) (π/2):=⟨h.1.le,by linarith [h.2]⟩
  have ss:=Real.strictMonoOn_sin.monotoneOn (r _ hx) (r _ hy) xy
  have cb:0≤cos β:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],B⟩
  have ur:π/2-β∈Icc (-(π/2)) (π/2):=⟨by linarith [Real.pi_pos],by linarith⟩
  have co(q:ℝ)(h:q∈cwindow β):sin q≤cos β:=by simpa only [Real.sin_pi_div_two_sub] using Real.strictMonoOn_sin.monotoneOn (r _ h) ur h.2.le
  let e:=exp t;have ep:0<e:=exp_pos _
  have bd:0≤(1+e^2)*cos β-e*(sin x+sin y):=by
    nlinarith only [mul_nonneg (sq_nonneg (e-1)) cb,mul_nonneg ep.le (sub_nonneg.mpr (co x hx)),mul_nonneg ep.le (sub_nonneg.mpr (co y hy))]
  have sq:(cprod β y t)^2≤(cprod β x t)^2:=by rw [cprod_poly,cprod_poly];dsimp [e] at bd;nlinarith only [mul_nonneg (mul_nonneg (exp_pos t).le (sub_nonneg.mpr ss)) bd]
  have cp(q:ℝ)(h:q∈cwindow β):0<cprod β q t:=by
    have Q:=cphase b B h
    exact mul_pos (lt_of_le_of_ne (norm_nonneg _) (nz_logNode Q.1 t).symm) (lt_of_le_of_ne (norm_nonneg _) (nz_logNode Q.2 t).symm)
  have n:cprod β y t≤cprod β x t:=by nlinarith [cp x hx,cp y hy]
  have SL(q:ℝ)(h:q∈cwindow β):csl β q t= -log (cprod β q t):=by
    have Q:=cphase b B h;unfold csl realLog cprod;rw [Real.log_mul (nz_logNode Q.1 t) (nz_logNode Q.2 t)];ring
  change csl β x t≤csl β y t;rw [SL x hx,SL y hy];exact neg_le_neg (Real.log_le_log (cp _ hy) n)
theorem cgroup_support {β x y:ℝ}(b:0≤β)(B:β≤π/2)(X:x∈cwindow β)(Y:y∈cwindow β)(t:ℝ):
    cgroup β y t≤cgroup β x t-csl β x t*(y-x):=by
  have E:=ordered_tangent_support (U:=cwindow β) (f:=fun x=> -cgroup β x t) (g:=fun x=>csl β x t) (show OrdConnected (cwindow β) by unfold cwindow;infer_instance)
    (fun z h=>by simpa only [Pi.neg_def,neg_neg] using (cgroup_d b B h t).neg) (csl_mono b B t) X Y
  linarith
def alphaSlope (p:Region)(s q:ℝ):ℝ:=realLog (aMinus p q) (-s)-realLog (aPlus p q) (-s)
theorem split_tangent {p p':Region}(b:p.β≤π/2)(A:p.α≤p.β)(A':p'.α≤p'.β)(B:p'.β=p.β){q q':ℝ}(X:Independent.allowed p q)(Y:Independent.allowed p' q')(s:ℝ):
    V p' s q'≤V p s q-radK p s q*(q'-q)+alphaSlope p s q*(p'.α-p.α):=by
  have U{p:Region}{q:ℝ}(h:Independent.allowed p q):q∈cwindow p.β:=⟨by have l:=h.1;unfold lower at l;linarith [p.α0],h.2⟩
  have M{p:Region}{q:ℝ}(C:p.α≤p.β)(h:Independent.allowed p q):
      aMinus p q∈Ioo π (2*π) ∧ aPlus p q∈Ioo π (2*π):=by
    obtain ⟨l,r⟩:=h;unfold lower at l;unfold upper at r
    unfold aMinus aPlus;constructor <;>constructor <;>linarith [p.α0]
  have G:=cgroup_support p.β0 b (U X) (B ▸ U Y) (-s)
  have mx:=M A X;have my:=M A' Y
  have m:=upper_support mx.1 my.1 (-s);have z:=upper_support mx.2 my.2 (-s)
  have E:=modulus_force X s
  unfold cgroup at G
  simp only [V,channels,alphaSlope] at *;unfold cPlus cMinus csl at *;rw [B,←E]
  rw [show aMinus p' q'-aMinus p q= -(q'-q)-(p'.α-p.α) by unfold aMinus;ring] at m
  rw [show aPlus p' q'-aPlus p q= -(q'-q)+(p'.α-p.α) by unfold aPlus;ring] at z
  nlinarith only [G,m,z]
#print axioms split_tangent
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
