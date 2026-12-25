import AdS4CFT3.SphereBallSpectrum

/-! Direct hyperbolic-ball metric test of the full-mass kernel.
r is the Euclidean radius of the unit ball and t is a unit-sphere zonal cosine.
No scattering eigenvalue occurs in the interior field equation. -/
namespace AdS4CFT3.Scalar.SphereFlow
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def horo (r t:ℝ):ℝ:=2*(1+r^2-2*r*t)/(1-r^2)
def ballPoint (d r t:ℝ):ℝ:=(horo r t)^(-d)
def ballLap (K:ℝ→ℝ→ℝ)(r t:ℝ):ℝ:=(ballX r)^2*(deriv (deriv (fun u=>K u t)) r+3/r*deriv (fun u=>K u t) r+((1-t^2)*deriv (deriv (K r)) t-3*t*deriv (K r) t)/r^2)+2*ballX r*r*deriv (fun u=>K u t) r

private def hrNumer (r t:ℝ):ℝ:=8*r-4*t*(1+r^2)
private def hrD (r t:ℝ):ℝ:=hrNumer r t/(1-r^2)^2
private def hrrD (r t:ℝ):ℝ:=(8-8*t*r)/(1-r^2)^2+4*r*hrNumer r t/(1-r^2)^3
private def htD (r:ℝ):ℝ:= -4*r/(1-r^2)

private theorem hBr {r:ℝ}(hr:0<r)(hR:r<1):0<1-r^2:=by
  nlinarith[mul_pos (sub_pos.mpr hR) (show 0<1+r by linarith)]
theorem horo_positive {r t:ℝ}(hr:0<r)(hR:r<1)(ht:t≤1):0<horo r t:=by
  unfold horo;apply div_pos _ (hBr hr hR)
  nlinarith[mul_nonneg hr.le (sub_nonneg.mpr ht),sq_pos_of_pos (sub_pos.mpr hR)]

private theorem radialH {r:ℝ}(hB:1-r^2≠0)(t:ℝ):HasDerivAt (fun u=>horo u t) (hrD r t) r:=by
  have B:HasDerivAt (fun u:ℝ=>1-u^2) (-2*r) r:=by convert (hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_pow 2 r) using 1 <;> norm_num <;> ring
  have N:HasDerivAt (fun u:ℝ=>2*(1+u^2-2*u*t)) (4*r-4*t) r:=by
    have H:=(((hasDerivAt_pow 2 r).const_add 1).sub (((hasDerivAt_id r).const_mul (2:ℝ)).mul_const t)).const_mul 2
    apply H.congr_deriv;norm_num;ring
  apply (N.div B hB).congr_deriv;unfold hrD hrNumer;field_simp[hB] <;> ring
private theorem radialHH {r:ℝ}(hB:1-r^2≠0)(t:ℝ):HasDerivAt (fun u=>hrD u t) (hrrD r t) r:=by
  have B:HasDerivAt (fun u:ℝ=>1-u^2) (-2*r) r:=by convert (hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_pow 2 r) using 1 <;> norm_num <;> ring
  have N:HasDerivAt (fun u:ℝ=>hrNumer u t) (8-8*t*r) r:=by
    apply (((hasDerivAt_id r).const_mul (8:ℝ)).sub (((hasDerivAt_pow 2 r).const_add 1).const_mul (4*t))).congr_deriv;norm_num;ring
  apply (N.div (B.pow 2) (pow_ne_zero 2 hB)).congr_deriv;unfold hrrD;dsimp;field_simp[hB] <;> ring
private theorem angularH (r t:ℝ):HasDerivAt (horo r) (htD r) t:=by
  have H:=((((hasDerivAt_const t (1+r^2)).sub ((hasDerivAt_id t).const_mul (2*r))).const_mul 2).div_const (1-r^2))
  apply H.congr_deriv;unfold htD;ring

private theorem powJets {f F:ℝ→ℝ}{s x F2:ℝ}(hp:0<f x)
    (h1:∀ᶠ v in 𝓝 x,HasDerivAt f (F v) v)(h2:HasDerivAt F F2 x):
    deriv (fun v=>(f v)^s) x=s*(f x)^(s-1)*F x ∧
    deriv (deriv (fun v=>(f v)^s)) x=s*(s-1)*(f x)^((s-1)-1)*(F x)^2+s*(f x)^(s-1)*F2:=by
  have h:=h1.self_of_nhds
  have P:∀ᶠ v in 𝓝 x,0<f v:=h.continuousAt.eventually (Ioi_mem_nhds hp)
  have E:deriv (fun v=>(f v)^s) =ᶠ[𝓝 x] fun v=>s*(f v)^(s-1)*F v:=by
    filter_upwards[h1,P] with v hv hpv
    have J:=hv.rpow_const (p:=s) (Or.inl hpv.ne');rw[J.deriv];ring
  refine ⟨E.self_of_nhds,E.deriv_eq.trans ?_⟩
  have J:=(((h.rpow_const (p:=s-1) (Or.inl hp.ne')).const_mul s).mul h2).deriv
  convert J using 1 <;> ring

/-- Hyperbolic Laplacian applied to a positive null ambient section and its
gradient norm. The full radial and angular derivatives appear, not a reduced
mass equation assumed for a projected mode. -/
private theorem horo_metric {r:ℝ}(hr:0<r)(hR:r<1)(t:ℝ):
    (ballX r)^2*((hrD r t)^2+(1-t^2)/r^2*(htD r)^2)=(horo r t)^2 ∧
    (ballX r)^2*(hrrD r t+3/r*hrD r t-3*t*htD r/r^2)+2*ballX r*r*hrD r t=4*horo r t:=by
  have B:1-r^2≠0:=(hBr hr hR).ne'
  unfold horo hrD hrrD hrNumer htD ballX;constructor <;> field_simp[B,hr.ne'] <;> ring

theorem ballPoint_KG (d:ℝ){r t:ℝ}(hr:0<r)(hR:r<1)(ht:t≤1):
    ballLap (ballPoint d) r t=d*(d-3)*ballPoint d r t:=by
  have B:=hBr hr hR;have P:=horo_positive hr hR ht
  have N:∀ᶠ u in 𝓝 r,1-u^2≠0:=(continuous_const.sub (continuous_id.pow 2)).continuousAt.eventually_ne B.ne'
  have R:=powJets (f:=fun u=>horo u t) (x:=r) (F:=fun u=>hrD u t) (s:= -d) P (N.mono (fun _ h=>radialH h t)) (radialHH B.ne' t)
  have T:=powJets (f:=horo r) (x:=t) (F:=fun _=>htD r) (s:= -d) P (Eventually.of_forall (fun u=>angularH r u)) (hasDerivAt_const t (htD r))
  obtain ⟨G,L⟩:=horo_metric hr hR t
  unfold ballLap ballPoint;rw[R.1,R.2,T.1,T.2]
  calc
    _=(-d)*(-d-1)*(horo r t)^((-d-1)-1)*((ballX r)^2*((hrD r t)^2+(1-t^2)/r^2*(htD r)^2))+(-d)*(horo r t)^(-d-1)*((ballX r)^2*(hrrD r t+3/r*hrD r t-3*t*htD r/r^2)+2*ballX r*r*hrD r t):=by ring
    _=_:=by rw[G,L,rpow_sub P (-d-1) 1,rpow_sub P (-d) 1,rpow_one];field_simp[P.ne'] <;> ring

/-- The full kernel on the ball, pulled back along its pole geodesic with true
geodesic defining function z, in a stereographic chart y on S³. -/
theorem ballPoint_stereo (d:ℝ){z:ℝ}(hz:0<z)(y:ℝ):
    ballPoint d (radius z) (poleArg y)=
      z^d*(4:ℝ)^(-d)*(1+y^2)^d*(y^2+(z/2)^2)^(-d):=by
  have A:0<1+z/2:=by positivity
  have Y:0<1+y^2:=by positivity
  have D:0<y^2+(z/2)^2:=by positivity
  have X:1-(radius z)^2=2*z/(1+z/2)^2:=by unfold radius;field_simp[A.ne'];ring
  have Q:horo (radius z) (poleArg y)=4*(y^2+(z/2)^2)/(z*(1+y^2)):=by
    rw[horo,X,radius,poleArg];field_simp[A.ne',Y.ne',hz.ne'];ring
  unfold ballPoint;rw[Q,div_rpow (by positivity) (by positivity),mul_rpow (by norm_num : (0:ℝ)≤4) D.le,mul_rpow hz.le Y.le,rpow_neg hz.le,rpow_neg Y.le];field_simp[(rpow_pos_of_pos hz d).ne',(rpow_pos_of_pos Y d).ne'] <;> ring

/-- Exact interior geometric identity, before taking either limit: the function
whose unit-source DtN was computed is the spherical Witten kernel integrated
against the unit normalized zonal harmonic, with the S³ Haar probability density. -/
theorem ballHarmonic_geometric (d:ℝ)(l:ℕ){z:ℝ}(hz:0<z):
    z^d*ballHarmonic d l z=4/π^2*∫y:E3,ballPoint d (radius z) (poleArg ‖y‖)*zonal l (poleArg ‖y‖)/(1+‖y‖^2)^3:=by
  unfold ballHarmonic ballSource subPoisson poleSource
  rw[show z^d*(4/π^2*(4:ℝ)^(-d)*(∫y:E3,(‖y‖^2+(z/2)^2)^(-d)*((1+‖y‖^2)^(d-3)*zonal l (poleArg ‖y‖))))=4/π^2*((z^d*(4:ℝ)^(-d))*(∫y:E3,(‖y‖^2+(z/2)^2)^(-d)*((1+‖y‖^2)^(d-3)*zonal l (poleArg ‖y‖)))) by ring,←integral_const_mul]
  apply congrArg ((4/π^2)*·);apply integral_congr_ae;filter_upwards with y
  rw[ballPoint_stereo d hz,rpow_sub (show 0<1+‖y‖^2 by positivity) d 3];norm_num only[rpow_ofNat];ring

#print axioms ballPoint_KG
#print axioms ballHarmonic_geometric
end
end AdS4CFT3.Scalar.SphereFlow
