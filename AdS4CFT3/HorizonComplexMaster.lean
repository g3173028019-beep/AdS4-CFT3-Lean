import AdS4CFT3.HorizonComplexSlice
/-! # The full complex radial master and its physical boundary dictionary
Regularity is analytic all the way from the future EF horizon to u=0;
the complex source/response are its actual boundary coefficients. -/
noncomputable section
open Complex Real Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Full
open Joint
def f(u:ℂ):=1-u^3
def d(K u:ℂ):=K+3*u
def bulk(s K u:ℂ):=Frob.z s K (1-u)
def p(s K u:ℂ):= -Frob.zp s K (1-u)
def pp(s K u:ℂ):=Frob.zpp s K (1-u)
def eps(s K:ℂ):=s-K^2/6
def wave(s K u:ℂ):=d K u*f u*p s K u-((s+K^2/6)*d K u+3*f u)*bulk s K u
def waveP(s K u:ℂ):=eps s K*(d K u*p s K u-3*bulk s K u)
def wavePP(s K u:ℂ):=eps s K*d K u*pp s K u
lemma fd(u:ℂ):HasDerivAt f (-3*u^2) u:=by unfold f;apply ((hasDerivAt_const u (1:ℂ)).fun_sub (hasDerivAt_pow 3 u)).congr_deriv;norm_num <;> ring
lemma dd(K u:ℂ):HasDerivAt (d K) 3 u:=by unfold d;apply ((hasDerivAt_const u K).fun_add ((hasDerivAt_id' u).const_mul 3)).congr_deriv;ring
lemma bulkD{s K u:ℂ}(w:Frob.Window s K)(h:‖1-u‖<9/8):HasDerivAt (bulk s K) (p s K u) u:=by
  have q:HasDerivAt (Frob.z s K) (Frob.zp s K (1-u)) (1-u):=((Frob.radial_holo 0 w).differentiableAt (isOpen_ball.mem_nhds (Frob.inner_mem h))).hasDerivAt
  apply (q.comp u ((hasDerivAt_const u (1:ℂ)).fun_sub (hasDerivAt_id' u))).congr_deriv;unfold p;ring
lemma pD{s K u:ℂ}(w:Frob.Window s K)(h:‖1-u‖<9/8):HasDerivAt (p s K) (pp s K u) u:=by
  have q:HasDerivAt (Frob.zp s K) (Frob.zpp s K (1-u)) (1-u):=((Frob.zp_holo w).differentiableAt (isOpen_ball.mem_nhds (Frob.inner_mem h))).hasDerivAt
  apply ((q.comp u ((hasDerivAt_const u (1:ℂ)).fun_sub (hasDerivAt_id' u))).neg).congr_deriv;unfold pp;ring
lemma odd{s K u:ℂ}(w:Frob.Window s K)(h:‖1-u‖<9/8)(n:1-u≠0):
 f u*pp s K u+(-3*u^2-2*s)*p s K u-(K-3*u)*bulk s K u=0:=by
  have e:=Frob.ode_nonzero w h n
  unfold f pp p bulk;linear_combination (norm:=ring) e
lemma waveD{s K u:ℂ}(w:Frob.Window s K)(h:‖1-u‖<9/8)(n:1-u≠0):HasDerivAt (wave s K) (waveP s K u) u:=by
  apply ((((dd K u).fun_mul (fd u)).fun_mul (pD w h)).fun_sub
    ((((dd K u).const_mul (s+K^2/6)).fun_add ((fd u).const_mul 3)).fun_mul (bulkD w h))).congr_deriv
  have e:=odd w h n;unfold waveP eps d f at *;linear_combination (norm:=ring) (K+3*u)*e
lemma wavePD{s K u:ℂ}(w:Frob.Window s K)(h:‖1-u‖<9/8):HasDerivAt (waveP s K) (wavePP s K u) u:=by
  apply ((((dd K u).fun_mul (pD w h)).fun_sub ((bulkD w h).const_mul 3)).const_mul _).congr_deriv;unfold wavePP;ring
theorem master{s K u:ℂ}(w:Frob.Window s K)(h:‖1-u‖<9/8)(n:1-u≠0):
 f u*d K u*wavePP s K u+(-3*u^2*d K u-6*f u-2*s*d K u)*waveP s K u-(K^2-6*s)*wave s K u=0:=by
  have e:=odd w h n;unfold wavePP waveP wave eps d f at *;linear_combination (norm:=ring) (s-K^2/6)*(K+3*u)^2*e
lemma horizon_analytic{s K:ℂ}(w:Frob.Window s K):AnalyticAt ℂ (wave s K) 1:=by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  have hn:∀ᶠ u:ℂ in 𝓝 1,‖1-u‖<9/8:=by
    have c:Continuous (fun u:ℂ=>‖1-u‖):=by fun_prop
    have a:∀ᶠ y:ℝ in 𝓝 ‖1-(1:ℂ)‖,y<9/8:=gt_mem_nhds (by norm_num)
    exact (c.continuousAt (x:=1)).tendsto.eventually a
  filter_upwards[hn] with u h
  have hb: DifferentiableAt ℂ (bulk s K) u:=(bulkD w h).differentiableAt
  have hp: DifferentiableAt ℂ (p s K) u:=(pD w h).differentiableAt
  unfold wave f d;fun_prop
lemma window_q {q:E}(h:UV.close q):Frob.Window (UV.freq q) q.1:=UV.region (small (by norm_num : (0:ℝ)<1/16) UV.ctr h)
lemma boundary{q:E}(h:UV.close q):
 wave (UV.freq q) q.1 0=UV.A q ∧ waveP (UV.freq q) q.1 0=UV.B q:=by
  have e:=Frob.euler 0 (t:=(1:ℂ)) (window_q h) (by norm_num)
  change 1*Frob.zp (UV.freq q) q.1 1=Frob.mom 1 (UV.freq q) q.1 1 at e;rw[one_mul] at e
  have pc:p (UV.freq q) q.1 0=UV.slope q:=by
    change -Frob.zp (UV.freq q) q.1 (1-0)= -Frob.mom 1 (UV.freq q) q.1 1
    rw[sub_zero,e]
  have vc:bulk (UV.freq q) q.1 0=UV.value q:=by
    change Frob.mom 0 (UV.freq q) q.1 (1-0)=Frob.mom 0 (UV.freq q) q.1 1;rw[sub_zero]
  constructor
  · rw[wave,pc,vc,UV.A];simp [d,f]
  · rw[waveP,pc,vc,UV.B,UV.M];simp[d,eps,UV.freq]
theorem real_dictionary{k x:ℝ}(h:UV.close (UV.pt k x))(kl:k< -3){Y P C:ℝ→ℝ}
 (r:Infall.FiniteEF k (UV.freqR k x) Y P C):
 (P 0:ℂ)*UV.A (UV.pt k x)=UV.B (UV.pt k x)*(Y 0:ℂ):=by
  have w:=UV.rwnd h
  have sh:0<UV.freqR k x:=by have a:1≤UV.freqR k x:=w.1;linarith
  have e:=Infall.unique kl sh r (Frob.finite w) (show (0:ℝ)∈Ico 0 1 by norm_num)
  rw[UV.ar w,UV.br w];exact_mod_cast (sub_eq_zero.mp e)
end AdS4CFT3.Planar.Hor.Full
