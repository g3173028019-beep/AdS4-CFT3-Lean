import AdS4CFT3.HorizonJointNormal
import AdS4CFT3.HorizonFrobeniusMoments
/-! # Jointly complex differentiable boundary source and response near chaos
Coordinates p=(K,x), s=K²/6+x. The numerator and denominator are
constructed from the convergent horizon-normalized physical radial mode. -/
noncomputable section
open Complex Real Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hor.UV
open Frob Joint
def ctr:E:=((3/2:ℂ),(-3:ℂ))
def centre:E:=((-3:ℂ),0)
def toSK(p:E):E:=(p.1^2/6+p.2,p.1)
def strong(f:E→ℂ)(p:E):Prop:=∃L:E→L[ℂ]ℂ,HasStrictFDerivAt f L p
lemma strong.der {f:E→ℂ}{p:E}(h:strong f p):HasStrictFDerivAt f (fderiv ℂ f p) p:=by obtain ⟨L,d⟩:=h;rwa [d.hasFDerivAt.fderiv]
lemma sc (v:ℂ)(p:E):strong (fun _=>v) p:=⟨_,hasStrictFDerivAt_const v p⟩
lemma s1(p:E):strong Prod.fst p:=⟨_,hasStrictFDerivAt_fst⟩
lemma s2(p:E):strong Prod.snd p:=⟨_,hasStrictFDerivAt_snd⟩
lemma strong.add{f g:E→ℂ}{p:E}(a:strong f p)(b:strong g p):strong (fun z=>f z+g z) p:=⟨_,a.der.add b.der⟩
lemma strong.sub{f g:E→ℂ}{p:E}(a:strong f p)(b:strong g p):strong (fun z=>f z-g z) p:=⟨_,a.der.sub b.der⟩
lemma strong.mul{f g:E→ℂ}{p:E}(a:strong f p)(b:strong g p):strong (fun z=>f z*g z) p:=⟨_,a.der.mul b.der⟩
lemma strong.neg{f:E→ℂ}{p:E}(a:strong f p):strong (fun z=> -f z) p:=⟨_,a.der.neg⟩
def freq(p:E):ℂ:=p.1^2/6+p.2
lemma sf(p:E):strong freq p:=by
  have h:=((s1 p).mul (s1 p)).mul (sc (1/6) p) |>.add (s2 p)
  change strong (fun z:E=>z.1^2/6+z.2) p
  simpa only [pow_two,div_eq_mul_inv,one_mul] using h
lemma transfer(p:E):HasStrictFDerivAt toSK ((fderiv ℂ freq p).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) p:=(sf p).der.prodMk hasStrictFDerivAt_fst
@[simp] lemma centre_sk:toSK centre=ctr:=by apply Prod.ext <;> norm_num [toSK,centre,ctr]
lemma region {p:E}(h:p∈ball ctr (3*(1/16:ℝ))):Window p.1 p.2:=by
  have d:=mem_ball.mp h
  have s0:dist p.1 ctr.1≤dist p ctr:=le_max_left ..
  have k0:dist p.2 ctr.2≤dist p ctr:=le_max_right ..
  rw[dist_eq_norm p.1 ctr.1] at s0;rw[dist_eq_norm p.2 ctr.2] at k0
  change ‖p.1-(3/2:ℂ)‖≤dist p ctr at s0;change ‖p.2-(-3:ℂ)‖≤dist p ctr at k0
  have s:‖p.1-(3/2:ℂ)‖<3/16:=by linarith
  have k:‖p.2+3‖<3/16:=by rw[sub_neg_eq_add] at k0;linarith
  have sr:=Complex.abs_re_le_norm (p.1-(3/2:ℂ))
  norm_num [Complex.sub_re] at sr
  have ks:=norm_add_le (p.2-(-3:ℂ)) (-3:ℂ);rw[sub_add_cancel] at ks;norm_num at ks
  have ss:=norm_add_le (p.1-(3/2:ℂ)) (3/2:ℂ);rw[sub_add_cancel] at ss;norm_num at ss
  exact ⟨by linarith [neg_abs_le (p.1.re-3/2)],by linarith,by linarith⟩
lemma coeffC(n:ℕ):ContDiffOn ℂ 1 (fun p:E=>a p.1 p.2 n) (ball ctr (3*(1/16))) ∧ ContDiffOn ℂ 1 (fun p:E=>prev p.1 p.2 n) (ball ctr (3*(1/16))):=by
  induction n with
  | zero=>exact ⟨contDiffOn_const,contDiffOn_const⟩
  | succ n ih=>
    let O:=ball ctr (3*(1/16:ℝ))
    have go:1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have d:ContDiffOn ℂ 1 (fun p:E=>Frob.D p.1 ((n:ℝ)+1)) O:=by unfold Frob.D;fun_prop
    have nz:∀p∈O,Frob.D p.1 ((n:ℝ)+1)≠0:=fun p hp=>D_ne (region hp).1 go
    have y:ContDiffOn ℂ 1 (fun p:E=>ca p.1 p.2 ((n:ℝ)+1)) O:=by unfold ca;apply ContDiffOn.div _ d nz;fun_prop
    have b:ContDiffOn ℂ 1 (fun p:E=>cb p.1 ((n:ℝ)+1)) O:=by unfold cb;apply ContDiffOn.div _ d nz;fun_prop
    simp only [prevS,step];exact ⟨(y.mul ih.1).add (b.mul ih.2),ih.1⟩
def uv(m:ℕ)(p:E):=mom m p.1 p.2 1
lemma joint(m:ℕ){p:E}(h:p∈ball ctr (1/16)):strong (uv m) p:=by
  have g(n:ℕ):ContDiffOn ℂ 1 (fun z:E=>term m z.1 z.2 1 n) (ball ctr (3*(1/16))):=by
    unfold term;apply ContDiffOn.mul _ contDiffOn_const;exact contDiffOn_const.mul (coeffC n).1
  exact ⟨_,strict_sum (by norm_num : (0:ℝ)<1/16) (F:=fun n z=>term m z.1 z.2 1 n) (Ws m) g (fun n _ h=>bound_term (region h) (by norm_num)) h⟩
def value(p:E):=uv 0 (toSK p)
def slope(p:E):= -uv 1 (toSK p)
def M(p:E):=p.1*slope p-3*value p
def A(p:E):=p.1*slope p-((freq p+p.1^2/6)*p.1+3)*value p
def B(p:E):=p.2*M p
def N(p:E):=p.1^2*A p
def S(p:E):=B p-freq p*A p
def map(p:E):E:=(N p,S p)
def close(p:E):Prop:=toSK p∈ball ctr (1/16)
lemma around:∀ᶠ p:E in 𝓝 centre,close p:=by
  have e:∀ᶠ q:E in 𝓝 (toSK centre),q∈ball ctr (1/16):=by rw[centre_sk];exact ball_mem_nhds ctr (by norm_num : (0:ℝ)<1/16)
  exact (transfer centre).continuousAt.tendsto.eventually e
lemma jets {p:E}(h:close p):strong value p ∧ strong slope p ∧ strong M p ∧ strong A p ∧ strong B p ∧ strong N p ∧ strong S p:=by
  have v:strong value p:=⟨_,(joint 0 h).der.comp p (transfer p)⟩
  have i:strong (fun z=>uv 1 (toSK z)) p:=⟨_,(joint 1 h).der.comp p (transfer p)⟩
  have d:strong slope p:=i.neg
  have m:strong M p:=((s1 p).mul d).sub ((sc 3 p).mul v)
  have a0:strong (fun z:E=>z.1^2/6) p:=by simpa only [pow_two,div_eq_mul_inv,one_mul] using ((s1 p).mul (s1 p)).mul (sc (1/6) p)
  have a:strong A p:=((s1 p).mul d).sub (((((sf p).add a0).mul (s1 p)).add (sc 3 p)).mul v)
  have b:strong B p:=(s2 p).mul m
  have n:strong N p:=by change strong (fun z:E=>z.1^2*A z) p;simpa only [pow_two] using (((s1 p).mul (s1 p)).mul a)
  exact ⟨v,d,m,a,b,n,b.sub ((sf p).mul a)⟩
end AdS4CFT3.Planar.Hor.UV
