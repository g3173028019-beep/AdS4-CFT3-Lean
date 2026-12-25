import AdS4CFT3.HorizonSoundTrace
/-! # Selecting the physical ingoing sound branch, not an arbitrary special-point mode
The near-horizon class contains regular C² EF master profiles (one-sided
Taylor jet at u=1). An exact positive-frequency Wronskian excludes an
additional regular outgoing contribution on each approaching curve. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Incoming
open Master SoundK
structure Equation(K s:ℝ)(Y P B:ℝ→ℝ):Prop where
  yd:∀u∈Ico (0:ℝ) 1,HasDerivAt Y (P u) u
  pd:∀u∈Ico (0:ℝ) 1,HasDerivAt P (B u) u
  eq:∀u∈Ico (0:ℝ) 1,reduced K s u (Y u) (P u) (B u)=0
structure Regular(K s:ℝ)(Y P B:ℝ→ℝ):Prop extends Equation K s Y P B where
  y1:Tendsto Y (𝓝[<]1) (𝓝 (Y 1))
  p1:Tendsto P (𝓝[<]1) (𝓝 (P 1))
  b1:Tendsto B (𝓝[<]1) (𝓝 (B 1))
  linear:Tendsto (fun u=>(Y u-Y 1)/(1-u)) (𝓝[<]1) (𝓝 (-P 1))
lemma horizon{K s:ℝ}{Y P B:ℝ→ℝ}(r:Regular K s Y P B):reduced K s 1 (Y 1) (P 1) (B 1)=0:=by
  let F:=fun w:ℝ×ℝ×ℝ×ℝ=>reduced K s w.1 w.2.1 w.2.2.1 w.2.2.2
  have c:Continuous F:=by unfold F reduced ff den;fun_prop
  have U:Tendsto (fun u:ℝ=>u) (𝓝[<]1) (𝓝 1):=nhdsWithin_le_nhds
  have L:=c.continuousAt.tendsto.comp (U.prodMk_nhds (r.y1.prodMk_nhds (r.p1.prodMk_nhds r.b1)))
  have Z:Tendsto (fun u=>F (u,Y u,P u,B u)) (𝓝[<]1) (𝓝 0):=
    tendsto_const_nhds.congr' (left_dom.mono (fun u h=>(r.eq u ⟨h.1.le,h.2⟩).symm))
  exact tendsto_nhds_unique L Z
lemma second_limit{s:ℝ}(hs:1≤s):Tendsto (d2psi s) (𝓝[<]1) (𝓝 0):=by
  have U:Tendsto (fun u:ℝ=>u) (𝓝[<]1) (𝓝 1):=nhdsWithin_le_nhds
  let Q:=fun p:ℝ×ℝ×ℝ=>((2*s+3*p.1^2)*p.2.1-(1-p.1)*p.2.2)/gg p.1-2*p.2.1
  have C:Continuous Q:=by unfold Q gg;fun_prop (disch:=intro p;exact (gg_pos _).ne')
  have e:=C.continuousAt.tendsto.comp (U.prodMk_nhds ((slope_limit hs).prodMk_nhds (y_limit hs)))
  have l:Tendsto (fun u=>Q (u,slopeY s u,y s u)) (𝓝[<]1) (𝓝 0):=by simpa [Q,gg,Function.comp_def] using e
  apply l.congr';filter_upwards [left_dom] with u h;unfold Q d2psi;rw [factor]
  field_simp [(sub_pos.mpr h.2).ne',(gg_pos u).ne'] <;> ring
theorem verticalRegular{s:ℝ}(hs:1≤s):Regular (-3) s (psi s) (dpsi s) (d2psi s):=by
  constructor
  · exact ⟨fun _ h=>(physical hs h).1,fun _ h=>(physical hs h).2.1,fun _ h=>(physical hs h).2.2⟩
  · simpa [psi] using (incoming hs).1
  · rw [show dpsi s 1= -1 by simp[dpsi,y1] ];exact (incoming hs).2.1
  · rw [show d2psi s 1=0 by simp[d2psi,slopeY,ff] ];exact second_limit hs
  · simpa only [show psi s 1=0 by simp [psi],sub_zero,show dpsi s 1= -1 by simp[dpsi,y1],neg_neg] using (incoming hs).2.2
theorem constantRegular(K:ℝ):Regular K (K^2/6) (fun _=>1) (fun _=>0) (fun _=>0):=by
  refine ⟨⟨fun _ _=>hasDerivAt_const ..,fun _ _=>hasDerivAt_const ..,fun u _=>along_constant K u⟩,tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds,?_⟩
  simpa using (tendsto_const_nhds (x:=(0:ℝ)) (f:=𝓝[<](1:ℝ)))
def wr(Y P Z Q:ℝ→ℝ)(u:ℝ):=P u*Z u-Q u*Y u
def scaled(K:ℝ)(Y P Z Q:ℝ→ℝ)(u:ℝ):=ff u/(den K u)^2*wr Y P Z Q u
lemma solve{K s u y p b:ℝ}(f0:ff u≠0)(d0:den K u≠0)(e:reduced K s u y p b=0):
 b=((3*u^2+2*s)/ff u+6/den K u)*p+omega K s/(ff u*den K u)*y:=by
  unfold reduced at e;field_simp [f0,d0];linear_combination e
lemma wrD{K s:ℝ}{Y P B Z Q C:ℝ→ℝ}(h:Equation K s Y P B)(a:Equation K s Z Q C){u:ℝ}
    (hu:u∈Ico (0:ℝ) 1)(d:den K u≠0):
  HasDerivAt (scaled K Y P Z Q) ((2*s/ff u)*scaled K Y P Z Q u) u:=by
  have f0:ff u≠0:=(fpos hu).ne'
  have dd:HasDerivAt (den K) 3 u:=by unfold den;apply ((hasDerivAt_const u K).fun_add ((hasDerivAt_id' u).const_mul 3)).congr_deriv;ring
  have w:=((h.pd u hu).fun_mul (a.yd u hu)).fun_sub ((a.pd u hu).fun_mul (h.yd u hu))
  apply (((ffD u).fun_div (dd.fun_pow 2) (pow_ne_zero _ d)).fun_mul w).congr_deriv
  unfold scaled wr;rw [solve f0 d (h.eq u hu),solve f0 d (a.eq u hu)]
  field_simp [f0,d] <;> ring
/-- A regular vanishing terminal Wronskian forbids another projectively
distinct incoming mode for s>0. The argument never divides by a solution. -/
theorem wronskian_zero{K s:ℝ}{Y P B Z Q C:ℝ→ℝ}(hs:0<s)
    (h:Equation K s Y P B)(a:Equation K s Z Q C)(d:∀u∈Ico (0:ℝ) 1,den K u≠0)
    (end0:Tendsto (scaled K Y P Z Q) (𝓝[<]1) (𝓝 0)){u:ℝ}(hu:u∈Ico (0:ℝ) 1):
    wr Y P Z Q u=0:=by
  let W:=scaled K Y P Z Q
  have da(x:ℝ)(hx:x∈Ico (0:ℝ) 1):HasDerivAt (fun t=>(W t)^2) ((2:ℝ)*W x*((2*s/ff x)*W x)) x:=by
    convert (wrD h a hx (d x hx)).fun_pow 2 using 1 <;> simp [W]
  have mon:MonotoneOn (fun t=>(W t)^2) (Ico (0:ℝ) 1):=by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) (fun x hx=>(da x hx).continuousAt.continuousWithinAt)
      (fun x hx=>(da x (interior_subset hx)).hasDerivWithinAt)
    intro x hx;have p:=fpos (interior_subset hx)
    have b:0<2*s/ff x:=by positivity
    nlinarith [mul_nonneg b.le (sq_nonneg (W x))]
  have tend:Tendsto (fun t=>(W t)^2) (𝓝[<]1) (𝓝 0):=by simpa [W] using end0.pow 2
  have le:(W u)^2≤0:=by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds tend
    filter_upwards [left_dom,(lt_mem_nhds hu.2).filter_mono (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))] with v hv uv
    exact mon hu ⟨hv.1.le,hv.2⟩ uv.le
  have z:W u=0:=by nlinarith [sq_nonneg (W u)]
  exact (mul_eq_zero.mp z).resolve_left (div_ne_zero (fpos hu).ne' (pow_ne_zero _ (d u hu)))
end AdS4CFT3.Planar.Hor.Incoming
