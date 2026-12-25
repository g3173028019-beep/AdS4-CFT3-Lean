import AdS4CFT3.RenyiShapeBoundary
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # The actual normalized Fefferman–Graham radial chart near the charged AdS boundary
u=1/r, z=u exp(∫₀ᵘ t B(t)dt). The harmless max extends the primitive
away from the boundary; it never changes the physical local chart or its jets. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.FGC
open Real Set Filter General MeasureTheory
open scoped Topology
def R(M Q u:ℝ):=sqrt (max (F M Q u) (1/2))
def B(M Q u:ℝ):=(1+2*M*u+Q^2*u^2)/(R M Q u*(1+R M Q u))
def I(M Q u:ℝ):=∫x in 0..u,x*B M Q x
def E(M Q u:ℝ):=exp (I M Q u)
def z(M Q u:ℝ):=u*E M Q u
def A(M Q u:ℝ):=exp (2*I M Q u)
lemma Rp(M Q u:ℝ):0<R M Q u:=sqrt_pos.mpr (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (le_max_right _ _))
lemma Rc(M Q:ℝ):Continuous (R M Q):=by unfold R F;fun_prop
lemma Bc(M Q:ℝ):Continuous (B M Q):=by
  have num:Continuous (fun u:ℝ=>1+2*M*u+Q^2*u^2):=by fun_prop
  exact num.div ((Rc M Q).mul (continuous_const.add (Rc M Q))) (fun u=>mul_ne_zero (Rp M Q u).ne' (by linarith [Rp M Q u]))
lemma ID(M Q u:ℝ):HasDerivAt (I M Q) (u*B M Q u) u:=by
  exact (continuous_id.mul (Bc M Q)).integral_hasStrictDerivAt 0 u |>.hasDerivAt
@[simp] lemma R0(M Q:ℝ):R M Q 0=1:=by norm_num [R,F]
@[simp] lemma B0(M Q:ℝ):B M Q 0=1/2:=by norm_num [B]
@[simp] lemma I0(M Q:ℝ):I M Q 0=0:=by simp [I]
@[simp] lemma E0(M Q:ℝ):E M Q 0=1:=by simp [E]
@[simp] lemma A0(M Q:ℝ):A M Q 0=1:=by simp [A]
lemma ep(M Q u:ℝ):0<E M Q u:=exp_pos _
lemma AD(M Q u:ℝ):HasDerivAt (A M Q) (2*u*(B M Q u*A M Q u)) u:=by
  apply ((ID M Q u).const_mul 2).exp.congr_deriv;unfold A;ring
lemma Ader0(M Q:ℝ):HasDerivAt (A M Q) 0 0:=by simpa using AD M Q 0
lemma RD0(M Q:ℝ):HasDerivAt (R M Q) 0 0:=by
  have d:HasDerivAt (F M Q) 0 0:=by
    unfold F
    have x:=hasDerivAt_id' (0:ℝ)
    simpa using ((((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (x.fun_pow 2)).fun_sub ((x.fun_pow 3).const_mul (2*M))).fun_sub ((x.fun_pow 4).const_mul (Q^2)))
  have pos:∀ᶠ t:ℝ in 𝓝 0,1/2<F M Q t:=d.continuousAt.eventually (Ioi_mem_nhds (by norm_num [F]:1/2<F M Q 0))
  apply ((d.sqrt (by norm_num [F])).congr_of_eventuallyEq ?_).congr_deriv
  · simp
  · filter_upwards [pos] with t ht;unfold R;rw [max_eq_left ht.le]
lemma BD0(M Q:ℝ):HasDerivAt (B M Q) M 0:=by
  have x:=hasDerivAt_id' (0:ℝ);have a:=RD0 M Q
  have d:=((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_add (x.const_mul (2*M))).fun_add ((x.fun_pow 2).const_mul (Q^2))
  apply (d.fun_div (a.fun_mul (a.const_add 1)) (by norm_num)).congr_deriv
  norm_num;ring
lemma ED(M Q u:ℝ):HasDerivAt (E M Q) (E M Q u*(u*B M Q u)) u:=(ID M Q u).exp
lemma zD(M Q u:ℝ):HasDerivAt (z M Q) (E M Q u*(1+u^2*B M Q u)) u:=by
  apply ((hasDerivAt_id' u).fun_mul (ED M Q u)).congr_deriv;ring
lemma zD_physical {M Q u:ℝ}(h:1/2≤F M Q u):
    HasDerivAt (z M Q) (E M Q u/sqrt (F M Q u)) u:=by
  have f0:0<F M Q u:=by linarith
  have rr:R M Q u=sqrt (F M Q u):=by unfold R;rw [max_eq_left h]
  have k:(R M Q u)^2=F M Q u:=by rw [rr,sq_sqrt f0.le]
  have one:1+u^2*B M Q u=1/R M Q u:=by
    unfold B;have rp:=Rp M Q u;field_simp [rp.ne',(show 1+R M Q u≠0 by linarith)];unfold F at k;linear_combination k
  apply (zD M Q u).congr_deriv;rw [one,rr];ring
theorem radial_metric {M Q u:ℝ}(p:0<u)(h:1/2≤F M Q u):
    0<deriv (z M Q) u ∧ (deriv (z M Q) u/z M Q u)^2=1/(u^2*F M Q u):=by
  have fp:0<F M Q u:=by linarith
  rw [(zD_physical h).deriv];refine ⟨div_pos (ep M Q u) (sqrt_pos.mpr fp),?_⟩
  unfold z;field_simp [(ep M Q u).ne',p.ne',(sqrt_pos.mpr fp).ne',fp.ne'];rw [sq_sqrt fp.le]
lemma sqE(M Q u:ℝ):E M Q u^2=A M Q u:=by rw [E,A,←Real.exp_nat_mul];push_cast;rfl
lemma uvZ(M Q:ℝ):Tendsto (fun u:ℝ=>z M Q u/u) (𝓝[>] 0) (𝓝 1):=by
  have h:=(ED M Q 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [E0] at h;apply h.congr';filter_upwards [self_mem_nhdsWithin] with t ht;unfold z;field_simp [(show t≠0 from ne_of_gt ht)]
lemma local_chart(M Q:ℝ):∃d:ℝ,0<d ∧ StrictMonoOn (z M Q) (Ioo 0 d) ∧
    ∀u∈Ioo 0 d,(deriv (z M Q) u/z M Q u)^2=1/(u^2*F M Q u):=by
  have c:Continuous (F M Q):=by unfold F;fun_prop
  have h:∀ᶠ u in 𝓝 (0:ℝ),1/2<F M Q u:=c.continuousAt.eventually (Ioi_mem_nhds (by norm_num [F]:1/2<F M Q 0))
  obtain ⟨a,ha,sub⟩:=Metric.eventually_nhds_iff.mp h
  have tr:∀u∈Ioo 0 a,1/2≤F M Q u:=by intro u hu;apply (sub (show dist u 0<a from ?_)).le;simpa [Real.dist_eq,abs_of_pos hu.1] using hu.2
  refine ⟨a,ha,strictMonoOn_of_deriv_pos (convex_Ioo ..) (fun t _=>(zD M Q t).continuousAt.continuousWithinAt) ?_,fun u h=>(radial_metric h.1 (tr u h)).2⟩
  intro u hu;have h':u∈Ioo 0 a:=interior_subset hu;exact (radial_metric h'.1 (tr u h')).1
end AdS4CFT3.Renyi.Shape.FGC
