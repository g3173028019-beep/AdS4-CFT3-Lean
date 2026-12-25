import AdS4CFT3.DibaryonDeterminant
import Mathlib.Analysis.Complex.Liouville
/-! Projective holomorphic wavefunctions in homogeneous coordinates:
on the punctured cone, a section of O(N) has weight N under nonzero
complex rescaling. Every affine line avoiding the origin then has
polynomial restriction of degree at most N, via Liouville growth at
infinity. For positive degree no regularity at the cone tip is needed. -/
noncomputable section
namespace AdS4CFT3.ProjectiveHolomorphic
open Filter Asymptotics Bornology
open scoped Topology
abbrev A (d:ℕ):=Fin d→ℂ
def Punctured {d:ℕ} (N:ℕ) (f:A d→ℂ):Prop:=
  DifferentiableOn ℂ f {0}ᶜ ∧ ∀(a:ℂ) (x:A d),a≠0→x≠0→f (a • x)=a^N*f x
def Wave {d:ℕ} (N:ℕ) (f:A d→ℂ):Prop:=
  DifferentiableOn ℂ f {0}ᶜ ∧ ∀(a:ℂ) (x:A d),f (a • x)=a^N*f x
theorem away {d N:ℕ} {f:A d→ℂ} (hf:Punctured N f) {x:A d} (hx:x≠0):DifferentiableAt ℂ f x:=
  (hf.1 x hx).differentiableAt (isOpen_compl_singleton.mem_nhds hx)
theorem line_free {d N:ℕ} {f:A d→ℂ} (hf:Punctured N f) (a b:A d) (hb:b≠0) (h:∀t:ℂ,a+t • b≠0):
    ∃q:Polynomial ℂ,q.natDegree≤N ∧ ∀t:ℂ,f (a+t • b)=q.eval t:=by
  have df:Differentiable ℂ (fun t:ℂ=>f (a+t • b)):=fun t=>(away hf (h t)).comp t (by fun_prop)
  have c:Tendsto (fun t:ℂ=>t⁻¹ • a+b) (cobounded ℂ) (𝓝 b):=by simpa using ((tendsto_inv₀_cobounded (α:=ℂ)).smul_const a).add_const b
  have fc:=((away hf hb).continuousAt.tendsto.comp c).norm
  have B:∀ᶠ t:ℂ in cobounded ℂ,‖f (t⁻¹ • a+b)‖<‖f b‖+1:=fc.eventually_lt_const (by linarith)
  have G:(fun t:ℂ=>f (a+t • b))=O[cobounded ℂ](fun t:ℂ=>t^N):=by
    apply IsBigO.of_bound (‖f b‖+1)
    filter_upwards [B,eventually_ne_cobounded (0:ℂ)] with t ht e
    have eq:t • (t⁻¹ • a+b)=a+t • b:=by simp [smul_add,smul_smul,e]
    have nz:t⁻¹ • a+b≠0:=by intro w;have K:=h t;rw [←eq,w,smul_zero] at K;exact K rfl
    rw [←eq,hf.2 t _ e nz,norm_mul,mul_comm];exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
  obtain ⟨q,deg,k⟩:=df.exists_eq_polynomial_eval_of_isBigO_pow G
  exact ⟨q,deg,congrFun k⟩
theorem lines {d N:ℕ} {f:A d→ℂ} (hf:Wave N f) (a b:A d):
    ∃q:Polynomial ℂ,q.natDegree≤N ∧ ∀t:ℂ,f (a+t • b)=q.eval t:=by
  by_cases b0:b=0
  · subst b;exact ⟨Polynomial.C (f a),by simp,fun t=>by simp⟩
  by_cases all:∀t:ℂ,a+t • b≠0
  · exact line_free ⟨hf.1,fun t x _ _=>hf.2 t x⟩ a b b0 all
  push_neg at all;obtain ⟨s,hs⟩:=all
  have shifted (t:ℂ):a+t • b=(t-s) • b:=by rw [sub_smul];abel_nf at hs ⊢;linear_combination (norm:=abel) hs
  refine ⟨((Polynomial.X-Polynomial.C s)^N)*Polynomial.C (f b),?_,fun t=>?_⟩
  · grw [Polynomial.natDegree_mul_le,Polynomial.natDegree_C,add_zero,Polynomial.natDegree_pow_le,Polynomial.natDegree_sub_le,Polynomial.natDegree_X_le,Polynomial.natDegree_C];simp
  · rw [shifted,hf.2];simp
/-- Off-tip extension of any positive-weight section is forced to vanish
at the origin. Holomorphy there is not a hypothesis of the argument. -/
theorem extension_pos {d N:ℕ} {f:A d→ℂ} (hN:0<N) (hf:Punctured N f):
    ∃g:A d→ℂ,Wave N g ∧ ∀x≠0,g x=f x:=by
  classical
  let g (x:A d):ℂ:=if x=0 then 0 else f x
  have agree:∀x≠0,g x=f x:=fun x hx=>if_neg hx
  refine ⟨g,⟨hf.1.congr (fun x hx=>agree x hx),?_⟩,agree⟩
  intro a x;by_cases ha:a=0
  · subst a;simp [g,zero_pow hN.ne']
  · by_cases hx:x=0
    · subst x;simp [g]
    · rw [agree _ (smul_ne_zero ha hx),agree x hx,hf.2 _ _ ha hx]
end AdS4CFT3.ProjectiveHolomorphic
#print axioms AdS4CFT3.ProjectiveHolomorphic.line_free
#print axioms AdS4CFT3.ProjectiveHolomorphic.lines
#print axioms AdS4CFT3.ProjectiveHolomorphic.extension_pos
