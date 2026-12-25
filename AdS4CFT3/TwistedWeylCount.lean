import AdS4CFT3.TwistedAlgebraicBAE
import Mathlib.Data.Fintype.Perm
/-! # Weyl-covariant isolated Bethe roots and their ordered count
The 2N-variable polynomialisation has the exact S_N×S_N symmetry. At an
admissible point isolation of the rational equations implies isolation of
the affine complex polynomial zero. Every separated Weyl orbit contributes
exactly (N!)² ordered zeros. The affine Bézout inequality is declared as a
named theorem parameter, not a global axiom or a kernel proof of Bézout. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Set Filter Finset MvPolynomial
open scoped Topology
abbrev Weyl (N:ℕ):=Equiv.Perm (Fin N)×Equiv.Perm (Fin N)
def wCoord {N:ℕ}(g:Weyl N):Cartan N≃Cartan N:=Equiv.sumCongr g.1 g.2
def act {N:ℕ}(g:Weyl N)(z:Point N):Point N:=z∘wCoord g
def rev {N:ℕ}(g:Weyl N):Weyl N:=(g.1.symm,g.2.symm)
theorem act_inverse {N:ℕ}(g:Weyl N)(z:Point N):act (rev g) (act g z)=z ∧ act g (act (rev g) z)=z:=by
  constructor <;>funext x <;>cases x <;>simp [act,wCoord,rev]
theorem act_continuous {N:ℕ}(g:Weyl N):Continuous (act g):=by apply continuous_pi;intro i;exact continuous_apply _
theorem arm_act {N:ℕ}(g:Weyl N)(z:Point N)(b:Bool)(u:Cartan N):
    prodArm b (act g z) u=prodArm b z (wCoord g u):=by
  cases u with
  | inl i=>exact Equiv.prod_comp g.2 (fun j=>pair b z (g.1 i) j^2)
  | inr j=>exact Equiv.prod_comp g.1 (fun i=>pair b z i (g.2 j)^2)
theorem zero_act {N k:ℕ}{z:Point N}(hz:z∈zeroSet N k)(g:Weyl N):act g z∈zeroSet N k:=by
  intro u;rw [eval_eq,arm_act,arm_act];exact (eval_eq k z (wCoord g u)).symm.trans (hz _)
def IsolatedAt {X:Type*}[TopologicalSpace X](A:Set X)(x:X):Prop:=x∈A ∧ ∀ᶠ y in 𝓝 x,y∈A→y=x
theorem isolated_act {N k:ℕ}{z:Point N}(h:IsolatedAt (zeroSet N k) z)(g:Weyl N):
    IsolatedAt (zeroSet N k) (act g z):=by
  refine ⟨zero_act h.1 g,?_⟩
  have H:Tendsto (act (rev g)) (𝓝 (act g z)) (𝓝 z):=by simpa only [(act_inverse g z).1] using (act_continuous (rev g)).tendsto (act g z)
  filter_upwards [H.eventually h.2] with y hy
  intro E;have q:=congrArg (act g) (hy (zero_act E (rev g)));simpa only [(act_inverse g y).2] using q
theorem regular_near {N:ℕ}{z:Point N}(R:regular z):∀ᶠ y in 𝓝 z,regular y:=by
  have h1:∀ᶠ y:Point N in 𝓝 z,∀u,y u≠0:=Filter.eventually_all.mpr fun u=>(continuous_apply u).continuousAt.eventually_ne (R.1 u)
  have h2:∀ᶠ y:Point N in 𝓝 z,∀i j,pair true y i j≠0:=by
    apply Filter.eventually_all.mpr;intro i;apply Filter.eventually_all.mpr;intro j
    have hc:Continuous (fun y:Point N=>pair true y i j):=by simp only [pair,ite_true];fun_prop
    exact hc.continuousAt.eventually_ne (R.2 i j)
  exact h1.and h2
theorem isolated_polynomial {N k:ℕ}{z:Point N}(R:regular z)(H:IsolatedAt (solutionSet N k) z):
    IsolatedAt (zeroSet N k) z:=by
  refine ⟨(regular_variety R).mpr H.1,?_⟩
  filter_upwards [regular_near R,H.2] with y hy he;exact fun h=>he ((regular_variety hy).mp h)
def separated {N:ℕ}(z:Point N):Prop:=Function.Injective (z∘low) ∧ Function.Injective (z∘high)
theorem weyl_free {N:ℕ}{z:Point N}(H:separated z):Function.Injective (fun g:Weyl N=>act g z):=by
  intro g h e
  apply Prod.ext
  · apply Equiv.ext;intro i;exact H.1 (congrFun e (low i))
  · apply Equiv.ext;intro j;exact H.2 (congrFun e (high j))
/-- Standard affine Bézout input over ℂ, with positive common total-degree cap.
It bounds isolated roots even when other components are positive-dimensional. -/
def AffineBezoutInput (N:ℕ):Prop:=∀(F:Cartan N→Poly N)(d:ℕ),0<d→(∀u,(F u).totalDegree≤d)→
  ∀S:Finset (Point N),(∀z∈S,IsolatedAt {x|∀u,eval x (F u)=0} z)→S.card≤d^(Fintype.card (Cartan N))
theorem weyl_isolated_bound {N k:ℕ}(hk:0<k)(B:AffineBezoutInput N){α:Type*}[Fintype α]
    (z:α→Point N)(reg:∀a,regular (z a))(sep:∀a,separated (z a))
    (isol:∀a,IsolatedAt (solutionSet N k) (z a))
    (different:∀a b,∀g h:Weyl N,act g (z a)=act h (z b)→a=b):
    Fintype.card α * N.factorial^2≤(2*N+k)^(2*N):=by
  classical
  let f:=fun t:α×Weyl N=>act t.2 (z t.1)
  have inj:Function.Injective f:=by
    rintro ⟨a,g⟩ ⟨b,h⟩ e
    obtain rfl:=different a b g h e
    exact Prod.ext rfl (weyl_free (sep a) e)
  let S:=Finset.univ.image f
  have E:∀y∈S,IsolatedAt (zeroSet N k) y:=by
    intro y hy;obtain ⟨⟨a,g⟩,_,rfl⟩:=Finset.mem_image.mp hy
    exact isolated_act (isolated_polynomial (reg a) (isol a)) g
  have H:=B (equation N k) (2*N+k) (by omega) (degree_system N k) S E
  simpa only [S,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_perm,Cartan,Weyl,pow_two,two_mul] using H
#print axioms regular_near
#print axioms weyl_isolated_bound
end AdS4CFT3.Twisted.AlgebraicBethe
