import AdS4CFT3.D4FluxSingleStringColor
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue

/-! # The parallel-transport law needed by a separated monopole string pair

A bilocal matter product with independent spacetime color frames cannot
be contracted with fixed Kronecker symbols. For any given differentiable
finite-dimensional Wilson transport on the path, derive the endpoint
covariance from the transport ODE. Anti-Hermitian connections give unitary
transport and uniqueness. This is not an existence claim for distributional
quantum gauge fields or a computation of a Wilson line path integral. -/
noncomputable section
namespace AdS4CFT3.D4FluxWilsonParallel
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental)
def Jet {n:ℕ} (f:ℝ→ColorMatrix n) (v:ColorMatrix n) (t:ℝ):Prop:=
  ∀i j,HasDerivAt (fun s=>f s i j) (v i j) t
theorem jet_mul {n:ℕ} {f g:ℝ→ColorMatrix n} {v w:ColorMatrix n} {t:ℝ}
    (F:Jet f v t) (G:Jet g w t) :
    Jet (fun s=>f s*g s) (v*g t+f t*w) t := by
  intro i j;simp only [Matrix.mul_apply,Matrix.add_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun a _=>(F i a).mul (G a j)
theorem jet_star {n:ℕ} {f:ℝ→ColorMatrix n} {v:ColorMatrix n} {t:ℝ}
    (F:Jet f v t) : Jet (fun s=>star (f s)) (star v) t := by
  intro i j;exact (F j i).star
theorem jet_const {n:ℕ} (A:ColorMatrix n) (t:ℝ) : Jet (fun _=>A) 0 t :=
  fun i j=>hasDerivAt_const t (A i j)
theorem constant {n:ℕ} {f:ℝ→ColorMatrix n} (z:∀t,Jet f 0 t) (a b:ℝ) : f a=f b := by
  ext i j;apply is_const_of_deriv_eq_zero (fun t=>(z t i j).differentiableAt) (fun t=>(z t i j).deriv)

structure Solves {n:ℕ} (A T:ℝ→ColorMatrix n) (a:ℝ):Prop where
  initial:T a=1
  evolution:∀t,Jet T (A t*T t) t
def skew {n:ℕ} (A:ℝ→ColorMatrix n):Prop:=∀t,star (A t)= -A t
def localFrame {n:ℕ} (G:ℝ→UN n) (Gdot A:ℝ→ColorMatrix n) (t:ℝ):ColorMatrix n:=
  (Gdot t+(G t).val*A t)*star (G t).val
def endpoint {n:ℕ} (G:ℝ→UN n) (T:ℝ→ColorMatrix n) (a t:ℝ):ColorMatrix n:=
  bifundamental (G t,G a) (T t)
theorem covariance {n:ℕ} {A T:ℝ→ColorMatrix n} {a:ℝ} (H:Solves A T a)
    (G:ℝ→UN n) (Gdot:ℝ→ColorMatrix n) (d:∀t,Jet (fun s=>(G s).val) (Gdot t) t) :
    Solves (localFrame G Gdot A) (endpoint G T a) a := by
  constructor
  · simpa [endpoint,bifundamental,H.initial] using (G a).property.2
  · intro t
    have E:=jet_mul (jet_mul (d t) (H.evolution t)) (jet_const (star (G a).val) t)
    change Jet (fun s=>((G s).val*T s)*star (G a).val) _ t
    convert E using 1
    unfold localFrame endpoint bifundamental
    calc
      _=(Gdot t+(G t).val*A t)*(star (G t).val*(G t).val)*T t*star (G a).val:=by simp only [mul_assoc]
      _=_:=by simp [Matrix.UnitaryGroup.star_mul_self,add_mul,mul_assoc]
theorem overlaps {n:ℕ} {A T S:ℝ→ColorMatrix n} {a:ℝ} (h:skew A)
    (t1:Solves A T a) (t2:Solves A S a) (t:ℝ) : star (T t)*S t=1 := by
  have e:∀s,Jet (fun v=>star (T v)*S v) 0 s:=by
    intro s
    have v:=jet_mul (jet_star (t1.evolution s)) (t2.evolution s)
    simpa only [star_mul,h s, mul_neg,neg_mul,mul_assoc,neg_add_cancel] using v
  have z:=constant e t a
  simpa [t1.initial,t2.initial] using z
theorem compact {n:ℕ} {A T:ℝ→ColorMatrix n} {a:ℝ} (h:skew A)
    (t1:Solves A T a) (t:ℝ) : T t∈Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (overlaps h t1 t1 t)
theorem unique {n:ℕ} {A T S:ℝ→ColorMatrix n} {a:ℝ} (h:skew A)
    (t1:Solves A T a) (t2:Solves A S a) : T=S := by
  funext t
  have m:=congrArg (fun B:ColorMatrix n=>T t*B) (overlaps h t1 t2 t)
  have U:T t*star (T t)=1:=Matrix.mem_unitaryGroup_iff.mp (compact h t1 t)
  simpa only [←mul_assoc,U,one_mul,mul_one] using m.symm

theorem connection_skew {n:ℕ} {A:ℝ→ColorMatrix n} (h:skew A) (G:ℝ→UN n)
    (Gdot:ℝ→ColorMatrix n) (d:∀t,Jet (fun s=>(G s).val) (Gdot t) t) :
    skew (localFrame G Gdot A) := by
  intro t
  have path:(fun s=>(G s).val*star (G s).val)=fun _=>(1:ColorMatrix n):=
    funext fun s=>(G s).property.2
  have j:=jet_mul (d t) (jet_star (d t))
  change Jet (fun s=>(G s).val*star (G s).val) _ t at j
  rw [path] at j
  have rel:Gdot t*star (G t).val+(G t).val*star (Gdot t)=0:=by
    ext i k;exact (j i k).unique (jet_const 1 t i k)
  have neg:(G t).val*star (Gdot t)= -(Gdot t*star (G t).val):=by
    rw [eq_neg_iff_add_eq_zero,add_comm];exact rel
  simp only [localFrame,star_mul,star_add,star_star,h t,mul_add,add_mul,mul_neg,neg_mul,mul_assoc,
    neg_add,neg]
end AdS4CFT3.D4FluxWilsonParallel
#print axioms AdS4CFT3.D4FluxWilsonParallel.covariance
#print axioms AdS4CFT3.D4FluxWilsonParallel.unique
#print axioms AdS4CFT3.D4FluxWilsonParallel.connection_skew
