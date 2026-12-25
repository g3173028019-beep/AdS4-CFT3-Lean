import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic
/-! # Regular (not necessarily diagonal) metric curvature and its true first variation
Coordinate indices are four-dimensional. We use 2Γ and 4Ric to keep all
tensor contractions polynomial, including over the square-zero jet ring. -/
noncomputable section
open Finset
namespace AdS4CFT3.Planar.Hor
abbrev Idx := Fin 4
abbrev D := TrivSqZeroExt ℂ ℂ
def j (a b : ℂ) : D := ⟨a,b⟩
@[simp] lemma jfst(a b:ℂ):(j a b).fst=a:=rfl
@[simp] lemma jsnd(a b:ℂ):(j a b).snd=b:=rfl
@[simp] lemma jmul (a b:D):(a*b).snd=a.fst*b.snd+a.snd*b.fst:=by
  simp [TrivSqZeroExt.snd_mul, mul_comm]
/-- A component and its *actual* derivative with respect to the perturbation parameter. -/
def Rep (f:ℂ→ℂ)(a:D):Prop := f 0=a.fst ∧ HasDerivAt f a.snd 0
lemma Rconst(c:ℂ):Rep (fun _=>c) (j c 0):=⟨rfl,hasDerivAt_const _ _⟩
lemma Radd {f g:ℂ→ℂ}{a b:D}(h:Rep f a)(k:Rep g b):Rep (fun t=>f t+g t) (a+b):=by
  exact ⟨by simp[h.1,k.1],h.2.fun_add k.2⟩
lemma Rsub {f g:ℂ→ℂ}{a b:D}(h:Rep f a)(k:Rep g b):Rep (fun t=>f t-g t) (a-b):=by
  exact ⟨by simp[h.1,k.1],h.2.fun_sub k.2⟩
lemma Rmul {f g:ℂ→ℂ}{a b:D}(h:Rep f a)(k:Rep g b):Rep (fun t=>f t*g t) (a*b):=by
  exact ⟨by simp[h.1,k.1],by simpa only [jmul,h.1,k.1,add_comm,mul_comm] using h.2.fun_mul k.2⟩
/-- The coordinate sum with all four terms spelled out, avoiding any sparsity assumption. -/
def S {K:Type*}[Add K](f:Idx→K):K:=f 0+f 1+f 2+f 3
lemma RS {f:ℂ→Idx→ℂ}{a:Idx→D}(h:∀i,Rep (fun t=>f t i) (a i)):
    Rep (fun t=>S (f t)) (S a):=Radd (Radd (Radd (h 0) (h 1)) (h 2)) (h 3)
structure Frame (K:Type*) where
  g:Idx→Idx→K
  gi:Idx→Idx→K
  dg:Idx→Idx→Idx→K
  dgi:Idx→Idx→Idx→K
  dd:Idx→Idx→Idx→Idx→K
section
variable {K:Type*}[CommRing K]
def lo (F:Frame K)(i j k:Idx) := F.dg j i k + F.dg k i j - F.dg i j k
def dlo(F:Frame K)(a i j k:Idx) := F.dd a j i k + F.dd a k i j - F.dd a i j k
def gamma(F:Frame K)(i j k:Idx) := S fun l=>F.gi i l * lo F l j k
def dgamma(F:Frame K)(a i j k:Idx) := S fun l=>F.dgi a i l * lo F l j k + F.gi i l * dlo F a l j k
def divergence(F:Frame K)(j k:Idx):=S fun i=>dgamma F i i j k-dgamma F k i j i
def product(F:Frame K)(j k:Idx):=S fun i=>S fun l=>gamma F i i l*gamma F l j k - gamma F i k l*gamma F l j i
def fourRic(F:Frame K)(j k:Idx):=divergence F j k+divergence F j k+product F j k
end
structure Represents (F:ℂ→Frame ℂ)(A:Frame D):Prop where
  g:∀i k,Rep (fun t=>(F t).g i k) (A.g i k)
  gi:∀i k,Rep (fun t=>(F t).gi i k) (A.gi i k)
  dg:∀a i k,Rep (fun t=>(F t).dg a i k) (A.dg a i k)
  dgi:∀a i k,Rep (fun t=>(F t).dgi a i k) (A.dgi a i k)
  dd:∀a b i k,Rep (fun t=>(F t).dd a b i k) (A.dd a b i k)
namespace Represents
variable {F:ℂ→Frame ℂ}{A:Frame D}
lemma lower(h:Represents F A)(i j k:Idx):Rep (fun t=>lo (F t) i j k) (lo A i j k):=
  Rsub (Radd (h.dg j i k) (h.dg k i j)) (h.dg i j k)
lemma dlower(h:Represents F A)(a i j k:Idx):Rep (fun t=>dlo (F t) a i j k) (dlo A a i j k):=
  Rsub (Radd (h.dd a j i k) (h.dd a k i j)) (h.dd a i j k)
lemma christ(h:Represents F A)(i j k:Idx):Rep (fun t=>gamma (F t) i j k) (gamma A i j k):=
  RS (fun l=>Rmul (h.gi i l) (h.lower l j k))
lemma dchrist(h:Represents F A)(a i j k:Idx):Rep (fun t=>dgamma (F t) a i j k) (dgamma A a i j k):=
  RS (fun l=>Radd (Rmul (h.dgi a i l) (h.lower l j k)) (Rmul (h.gi i l) (h.dlower a l j k)))
/-- Actual derivative of 4R_jk, independently of the background and the coordinate gauge. -/
theorem ric(h:Represents F A)(j k:Idx):Rep (fun t=>fourRic (F t) j k) (fourRic A j k):=by
  have d:Rep (fun t=>divergence (F t) j k) (divergence A j k):=
    RS (fun i=>Rsub (h.dchrist i i j k) (h.dchrist k i j i))
  exact Radd (Radd d d) (RS fun i=>RS fun l=>
    Rsub (Rmul (h.christ i i l) (h.christ l j k)) (Rmul (h.christ i k l) (h.christ l j i)))
end Represents
end AdS4CFT3.Planar.Hor
