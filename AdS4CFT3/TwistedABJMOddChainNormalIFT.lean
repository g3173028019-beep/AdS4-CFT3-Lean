import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic
/-! # Normal operator of a genuine odd alternating chiral collision chain
A path with m+1 lower and m upper roots plus one isolated upper
spectator has 2m+2 independent normal variables: one root amplitude,
one spectator, and two normal edge ratios per upper root. At the
reciprocal boundary, after normalizing each factor by its nonzero
on-shell value, the row variations are:
 lower0: h+ℓ0; lower i+1: h+u_i+ℓ_{i+1}, with ℓ_m=0;
 upper i: h+ℓ_i+u_i; isolated upper: z.
Subtracting the actual lower and upper rows gives a backward
recurrence. Hence the full Bethe normal derivative is invertible
at every finite length, not just the previously resolved 4×4 V.
The abstract IFT at the end is used only after the physical
desingularized rows are identified with this boundary operator. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter

abbrev Labels (m:ℕ):=Unit⊕(Unit⊕(Fin m⊕Fin m))
abbrev Normals (m:ℕ):=Labels m→ℂ
def rootLabel (m:ℕ):Labels m:=.inl ()
def spectatorLabel (m:ℕ):Labels m:=.inr (.inl ())
def leftEdge {m:ℕ}(i:Fin m):Labels m:=.inr (.inr (.inl i))
def rightEdge {m:ℕ}(i:Fin m):Labels m:=.inr (.inr (.inr i))

def edgeExtended {m:ℕ}(v:Normals m)(i:ℕ):ℂ:=
    if h:i<m then v (leftEdge ⟨i,h⟩) else 0
theorem edgeExtended_apply {m:ℕ}(v:Normals m)(i:Fin m):
    edgeExtended v i.val=v (leftEdge i):=by simp [edgeExtended,i.isLt]
theorem edgeExtended_last_zero {m:ℕ}(v:Normals m):edgeExtended v m=0:=by simp [edgeExtended]
theorem edgeExtended_add {m:ℕ}(v w:Normals m)(i:ℕ):
    edgeExtended (v+w) i=edgeExtended v i+edgeExtended w i:=by
  by_cases h:i<m <;>simp [edgeExtended,h]
theorem edgeExtended_smul {m:ℕ}(c:ℂ)(v:Normals m)(i:ℕ):
    edgeExtended (c • v) i=c*edgeExtended v i:=by
  by_cases h:i<m <;>simp [edgeExtended,h]

def normalRows {m:ℕ}(v:Normals m):Normals m
  | .inl _=>v (rootLabel m)+edgeExtended v 0
  | .inr (.inl _)=>v (spectatorLabel m)
  | .inr (.inr (.inl i))=>v (rootLabel m)+v (rightEdge i)+edgeExtended v (i.val+1)
  | .inr (.inr (.inr i))=>v (rootLabel m)+v (leftEdge i)+v (rightEdge i)

def normalLinear (m:ℕ):Normals m→ₗ[ℂ]Normals m where
  toFun:=normalRows
  map_add' v w:=by
    funext q
    rcases q with q|q
    · simp [normalRows,edgeExtended_add];ring
    rcases q with q|q
    · rfl
    rcases q with q|q <;>simp [normalRows,edgeExtended_add] <;>ring
  map_smul' c v:=by
    funext q
    rcases q with q|q
    · simp [normalRows,edgeExtended_smul];ring
    rcases q with q|q
    · rfl
    rcases q with q|q <;>simp [normalRows,edgeExtended_smul] <;>ring

theorem extended_edge_telescopes {m:ℕ}(v:Normals m)
    (H:∀i<m,edgeExtended v (i+1)=edgeExtended v i):
    ∀i≤m,edgeExtended v i=0:=by
  have T(i n:ℕ)(hn:i+n≤m):edgeExtended v i=edgeExtended v (i+n):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have h:i+n<m:=by omega
      exact (ih (by omega)).trans (by rw [show i+(n+1)=i+n+1 by omega,H _ h])
  intro i hi
  have E:=T i (m-i) (by omega)
  rw [Nat.add_sub_of_le hi,edgeExtended_last_zero] at E
  exact E

theorem normal_rows_zero_kernel {m:ℕ}(v:Normals m)(H:normalRows v=0):v=0:=by
  have root:v (rootLabel m)+edgeExtended v 0=0:=congrFun H (rootLabel m)
  have spec:v (spectatorLabel m)=0:=congrFun H (spectatorLabel m)
  have lo(i:Fin m):v (rootLabel m)+v (rightEdge i)+edgeExtended v (i.val+1)=0:=
    congrFun H (leftEdge i)
  have hi(i:Fin m):v (rootLabel m)+v (leftEdge i)+v (rightEdge i)=0:=
    congrFun H (rightEdge i)
  have recur:∀i<m,edgeExtended v (i+1)=edgeExtended v i:=by
    intro i h
    have A:=lo ⟨i,h⟩;have B:=hi ⟨i,h⟩
    rw [edgeExtended_apply v ⟨i,h⟩]
    linear_combination A-B
  have all:=extended_edge_telescopes v recur
  have H0:v (rootLabel m)=0:=by rw [all 0 (Nat.zero_le _),add_zero] at root;exact root
  have H1(i:Fin m):v (leftEdge i)=0:=by rw [←edgeExtended_apply v i];exact all _ i.isLt.le
  have H2(i:Fin m):v (rightEdge i)=0:=by
    have A:=hi i
    rw [H0,H1 i,zero_add,zero_add] at A;exact A
  funext q
  rcases q with q|q
  · cases q;exact H0
  rcases q with q|q
  · cases q;exact spec
  rcases q with q|q
  · exact H1 q
  · exact H2 q

theorem normalLinear_injective (m:ℕ):Function.Injective (normalLinear m):=by
  intro v w H
  apply sub_eq_zero.mp
  apply normal_rows_zero_kernel
  change normalLinear m (v-w)=0
  rw [map_sub,H,sub_self]

def normalDerivative (m:ℕ):Normals m→L[ℂ]Normals m:=(normalLinear m).toContinuousLinearMap

theorem normalDerivative_isInvertible (m:ℕ):(normalDerivative m).IsInvertible:=by
  exact ⟨((normalLinear m).linearEquivOfInjective (normalLinear_injective m) rfl).toContinuousLinearEquiv,rfl⟩

def boundaryExponentialRows {m:ℕ}(v:Normals m):Normals m:=fun q=>Complex.exp (normalRows v q)-1

theorem boundary_rows_zero (m:ℕ):boundaryExponentialRows (m:=m) 0=0:=by
  funext q
  change Complex.exp (normalLinear m 0 q)-1=0
  rw [map_zero,Pi.zero_apply,Complex.exp_zero,sub_self]

theorem derivative_of_boundary_rows (m:ℕ):
    HasFDerivAt (boundaryExponentialRows (m:=m)) (normalDerivative m) 0:=by
  apply hasFDerivAt_pi''
  intro q
  have A:HasFDerivAt (fun v:Normals m=>normalRows v q)
      ((ContinuousLinearMap.proj q).comp (normalDerivative m)) 0:=by
    have H:HasFDerivAt (fun v:Normals m=>(normalDerivative m v) q)
      ((ContinuousLinearMap.proj q).comp (normalDerivative m)) 0:=
      (ContinuousLinearMap.proj q : Normals m→L[ℂ]ℂ).hasFDerivAt.comp 0 (normalDerivative m).hasFDerivAt
    exact H
  have Z:normalRows (0:Normals m) q=0:=by change normalLinear m 0 q=0;rw [map_zero];rfl
  change HasFDerivAt (fun v:Normals m=>Complex.exp (normalRows v q)-1)
    ((ContinuousLinearMap.proj q).comp (normalDerivative m)) 0
  simpa only [Z,Complex.exp_zero,one_smul] using A.cexp.sub_const (1:ℂ)

theorem implicit_chain_resolution (m:ℕ)(f:ℂ×Normals m→Normals m)
    (analytic:AnalyticAt ℂ f (0,0))
    (boundary:(fun v:Normals m=>f (0,v))=ᶠ[𝓝 0] boundaryExponentialRows):
    ∃G:ℂ→Normals m,G 0=0∧AnalyticAt ℂ G 0∧(∀ᶠt:ℂ in 𝓝 0,f (t,G t)=0):=by
  have Z:f (0,0)=0:=boundary.eq_of_nhds.trans (boundary_rows_zero m)
  have V:fderiv ℂ (fun v:Normals m=>f (0,v)) 0=normalDerivative m:=by
    rw [boundary.fderiv_eq,(derivative_of_boundary_rows m).fderiv]
  let O:ℂ×Normals m:=(0,0)
  have H:ContDiffAt ℂ ω f O:=analytic.contDiffAt
  let right:=ContinuousLinearMap.inr ℂ ℂ (Normals m)
  let df:=fderiv ℂ f O
  have dr:HasFDerivAt (fun v=>f (right v)) (df.comp right) (0:Normals m):=
    (H.differentiableAt (by decide)).hasFDerivAt.comp _ right.hasFDerivAt
  have vert:df.comp right=normalDerivative m:=dr.fderiv.symm.trans V
  have inv:(df.comp right).IsInvertible:=by rw [vert];exact normalDerivative_isInvertible m
  let G:=H.implicitFunction (by decide) inv
  refine ⟨G,H.implicitFunction_apply_self (by decide) inv,(H.contDiffAt_implicitFunction (by decide) inv).analyticAt,?_⟩
  filter_upwards [H.eventually_apply_implicitFunction (by decide) inv] with t ht
  exact ht.trans Z

#print axioms normal_rows_zero_kernel
#print axioms implicit_chain_resolution
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

