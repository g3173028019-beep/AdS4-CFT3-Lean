import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic
/-! # Arbitrary many odd-path normal blocks and exact global IFT
A finite collision forest consists of disjoint odd alternating paths
and isolated vertices, each with independent root amplitude h and
two normal pole coordinates per inner pair. At the reciprocal
boundary each nonincident matter factor equals one, so its
contribution to the vertical derivative vanishes. Each physical
component has exactly the same normal row pattern, regardless of
which gauge node is in excess. The block diagonal system is
invertible at every finite forest size by an exact recurrence,
without a uniform large-N inverse bound. The IFT is used only once
the actual nonlinear finite Bethe row map is shown to have this
boundary restriction. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Complex Filter Finset

abbrev LocalLabels(m:ℕ):=Unit⊕(Fin m⊕Fin m)
abbrev LocalNormals(m:ℕ):=LocalLabels m→ℂ
def rootLabel(m:ℕ):LocalLabels m:=Sum.inl ()
def leftLabel {m:ℕ}(i:Fin m):LocalLabels m:=Sum.inr (Sum.inl i)
def rightLabel {m:ℕ}(i:Fin m):LocalLabels m:=Sum.inr (Sum.inr i)
def leftExtended {m:ℕ}(v:LocalNormals m)(i:ℕ):ℂ:=
  if h:i<m then v (leftLabel ⟨i,h⟩) else 0

theorem leftExtended_apply {m:ℕ}(v:LocalNormals m)(i:Fin m):
    leftExtended v i.val=v (leftLabel i):=by simp [leftExtended,i.isLt]
theorem leftExtended_end {m:ℕ}(v:LocalNormals m):leftExtended v m=0:=by simp [leftExtended]
theorem leftExtended_add {m:ℕ}(v w:LocalNormals m)(i:ℕ):
    leftExtended (v+w) i=leftExtended v i+leftExtended w i:=by
  by_cases H:i<m <;>simp [leftExtended,H]
theorem leftExtended_smul {m:ℕ}(a:ℂ)(v:LocalNormals m)(i:ℕ):
    leftExtended (a • v) i=a*leftExtended v i:=by
  by_cases H:i<m <;>simp [leftExtended,H]

def localRows {m:ℕ}(v:LocalNormals m):LocalNormals m
  | .inl _=>v (rootLabel m)+leftExtended v 0
  | .inr (.inl i)=>v (rootLabel m)+v (rightLabel i)+leftExtended v (i.val+1)
  | .inr (.inr i)=>v (rootLabel m)+v (leftLabel i)+v (rightLabel i)

def localLinear(m:ℕ):LocalNormals m→ₗ[ℂ]LocalNormals m where
  toFun:=localRows
  map_add' v w:=by
    funext q
    rcases q with q|q
    · simp [localRows,leftExtended_add];ring
    rcases q with q|q <;>simp [localRows,leftExtended_add] <;>ring
  map_smul' a v:=by
    funext q
    rcases q with q|q
    · simp [localRows,leftExtended_smul];ring
    rcases q with q|q <;>simp [localRows,leftExtended_smul] <;>ring

private theorem recurrence_zero {m:ℕ}(v:LocalNormals m)
    (H:∀i<m,leftExtended v (i+1)=leftExtended v i):
    ∀i≤m,leftExtended v i=0:=by
  have E(i n:ℕ)(N:i+n≤m):leftExtended v i=leftExtended v (i+n):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have R:i+n<m:=by omega
      exact (ih (by omega)).trans (by rw [show i+(n+1)=i+n+1 by omega,H _ R])
  intro i I
  have P:=E i (m-i) (by omega)
  rw [Nat.add_sub_of_le I,leftExtended_end] at P
  exact P

theorem local_rows_zero_kernel {m:ℕ}(v:LocalNormals m)(H:localRows v=0):v=0:=by
  have R:v (rootLabel m)+leftExtended v 0=0:=congrFun H (rootLabel m)
  have L(i:Fin m):v (rootLabel m)+v (rightLabel i)+leftExtended v (i.val+1)=0:=
    congrFun H (leftLabel i)
  have U(i:Fin m):v (rootLabel m)+v (leftLabel i)+v (rightLabel i)=0:=
    congrFun H (rightLabel i)
  have E:∀i<m,leftExtended v (i+1)=leftExtended v i:=by
    intro i I
    have A:=L ⟨i,I⟩;have B:=U ⟨i,I⟩
    rw [leftExtended_apply v ⟨i,I⟩]
    linear_combination A-B
  have Z:=recurrence_zero v E
  have H0:v (rootLabel m)=0:=by rw [Z 0 (Nat.zero_le _),add_zero] at R;exact R
  have H1(i:Fin m):v (leftLabel i)=0:=by rw [←leftExtended_apply v i];exact Z _ i.isLt.le
  have H2(i:Fin m):v (rightLabel i)=0:=by
    have A:=U i
    rw [H0,H1 i,zero_add,zero_add] at A;exact A
  funext q
  rcases q with q|q
  · cases q;exact H0
  rcases q with q|q
  · exact H1 q
  · exact H2 q

theorem isolated_vertex_normal_row(v:LocalNormals 0):
    localRows v (rootLabel 0)=v (rootLabel 0):=by simp [localRows,leftExtended,rootLabel]

variable {C:Type*}[Fintype C](m:C→ℕ)
abbrev Labels:=Σ c:C,LocalLabels (m c)
abbrev Normals:=Labels m→ℂ
def restrictComponent(v:Normals m)(c:C):LocalNormals (m c):=fun q=>v ⟨c,q⟩
def globalRows(v:Normals m):Normals m:=fun q=>localRows (restrictComponent m v q.1) q.2

theorem global_rows_zero_kernel(v:Normals m)(H:globalRows m v=0):v=0:=by
  have E(c:C):localRows (restrictComponent m v c)=0:=by
    funext q;exact congrFun H ⟨c,q⟩
  have Z(c:C):restrictComponent m v c=0:=local_rows_zero_kernel _ (E c)
  funext q
  exact congrFun (Z q.1) q.2

def globalLinear:Normals m→ₗ[ℂ]Normals m where
  toFun:=globalRows m
  map_add' v w:=by
    funext q
    change localLinear (m q.1) (restrictComponent m (v+w) q.1) q.2=_
    have E:restrictComponent m (v+w) q.1=restrictComponent m v q.1+restrictComponent m w q.1:=rfl
    rw [E,map_add]
    rfl
  map_smul' a v:=by
    funext q
    change localLinear (m q.1) (restrictComponent m (a • v) q.1) q.2=_
    have E:restrictComponent m (a • v) q.1=a • restrictComponent m v q.1:=rfl
    rw [E,map_smul]
    rfl

theorem globalLinear_injective:Function.Injective (globalLinear m):=by
  intro v w E
  apply sub_eq_zero.mp
  apply global_rows_zero_kernel m
  change globalLinear m (v-w)=0
  rw [map_sub,E,sub_self]

def globalDerivative:Normals m→L[ℂ]Normals m:=(globalLinear m).toContinuousLinearMap
theorem globalDerivative_invertible:(globalDerivative m).IsInvertible:=by
  exact ⟨((globalLinear m).linearEquivOfInjective (globalLinear_injective m) rfl).toContinuousLinearEquiv,rfl⟩

def boundaryRows(v:Normals m):Normals m:=fun q=>Complex.exp (globalRows m v q)-1
theorem boundaryRows_zero:boundaryRows m 0=0:=by
  funext q
  change Complex.exp (globalLinear m 0 q)-1=0
  rw [map_zero,Pi.zero_apply,Complex.exp_zero,sub_self]

theorem boundaryRows_derivative:
    HasFDerivAt (boundaryRows m) (globalDerivative m) 0:=by
  apply hasFDerivAt_pi''
  intro q
  have E:HasFDerivAt (fun v:Normals m=>globalRows m v q)
      ((ContinuousLinearMap.proj q).comp (globalDerivative m)) 0:=
    (ContinuousLinearMap.proj q:Normals m→L[ℂ]ℂ).hasFDerivAt.comp 0 (globalDerivative m).hasFDerivAt
  have Z:globalRows m (0:Normals m) q=0:=by change globalLinear m 0 q=0;rw [map_zero];rfl
  change HasFDerivAt (fun v:Normals m=>Complex.exp (globalRows m v q)-1)
    ((ContinuousLinearMap.proj q).comp (globalDerivative m)) 0
  simpa only [Z,Complex.exp_zero,one_smul] using E.cexp.sub_const (1:ℂ)

theorem analytic_forest_resolution (f:ℂ×Normals m→Normals m)
    (analytic:AnalyticAt ℂ f (0,0))
    (boundary:(fun v:Normals m=>f (0,v))=ᶠ[𝓝 0] boundaryRows m):
    ∃G:ℂ→Normals m,G 0=0∧AnalyticAt ℂ G 0∧(∀ᶠt:ℂ in 𝓝 0,f (t,G t)=0):=by
  have Z:f (0,0)=0:=boundary.eq_of_nhds.trans (boundaryRows_zero m)
  have V:fderiv ℂ (fun v:Normals m=>f (0,v)) 0=globalDerivative m:=by
    rw [boundary.fderiv_eq,(boundaryRows_derivative m).fderiv]
  let O:ℂ×Normals m:=(0,0)
  have H:ContDiffAt ℂ ω f O:=analytic.contDiffAt
  let right:=ContinuousLinearMap.inr ℂ ℂ (Normals m)
  let df:=fderiv ℂ f O
  have dr:HasFDerivAt (fun v=>f (right v)) (df.comp right) (0:Normals m):=
    (H.differentiableAt (by decide)).hasFDerivAt.comp _ right.hasFDerivAt
  have vert:df.comp right=globalDerivative m:=dr.fderiv.symm.trans V
  have inv:(df.comp right).IsInvertible:=by rw [vert];exact globalDerivative_invertible m
  let G:=H.implicitFunction (by decide) inv
  refine ⟨G,H.implicitFunction_apply_self (by decide) inv,(H.contDiffAt_implicitFunction (by decide) inv).analyticAt,?_⟩
  filter_upwards [H.eventually_apply_implicitFunction (by decide) inv] with t ht
  exact ht.trans Z

#print axioms global_rows_zero_kernel
#print axioms analytic_forest_resolution
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

