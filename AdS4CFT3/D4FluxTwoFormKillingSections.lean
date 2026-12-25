import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Actual lowest coexact 2-form waves on the round seven-sphere

Start with a parallel Cartesian 3-form Γ on ℝ⁸, complexified if desired.
Its contraction with the Euler field is a linear-coefficient 2-form
Y_{jk}=xⁱΓ_{ijk}. We compute the ambient divergence, the exterior
derivative (3Γ), and its divergence, using derivatives of the coordinate
functions. This gives tangential, closed-field-strength Maxwell modes
of cone degree 1. Restriction is injective ON THE SPHERE: testing on
orthonormal triples of Cartesian frame vectors recovers every coefficient.
In particular this does not count 56 formal labels with an unproved
nonzero map to internal wavefunctions. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoFormKillingSections
abbrev Axis:=Fin 8
abbrev Space:=Axis→ℝ
abbrev Tensor:=Axis→Axis→Axis→ℝ
structure Parallel where
  coeff:Tensor
  swap₁:∀i j k,coeff j i k= -coeff i j k
  swap₂:∀i j k,coeff i k j= -coeff i j k
theorem left_repeat (g:Parallel) (i j:Axis):g.coeff i i j=0:=by linarith [g.swap₁ i i j]
theorem right_repeat (g:Parallel) (i j:Axis):g.coeff i j j=0:=by linarith [g.swap₂ i j j]
theorem outer_repeat (g:Parallel) (i j:Axis):g.coeff i j i=0:=by rw [g.swap₂ i i j,left_repeat,neg_zero]
theorem cyclic (g:Parallel) (i j k:Axis):g.coeff j k i=g.coeff i j k:=by
  rw [g.swap₂ j i k,g.swap₁ i j k,neg_neg]
def inner (x u:Space):ℝ:=∑i:Axis,x i*u i
def unit (i:Axis):Space:=Pi.single i 1
def UnitSphere (x:Space):Prop:=inner x x=1
def Tangent (x u:Space):Prop:=inner x u=0
theorem unit_pair (i j:Axis):inner (unit i) (unit j)=if i=j then 1 else 0:=by
  classical
  simp [inner,unit,Pi.single_apply,ite_mul,eq_comm]
theorem unit_sphere (i:Axis):UnitSphere (unit i):=by simp [UnitSphere,unit_pair]
theorem unit_tangent {i j:Axis} (H:i≠j):Tangent (unit i) (unit j):=by simp [Tangent,unit_pair,H]
def coeff (g:Parallel) (x:Space) (j k:Axis):ℝ:=∑i:Axis,x i*g.coeff i j k
def sectionValue (g:Parallel) (x u v:Space):ℝ:=∑j:Axis,∑k:Axis,u j*v k*coeff g x j k
theorem alternating (g:Parallel) (x:Space) (j k:Axis):coeff g x k j= -coeff g x j k:=by
  simp only [coeff,g.swap₂ _ j k,mul_neg,Finset.sum_neg_distrib]
theorem radial_zero (g:Parallel) (x:Space) (k:Axis):(∑j:Axis,x j*coeff g x j k)=0 := by
  simp only [coeff,Finset.mul_sum]
  have e:(∑j:Axis,∑i:Axis,x j*(x i*g.coeff i j k))=
      -(∑j:Axis,∑i:Axis,x j*(x i*g.coeff i j k)):=by
    calc
      _=(∑i:Axis,∑j:Axis,x j*(x i*g.coeff i j k)):=Finset.sum_comm
      _=_:=by
        simp only [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl;intro i _
        apply Finset.sum_congr rfl;intro j _
        rw [g.swap₁ i j k];ring
  linarith
def shifted (x:Space) (a:Axis) (t:ℝ):Space:=fun i=>x i+t*unit a i
theorem coordinate_shift (g:Parallel) (x:Space) (a j k:Axis) (t:ℝ):
    coeff g (shifted x a t) j k=coeff g x j k+t*g.coeff a j k:=by
  simp [coeff,shifted,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,unit,Pi.single_apply,ite_mul]
theorem coordinate_d (g:Parallel) (x:Space) (a j k:Axis):
    HasDerivAt (fun t=>coeff g (shifted x a t) j k) (g.coeff a j k) 0 := by
  simp only [coordinate_shift]
  convert ((hasDerivAt_id' (0:ℝ)).mul_const (g.coeff a j k)).const_add (coeff g x j k) using 1 <;>simp
def divergence (g:Parallel) (x:Space) (k:Axis):ℝ:=
  ∑a:Axis,deriv (fun t=>coeff g (shifted x a t) a k) 0
def exterior (g:Parallel) (x:Space) (i j k:Axis):ℝ:=
  deriv (fun t=>coeff g (shifted x i t) j k) 0+
  deriv (fun t=>coeff g (shifted x j t) k i) 0+
  deriv (fun t=>coeff g (shifted x k t) i j) 0
theorem coclosed (g:Parallel) (x:Space) (k:Axis):divergence g x k=0:=by
  simp only [divergence,(coordinate_d _ _ _ _ _).deriv,left_repeat,Finset.sum_const_zero]
theorem constant_d (g:Parallel) (x:Space) (i j k:Axis):exterior g x i j k=3*g.coeff i j k:=by
  simp only [exterior,(coordinate_d _ _ _ _ _).deriv,cyclic g i j k,cyclic g k i j];ring
theorem ambient_maxwell (g:Parallel) (x:Space) (j k:Axis):
    (∑i:Axis,deriv (fun t=>exterior g (shifted x i t) i j k) 0)=0 := by
  simp only [constant_d,deriv_const,Finset.sum_const_zero]
theorem extract (g:Parallel) (i j k:Axis):
    sectionValue g (unit i) (unit j) (unit k)=g.coeff i j k := by
  simp [sectionValue,coeff,unit,Pi.single_apply,ite_mul,mul_ite]
/-- Φ|S⁷ remembers the ambient parallel form even though its two slots
are restricted to actual tangent vectors at the same point. -/
theorem faithful (g h:Parallel)
    (e:∀x u v:Space,UnitSphere x→Tangent x u→Tangent x v→
      sectionValue g x u v=sectionValue h x u v):g.coeff=h.coeff := by
  funext i j k
  by_cases J:i=j
  · subst j;rw [left_repeat,left_repeat]
  by_cases K:i=k
  · subst k;rw [outer_repeat,outer_repeat]
  simpa only [extract] using e (unit i) (unit j) (unit k) (unit_sphere i) (unit_tangent J) (unit_tangent K)
end AdS4CFT3.D4FluxTwoFormKillingSections
#print axioms AdS4CFT3.D4FluxTwoFormKillingSections.faithful
#print axioms AdS4CFT3.D4FluxTwoFormKillingSections.ambient_maxwell
