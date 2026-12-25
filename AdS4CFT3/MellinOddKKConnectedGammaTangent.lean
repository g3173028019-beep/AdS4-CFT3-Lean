import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
/-!
# A subleading obstruction to the Gamma hierarchy of radial cumulants

The leading connected 22pp charge hierarchy has the same factorial
slopes as a Gamma cumulant sequence. Its first nontrivial test is a
quadratic relation whose leading homogeneous term cancels. This
module extracts the remaining tangent without taking a difference of
two divergent limits. The rank-two test deliberately does not use the
first cumulant, hence even a freely translated Gamma law must obey it.
-/
namespace AdS4CFT3.MellinOddKKConnectedGammaTangent
open Filter
open scoped Topology
noncomputable section
def disc (u v x y z:ℝ) : ℝ := u*x*z-v*y^2
def linearTerm (u v A B C x y z:ℝ) : ℝ := u*(A*z+C*x)-2*v*B*y

theorem translate (u v A B C x y z p:ℝ) :
    disc u v (A*p+x) (B*p+y) (C*p+z) =
      (u*A*C-v*B^2)*p^2+linearTerm u v A B C x y z*p+disc u v x y z := by
  unfold disc linearTerm;ring

theorem tangent {α:Type*} {F:Filter α} {p X Y Z:α→ℝ} {u v A B C a b c:ℝ}
    (H:u*A*C=v*B^2) (hp:Tendsto p F atTop)
    (hx:Tendsto (fun i=>X i-A*p i) F (𝓝 a))
    (hy:Tendsto (fun i=>Y i-B*p i) F (𝓝 b))
    (hz:Tendsto (fun i=>Z i-C*p i) F (𝓝 c)) :
    Tendsto (fun i=>disc u v (X i) (Y i) (Z i)/p i) F (𝓝 (linearTerm u v A B C a b c)) := by
  let x:=fun i=>X i-A*p i
  let y:=fun i=>Y i-B*p i
  let z:=fun i=>Z i-C*p i
  have L:Tendsto (fun i=>linearTerm u v A B C (x i) (y i) (z i)) F (𝓝 (linearTerm u v A B C a b c)) := by
    unfold linearTerm
    exact (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hz).add (tendsto_const_nhds.mul hx))).sub
      (tendsto_const_nhds.mul hy)
  have R:Tendsto (fun i=>disc u v (x i) (y i) (z i)) F (𝓝 (disc u v a b c)) := by
    unfold disc
    exact (((tendsto_const_nhds.mul hx).mul hz).sub (tendsto_const_nhds.mul (hy.pow 2)))
  have tot:=L.add (R.div_atTop hp)
  rw [add_zero] at tot
  apply tot.congr'
  filter_upwards [hp.eventually_gt_atTop 0] with i h
  have ex:A*p i+x i=X i:=by dsimp [x];ring
  have ey:B*p i+y i=Y i:=by dsimp [y];ring
  have ez:C*p i+z i=Z i:=by dsimp [z];ring
  rw [←ex,←ey,←ez,translate,H,sub_self,zero_mul,zero_add]
  field_simp [h.ne']

/-- A Gamma family with arbitrary charge-dependent shape and scale but
no shift satisfies the order-three determinant identically. -/
theorem shape_scale (k t:ℝ) : disc 1 2 (k*t) (k*t^2) (2*k*t^3)=0 := by
  unfold disc;ring
/-- This determinant is independent of any translation. It vanishes
on *every* shape/scale Gamma triple of orders two through four. -/
theorem location_shape_scale (k t:ℝ) : disc 2 3 (k*t^2) (2*k*t^3) (6*k*t^4)=0 := by
  unfold disc;ring

theorem forbid_three {x y z:ℝ} (h:disc 1 2 x y z≠0) :
    ¬∃k t:ℝ,x=k*t ∧ y=k*t^2 ∧ z=2*k*t^3 := by
  rintro ⟨k,t,rfl,rfl,rfl⟩;exact h (shape_scale k t)
theorem forbid_four {x y z:ℝ} (h:disc 2 3 x y z≠0) :
    ¬∃k t:ℝ,x=k*t^2 ∧ y=2*k*t^3 ∧ z=6*k*t^4 := by
  rintro ⟨k,t,rfl,rfl,rfl⟩;exact h (location_shape_scale k t)
#print axioms tangent
end
end AdS4CFT3.MellinOddKKConnectedGammaTangent
