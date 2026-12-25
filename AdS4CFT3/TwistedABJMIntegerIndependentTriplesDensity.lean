import AdS4CFT3.TwistedABJMPrincipalNonresonance
import Mathlib.Topology.Baire.CompleteMetrizable
/-! # Dense independent principal chemical angles
The generic condition used in the actual collision analysis
excludes countably many rational affine hyperplanes, not merely
the finitely many radial resonance walls at a fixed rank.
Each nonzero integer affine relation cuts a closed nowhere
dense hyperplane in the three independent real angles.
Baire's theorem gives a dense set of independent triples;
the positive principal simplex is the open affine image
with its fourth angle fixed by balance. Every actual principal
neighborhood therefore contains an integer-independent point,
including neighborhoods of the rational fixtures used in
the exact isolated-square tests. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Filter Set

abbrev AngleTriple:=Fin 3→ℝ
abbrev IntegerWallLabel:= {q:(Fin 3→ℤ)×ℤ // q.1≠0∨q.2≠0}

def integerWallComplement(q:IntegerWallLabel):Set AngleTriple:=
  {x | (∑i:Fin 3,(q.val.1 i:ℝ)*x i)≠(q.val.2:ℝ)}

theorem integer_wall_complement_open(q:IntegerWallLabel):IsOpen (integerWallComplement q):=by
  unfold integerWallComplement
  have C:Continuous (fun x:AngleTriple=>∑i:Fin 3,(q.val.1 i:ℝ)*x i):=by fun_prop
  exact (isOpen_ne : IsOpen {y:ℝ | y≠(q.val.2:ℝ)}).preimage C

theorem integer_wall_complement_dense(q:IntegerWallLabel):Dense (integerWallComplement q):=by
  apply Metric.dense_iff.mpr
  intro x ε ep
  by_cases H:x∈integerWallComplement q
  · exact ⟨x,Metric.mem_ball_self ep,H⟩
  have EQ:(∑i:Fin 3,(q.val.1 i:ℝ)*x i)=(q.val.2:ℝ):=by
    by_contra E;exact H E
  have qn:q.val.1≠0:=by
    intro E
    have dn:q.val.2≠0:=q.property.resolve_left (fun h=>h E)
    rw [E] at EQ
    simp at EQ
    exact dn (by exact_mod_cast EQ.symm)
  obtain ⟨i,hn⟩:∃i:Fin 3,q.val.1 i≠0:=by
    by_contra! A;exact qn (funext A)
  let v:AngleTriple:=fun j=>if j=i then ε/2 else 0
  refine ⟨x+v,?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    have E:‖v‖≤ε/2:=by
      apply (pi_norm_le_iff_of_nonneg (by linarith:0≤ε/2)).mpr
      intro j
      unfold v
      split_ifs <;>simp [Real.norm_eq_abs,abs_of_pos ep] <;>linarith
    exact E.trans_lt (by linarith)
  · intro E
    change (∑j:Fin 3,(q.val.1 j:ℝ)*(x+v) j)=(q.val.2:ℝ) at E
    have D:(∑j:Fin 3,(q.val.1 j:ℝ)*v j)=(q.val.1 i:ℝ)*(ε/2):=by
      simp [v,mul_ite,Finset.sum_ite_eq']
    simp only [Pi.add_apply,mul_add,sum_add_distrib,EQ,D] at E
    have F:(q.val.1 i:ℝ)*(ε/2)=0:=by linarith
    exact (mul_ne_zero (by exact_mod_cast hn) (by positivity)) F

def independentAngleTriples:Set AngleTriple:=⋂q:IntegerWallLabel,integerWallComplement q

theorem independent_angle_triples_dense:Dense independentAngleTriples:=
  dense_iInter_of_isOpen integer_wall_complement_open integer_wall_complement_dense

theorem independent_angle_triple_moment {x:AngleTriple}(H:x∈independentAngleTriples)
    (a b c d:ℤ)(E:(a:ℝ)*x 0+(b:ℝ)*x 1+(c:ℝ)*x 2=(d:ℝ)):
    a=0∧b=0∧c=0∧d=0:=by
  by_contra! h
  let f:Fin 3→ℤ:=![a,b,c]
  have qn:f≠0∨d≠0:=by
    by_contra! Q
    have A:=congrFun Q.1 0
    have B:=congrFun Q.1 1
    have C:=congrFun Q.1 2
    simp [f] at A B C
    exact h A B C Q.2
  let q:IntegerWallLabel:=⟨(f,d),qn⟩
  have F:x∈integerWallComplement q:=Set.mem_iInter.mp H q
  apply F
  rw [Fin.sum_univ_three]
  exact E

#print axioms independent_angle_triples_dense
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
