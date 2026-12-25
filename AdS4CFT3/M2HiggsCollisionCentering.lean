import AdS4CFT3.M2HiggsCollisionRelativeRank
/-! # Passing from the projected bracket to the actual relative chiral ring
Subtracting the physical barycenter translates every occupied point by
the same vector. No clusters merge or split. At the centered point
the first derivatives of a projected operator differ from its original
ones precisely by one uniform gradient in each polarization. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
variable {N:ℕ}

def centeredPosition (u:configuration N):configuration N:=fun c=>MvPolynomial.eval u (relativeVariable c)

theorem eval_centering (u:configuration N)(P:Functions N):
    MvPolynomial.eval u (projectCenter N P)=MvPolynomial.eval (centeredPosition u) P:=by
  induction P using MvPolynomial.induction_on with
  | C c=>rw [show projectCenter N (C c)=C c from (projectCenter N).commutes _];simp
  | add P Q p q=>simp only [map_add,p,q]
  | mul_X P a p=>simp only [map_mul,p,projector_generator,MvPolynomial.eval_X];rfl

def zeroBarycenter (u:configuration N):Prop:=∀s:Bool,MvPolynomial.eval u (barycenter N s)=0

theorem centered_really_has_zero_center [NeZero N](u:configuration N):zeroBarycenter (centeredPosition u):=by
  intro s;rw [←eval_centering,projector_kills_center,map_zero]

theorem centered_configuration_fixed (u:configuration N)(hz:zeroBarycenter u):centeredPosition u=u:=by
  funext p;change MvPolynomial.eval u (X p-barycenter N p.2)=u p
  rw [map_sub,MvPolynomial.eval_X,hz,sub_zero]

theorem centered_evaluation (u:configuration N)(hz:zeroBarycenter u)(P:Functions N):
    MvPolynomial.eval u (projectCenter N P)=MvPolynomial.eval u P:=by
  rw [eval_centering,centered_configuration_fixed u hz]

def subtractBarycenter (u:configuration N)(q:configuration 1):configuration 1:=
  fun p=>q p-MvPolynomial.eval u (barycenter N p.2)

theorem subtraction_injective (u:configuration N):Function.Injective (subtractBarycenter u):=by
  intro p q eq;funext s
  have e:=congrFun eq s
  change p s-MvPolynomial.eval u (barycenter N s.2)=q s-MvPolynomial.eval u (barycenter N s.2) at e
  linear_combination e

theorem translates_every_pair (u:configuration N)(i:Fin N):
    atom (centeredPosition u) i=subtractBarycenter u (atom u i):=by
  funext s;change MvPolynomial.eval u (X (i,s.2)-barycenter N s.2)=_
  rw [map_sub,MvPolynomial.eval_X];rfl

theorem translate_cluster_support (u:configuration N):
    occupied (centeredPosition u)=(occupied u).image (subtractBarycenter u):=by
  rw [occupied,occupied,Finset.image_image]
  apply Finset.image_congr;intro i _;exact translates_every_pair u i

theorem centering_preserves_cluster_count (u:configuration N):
    (occupied (centeredPosition u)).card=(occupied u).card:=by
  rw [translate_cluster_support,Finset.card_image_of_injective _ (subtraction_injective u)]

def includeRelative (N:ℕ):relativeRing N→ₐ[ℂ]invariantRing N:=
  Subalgebra.inclusion (show relativeRing N ≤ invariantRing N from inf_le_left)

def relativeOperator [NeZero N](F:invariantRing N):relativeRing N:=
  ⟨projectCenter N F.val,⟨fun g=>by rw [projection_equivariant,F.property g],projection_idempotent _⟩⟩

theorem projected_slope_at_center (u:configuration N)(hz:zeroBarycenter u)
    (P:Functions N)(i:Fin N)(s:Bool):
    jet u (projectCenter N P) i s=jet u P i s-(N:ℂ)⁻¹*MvPolynomial.eval u (uniform s P):=by
  rw [jet,physical_projection_chain,centered_evaluation u hz]
  simp only [velocity,map_mul,map_sub,rho,MvPolynomial.eval_C,jet,uniform]

theorem difference_after_centering [NeZero N](u:configuration N)(hz:zeroBarycenter u)
    (b:Cluster u)(P:invariantRing N):
    slopeDifference u b (includeRelative N (relativeOperator P))=slopeDifference u b P:=by
  funext q s
  change jet u (projectCenter N P.val) (representative u q.val) s-jet u (projectCenter N P.val) (representative u b) s=
    jet u P.val (representative u q.val) s-jet u P.val (representative u b) s
  rw [projected_slope_at_center u hz,projected_slope_at_center u hz];ring

def trueRelativeSlope [NeZero N](u:configuration N):
    relativeRing N→ₗ[ℂ](OtherCluster (baseCluster (centeredPosition u))→Bool→ℂ):=
  (slopeDifference (centeredPosition u) (baseCluster _)).comp (includeRelative N).toLinearMap

theorem surjective_true_relative_slope [NeZero N](u:configuration N):
    Function.Surjective (trueRelativeSlope u):=by
  intro f
  obtain ⟨F,eq⟩:=surjective_slope_difference (centeredPosition u) (baseCluster _) f
  exact ⟨relativeOperator F,(difference_after_centering _ (centered_really_has_zero_center u) _ F).trans eq⟩

#print axioms centering_preserves_cluster_count
#print axioms surjective_true_relative_slope
end AdS4CFT3.M2HiggsMixedTrace

