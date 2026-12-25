import AdS4CFT3.TwistedABJMActualNaturalArcSectors
import AdS4CFT3.TwistedABJMActualOrientedTorusLift

/-! # Complete physical torus lift of the wider asymmetric natural strip

A physical forward arc condition on every actual pair ratio,
with a,b≤π/2, admits an exact jointly consistent logarithmic
Cartan lift. The rotated pair principal logarithms have
imaginary parts in the same interval (-b,a) of width ≤π,
so the genuine multiplicative four-cycle identities have
zero additive winding. Gluing all of them yields actual
original holonomies, with every shifted log pair in the
natural strip. This is an exact global physical torus
coverage statement, not merely a chosen unwrapped
branch. No derivative or matter-model approximation.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def actualNaturalPairStrip(δ a b:ℝ)(w:CoeffPoint N):Prop:=
  ∀i j,-b<(w (.inr j)-w (.inl i)-I*(δ:ℂ)).im∧(w (.inr j)-w (.inl i)-I*(δ:ℂ)).im<a

theorem actual_natural_four_cycle {a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2)
    {u v x y:ℂ}(U:-b<u.im∧u.im<a)(V:-b<v.im∧v.im<a)
    (X:-b<x.im∧x.im<a)(Y:-b<y.im∧y.im<a)
    (E:Complex.exp u*Complex.exp v=Complex.exp x*Complex.exp y):
    u+v=x+y:=by
  let θ:Fin 4→ℝ:=![a,a,b,b]
  have H(s:ℂ)(S:-b<s.im∧s.im<a):actualPrincipalEdgeStrip θ s:=by
    unfold actualPrincipalEdgeStrip θ
    change (0<a-s.im∧a-s.im<Real.pi)∧(0<a-s.im∧a-s.im<Real.pi)∧
      (0<s.im+b∧s.im+b<Real.pi)∧(0<s.im+b∧s.im+b<Real.pi)
    refine ⟨⟨by linarith [S.2],by linarith [S.1,A,B]⟩,⟨by linarith [S.2],by linarith [S.1,A,B]⟩,
      ⟨by linarith [S.1],by linarith [S.2,A,B]⟩,⟨by linarith [S.1],by linarith [S.2,A,B]⟩⟩
  exact actual_principal_four_cycle_log (H u U) (H v V) (H x X) (H y Y) E

theorem actual_forward_arc_has_natural_lift {δ a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2)
    (i0:Fin N)(z:CoeffPoint N)(R:∀u,z u≠0)(F:actualForwardPointArc δ a b z):
    ∃w:CoeffPoint N,actualExpCartanLogPoint w=z∧actualNaturalPairStrip δ a b w:=by
  let l(i j:Fin N):ℂ:=Complex.log (actualRotatedRatio δ (upperTuple z j/lowerTuple z i))
  have S(i j:Fin N):-b<(l i j).im∧(l i j).im<a:=by
    simpa [l,Complex.log_im,actualForwardRatioArc] using F i j
  have E(i j:Fin N):Complex.exp (l i j)=actualRotatedRatio δ (upperTuple z j/lowerTuple z i):=
    Complex.exp_log (actual_rotated_ratio_nonzero δ (div_ne_zero (R (.inr j)) (R (.inl i))))
  have Cycle (i j:Fin N) : l i j+l i0 i0=l i i0+l i0 j := by
    apply actual_natural_four_cycle A B (S i j) (S i0 i0) (S i i0) (S i0 j)
    rw [E,E,E,E]
    unfold actualRotatedRatio
    ring
  let x:=Complex.log (lowerTuple z i0)
  have X:Complex.exp x=lowerTuple z i0:=Complex.exp_log (R (.inl i0))
  let w:CoeffPoint N:=Sum.elim (fun i=>x+l i0 i0-l i i0) (fun j=>x+I*(δ:ℂ)+l i0 j)
  have c:Complex.exp (-I*(δ:ℂ))≠0:=Complex.exp_ne_zero _
  refine ⟨w,?_,?_⟩
  · funext u
    cases u with
    | inl i=>
      change Complex.exp (x+l i0 i0-l i i0)=lowerTuple z i
      rw [Complex.exp_sub,Complex.exp_add,X,E,E]
      unfold actualRotatedRatio
      field_simp [c,show lowerTuple z i≠0 from R (.inl i),show lowerTuple z i0≠0 from R (.inl i0),show upperTuple z i0≠0 from R (.inr i0)]
    | inr j=>
      change Complex.exp (x+I*(δ:ℂ)+l i0 j)=upperTuple z j
      rw [Complex.exp_add,Complex.exp_add,X,E]
      unfold actualRotatedRatio
      have C:Complex.exp (I*(δ:ℂ))*Complex.exp (-I*(δ:ℂ))=1:=by
        rw [←Complex.exp_add,show I*(δ:ℂ)+ -I*(δ:ℂ)=0 by ring,Complex.exp_zero]
      rw [show lowerTuple z i0*Complex.exp (I*(δ:ℂ))*(Complex.exp (-I*(δ:ℂ))*
        (upperTuple z j/lowerTuple z i0))=lowerTuple z i0*
          (Complex.exp (I*(δ:ℂ))*Complex.exp (-I*(δ:ℂ)))*(upperTuple z j/lowerTuple z i0) by ring,C,mul_one]
      field_simp [show lowerTuple z i0≠0 from R (.inl i0)]
  · intro i j
    have Q:w (.inr j)-w (.inl i)-I*(δ:ℂ)=l i j:=by
      change (x+I*(δ:ℂ)+l i0 j)-(x+l i0 i0-l i i0)-I*(δ:ℂ)=l i j
      linear_combination -(Cycle i j)
    rw [Q]
    exact S i j

theorem actual_natural_lift_has_forward_arc {δ a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2)
    (w:CoeffPoint N)(F:actualNaturalPairStrip δ a b w):
    actualForwardPointArc δ a b (actualExpCartanLogPoint w):=by
  intro i j
  let u:=w (.inr j)-w (.inl i)-I*(δ:ℂ)
  have E:actualRotatedRatio δ (upperTuple (actualExpCartanLogPoint w) j/
      lowerTuple (actualExpCartanLogPoint w) i)=Complex.exp u:=by
    unfold actualRotatedRatio
    change Complex.exp (-I*(δ:ℂ))*(Complex.exp (w (.inr j))/Complex.exp (w (.inl i)))=_
    rw [←Complex.exp_sub,←Complex.exp_add]
    congr 1
    unfold u
    ring
  have U:-Real.pi<u.im:=by have L: -b<u.im:=(F i j).1;linarith [Real.pi_pos]
  have V:u.im≤Real.pi:=by have L:u.im<a:=(F i j).2;linarith [Real.pi_pos]
  unfold actualForwardRatioArc
  rw [E,←Complex.log_im,Complex.log_exp U V]
  exact F i j

theorem actual_forward_arc_lift_iff {δ a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2)
    (i0:Fin N)(z:CoeffPoint N)(R:∀u,z u≠0):
    actualForwardPointArc δ a b z↔∃w:CoeffPoint N,actualExpCartanLogPoint w=z∧actualNaturalPairStrip δ a b w:=by
  constructor
  · exact actual_forward_arc_has_natural_lift A B i0 z R
  · rintro ⟨w,rfl,F⟩;exact actual_natural_lift_has_forward_arc A B w F

#print axioms actual_forward_arc_lift_iff
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
