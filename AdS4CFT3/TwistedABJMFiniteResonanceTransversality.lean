import AdS4CFT3.TwistedABJMFinitePrincipalResonanceLocus
/-! # One explicit principal-simplex tangent transverse to every finite wall
A positive-degree resonance exponent cannot be proportional to the
superpotential relation. On the normalized physical angle simplex
the linear moment has nonzero normal (e0+e3,e1+e3,e3−e2).
Since every coordinate lies in a fixed integer box, one sufficiently
large integer base u makes (1,u,u²) transverse to *all* these
normals simultaneously. The full four-angle tangent sums to zero.
This avoids assuming rational independence at the initial point. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem integer_small_multiple_zero {u b q:ℤ}(up:0<u)(B:|b|<u)(E:b=u*q):b=0:=by
  by_contra! h
  have qn:q≠0:=by intro hq;rw [hq,mul_zero] at E;exact h E
  have Q:1≤|q|:=by
    have P:0 < |q|:=abs_pos.mpr qn
    omega
  have K:u≤|b|:=by
    rw [E,abs_mul,abs_of_pos up]
    nlinarith
  omega

def tangentBase(N:ℕ):ℤ:=2*(labelRadius N:ℤ)+1

def escapeAngleTangent(N:ℕ):Angles:=
  ![1,(tangentBase N:ℝ),(tangentBase N:ℝ)^2,-(1+(tangentBase N:ℝ)+(tangentBase N:ℝ)^2)]

theorem escape_angle_tangent_sum(N:ℕ):∑a:Fin 4,escapeAngleTangent N a=0:=by
  rw [Fin.sum_univ_four]
  simp [escapeAngleTangent] <;> ring

theorem bounded_normal_coordinates {N:ℕ}(e:BoundedExponent N):
    |e.val 0+e.val 3|≤2*(labelRadius N:ℤ)∧|e.val 1+e.val 3|≤2*(labelRadius N:ℤ)∧
      |e.val 3-e.val 2|≤2*(labelRadius N:ℤ):=by
  have B(a:Fin 4):|e.val a|≤(labelRadius N:ℤ):=by simpa only [labelRadius_cast] using e.property a
  refine ⟨(abs_add_le _ _).trans (by linarith [B 0,B 3]),
    (abs_add_le _ _).trans (by linarith [B 1,B 3]),?_⟩
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg];linarith [B 3,B 2])

theorem integer_tangent_polynomial_nonzero {N:ℕ}(r:FiniteResonanceLabel N):
    let e:=r.val.2.val
    e 0+e 3+(e 1+e 3)*tangentBase N+(e 3-e 2)*(tangentBase N)^2≠0:=by
  let e:=r.val.2.val
  let u:=tangentBase N
  let a:=e 0+e 3
  let b:=e 1+e 3
  let c:=e 3-e 2
  change a+b*u+c*u^2≠0
  intro H
  obtain ⟨A,B,C⟩:=bounded_normal_coordinates r.val.2
  change |a|≤2*(labelRadius N:ℤ) at A
  change |b|≤2*(labelRadius N:ℤ) at B
  change |c|≤2*(labelRadius N:ℤ) at C
  have uPos:0<u:=by unfold u tangentBase;positivity
  have aSmall:|a|<u:=by unfold u tangentBase;omega
  have bSmall:|b|<u:=by unfold u tangentBase;omega
  have aEq:a=u*(-b-c*u):=by nlinarith
  have a0:a=0:=integer_small_multiple_zero uPos aSmall aEq
  have E:u*(b+c*u)=0:=by rw [a0,zero_add] at H;nlinarith
  have F:b+c*u=0:=(mul_eq_zero.mp E).resolve_left uPos.ne'
  have bEq:b=u*(-c):=by nlinarith
  have b0:b=0:=integer_small_multiple_zero uPos bSmall bEq
  have c0:c=0:=by rw [b0,zero_add] at F;exact (mul_eq_zero.mp F).resolve_right uPos.ne'
  have degree:r.val.1.val>0:=r.property.1
  have D:exponentDegree e=(r.val.1.val:ℤ):=r.property.2
  unfold exponentDegree at D
  rw [Fin.sum_univ_four] at D
  change e 0+e 3=0 at a0
  change e 1+e 3=0 at b0
  change e 3-e 2=0 at c0
  omega

theorem finite_wall_tangent_nonzero {N:ℕ}(r:FiniteResonanceLabel N):
    signedAngleMoment (escapeAngleTangent N) r.val.2.val≠0:=by
  have H:=integer_tangent_polynomial_nonzero r
  let e:=r.val.2.val
  have E:signedAngleMoment (escapeAngleTangent N) e=
    ((e 0+e 3+(e 1+e 3)*tangentBase N+(e 3-e 2)*(tangentBase N)^2:ℤ):ℝ):=by
    unfold signedAngleMoment escapeAngleTangent
    simp
    push_cast
    ring
  rw [E]
  exact_mod_cast H

theorem signed_moment_linear_perturbation(θ v:Angles)(t:ℝ)(e:Fin 4→ℤ):
    signedAngleMoment (θ+t•v) e=signedAngleMoment θ e+t*signedAngleMoment v e:=by
  unfold signedAngleMoment
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms finite_wall_tangent_nonzero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
