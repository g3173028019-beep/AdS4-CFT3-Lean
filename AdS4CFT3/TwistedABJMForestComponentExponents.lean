import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # Integral component exponents of finite reciprocal ABJM collision forests
Encode a left-excess (m+1,m) chain by e=m, and a right-excess
(m,m+1) chain by e=−m−1. At fixed level k>0 use B=τ b^k and
q=a/b. The same physical nonresonance as for a single chain says
B^d q^(kp) ≠ 1 for 1 ≤ d ≤ N. The integer version separates
component exponents, including the opposite-node families.
The normal lower roots x and upper roots y/b both have kth powers
of the form B^e q^(kp); this is the reason that this single resonance
condition controls all cross-component Weyl and chiral collisions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Complex

structure Parameters (N k:ℕ) where
  a:ℂ
  b:ℂ
  τ:ℂ
  level:0<k
  a_ne:a≠0
  b_ne:b≠0
  τ_ne:τ≠0
  nonTorsion:∀n:ℤ,(a/b)^n=1→n=0
  resonance:∀d:ℕ,0<d→d≤N→∀p:ℤ,τ^d*b^(k*d)*(a/b)^(p*(k:ℤ))≠1

namespace Parameters
variable {N k:ℕ}(D:Parameters N k)

def q:ℂ:=D.a/D.b
def B:ℂ:=D.τ*D.b^k
def A:ℂ:=D.τ*D.a^k
theorem q_ne:D.q≠0:=div_ne_zero D.a_ne D.b_ne
theorem B_ne:D.B≠0:=mul_ne_zero D.τ_ne (pow_ne_zero _ D.b_ne)
theorem A_ne:D.A≠0:=mul_ne_zero D.τ_ne (pow_ne_zero _ D.a_ne)
theorem B_q_bridge:D.B*D.q^k=D.A:=by
  unfold B q A
  rw [div_pow]
  field_simp [D.b_ne] <;>ring

theorem positive_exponent_resonance {d:ℕ}(L:0<d)(U:d≤N)(p:ℤ):
    D.B^d*D.q^(p*(k:ℤ))≠1:=by
  unfold B q
  rw [mul_pow,←pow_mul]
  exact D.resonance d L U p

theorem positive_integer_resonance {d:ℤ}(L:0<d)(U:d≤N)(p:ℤ):
    D.B^d*D.q^(p*(k:ℤ))≠1:=by
  have E:(d.toNat:ℤ)=d:=Int.toNat_of_nonneg L.le
  rw [←E,zpow_natCast]
  exact D.positive_exponent_resonance (by omega) (by omega) p

theorem signed_exponent_resonance {d:ℤ}(L:d≠0)(U:-(N:ℤ)≤d∧d≤N)(p:ℤ):
    D.B^d*D.q^(p*(k:ℤ))≠1:=by
  by_cases H:0<d
  · exact D.positive_integer_resonance H U.2 p
  · have P:0< -d:=by omega
    have Q:-d≤(N:ℤ):=by omega
    intro E
    apply D.positive_integer_resonance P Q (-p)
    rw [neg_mul,zpow_neg,zpow_neg,←mul_inv,E,inv_one]

theorem q_integer_injective:Function.Injective (fun p:ℤ=>D.q^p):=by
  intro p r E
  change D.q^p=D.q^r at E
  have H:D.q^(p-r)=1:=by
    rw [zpow_sub₀ D.q_ne,E,div_self (zpow_ne_zero _ D.q_ne)]
  exact sub_eq_zero.mp (D.nonTorsion _ H)

/-- Every nonresonant normalized kth power uniquely fixes the two
integer quantum labels when the component exponent difference is
inside the actual finite rank bound. -/
theorem exponent_pair_injective {e f p r:ℤ}(H:-(N:ℤ)≤e-f∧e-f≤N)
    (E:D.B^e*D.q^(p*(k:ℤ))=D.B^f*D.q^(r*(k:ℤ))):e=f∧p=r:=by
  have Q:D.B^(e-f)*D.q^((p-r)*(k:ℤ))=1:=by
    rw [sub_mul,zpow_sub₀ D.B_ne,zpow_sub₀ D.q_ne,div_mul_div_comm,E,
      div_self (mul_ne_zero (zpow_ne_zero _ D.B_ne) (zpow_ne_zero _ D.q_ne))]
  have ef:e=f:=by
    by_contra T
    exact D.signed_exponent_resonance (sub_ne_zero.mpr T) H (p-r) Q
  subst f
  have qr:D.q^(p*(k:ℤ))=D.q^(r*(k:ℤ)):=mul_left_cancel₀ (zpow_ne_zero _ D.B_ne) E
  have Z:p*(k:ℤ)=r*(k:ℤ):=D.q_integer_injective qr
  have K:(k:ℤ)≠0:=by exact_mod_cast D.level.ne'
  exact ⟨rfl,mul_right_cancel₀ K Z⟩

/-- Common normalization of both nodes: the actual upper root
is b times this value. The exponent of a normalized kth power is
independent of the choice of kth root amplitude. -/
def coordinate (R:ℂ)(p:ℤ):ℂ:=R*D.q^p

theorem coordinate_nonzero {R:ℂ}(H:R≠0)(p:ℤ):D.coordinate R p≠0:=
  mul_ne_zero H (zpow_ne_zero _ D.q_ne)

theorem normalized_coordinate_power {R:ℂ}{e:ℤ}(H:R^k=D.B^e)(p:ℤ):
    (D.coordinate R p)^k=D.B^e*D.q^(p*(k:ℤ)):=by
  unfold coordinate
  rw [mul_pow,H,←zpow_natCast (D.q^p) k,←zpow_mul]

theorem normalized_coordinate_equal {R S:ℂ}{e f p r:ℤ}
    (H:R^k=D.B^e)(J:S^k=D.B^f)(U:-(N:ℤ)≤e-f∧e-f≤N)
    (E:D.coordinate R p=D.coordinate S r):
    e=f∧p=r∧R=S:=by
  have Z:=congrArg (fun z:ℂ=>z^k) E
  rw [D.normalized_coordinate_power H,D.normalized_coordinate_power J] at Z
  obtain ⟨ef,pr⟩:=D.exponent_pair_injective U Z
  subst r
  exact ⟨ef,rfl,mul_right_cancel₀ (zpow_ne_zero _ D.q_ne) E⟩

theorem coordinate_shift (R:ℂ)(p:ℤ):
    D.coordinate R (p+1)=D.q*D.coordinate R p:=by
  unfold coordinate
  rw [zpow_add₀ D.q_ne,zpow_one]
  ring

/-- Actual b-divisor: equality of a lower point with the normalized
upper point; actual a-divisor: the latter equals the former's
next lattice coordinate. Distinct components (exponent or
amplitude) therefore have neither chiral divisor. -/
theorem no_cross_component_poles {R S:ℂ}{e f p r:ℤ}
    (H:R^k=D.B^e)(J:S^k=D.B^f)(U:-(N:ℤ)≤e-f∧e-f≤N)
    (Dsep:e≠f∨R≠S):
    D.b*D.coordinate S r≠D.b*D.coordinate R p ∧
      D.b*D.coordinate S r≠D.a*D.coordinate R p:=by
  have prod:D.b*D.q=D.a:=by unfold q;field_simp [D.b_ne]
  constructor
  · intro E
    have Q:=mul_left_cancel₀ D.b_ne E
    obtain ⟨ef,_,rs⟩:=D.normalized_coordinate_equal H J U Q.symm
    exact Dsep.elim (fun h=>h ef) (fun h=>h rs)
  · intro E
    have P:D.b*D.coordinate R (p+1)=D.a*D.coordinate R p:=by
      rw [D.coordinate_shift,←mul_assoc,prod]
    have Q:D.coordinate R (p+1)=D.coordinate S r:=
      mul_left_cancel₀ D.b_ne (P.trans E.symm)
    obtain ⟨ef,_,rs⟩:=D.normalized_coordinate_equal H J U Q
    exact Dsep.elim (fun h=>h ef) (fun h=>h rs)

/-- Cross-component actual lower roots are Weyl-distinct; upper
roots acquire only the common nonzero b normalization. -/
theorem no_cross_component_same_node {R S:ℂ}{e f p r:ℤ}
    (H:R^k=D.B^e)(J:S^k=D.B^f)(U:-(N:ℤ)≤e-f∧e-f≤N)
    (Dsep:e≠f∨R≠S):
    D.coordinate R p≠D.coordinate S r∧D.b*D.coordinate R p≠D.b*D.coordinate S r:=by
  have E:D.coordinate R p≠D.coordinate S r:=by
    intro Q
    obtain ⟨ef,_,rs⟩:=D.normalized_coordinate_equal H J U Q
    exact Dsep.elim (fun h=>h ef) (fun h=>h rs)
  exact ⟨E,fun Q=>E (mul_left_cancel₀ D.b_ne Q)⟩

#print axioms exponent_pair_injective
#print axioms no_cross_component_poles
end Parameters
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

