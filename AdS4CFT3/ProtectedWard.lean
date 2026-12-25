import AdS4CFT3.MassGasFourMoments

/-! # Topological four-point crossing and integrated Ward constraints
In the ordered chamber the SU(2) triplet tensor below is the stripped
tensor structure of Agmon–Chester–Pufu, arXiv:1711.07343 (3.13).
No microscopic representation/SCFT Ward identity is added as an axiom.
The tensor crossing equivalence is derived for all four flavor indices. -/
noncomputable section
namespace AdS4CFT3.MassGas.Protected
open Real
def δ (i j:Fin 3) : ℝ := if i=j then 1 else 0
lemma δsym (i j:Fin 3) : δ i j=δ j i := by simp [δ,eq_comm]

/-- s, b, c are the squares of the stress, (B,+), (B,2) OPE coefficients. -/
def tensor (s b c:ℝ) (i j k l:Fin 3) :=
  (1+c/16)*δ i j*δ k l
  +s/4*(δ i k*δ j l-δ i l*δ j k)
  +3*b/16*(δ i k*δ j l+δ i l*δ j k-2/3*δ i j*δ k l)

def Crossing (s b c:ℝ) := ∀i j k l:Fin 3,tensor s b c i j k l=tensor s b c k j i l

theorem crossing_iff (s b c:ℝ) : Crossing s b c ↔ 4*s-5*b+c+16=0 := by
  constructor
  · intro h;have hh:=h 0 0 1 1
    norm_num [tensor,δ] at hh;linarith
  · intro h i j k l
    unfold tensor;rw [δsym k j,δsym k i,δsym j i]
    linear_combination ((δ i j*δ k l-δ i l*δ j k)/16)*h
lemma diagonal (s b c:ℝ) (i:Fin 3) : tensor s b c i i i i=1+b/4+c/16 := by
  simp [tensor,δ];ring

/-- Explicit bridge: the dimensionless ordered topological tensor obeys
crossing, the mass two- and four-point integrals project to its stress
normalization and identical-index component. f is normalized by Z(0). -/
structure Bridge (f:ℝ→ℝ) (s b c:ℝ) : Prop where
  cross : Crossing s b c
  two : s*iteratedDeriv 2 f 0= -4*π^2
  four : iteratedDeriv 4 f 0=tensor s b c 0 0 0 0*(iteratedDeriv 2 f 0)^2

/-- The bridge determines a unique triple and is consistent for every
nonzero susceptibility; these are not assumptions of solved OPE values. -/
theorem reconstruct {f:ℝ→ℝ} {s b c u v:ℝ} (h₂:iteratedDeriv 2 f 0=u) (h₄:iteratedDeriv 4 f 0=v) (hu:u≠0) :
    Bridge f s b c ↔ s= -4*(π^2/u) ∧ b=16/9*(-(π^2/u)+v/u^2) ∧ c=16*(-1+4/9*(π^2/u)+5/9*(v/u^2)) := by
  constructor
  · intro h
    have C:=(crossing_iff s b c).mp h.cross
    have H:=h.two;rw [h₂] at H
    have S : s= -4*(π^2/u) := by calc
      s = (-4*π^2)/u := (eq_div_iff hu).mpr H
      _ = _ := by ring
    have Q : v/u^2=1+b/4+c/16 := by
      apply (div_eq_iff (pow_ne_zero 2 hu)).mpr;simpa only [h₂,h₄,diagonal] using h.four
    refine ⟨S,?_,?_⟩ <;> rw [Q] <;> linarith
  · rintro ⟨rfl,rfl,rfl⟩;constructor
    · rw [crossing_iff];ring
    · rw [h₂];field_simp [hu] <;> ring
    · rw [h₂,h₄,diagonal];field_simp [hu] <;> ring

/-- Exact all-rank formula in the even moments of the positive
massless ensemble. When k does not have N=8, no such Ward bridge
is asserted. Positive n prevents all zero-denominator shortcuts. -/
theorem gas_moments {k n:ℕ} (hk:0<k) (hn:0<n) (s b c:ℝ) :
    Bridge (normPartition k n) s b c ↔
      s=16*π^2/moment k n 2 ∧
      b=16/9*(4*π^2/moment k n 2+moment k n 4/(moment k n 2)^2) ∧
      c=16*(-1-16*π^2/(9*moment k n 2)+5/9*(moment k n 4/(moment k n 2)^2)) := by
  have hP:=second_positive hk hn
  have hN:moment k n 2≠0 := hP.ne'
  rw [reconstruct (second_moment hk n) (fourth_moment hk n) (div_ne_zero (neg_ne_zero.mpr hN) (by norm_num))]
  have A : -4*(π^2/(-moment k n 2/4))=16*π^2/moment k n 2 := by ring
  have B : -(π^2/(-moment k n 2/4))=4*π^2/moment k n 2 := by ring
  have C : moment k n 4/16/(-moment k n 2/4)^2=moment k n 4/(moment k n 2)^2 := by ring
  have D : 4/9*(π^2/(-moment k n 2/4))= -(16*π^2/(9*moment k n 2)) := by ring
  rw [A,B,C,D];rfl

end AdS4CFT3.MassGas.Protected
