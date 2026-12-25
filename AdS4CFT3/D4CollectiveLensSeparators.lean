import AdS4CFT3.D4CollectiveHopfGap
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Sixteen holomorphic degree-k measurements recover the finite lens fiber

Unlike the charge-zero Higgs gap and CP³ projector, the allowed
holomorphic KK coefficient of charge k separates all Z_k orbits.
It suffices to use the sixteen monomials zᵢ zⱼ^(k−1), not the
whole symmetric-power basis. Their common scaling character is
derived from actual polynomial evaluation. On a nonzero chart one
recovers all zᵢ/zⱼ and the kth power of the pivot; the common
kth-root ambiguity is exactly the prescribed orbifold action.
The statement includes the cone vertex. It concerns classical
KK/chiral coordinate symbols, not nonabelian local operator
dressing, full chiral-ring dynamics, or operator normalization. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveLensSeparators
open MvPolynomial
open D4CollectiveSupercurrentColor (F Fl)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHopfGap (sameOrbifold)
abbrev P := MvPolynomial F ℂ

/-- The index d corresponds to the strictly positive charge d+1. -/
def mode (d : ℕ) (i j : F) : P := X i*X j^d
def table (d : ℕ) (a : V) : Fl := fun i j=>eval a (mode d i j)

theorem mode_entry (d : ℕ) (a : V) (i j : F) : table d a i j=a i*(a j)^d := by
  simp [table,mode]

theorem height (d : ℕ) (i j : F) : (mode d i j).IsHomogeneous (d+1) := by
  have a:((X i:P)*(X j:P)^d).IsHomogeneous (1+1*d):=
    (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).pow d)
  simpa [mode,Nat.add_comm] using a

theorem holomorphic_charge (d : ℕ) (c : ℂ) (a : V) :
    table d (fun i=>c*a i)=(c^(d+1)) • table d a := by
  ext i j;rw [mode_entry,Matrix.smul_apply,mode_entry,smul_eq_mul,mul_pow,pow_succ];ring

theorem pivot_power (d : ℕ) (a : V) (j : F) : table d a j j=(a j)^(d+1) := by
  rw [mode_entry,pow_succ];ring

theorem chart_ratios (d : ℕ) (a : V) {j : F} (h : a j≠0) (i : F) :
    table d a i j/table d a j j=a i/a j := by
  rw [mode_entry,pivot_power,pow_succ]
  field_simp [h,pow_ne_zero d h]

theorem vertex (d : ℕ) (a : V) : table d a=0 ↔ a=0 := by
  constructor
  · intro h;funext i
    have q:=congrFun (congrFun h i) i
    rw [pivot_power] at q
    by_contra nz
    exact pow_ne_zero (d+1) nz q
  · rintro rfl;ext i j;simp [mode_entry]

theorem from_one_chart {d : ℕ} {a b : V} {j : F} (live : a j≠0) (h : table d a=table d b) :
    (b j/a j)^(d+1)=1 ∧ ∀ i,b i=(b j/a j)*a i := by
  have power:=congrFun (congrFun h j) j
  rw [pivot_power,pivot_power] at power
  have n:b j≠0:=by
    intro z
    have bad:(a j)^(d+1)=0:=by simpa [z] using power
    exact pow_ne_zero _ live bad
  constructor
  · rw [div_pow,← power,div_self (pow_ne_zero _ live)]
  · intro i;have q:=chart_ratios d a live i
    rw [h,chart_ratios d b n i] at q
    field_simp [live,n] at q ⊢
    linear_combination q

theorem separates (d : ℕ) (a b : V) : table d a=table d b ↔ sameOrbifold (d+1) a b := by
  constructor
  · intro h
    by_cases z:a=0
    · subst a
      have bz:b=0:=(vertex d b).mp (h.symm.trans ((vertex d 0).mpr rfl))
      subst b;exact ⟨1,by simp,by simp⟩
    · obtain ⟨j,n⟩:=D4CollectiveCSDiagonalVacua.nonzero_slot z
      exact ⟨_,from_one_chart n h⟩
  · rintro ⟨c,p,along⟩
    rw [show b=fun i=>c*a i from funext along,holomorphic_charge,p,one_smul]

/-- Exact character selection for actual evaluated probes. A
nonzero common pivot prevents a nominally nontrivial character from
passing unnoticed on an identically vanishing family. -/
theorem descends_iff (k d : ℕ) (live : 0<k) :
    (∀ a b,sameOrbifold k a b → table d a=table d b) ↔ k∣d+1 := by
  constructor
  · intro h
    let z:=Complex.exp (2*Real.pi*Complex.I/k)
    have p:IsPrimitiveRoot z k:=Complex.isPrimitiveRoot_exp k live.ne'
    have t:=h (fun _=>1) (fun _=>z) ⟨z,p.pow_eq_one,by simp⟩
    have q:=congrFun (congrFun t 0) 0
    rw [pivot_power,pivot_power,one_pow] at q
    exact p.dvd_of_pow_eq_one _ q.symm
  · rintro ⟨n,eq⟩ a b ⟨c,u,along⟩
    rw [show b=fun i=>c*a i from funext along,holomorphic_charge,eq,pow_mul,u,one_pow,one_smul]

/-- At every positive k the geometrically invisible half-fiber
turn reverses the sign of every probe of the lowest invariant
holomorphic charge. There is a nonzero probe at each nonvertex. -/
theorem resolves_half_step (d : ℕ) {a : V} (live : a≠0) :
    ∃ b : V,D4CollectiveHiggsGram.gap a b=0 ∧
      D4CollectiveHopfGap.projector a=D4CollectiveHopfGap.projector b ∧
      table d b= -table d a ∧ table d a≠table d b := by
  let c:=D4CollectiveHopfGap.halfStep (d+1)
  have p:c^(d+1)= -1:=D4CollectiveHopfGap.halfStep_power (by omega)
  have u:star c*c=1:=D4CollectiveHopfGap.halfStep_unit _
  have n:c≠0:=by intro z;simp [z] at u
  refine ⟨fun i=>c*a i,(D4CollectiveHiggsGram.signature _ _).mpr ⟨c,u,by simp⟩,
    (D4CollectiveHopfGap.phase_rescaling c n).symm,?_,?_⟩
  · rw [holomorphic_charge,p,neg_one_smul]
  · intro h
    obtain ⟨j,jj⟩:=D4CollectiveCSDiagonalVacua.nonzero_slot live
    have m:=congrFun (congrFun h j) j
    rw [pivot_power,pivot_power,mul_pow,p] at m
    have z:(a j)^(d+1)=0:=by linear_combination m/2
    exact pow_ne_zero _ jj z

end AdS4CFT3.D4CollectiveLensSeparators
#print axioms AdS4CFT3.D4CollectiveLensSeparators.separates
#print axioms AdS4CFT3.D4CollectiveLensSeparators.descends_iff
#print axioms AdS4CFT3.D4CollectiveLensSeparators.resolves_half_step
