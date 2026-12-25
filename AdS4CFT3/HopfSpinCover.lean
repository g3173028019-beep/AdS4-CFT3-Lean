import AdS4CFT3.HopfClifford
import AdS4CFT3.ABJM

/-! The four-plane rotor covers the actual Hopf action on Clifford vectors.
Its chirality is the eight-generator volume element. The dimension of its
fixed chiral subspace is computed from the operator, including the second
deck spin lift when k is even. -/
noncomputable section
namespace AdS4CFT3.HopfSpinCover
open HopfClifford ABJM
open scoped ComplexConjugate

private theorem weight_change : ∀ j s, weight s=occupancy j s+weight (toggle j s) := by decide

private theorem trig_minus (g : Circle) :
    ((g:ℂ).re:ℂ) - ((g:ℂ).im:ℂ)*Complex.I = (g:ℂ)⁻¹ := by
  rw [←Circle.coe_inv,Circle.coe_inv_eq_conj];apply Complex.ext <;> simp

private theorem weight_ratio (g : Circle) (j : Slot) (s : State) :
    (g:ℂ)^(weight s)=(if j∈s then (g:ℂ)⁻¹ else (g:ℂ)) * (g:ℂ)^(weight (toggle j s)) := by
  rw [weight_change j s,zpow_add₀ (Circle.coe_ne_zero g)]
  by_cases h : j∈s <;> simp [occupancy,h]

/-- Intertwiner covering the real 2 × 2 block of z↦gz in each of four
coordinate planes. In particular this is a spin lift of the geometrical
circle action rather than merely a diagonal representation with preset weights. -/
theorem covers_rotation (g : Circle) (j : Slot) (v : Spinor) :
    spinLift g (gamma (j,false) v) =
      ((g:ℂ).re:ℂ) • gamma (j,false) (spinLift g v) + ((g:ℂ).im:ℂ) • gamma (j,true) (spinLift g v) ∧
    spinLift g (gamma (j,true) v) =
      -((g:ℂ).im:ℂ) • gamma (j,false) (spinLift g v) + ((g:ℂ).re:ℂ) • gamma (j,true) (spinLift g v) := by
  have hplus : ((g:ℂ).re:ℂ) + ((g:ℂ).im:ℂ)*Complex.I = (g:ℂ) := Complex.re_add_im _
  constructor <;> funext s <;>
    simp only [spinLift,gamma,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,phase,oscSign,Bool.false_eq_true,if_false,if_true,one_mul,Int.cast_mul] <;>
    rw [weight_ratio g j s] <;> by_cases h : j∈s <;>
    simp only [occupancy,h,if_true,if_false,Int.cast_one,Int.cast_neg] 
  · nth_rw 1 [←trig_minus g];ring
  · nth_rw 1 [←hplus];ring
  · nth_rw 1 [←trig_minus g];ring_nf;rw [Complex.I_sq];ring
  · nth_rw 1 [←hplus];ring_nf;rw [Complex.I_sq];ring

/-- Positive chirality, with volume operator B₀B₁B₂B₃. -/
def chirality : EndSpin := (bivector 0).comp ((bivector 1).comp ((bivector 2).comp (bivector 3)))

private theorem parity_prod : ∀ s : State, occupancy 0 s * occupancy 1 s * occupancy 2 s * occupancy 3 s =
    if Even s.card then 1 else -1 := by decide

theorem chirality_action (v : Spinor) (s : State) : chirality v s = (if Even s.card then 1 else -1)*v s := by
  change bivector 0 (bivector 1 (bivector 2 (bivector 3 v))) s = _
  simp only [bivector_action]
  calc _ = (Complex.I^4) * ((occupancy 0 s*occupancy 1 s*occupancy 2 s*occupancy 3 s:ℤ):ℂ)*v s := by simp only [Int.cast_mul];ring
       _ = _ := by rw [parity_prod]; split_ifs <;> norm_num [show Complex.I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num]

/-- Integer character twist. For a genuine alternate spin lift on the even
cyclic subgroup use q=k/2, for which the twist is central and squares to 1. -/
def twisted (q : ℤ) (g : Circle) : EndSpin := (g:ℂ)^q • spinLift g

def fixedChiral (k : ℕ) (q : ℤ) : Submodule ℂ Spinor :=
  LinearMap.ker (chirality - LinearMap.id) ⊓ ⨅ g : residual k, LinearMap.ker (twisted q g.val - LinearMap.id)

theorem mem_fixed (k : ℕ) (q : ℤ) (v : Spinor) :
    v∈fixedChiral k q ↔ chirality v=v ∧ ∀ g : residual k, twisted q g.val v=v := by
  simp [fixedChiral,sub_eq_zero]

def allowed (k : ℕ) (q : ℤ) : Finset State :=
  Finset.univ.filter fun s => Even s.card ∧ (k:ℤ) ∣ q+weight s

theorem support_iff (k : ℕ) [NeZero k] (q : ℤ) (v : Spinor) :
    v∈fixedChiral k q ↔ ∀ s : State, s∉allowed k q → v s=0 := by
  rw [mem_fixed];constructor
  · rintro ⟨hchi,hfix⟩ s hs;by_contra hn
    apply hs;apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_,?_⟩
    · by_contra h;have e := congrFun hchi s
      rw [chirality_action,if_neg h,neg_one_mul] at e
      exact hn (by linear_combination -(1/2:ℂ)*e)
    · apply (residual_int_character_iff k _).mp
      intro g;have e := congrFun (hfix g) s
      change (g.val:ℂ)^q*((g.val:ℂ)^weight s*v s)=v s at e
      rw [zpow_add₀ (Circle.coe_ne_zero _)]
      exact mul_right_cancel₀ hn (by simpa only [mul_assoc,one_mul] using e)
  · intro h
    constructor
    · funext s;rw [chirality_action]
      by_cases hs : s∈allowed k q
      · rw [if_pos (Finset.mem_filter.mp hs).2.1,one_mul]
      · rw [h s hs,mul_zero]
    · intro g;funext s
      change (g.val:ℂ)^q*((g.val:ℂ)^weight s*v s)=v s
      by_cases hs : s∈allowed k q
      · rw [←mul_assoc,←zpow_add₀ (Circle.coe_ne_zero _),
          (residual_int_character_iff k _).mpr (Finset.mem_filter.mp hs).2.2 g,one_mul]
      · rw [h s hs,mul_zero,mul_zero]

def coordinateEquiv (k : ℕ) [NeZero k] (q : ℤ) : fixedChiral k q ≃ₗ[ℂ] (↥(allowed k q)→ℂ) where
  toFun v s := v.val s.val
  invFun f := ⟨fun s => if h : s∈allowed k q then f ⟨s,h⟩ else 0,
    (support_iff k q _).mpr (fun s hs => by simp [hs])⟩
  left_inv v := by
    apply Subtype.ext;funext s;by_cases h:s∈allowed k q <;> simp [h,(support_iff k q _).mp v.property]
  right_inv f := by funext s;simp [s.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension (k : ℕ) [NeZero k] (q : ℤ) :
    Module.finrank ℂ (fixedChiral k q)=(allowed k q).card := by
  rw [(coordinateEquiv k q).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_coe]

theorem standard_weights (k : ℕ) : allowed k 0=invariantSpinWeights k := by
  ext s;simp [allowed,invariantSpinWeights,weight]

/-- 8 at k=1,2 and 6 otherwise, as dimensions of the true invariant
chiral subspace of the Clifford representation, not a sign list. -/
theorem standard_dimension (k : ℕ) [NeZero k] :
    Module.finrank ℂ (fixedChiral k 0) = if k≤2 then 8 else 6 := by
  rw [dimension,standard_weights];split_ifs with h
  · have hk := NeZero.pos k; interval_cases k <;> decide
  · exact count_spin_weights_above_two (lt_of_not_ge h)


/-- On the deck subgroup of order 2m this twist really is a spin sign:
it is always +1 or −1. The altered rotor therefore covers the same rotation. -/
theorem alternate_is_sign (m : ℕ) (g : residual (2*m)) :
    (g.val:ℂ)^m = 1 ∨ (g.val:ℂ)^m = -1 := by
  have hp : (g.val:ℂ)^(2*m)=1 := by simpa using congrArg (fun z : Circle => (z:ℂ)) g.property
  have hsq : ((g.val:ℂ)^m)^2=1^2 := by rw [←pow_mul, Nat.mul_comm m 2,hp,one_pow]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

theorem alternate_dimension (m : ℕ) [NeZero (2*m)] :
    Module.finrank ℂ (fixedChiral (2*m) (m:ℤ))=if m=2 then 2 else 0 := by
  rw [dimension]
  by_cases hm : m=2
  · subst m;decide
  · rw [if_neg hm,Finset.card_eq_zero];apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs;obtain ⟨_,he,hd⟩ := Finset.mem_filter.mp hs
    have cardbound : s.card≤4 := by simpa using s.card_le_univ
    have cases' : s.card=0 ∨ s.card=2 ∨ s.card=4 := by obtain ⟨n,hn⟩:=he;omega
    obtain ⟨y,hy⟩:=hd
    have hm0 : 0<m := by have := NeZero.pos (2*m);omega
    have heq : (2*(m:ℤ)) ∣ (m:ℤ) + (2-(s.card:ℤ)) := by
      exact ⟨y,by simpa [weight] using hy⟩
    by_cases hone : m=1
    · subst m;rcases cases' with H|H|H <;> simp [H] at heq <;> omega
    · have hl : 3≤m := by omega
      have hp : 0<(m:ℤ)+(2-(s.card:ℤ)) := by omega
      have hh : 2*(m:ℤ)≤(m:ℤ)+(2-(s.card:ℤ)) := Int.le_of_dvd hp heq
      omega

end AdS4CFT3.HopfSpinCover
#print axioms AdS4CFT3.HopfSpinCover.covers_rotation
#print axioms AdS4CFT3.HopfSpinCover.standard_dimension
#print axioms AdS4CFT3.HopfSpinCover.alternate_dimension
