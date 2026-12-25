import AdS4CFT3.HopfSpinCover
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! The real form of the eight-dimensional transverse spin representation.
The complement sign is chosen so conjugation actually commutes with every
gamma matrix; reality is not inferred only from the numerical weight count. -/
noncomputable section
namespace AdS4CFT3.HopfMajorana
open HopfClifford HopfSpinCover ABJM
open scoped ComplexConjugate

def dualSign (s : State) : ℤ := (-1)^(∑ j ∈ s, (j:ℕ))

private theorem dual_square : ∀ s : State, dualSign s * dualSign sᶜ=1 := by decide
private theorem dual_toggle : ∀ (j : Slot) (s : State), (toggle j sᶜ)=(toggle j s)ᶜ := by decide
private theorem dual_osc : ∀ (a : Axis) (s : State),
    dualSign s * oscSign a sᶜ = (if a.2 then -1 else 1) * oscSign a s * dualSign (toggle a.1 s) := by decide
private theorem dual_weight : ∀ s : State, weight sᶜ = -weight s := by decide
private theorem dual_even : ∀ s : State, Even sᶜ.card ↔ Even s.card := by decide

/-- Weyl-compatible, real-linear charge conjugation on the Fock module. -/
def charge : Spinor →ₗ[ℝ] Spinor where
  toFun v := fun s => (dualSign s:ℂ)*conj (v sᶜ)
  map_add' x y := by funext s;simp [mul_add]
  map_smul' c x := by funext s;simp [Complex.real_smul,mul_left_comm]

theorem charge_star_smul (z : ℂ) (v : Spinor) : charge (z • v)=conj z • charge v := by
  funext s;simp [charge,map_mul,smul_eq_mul,mul_left_comm]

theorem charge_twice (v : Spinor) : charge (charge v)=v := by
  funext s
  change (dualSign s:ℂ)*conj ((dualSign sᶜ:ℂ)*conj (v sᶜᶜ))=v s
  simp only [map_mul,map_intCast,Complex.conj_conj,compl_compl,←mul_assoc,←Int.cast_mul,dual_square,Int.cast_one,one_mul]

theorem charge_gamma (a : Axis) (v : Spinor) : charge (gamma a v)=gamma a (charge v) := by
  funext s
  change (dualSign s:ℂ)*conj (phase a * (oscSign a sᶜ:ℂ) * v (toggle a.1 sᶜ)) =
    phase a * (oscSign a s:ℂ) * ((dualSign (toggle a.1 s):ℂ)*conj (v (toggle a.1 s)ᶜ))
  have h := congrArg (fun z : ℤ => (z:ℂ)) (dual_osc a s)
  simp only [map_mul,map_intCast,dual_toggle];push_cast at h
  rcases a with ⟨j,t⟩;cases t <;> simp [phase] at h ⊢
  · linear_combination conj (v (toggle j s)ᶜ) * h
  · linear_combination -Complex.I * conj (v (toggle j s)ᶜ) * h

def majorana (V : Submodule ℂ Spinor) : Submodule ℝ Spinor :=
  V.restrictScalars ℝ ⊓ LinearMap.ker (charge - LinearMap.id)

theorem majorana_iff (V : Submodule ℂ Spinor) (v : Spinor) :
    v∈majorana V ↔ v∈V ∧ charge v=v := by simp [majorana,sub_eq_zero]

def realPart (v : Spinor) : Spinor := (1/2:ℝ) • (v + charge v)

theorem charge_realPart (v : Spinor) : charge (realPart v)=realPart v := by
  simp [realPart,charge_twice,add_comm]

theorem decompose (v : Spinor) : realPart v + Complex.I • realPart ((-Complex.I) • v)=v := by
  simp only [realPart,charge_star_smul,map_neg,Complex.conj_I,neg_neg]
  funext s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
  push_cast;ring_nf;rw [Complex.I_sq];ring

theorem realPart_combined (a b : Spinor) (ha : charge a=a) (hb : charge b=b) :
    realPart (a+Complex.I • b)=a := by
  simp only [realPart,map_add,charge_star_smul,Complex.conj_I,ha,hb]
  funext s;simp only [Pi.smul_apply,Pi.add_apply,Complex.real_smul,smul_eq_mul];push_cast;ring

theorem imagPart_combined (a b : Spinor) (ha : charge a=a) (hb : charge b=b) :
    realPart ((-Complex.I) • (a+Complex.I • b))=b := by
  have e : (-Complex.I) • (a+Complex.I • b) = b+Complex.I • (-a) := by
    funext s;simp only [Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
    ring_nf;rw [Complex.I_sq];ring
  rw [e, realPart_combined b (-a) hb (by rw [map_neg,ha])]

private def realL : Spinor →ₗ[ℝ] Spinor :=
  (1/2:ℝ) • (LinearMap.id + charge)

private def imagL : Spinor →ₗ[ℝ] Spinor :=
  realL.comp ((-Complex.I:ℂ) • (LinearMap.id : Spinor →ₗ[ℝ] Spinor))

def splitEquiv (V : Submodule ℂ Spinor) (hV : ∀ v∈V, charge v∈V) :
    V ≃ₗ[ℝ] majorana V × majorana V := by
  have hreal (v : Spinor) (hv : v∈V) : realPart v∈majorana V :=
    (majorana_iff V _).mpr ⟨(V.restrictScalars ℝ).smul_mem _ (V.add_mem hv (hV v hv)),charge_realPart v⟩
  refine
    { toFun := fun v => (⟨realPart v.val,hreal v.val v.property⟩,
          ⟨realPart ((-Complex.I) • v.val),hreal _ (V.smul_mem _ v.property)⟩)
      invFun := fun p => ⟨p.1.val + Complex.I • p.2.val,
          V.add_mem ((majorana_iff V _).mp p.1.property).1 (V.smul_mem _ ((majorana_iff V _).mp p.2.property).1)⟩
      left_inv := fun v => Subtype.ext (decompose v.val)
      right_inv := fun p => Prod.ext
        (Subtype.ext (realPart_combined _ _ ((majorana_iff V _).mp p.1.property).2 ((majorana_iff V _).mp p.2.property).2))
        (Subtype.ext (imagPart_combined _ _ ((majorana_iff V _).mp p.1.property).2 ((majorana_iff V _).mp p.2.property).2))
      map_add' := ?_
      map_smul' := ?_ }
  · intro v w;apply Prod.ext
    · apply Subtype.ext;exact realL.map_add v.val w.val
    · apply Subtype.ext;exact imagL.map_add v.val w.val
  · intro t v;apply Prod.ext
    · apply Subtype.ext;exact realL.map_smul t v.val
    · apply Subtype.ext;exact imagL.map_smul t v.val

theorem majorana_dimension (V : Submodule ℂ Spinor) (hV : ∀ v∈V, charge v∈V) :
    Module.finrank ℝ (majorana V)=Module.finrank ℂ V := by
  have h := (splitEquiv V hV).finrank_eq
  rw [Module.finrank_prod,←Module.finrank_mul_finrank ℝ ℂ V,Complex.finrank_real_complex] at h
  omega

/-- If the character twist is real on the deck group (2q=0 mod k), the
fixed chiral space is closed under the explicit Majorana conjugation. -/
theorem charge_preserves (k : ℕ) [NeZero k] (q : ℤ) (ht : (k:ℤ)∣2*q) :
    ∀ v∈fixedChiral k q, charge v∈fixedChiral k q := by
  intro v hv;rw [support_iff];intro s hs
  have hcompl : sᶜ∉allowed k q := by
    intro hc;apply hs
    obtain ⟨_,he,hd⟩:=Finset.mem_filter.mp hc
    have d : (k:ℤ)∣(2*q-(q+weight sᶜ)) := dvd_sub ht hd
    rw [dual_weight,show 2*q-(q + -weight s)=q+weight s by ring] at d
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(dual_even s).mp he,d⟩
  change (dualSign s:ℂ)*conj (v sᶜ)=0
  rw [(support_iff k q v).mp hv sᶜ hcompl,map_zero,mul_zero]

theorem standard_real (k : ℕ) [NeZero k] :
    Module.finrank ℝ (majorana (fixedChiral k 0))=if k≤2 then 8 else 6 := by
  rw [majorana_dimension _ (charge_preserves k 0 (by simp)),standard_dimension]

theorem alternate_real (m : ℕ) [NeZero (2*m)] :
    Module.finrank ℝ (majorana (fixedChiral (2*m) (m:ℤ)))=if m=2 then 2 else 0 := by
  rw [majorana_dimension _ (charge_preserves _ _ (by simp)),alternate_dimension]

end AdS4CFT3.HopfMajorana
#print axioms AdS4CFT3.HopfMajorana.standard_real
#print axioms AdS4CFT3.HopfMajorana.alternate_real
