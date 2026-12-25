import AdS4CFT3.D4FluxActualHaarDeckProjection

/-! # Exact twisted Reynolds functor for genuine polynomial maps

A finite cyclic equivariant projection preserves an exact
surjection over complex vector spaces. The construction here
is the same finite geometric sum used for actual Haar forms,
now on a linear circle action on a polynomial tensor module.
For any commuting ordinary surjection we explicitly average
a preimage and obtain a preimage in the fixed character.
This is the mechanism by which all four actual differential
rank-nullity sequences descend to the lens quotient.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorExactReynolds
open D4FluxActualFormCircleCharacter (phase angle phase_add_angle phase_zero_angle phase_period)
open D4FluxActualHaarDeckProjection (phase_reciprocal phase_reciprocal' angle_cycle sum_shift_cycle)
variable {E:Type*} [AddCommGroup E] [Module ℂ E]
variable {F:Type*} [AddCommGroup F] [Module ℂ F]

structure Circle (E:Type*) [AddCommGroup E] [Module ℂ E] where
  turn:ℝ→E→ₗ[ℂ]E
  zero:∀v,turn 0 v=v
  add:∀t s v,turn t (turn s v)=turn (t+s) v
  period:∀t v,turn (t+2*Real.pi) v=turn t v

def twist (A:Circle E) (m:ℤ) (t:ℝ):E→ₗ[ℂ]E:=phase (-m) t • A.turn t
theorem twist_apply (A:Circle E) (m:ℤ) (t:ℝ) (v:E):
    twist A m t v=phase (-m) t • A.turn t v:=rfl
theorem twist_zero (A:Circle E) (m:ℤ) (v:E):twist A m 0 v=v:=by
  rw [twist_apply,phase_zero_angle,one_smul,A.zero]
theorem twist_add (A:Circle E) (m:ℤ) (t s:ℝ) (v:E):
    twist A m t (twist A m s v)=twist A m (t+s) v:=by
  simp only [twist_apply,map_smul,smul_smul,A.add,phase_add_angle]
  rw [mul_comm]
theorem twist_period (A:Circle E) (m:ℤ) (t:ℝ) (v:E):
    twist A m (t+2*Real.pi) v=twist A m t v:=by
  rw [twist_apply,twist_apply,phase_period,A.period]
def fixed (A:Circle E) (k:ℕ) (m:ℤ):Submodule ℂ E:=LinearMap.ker (twist A m (angle k)-LinearMap.id)
theorem fixed_mem (A:Circle E) (k:ℕ) (m:ℤ) (v:E):
    v∈fixed A k m↔twist A m (angle k) v=v:=by
  simp [fixed,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
theorem fixed_character (A:Circle E) (k:ℕ) (m:ℤ) (v:E):
    v∈fixed A k m↔A.turn (angle k) v=phase m (angle k) • v:=by
  rw [fixed_mem,twist_apply]
  constructor
  · intro h
    have E:=congrArg (fun x:E=>phase m (angle k) • x) h
    rw [smul_smul,phase_reciprocal',one_smul] at E
    exact E
  · intro h
    rw [h,smul_smul,phase_reciprocal,one_smul]
def avg (A:Circle E) (k:ℕ) (m:ℤ):E→ₗ[ℂ]E:=
  (k:ℂ)⁻¹ • ∑j∈Finset.range k,twist A m ((j:ℝ)*angle k)
theorem avg_apply (A:Circle E) (k:ℕ) (m:ℤ) (v:E):
    avg A k m v=(k:ℂ)⁻¹ • ∑j∈Finset.range k,twist A m ((j:ℝ)*angle k) v:=by
  simp [avg,LinearMap.sum_apply]
theorem avg_fixed (A:Circle E) {k:ℕ} (hk:0<k) (m:ℤ) (v:E):avg A k m v∈fixed A k m:=by
  apply (fixed_mem _ _ _ _).mpr
  rw [avg_apply,map_smul,map_sum]
  simp only [twist_add]
  have E (j:ℕ):angle k+(j:ℝ)*angle k=((j+1:ℕ):ℝ)*angle k:=by push_cast;ring
  simp only [E]
  have G:twist A m ((k:ℝ)*angle k) v=twist A m (((0:ℕ):ℝ)*angle k) v:=by
    rw [angle_cycle hk]
    rw [←zero_add (2*Real.pi),twist_period,twist_zero]
    simp [twist_zero]
  rw [sum_shift_cycle k (fun j=>twist A m ((j:ℝ)*angle k) v) G]
theorem fixed_power (A:Circle E) {k:ℕ} {m:ℤ} {v:E} (h:v∈fixed A k m) (j:ℕ):
    twist A m ((j:ℝ)*angle k) v=v:=by
  induction j with
  | zero=>simp [twist_zero]
  | succ j IH=>
    rw [show ((j+1:ℕ):ℝ)*angle k=angle k+(j:ℝ)*angle k by push_cast;ring,←twist_add,IH]
    exact (fixed_mem _ _ _ _).mp h
theorem avg_same (A:Circle E) {k:ℕ} (hk:0<k) {m:ℤ} {v:E} (h:v∈fixed A k m):
    avg A k m v=v:=by
  rw [avg_apply]
  simp only [fixed_power _ h,Finset.sum_const,Finset.card_range]
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.ne_of_gt hk),one_smul]
theorem avg_intertwines (A:Circle E) (B:Circle F) (L:E→ₗ[ℂ]F)
    (h:∀t v,L (A.turn t v)=B.turn t (L v)) (k:ℕ) (m:ℤ) (v:E):
    L (avg A k m v)=avg B k m (L v):=by
  simp only [avg_apply,map_smul,map_sum,twist_apply,h]
def restrictFixed (A:Circle E) (B:Circle F) (L:E→ₗ[ℂ]F)
    (h:∀t v,L (A.turn t v)=B.turn t (L v)) (k:ℕ) (m:ℤ):
    fixed A k m→ₗ[ℂ]fixed B k m where
  toFun v:=⟨L v.1,by
    have G:twist A m (angle k) v.1=v.1:=(fixed_mem _ _ _ _).mp v.2
    apply (fixed_mem _ _ _ _).mpr
    rw [←show L (twist A m (angle k) v.1)=twist B m (angle k) (L v.1) by
      simp only [twist_apply,map_smul,h],G]⟩
  map_add' _ _:=Subtype.ext (map_add L _ _)
  map_smul' _ _:=Subtype.ext (map_smul L _ _)
theorem fixed_surjective (A:Circle E) (B:Circle F) (L:E→ₗ[ℂ]F)
    (h:∀t v,L (A.turn t v)=B.turn t (L v)) (hs:Function.Surjective L)
    {k:ℕ} (hk:0<k) (m:ℤ):Function.Surjective (restrictFixed A B L h k m):=by
  intro w
  obtain ⟨v,E⟩:=hs w.1
  refine ⟨⟨avg A k m v,avg_fixed A hk m v⟩,Subtype.ext ?_⟩
  change L (avg A k m v)=w.1
  rw [avg_intertwines A B L h,E,avg_same B hk w.2]
end D4FluxActualTensorExactReynolds
#print axioms AdS4CFT3.D4FluxActualTensorExactReynolds.fixed_surjective
