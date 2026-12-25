import AdS4CFT3.D4FluxActualHaarFormCircleAction

/-! # Bounded Reynolds projection on actual twisted round Haar forms

For every positive integer k and twist m, multiply the true
geometric circle pullback by the inverse character. The resulting
continuous-linear action is periodic and has an exact kth-root
generator. Its finite average is the actual bounded projection
onto this twisted equivariance space. The proof of shift
invariance is the finite sum telescoping identity and the full
2π group law; it is not an exchange of an infinite spectral
sum and integration. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarDeckProjection
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualHaarFormCircleAction (turn turn_zero turn_add turn_period)
open D4FluxActualFormCircleCharacter (phase angle phase_add_angle phase_add_charge phase_circle
  phase_zero_angle phase_zero_charge phase_period)

def twistedTurn (p:ℕ) (m:ℤ) (t:ℝ):H p→L[ℂ] H p:=phase (-m) t • turn p t
theorem twist_apply (p:ℕ) (m:ℤ) (t:ℝ) (v:H p):
    twistedTurn p m t v=phase (-m) t • turn p t v:=rfl
theorem twist_zero (p:ℕ) (m:ℤ):twistedTurn p m 0=ContinuousLinearMap.id ℂ (H p):=by
  rw [twistedTurn,phase_zero_angle,one_smul,turn_zero]
theorem twist_add (p:ℕ) (m:ℤ) (t s:ℝ) (v:H p):
    twistedTurn p m t (twistedTurn p m s v)=twistedTurn p m (t+s) v:=by
  simp only [twist_apply,map_smul,smul_smul,phase_add_angle]
  rw [show turn p t (turn p s v)=turn p (t+s) v from DFunLike.congr_fun (turn_add p t s) v,mul_comm]
theorem twist_period (p:ℕ) (m:ℤ) (t:ℝ):twistedTurn p m (t+2*Real.pi)=twistedTurn p m t:=by
  rw [twistedTurn,twistedTurn,phase_period,turn_period]
theorem twist_circle (p:ℕ) (m:ℤ):twistedTurn p m (2*Real.pi)=ContinuousLinearMap.id ℂ (H p):=by
  rw [←zero_add (2*Real.pi),twist_period,twist_zero]
theorem angle_cycle {k:ℕ} (hk:0 < k):(k:ℝ)*angle k=2*Real.pi:=by
  unfold angle
  field_simp [show (k:ℝ)≠0 by exact_mod_cast (Nat.ne_of_gt hk)]
theorem phase_reciprocal (m:ℤ) (t:ℝ):phase (-m) t*phase m t=1:=by
  rw [←phase_add_charge,neg_add_cancel,phase_zero_charge]
theorem phase_reciprocal' (m:ℤ) (t:ℝ):phase m t*phase (-m) t=1:=by
  rw [mul_comm,phase_reciprocal]
def equivariant (p k:ℕ) (m:ℤ):Submodule ℂ (H p):=
  LinearMap.ker ((turn p (angle k)).toLinearMap-phase m (angle k) • LinearMap.id)
theorem equivariant_mem (p k:ℕ) (m:ℤ) (v:H p):
    v∈equivariant p k m↔turn p (angle k) v=phase m (angle k) • v:=by
  simp [equivariant,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
theorem fixed_twist (p k:ℕ) (m:ℤ) (v:H p):
    v∈equivariant p k m↔twistedTurn p m (angle k) v=v:=by
  rw [equivariant_mem,twist_apply]
  constructor
  · intro h;rw [h,smul_smul,phase_reciprocal,one_smul]
  · intro h
    have E:=congrArg (fun v:H p=>phase m (angle k) • v) h
    rw [smul_smul,phase_reciprocal',one_smul] at E
    exact E
theorem equivariant_closed (p k:ℕ) (m:ℤ):IsClosed (equivariant p k m: Set (H p)):=by
  change IsClosed {v:H p|v∈equivariant p k m}
  simp_rw [equivariant_mem]
  have C:Continuous (fun v:H p=>phase m (angle k) • v):=continuous_const_smul _
  exact isClosed_eq (turn p (angle k)).continuous C
def average (p k:ℕ) (m:ℤ):H p→L[ℂ] H p:=
  (k:ℂ)⁻¹ • ∑j∈Finset.range k,twistedTurn p m ((j:ℝ)*angle k)
theorem average_apply (p k:ℕ) (m:ℤ) (v:H p):
    average p k m v=(k:ℂ)⁻¹ • ∑j∈Finset.range k,twistedTurn p m ((j:ℝ)*angle k) v:=by
  simp [average]
theorem sum_shift_cycle {E:Type*} [AddCommGroup E] (k:ℕ) (f:ℕ→E) (h:f k=f 0):
    ∑j∈Finset.range k,f (j+1)=∑j∈Finset.range k,f j:=by
  have A:=Finset.sum_range_succ f k
  have B:=Finset.sum_range_succ' f k
  rw [h] at A
  rw [A] at B
  exact add_right_cancel B.symm
theorem average_fixed (p k:ℕ) (m:ℤ) (hk:0 < k) (v:H p):average p k m v∈equivariant p k m:=by
  apply (fixed_twist _ _ _ _).mpr
  rw [average_apply,map_smul,map_sum]
  simp only [twist_add]
  have E:∀j:ℕ,angle k+(j:ℝ)*angle k=((j+1:ℕ):ℝ)*angle k:=by
    intro j;push_cast;ring
  simp only [E]
  have A:twistedTurn p m ((k:ℝ)*angle k) v=twistedTurn p m (((0:ℕ):ℝ)*angle k) v:=by
    rw [angle_cycle hk,twist_circle,ContinuousLinearMap.id_apply]
    norm_num
    rw [twist_zero,ContinuousLinearMap.id_apply]
  rw [sum_shift_cycle k (fun j=>twistedTurn p m ((j:ℝ)*angle k) v) A]
theorem fixed_power (p k:ℕ) (m:ℤ) {v:H p} (hv:v∈equivariant p k m) (j:ℕ):
    twistedTurn p m ((j:ℝ)*angle k) v=v:=by
  induction j with
  | zero=>simp [twist_zero]
  | succ j IH=>
    rw [show ((j+1:ℕ):ℝ)*angle k=angle k+(j:ℝ)*angle k by push_cast;ring,←twist_add,IH]
    exact (fixed_twist _ _ _ _).mp hv
theorem average_same (p k:ℕ) (m:ℤ) (hk:0 < k) {v:H p} (hv:v∈equivariant p k m):
    average p k m v=v:=by
  rw [average_apply]
  simp only [fixed_power _ _ _ hv,Finset.sum_const,Finset.card_range]
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hk)),one_smul]
theorem average_idempotent (p k:ℕ) (m:ℤ) (hk:0 < k) (v:H p):
    average p k m (average p k m v)=average p k m v:=
  average_same p k m hk (average_fixed p k m hk v)
theorem average_range (p k:ℕ) (m:ℤ) (hk:0 < k):
    LinearMap.range (average p k m).toLinearMap=equivariant p k m:=by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact average_fixed p k m hk v
  · intro v hv
    exact ⟨v,average_same p k m hk hv⟩
end D4FluxActualHaarDeckProjection
#print axioms AdS4CFT3.D4FluxActualHaarDeckProjection.average_fixed
#print axioms AdS4CFT3.D4FluxActualHaarDeckProjection.average_range
