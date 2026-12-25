import AdS4CFT3.D4FluxActualTensorCartanDiagonalAction

/-! # Isolating an exact continuous Cartan character in a finite sector

For a field with faithful actual diagonal coordinates, if
every nonzero coordinate's weight differs from the specified
weight by less than the chosen positive cyclic level in each
plane, the joint finite character is precisely the original
continuous character. This prevents a congruence from being
confused with equality of continuous integer charges.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanFiniteIsolation
open D4FluxActualTensorCartanReynolds (FourCircle jointFixed joint_mem)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualTensorCartanDiagonalAction (Faithful)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
variable {E:Type*} [AddCommGroup E] [Module ℂ E]
variable {ι:Type*}

def continuousFixed (A:FourCircle E) (q:Fin 4→ℤ):Submodule ℂ E where
  carrier:={v|∀a:Fin 4,∀t:ℝ,(A.plane a).turn t v=phase (q a) t • v}
  zero_mem':=by intro a t;simp
  add_mem':=by intro v w h g a t;rw [map_add,h a t,g a t,smul_add]
  smul_mem':=by intro c v h a t;rw [map_smul,h a t,smul_comm]

theorem continuous_mem (A:FourCircle E) (q:Fin 4→ℤ) (v:E):
    v∈continuousFixed A q↔∀a:Fin 4,∀t:ℝ,(A.plane a).turn t v=phase (q a) t • v:=Iff.rfl

theorem continuous_le_joint (A:FourCircle E) (k:ℕ) (q:Fin 4→ℤ):
    continuousFixed A q≤jointFixed A k q:=by
  intro v V
  apply (joint_mem _ _ _ _).mpr
  intro a
  exact (fixed_character _ _ _ _).mpr ((continuous_mem _ _ _).mp V a (angle k))

theorem finite_small_dvd_zero {k:ℕ} {r:ℤ} (D:(k:ℤ)∣r) (B:r.natAbs<k):r=0:=by
  by_contra N
  have N':0<r.natAbs:=Int.natAbs_pos.mpr N
  have E:=Int.natAbs_dvd_natAbs.mpr D
  simp only [Int.natAbs_natCast] at E
  have H:=Nat.le_of_dvd N' E
  omega

theorem joint_exact_of_bound (A:FourCircle E) (c:ι→E→ₗ[ℂ]ℂ) (w:Fin 4→ι→ℤ)
    (I:Faithful c)
    (D:∀a:Fin 4,∀t:ℝ,∀v:E,∀i:ι,c i ((A.plane a).turn t v)=phase (w a i) t*c i v)
    {k:ℕ} (hk:0<k) (q:Fin 4→ℤ) (v:E)
    (B:∀a:Fin 4,∀i:ι,c i v≠0→(w a i-q a).natAbs<k):
    v∈jointFixed A k q↔v∈continuousFixed A q:=by
  constructor
  · intro H
    apply (continuous_mem _ _ _).mpr
    intro a t
    apply I
    intro i
    rw [D,map_smul,smul_eq_mul]
    by_cases N:c i v=0
    · simp [N]
    · have J:=(joint_mem _ _ _ _).mp H a
      have K:=congrArg (c i) ((fixed_character _ _ _ _).mp J)
      rw [D,map_smul,smul_eq_mul] at K
      have L:phase (w a i) (angle k)=phase (q a) (angle k):=mul_right_cancel₀ N K
      have M:=(deck_phase_iff hk _ _).mp L
      have W:=sub_eq_zero.mp (finite_small_dvd_zero M (B a i N))
      rw [W]
  · intro H
    exact continuous_le_joint A k q H

theorem joint_eq_continuous_of_uniform_bound (A:FourCircle E) (c:ι→E→ₗ[ℂ]ℂ) (w:Fin 4→ι→ℤ)
    (I:Faithful c)
    (D:∀a:Fin 4,∀t:ℝ,∀v:E,∀i:ι,c i ((A.plane a).turn t v)=phase (w a i) t*c i v)
    {k:ℕ} (hk:0<k) (q:Fin 4→ℤ)
    (B:∀v:E,∀a:Fin 4,∀i:ι,c i v≠0→(w a i-q a).natAbs<k):
    jointFixed A k q=continuousFixed A q:=by
  ext v
  exact joint_exact_of_bound A c w I D hk q v (B v)

end D4FluxActualTensorCartanFiniteIsolation
#print axioms AdS4CFT3.D4FluxActualTensorCartanFiniteIsolation.joint_eq_continuous_of_uniform_bound
