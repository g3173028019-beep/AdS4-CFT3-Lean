import AdS4CFT3.D4FluxHalfWindingCurrent
import AdS4CFT3.D4FluxRealizedGiantDictionary

/-! # Sharp geometric existence and uniqueness of the shape modulus for k=2s

Unlike the general-winding sufficient condition, the half-wound charge
threshold is an if and only if. Above it there is exactly one modulus
C=log(Q/(2πT)); equality gives only the degenerate equatorial orbit,
not a smooth supercritical torus. This statement does not identify
all quantum states or rule out nonsymmetric membrane solutions. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfWindingSelection
open Real
open D4FluxHalfWindingMeridian
open D4FluxM2TorusTopology (Window)
open D4FluxM2TorusFirstIntegral (shape pivot)
open D4FluxM2TorusFiniteCharges (charge)
open D4FluxM2TorusNoether (J)
open D4FluxGiantTorusWeakDictionary (winding hopf)
def modulus (Q T:ℝ):ℝ:=log (Q/(2*π*T))
theorem invert {C T Q:ℝ} (Tpos:0<T) (Qpos:0<Q) (W:Window w C) :
    T*charge W J=Q ↔ C=modulus Q T := by
  have exactJ:=D4FluxHalfWindingCurrent.exact_charge W
  have n:2*π*T≠0:=by positivity
  constructor
  · intro eq;rw [exactJ] at eq;unfold modulus
    have val:Q/(2*π*T)=exp C:=(div_eq_iff n).mpr (by linarith only [eq])
    rw [val,log_exp]
  · intro eq
    have q:=congrArg exp eq;rw [modulus,exp_log (by positivity)] at q
    rw [exactJ,q];field_simp [n]
theorem sharp {T Q:ℝ} (Tpos:0<T) :
    (∃(C:ℝ)(W:Window w C),T*charge W J=Q) ↔ 4*π*T<Q := by
  constructor
  · rintro ⟨C,W,E⟩
    rw [D4FluxHalfWindingCurrent.exact_charge W] at E
    have gt:=mul_lt_mul_of_pos_left (super W) (by positivity : 0<2*π*T)
    linarith only [E,gt]
  · intro H
    have pos:0<Q:=lt_trans (by positivity) H
    have n:0<2*π*T:=by positivity
    have rate:2<Q/(2*π*T):=(lt_div_iff₀ n).mpr (by linarith only [H])
    have M:shape w (pivot w)<modulus Q T:=by
      rw [critical_level,modulus];exact log_lt_log (by norm_num) rate
    obtain ⟨W⟩:=D4FluxM2TorusTopology.window wpos M
    exact ⟨_,W,(invert Tpos pos W).mpr rfl⟩
theorem unique {T Q C D:ℝ} (Tpos:0<T) (A:Window w C) (B:Window w D)
    (L:T*charge A J=Q) (R:T*charge B J=Q) : C=D := by
  have pos:0<Q:=L ▸ mul_pos Tpos (D4FluxM2TorusFiniteCharges.giant wpos A).1
  exact ((invert Tpos pos A).mp L).trans ((invert Tpos pos B).mp R).symm
theorem gno_iff {s M:ℕ} (wind:0<s) {T:ℝ} (norm:0<T) :
    Nonempty (D4FluxRealizedGiantDictionary.Matched (2*(s:ℝ)) T s M) ↔
      4*π*T<2*(s:ℝ)*(M:ℝ) := by
  have s0:0<(s:ℝ):=by exact_mod_cast wind
  have e:winding (2*(s:ℝ)) s=w:=by unfold winding w;field_simp [s0.ne']
  constructor
  · rintro ⟨A⟩
    have transfer {z C:ℝ} (Z:z=w) (V:Window z C) :
        4*π*T<T*charge V J:=by
      subst z;exact (sharp norm).mp ⟨C,V,rfl⟩
    exact (transfer e A.torus).trans_eq A.integralJ
  · intro H
    obtain ⟨C,W,Q⟩:=(sharp norm).mpr H
    have grant {z:ℝ} (Z:z=w):∃V:Window z C,T*charge V J=2*(s:ℝ)*M:=by subst z;exact ⟨W,Q⟩
    obtain ⟨V,VJ⟩:=grant e
    exact ⟨⟨C,V,VJ⟩⟩
end AdS4CFT3.D4FluxHalfWindingSelection
#print axioms AdS4CFT3.D4FluxHalfWindingSelection.gno_iff
