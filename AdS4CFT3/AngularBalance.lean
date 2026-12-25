import AdS4CFT3.VectorSparse
import Mathlib.Analysis.Matrix.Spectrum
/-! # Genuine diagonalizability, not only angular algebraic multiplicity
The monomial basis is not orthonormal. Binomial weights explicitly render
the Dirac and curl matrices Hermitian by a diagonal change of basis. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular
open Matrix
def gram (l:ℕ) (r:Fin (l+1)) : ℝ := (l.choose r.val:ℝ)⁻¹
theorem gram_pos {l:ℕ} (r:Fin (l+1)) : 0<gram l r := by
  have h:=Nat.choose_pos (show r.val≤l by have:=r.isLt;omega)
  unfold gram;exact inv_pos.mpr (by exact_mod_cast h)
theorem gram_ladder {l:ℕ} (z r:Fin (l+1)) (hz:z.val+1=r.val) :
    (gram l z:ℂ)*(r.val:ℂ)=(gram l r:ℂ)*((l:ℂ)-z.val) := by
  have h:=Nat.choose_succ_right_eq l z.val
  rw [hz] at h
  have h1 : (l.choose r.val:ℂ)≠0:=by exact_mod_cast Nat.choose_ne_zero (show r.val≤l by have:=r.isLt;omega)
  have h2 : (l.choose z.val:ℂ)≠0:=by exact_mod_cast Nat.choose_ne_zero (show z.val≤l by have:=z.isLt;omega)
  have hc : (l.choose r.val:ℂ)*(r.val:ℂ)=(l.choose z.val:ℂ)*((l:ℂ)-(z.val:ℂ)) := by
    rw [←Nat.cast_sub (show z.val≤l by have:=z.isLt;omega)];exact_mod_cast h
  unfold gram;push_cast;field_simp;linear_combination hc
def balanced {ι:Type*} (M:Matrix ι ι ℂ) (g:ι→ℝ) :=
  ∀ i j,(g i:ℂ)*M i j=(g j:ℂ)*star (M j i)
theorem dirac_balanced (l:ℕ) : balanced (diracMatrix l) (fun a=>gram l a.2) := by
  rintro ⟨s,z⟩ ⟨t,r⟩
  fin_cases s <;> fin_cases t
  · by_cases h:z=r
    · subst r;simp [diracMatrix,productSpinOrbit]
    · simp [diracMatrix,productSpinOrbit,h,Ne.symm h]
  · change (gram l z:ℂ)*(if z.val+1=r.val then 2*(r.val:ℂ) else 0)=
      (gram l r:ℂ)*star (if r.val=z.val+1 then 2*((l:ℂ)-z.val) else 0)
    by_cases h:z.val+1=r.val
    · rw [if_pos h,if_pos h.symm];simp only [star_mul',star_sub,star_natCast,star_ofNat]
      linear_combination 2*gram_ladder z r h
    · rw [if_neg h,if_neg (Ne.symm h)];simp
  · change (gram l z:ℂ)*(if z.val=r.val+1 then 2*((l:ℂ)-r.val) else 0)=
      (gram l r:ℂ)*star (if r.val+1=z.val then 2*(z.val:ℂ) else 0)
    by_cases h:r.val+1=z.val
    · rw [if_pos h.symm,if_pos h];simp only [star_mul',star_sub,star_natCast,star_ofNat]
      linear_combination -2*gram_ladder r z h
    · rw [if_neg (Ne.symm h),if_neg h];simp
  · by_cases h:z=r
    · subst r;simp [diracMatrix,productSpinOrbit]
    · simp [diracMatrix,productSpinOrbit,h,Ne.symm h]
def vecGram {l:ℕ} (a:Vector.RawV l) := gram 2 a.1 * gram l a.2
theorem curl_balanced (l:ℕ) : balanced (Vector.curlMatrix l) vecGram := by
  rintro ⟨a,z⟩ ⟨b,r⟩
  rw [Vector.sparse,Vector.sparse]
  by_cases h0:a=b
  · subst b;by_cases hz:z=r
    · subst r;simp [vecGram]
    · simp [hz,Ne.symm hz]
  · have ha':b≠a:=Ne.symm h0
    simp only [if_neg h0,if_neg ha']
    by_cases hs:a.val+1=b.val
    · have hn:b.val+1≠a.val:=by omega
      simp only [if_pos hs,if_neg hn,if_pos hs.symm]
      by_cases hz:z.val=r.val+1
      · simp only [if_pos hz,if_pos hz.symm,vecGram,Complex.ofReal_mul,star_mul',star_natCast,star_sub,star_ofNat]
        have h1:=gram_ladder a b hs;have h2:=gram_ladder r z hz.symm
        linear_combination ((gram l z:ℂ)*((l:ℂ)-r.val))*h1-
          ((gram 2 b:ℂ)*(2-(a.val:ℂ)))*h2
      · simp [hz,Ne.symm hz]
    · by_cases ha:a.val=b.val+1
      · simp only [if_neg hs,if_pos ha,if_pos ha.symm]
        by_cases hz:z.val+1=r.val
        · simp only [if_pos hz,if_pos hz.symm,vecGram,Complex.ofReal_mul,star_mul',star_natCast,star_sub,star_ofNat]
          have h1:=gram_ladder b a ha.symm;have h2:=gram_ladder z r hz
          linear_combination -((gram l r:ℂ)*((l:ℂ)-z.val))*h1+
            ((gram 2 a:ℂ)*(2-(b.val:ℂ)))*h2
        · simp [hz,Ne.symm hz]
      · simp [hs,Ne.symm hs,ha,Ne.symm ha]
#print axioms dirac_balanced
#print axioms curl_balanced
end AdS4CFT3.OneLoop.Angular
