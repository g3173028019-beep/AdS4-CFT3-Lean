import AdS4CFT3.OneLoopLocalization
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # The actual finite angular fluctuation determinants for round-S³ chirals
The spin m doublets of 2α L·S + 2β S₃ + γ are written in an unnormalized
polynomial SU(2) basis. Off-diagonal ladder coefficients are q+1 and ℓ−q.
This verifies Jafferis (3.2)–(3.4) at the finite-matrix level, before any
zeta normalization or infinite product. The harmonic decomposition of the
full differential operators remains an independent geometric input.
-/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular
open Matrix AdS4CFT3.OneLoop
def magnetic (l q : ℕ) : ℝ := (q:ℝ)-(l:ℝ)/2
/-- Conserved J₃ doublet (|m,↑⟩,|m+1,↓⟩), m=q−ℓ/2. -/
def doublet (l q : ℕ) (α β γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![α*(magnetic l q:ℂ)+β+γ, α*((q:ℂ)+1);
     α*((l:ℂ)-q), -α*((magnetic l q:ℂ)+1)-β+γ]
def edge0 (l : ℕ) (α β γ : ℂ) : ℂ := α*(l:ℂ)/2+β+γ
def edge1 (l : ℕ) (α β γ : ℂ) : ℂ := α*(l:ℂ)/2-β+γ
def fermionTotal (l : ℕ) (α β γ : ℂ) :
    Matrix ((Fin 2) ⊕ (Fin 2×Fin l)) ((Fin 2) ⊕ (Fin 2×Fin l)) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal ![edge0 l α β γ, edge1 l α β γ]) 0 0
    (Matrix.blockDiagonal (fun q : Fin l => doublet l q α β γ))
theorem det_doublet (l q : ℕ) (α β γ : ℂ) :
    (doublet l q α β γ).det =
     -((l:ℂ)/2)*((l:ℂ)/2+1)*α^2-(2*(magnetic l q:ℂ)+1)*α*β-α*γ-β^2+γ^2 := by
  simp [doublet,Matrix.det_fin_two,magnetic];ring
theorem det_fermionTotal (l : ℕ) (α β γ : ℂ) :
    (fermionTotal l α β γ).det = edge0 l α β γ * edge1 l α β γ *
      ∏q : Fin l,(doublet l q α β γ).det := by
  simp [fermionTotal,Matrix.det_fromBlocks_zero₂₁,Matrix.det_diagonal,Fin.prod_univ_two]

/-- Canonical bosonic angular operator on magnetic states, without the spectator SU(2) factor. -/
def bosValue (l q : ℕ) (d u : ℝ) : ℝ :=
  (l:ℝ)*((l:ℝ)+2)-4*magnetic l q*(1-d)+d^2+u^2
def bosonTotal (l : ℕ) (d u : ℝ) : Matrix (Fin (l+1)) (Fin (l+1)) ℂ :=
  Matrix.diagonal (fun q => (bosValue l q d u:ℂ))
def fermionChiral (l : ℕ) (d u : ℝ) := fermionTotal l (-2) (1-(d:ℂ)) (-1-(u:ℂ)*Complex.I)
theorem doublet_is_negative_boson (l q : ℕ) (d u : ℝ) :
    (doublet l q (-2) (1-(d:ℂ)) (-1-(u:ℂ)*Complex.I)).det = -(bosValue l q d u:ℂ) := by
  rw [det_doublet];unfold bosValue
  push_cast;ring_nf;rw [Complex.I_sq];ring
theorem last_boson (l : ℕ) (d u : ℝ) :
    bosValue l l d u = ((l:ℝ)+d)^2+u^2 := by unfold bosValue magnetic;ring
private theorem bos_pos (l q : ℕ) (hq : q≤l) {d : ℝ} (hd : 0<d) (hd1 : d≤1) (u : ℝ) :
    0<bosValue l q d u := by
  have hl : 0<((l:ℝ)+d)^2+u^2 := by positivity
  rw [←last_boson] at hl
  apply hl.trans_le
  unfold bosValue magnetic at *
  have hq' : (q:ℝ) ≤ l := by exact_mod_cast hq
  nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hd1)]
private theorem bos_nonzero (l q : ℕ) (hq : q≤l) {d : ℝ} (hd : 0<d) (hd1 : d≤1) (u : ℝ) :
    (bosValue l q d u:ℂ)≠0 := by exact_mod_cast (bos_pos l q hq hd hd1 u).ne'

/-- One-shell determinant ratio including both unpaired spinor endpoints.
Its sign is removed by the spectator multiplicity l+1. -/
theorem angular_ratio {d : ℝ} (hd : 0<d) (hd1 : d≤1) (u : ℝ) (l : ℕ) :
    (fermionChiral l d u).det/(bosonTotal l d u).det =
      (-1:ℂ)^l * (((l:ℂ)+2-d+(u:ℂ)*Complex.I)/((l:ℂ)+d-(u:ℂ)*Complex.I)) := by
  let B (q : ℕ) : ℂ := (bosValue l q d u:ℂ)
  have hP : (∏q : Fin l,B q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => bos_nonzero l q q.isLt.le hd hd1 u
  let E := (l:ℂ)+(d:ℂ)
  let T := (u:ℂ)*Complex.I
  have hl : E+T≠0 := by
    intro h
    have hR := congrArg Complex.re h
    simp [E,T,Complex.add_re,Complex.mul_re] at hR
    have hL : 0≤(l:ℝ) := by positivity
    linarith
  have hr : E-T≠0 := by
    intro h
    have hR := congrArg Complex.re h
    simp [E,T,Complex.add_re,Complex.sub_re,Complex.mul_re] at hR
    have hL : 0≤(l:ℝ) := by positivity
    linarith
  have hlast : B l = (E+T)*(E-T) := by
    unfold B E T;rw [last_boson];push_cast;ring_nf;rw [Complex.I_sq];ring
  have hB : (bosonTotal l d u).det = (∏q : Fin l,B q)*B l := by
    rw [bosonTotal,Matrix.det_diagonal,Fin.prod_univ_castSucc];rfl
  have hF : (fermionChiral l d u).det =
      (E+T)*((l:ℂ)+2-d+T)*((-1:ℂ)^l*(∏q : Fin l,B q)) := by
    rw [fermionChiral,det_fermionTotal]
    simp_rw [doublet_is_negative_boson]
    simp only [Finset.prod_neg,Finset.card_univ,Fintype.card_fin]
    unfold edge0 edge1 E T B;ring
  rw [hB,hF,hlast]
  change (E+T)*((l:ℂ)+2-d+T)*((-1:ℂ)^l*(∏q : Fin l,B q))/
    ((∏q : Fin l,B q)*((E+T)*(E-T))) =
    (-1:ℂ)^l*(((l:ℂ)+2-d+T)/(E-T))
  field_simp
/-- The multiplicity l+1 is the spectator copy of the angular representation. -/
theorem spectator_sign (l : ℕ) : (((-1:ℂ)^l)^(l+1))=1 := by
  rw [←pow_mul,Even.neg_one_pow (Nat.even_mul_succ_self l)]
theorem chiral_shell_from_matrices (u : ℝ) (l : ℕ) :
    ((fermionChiral l (1/2) u).det/(bosonTotal l (1/2) u).det)^(l+1) =
      chiralFactorC ((u:ℂ)*Complex.I) l := by
  rw [angular_ratio (by norm_num) (by norm_num),mul_pow,spectator_sign,one_mul]
  unfold chiralFactorC
  congr 2 <;> push_cast <;> ring
/-- One conjugate pair; this is the positive shell object used at finite cutoff. -/
theorem conjugate_shell_from_matrices (u : ℝ) (l : ℕ) :
    ((fermionChiral l (1/2) u).det/(bosonTotal l (1/2) u).det)^(l+1) *
    ((fermionChiral l (1/2) (-u)).det/(bosonTotal l (1/2) (-u)).det)^(l+1) =
      (chiralShell u l:ℂ) := by
  simp_rw [chiral_shell_from_matrices]
  simpa [Complex.ofReal_neg,neg_mul] using chiral_shell_pair u l
#print axioms conjugate_shell_from_matrices
end AdS4CFT3.OneLoop.Angular
