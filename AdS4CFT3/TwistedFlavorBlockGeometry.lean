import AdS4CFT3.TwistedFlavorRecoveryCounts
import AdS4CFT3.TwistedFlavorPeriodicBlock
/-! # Separated block recovery geometry for the true finite pair kernel
Keep a macroscopic gap δ/(M+1) between blocks, at total cost at most
one mesh in position. At fixed mesh all off-block terms are then
exponentially small at large rank. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Finset Set AlgebraicBethe.Chamber.Homotopy
abbrev Labels {M:ℕ}(s:Fin M→ℕ):=Σ j:Fin M,Fin (s j)
def gap (M:ℕ)(δ:ℝ):ℝ:=δ/((M:ℝ)+1)
def place {M:ℕ}(s:Fin M→ℕ)(a δ:ℝ)(i:Labels s):ℝ:=base a δ i.1+δ*((i.2:ℝ)/(s i.1:ℝ))+(i.1:ℝ)*gap M δ
theorem gap_pos (M:ℕ){δ:ℝ}(h:0<δ):0<gap M δ:=by unfold gap;positivity
theorem fraction {n:ℕ}(i:Fin n):0≤(i:ℝ)/(n:ℝ) ∧ (i:ℝ)/(n:ℝ)≤1:=by
  have np:0<(n:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact ⟨div_nonneg (by positivity) np.le,(div_le_one np).mpr (by exact_mod_cast i.isLt.le)⟩
theorem place_close {M:ℕ}(s:Fin M→ℕ)(a:ℝ){δ:ℝ}(dp:0<δ)(i:Labels s):|place s a δ i-base a δ i.1|≤2*δ:=by
  have pos:0≤(i.1:ℝ):=by positivity
  have ub:(i.1:ℝ)≤(M:ℝ)+1:=by
    have t:(i.1:ℝ)<(M:ℝ):=by exact_mod_cast i.1.isLt
    linarith
  have E:(i.1:ℝ)*gap M δ≤δ:=by
    apply (mul_le_mul_of_nonneg_right ub (gap_pos M dp).le).trans_eq
    unfold gap;field_simp
  have x:=fraction i.2
  unfold place;rw [abs_of_nonneg (by linarith [mul_nonneg dp.le x.1,mul_nonneg pos (gap_pos M dp).le])]
  linarith [mul_le_mul_of_nonneg_left x.2 dp.le]
theorem place_separation {M:ℕ}(s:Fin M→ℕ)(a:ℝ){δ:ℝ}(dp:0<δ){i j:Labels s}(ne:i.1≠j.1):gap M δ≤|place s a δ i-place s a δ j|:=by
  have left(x y:Labels s)(lt:x.1<y.1):place s a δ x+gap M δ≤place s a δ y:=by
    have ij:(x.1:ℝ)+1≤(y.1:ℝ):=by exact_mod_cast Nat.succ_le_of_lt (show x.1.val<y.1.val from lt)
    have X:=mul_le_mul_of_nonneg_left (fraction x.2).2 dp.le
    have Y:=mul_nonneg (fraction y.2).1 dp.le
    have U:=mul_le_mul_of_nonneg_right ij dp.le;have V:=mul_le_mul_of_nonneg_right ij (gap_pos M dp).le
    unfold place base;linarith
  rcases lt_or_gt_of_ne ne with h|h
  · rw [abs_of_nonpos (by linarith [left i j h,(gap_pos M dp).le])];linarith [left i j h]
  · rw [abs_of_nonneg (by linarith [left j i h,(gap_pos M dp).le])];linarith [left j i h]
theorem same_block {M:ℕ}(s:Fin M→ℕ)(a:ℝ){δ d:ℝ}(dp:0<δ)(z:0<d)(j:Fin M)(i l:Fin (s j)):
    d*|place s a δ ⟨j,i⟩-place s a δ ⟨j,l⟩|=gridGap (d*δ/(s j:ℝ)) i l:=by
  have sp:0<(s j:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have eq:place s a δ ⟨j,i⟩-place s a δ ⟨j,l⟩=(δ/(s j:ℝ))*((i:ℝ)-(l:ℝ)):=by unfold place;dsimp;ring
  rw [eq,abs_mul,abs_of_pos (div_pos dp sp),abs_sub_comm];unfold gridGap;ring
theorem block_diagonal {M:ℕ}(s:Fin M→ℕ)(f:Labels s→Labels s→ℝ):
    (∑i,∑j,if j.1=i.1 then f i j else 0)=∑b:Fin M,∑i:Fin (s b),∑j:Fin (s b),f ⟨b,i⟩ ⟨b,j⟩:=by
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl;intro b _;apply sum_congr rfl;intro i _
  rw [sum_eq_single b]
  · simp
  · intro j _ ne;simp [ne]
  · simp
theorem labels_card {M:ℕ}(s:Fin M→ℕ):Fintype.card (Labels s)=∑j,s j:=by simp [Labels,Fintype.card_sigma]
#print axioms place_separation
#print axioms block_diagonal
end AdS4CFT3.Twisted.FlavorCertificate
