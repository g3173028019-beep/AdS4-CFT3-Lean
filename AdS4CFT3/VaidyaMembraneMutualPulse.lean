import AdS4CFT3.VaidyaMembraneFourLines

/-!
# Mutual-information pulse of two large strips after a homogeneous quench

The leading extensive entropy uses the actual compatible four-line
membrane minimum. For equal widths W and gap g, introduce
c=2v_E T. The normalized mutual information is a triangular pulse
max(0,min(c−g,2W−g−c)). It vanishes for all times if g≥W, peaks at
c=W otherwise, and dies out at c=2W−g. Values are per transverse
length in units of equilibrium entropy density. This is not a claim
that finite-size or order-N⁰ correlations vanish.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.VaidyaMembrane

def frontLength (T : ℝ) := 2*T*entanglementSpeed
def widthEntropy (T W : ℝ) := min (frontLength T) W
def mutualPulse (T W g : ℝ) := 2*stripValue T (W/2)-combinedValue T W g
def triangular (c W g : ℝ) := max 0 (min (c-g) (2*W-g-c))

theorem width_entropy_formula (T W : ℝ) : stripValue T (W/2)=widthEntropy T W := by
  unfold stripValue widthEntropy frontLength
  by_cases E : T*entanglementSpeed≤W/2
  · rw [min_eq_left E,min_eq_left (by linarith only [E] : 2*T*entanglementSpeed≤W)]; ring
  · rw [min_eq_right (le_of_not_ge E),min_eq_right (by linarith only [le_of_not_ge E] : W≤2*T*entanglementSpeed)]; ring

theorem combined_widths (T W g : ℝ) :
    combinedValue T W g=min (2*widthEntropy T W) (widthEntropy T (2*W+g)+widthEntropy T g) := by
  unfold combinedValue; rw [show W+g/2=(2*W+g)/2 by ring]
  simp only [width_entropy_formula]

theorem mutual_from_areas (T W g : ℝ) :
    mutualPulse T W g=max 0 (2*widthEntropy T W-widthEntropy T g-widthEntropy T (2*W+g)) := by
  rw [mutualPulse,combined_widths,width_entropy_formula]
  by_cases E : 2*widthEntropy T W≤widthEntropy T (2*W+g)+widthEntropy T g
  · rw [min_eq_left E,sub_self,max_eq_left (by linarith only [E])]
  · rw [min_eq_right (le_of_not_ge E),max_eq_right (by linarith only [le_of_not_ge E])]; ring

theorem pulse_exact {W g : ℝ} (P : 0≤W) (G : 0≤g) (T : ℝ) :
    mutualPulse T W g=triangular (frontLength T) W g := by
  rw [mutual_from_areas]; unfold widthEntropy triangular
  let c := frontLength T
  change max 0 (2*min c W-min c g-min c (2*W+g))=max 0 (min (c-g) (2*W-g-c))
  by_cases L : c≤W
  · rw [min_eq_left L,min_eq_left (by linarith only [L,P,G] : c≤2*W+g),min_eq_left (by linarith only [L] : c-g≤2*W-g-c)]
    by_cases D : c≤g
    · rw [min_eq_left D,max_eq_left (by linarith only [D] : c-g≤0)]
      have Z : 2*c-c-c=0 := by ring
      rw [Z,max_self]
    · rw [min_eq_right (le_of_not_ge D)]; congr 1; ring
  · have S : W≤c := le_of_not_ge L
    rw [min_eq_right S,min_eq_right (by linarith only [S] : 2*W-g-c≤c-g)]
    by_cases D : c≤g
    · rw [min_eq_left D,min_eq_left (by linarith only [P,D] : c≤2*W+g)]
      rw [max_eq_left (by linarith only [S] : 2*W-c-c≤0),max_eq_left (by linarith only [S,D] : 2*W-g-c≤0)]
    · rw [min_eq_right (le_of_not_ge D)]; by_cases F : c≤2*W+g
      · rw [min_eq_left F]
      · rw [min_eq_right (le_of_not_ge F),max_eq_left (by linarith only [G] : 2*W-g-(2*W+g)≤0),
          max_eq_left (by linarith only [G,le_of_not_ge F] : 2*W-g-c≤0)]

theorem nonzero_window {T W g : ℝ} (P : 0≤W) (G : 0≤g) :
    0<mutualPulse T W g ↔ g<frontLength T ∧ frontLength T<2*W-g := by
  rw [pulse_exact P G,triangular,lt_max_iff]; simp only [lt_self_iff_false,false_or,lt_min_iff]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem peak_mutual {W g : ℝ} (G : 0≤g) (P : g≤W) :
    mutualPulse (W/(2*entanglementSpeed)) W g=W-g := by
  rw [pulse_exact (G.trans P) G]
  have p := signal_speeds_separated.1
  have E : frontLength (W/(2*entanglementSpeed))=W := by unfold frontLength; field_simp [p.ne']
  rw [E,triangular,show 2*W-g-W=W-g by ring,min_self,max_eq_right (sub_nonneg.mpr P)]

theorem separated_disconnected {T W g : ℝ} (P : 0≤W) (G : W≤g) : mutualPulse T W g=0 := by
  rw [pulse_exact P (P.trans G),triangular]
  apply max_eq_left
  by_cases C : frontLength T≤W
  · exact (min_le_left _ _).trans (sub_nonpos.mpr (C.trans G))
  · exact (min_le_right _ _).trans (by linarith only [le_of_not_ge C,G])

#print axioms pulse_exact
#print axioms nonzero_window
#print axioms peak_mutual
end AdS4CFT3.VaidyaMembrane
