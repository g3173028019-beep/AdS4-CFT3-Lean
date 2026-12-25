import AdS4CFT3.MellinOddKKFirstRadialSignGeometry
/-!
# All first-radial crossover windows through J=10
The physical odd charge is p=2b+3. At J=2 there are two crossings: the
p=3 value is below its asymptotic comparator, it overshoots for p=5…23,
then falls below again. At J=4,6,8,10 there is one observed crossing.
The comparator is p times the *same-spin* threshold, not the adjacent
spin-12 contour. No extrapolation to unattached spins is made.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialWindows
open MellinOddKKFirstRadialSpinTransfer (transfer difference sign_above sign_below)
open MellinOddKKFirstRadialSignGeometry (A B C F reflected between after)
def bit : ℕ → ℕ → Prop
  | 0,_=>False
  | 1,b=>1≤b ∧ b≤10
  | 2,b=>b≤62
  | 3,b=>b≤145
  | 4,b=>b≤260
  | 5,b=>b≤407
  | _,_=>False
theorem scalar {p:ℚ} (hp:0<p) : difference 0 p<0 := by
  have H:difference 0 p= -p*(p+5)*(p+8):=by unfold difference;ring
  rw [H];exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (by linarith)) (by linarith)
theorem two_base : difference 2 3<0 := by norm_num [difference]
theorem pre2 {p:ℚ} (lo:5≤p) (hi:p≤23) : 0<difference 2 p := by
  rw [reflected]
  exact between (by norm_num : (5:ℚ)<23) lo hi (by norm_num [A,B,C,F]) (by norm_num [A,B,C,F])
    (by norm_num [A])
theorem post2 {p:ℚ} (p0:25≤p) : difference 2 p<0 := by
  rw [reflected]
  exact after p0 (by norm_num [A,B,C,F]) (by norm_num [A,B]) (by norm_num [A])
theorem pre4 {p:ℚ} (lo:3≤p) (hi:p≤127) : 0<difference 4 p := by
  rw [reflected]
  exact between (by norm_num : (3:ℚ)<127) lo hi (by norm_num [A,B,C,F]) (by norm_num [A,B,C,F])
    (by norm_num [A])
theorem post4 {p:ℚ} (p0:129≤p) : difference 4 p<0 := by
  rw [reflected]
  exact after p0 (by norm_num [A,B,C,F]) (by norm_num [A,B]) (by norm_num [A])
theorem pre6 {p:ℚ} (lo:3≤p) (hi:p≤293) : 0<difference 6 p := by
  rw [reflected]
  exact between (by norm_num : (3:ℚ)<293) lo hi (by norm_num [A,B,C,F]) (by norm_num [A,B,C,F])
    (by norm_num [A])
theorem post6 {p:ℚ} (p0:295≤p) : difference 6 p<0 := by
  rw [reflected]
  exact after p0 (by norm_num [A,B,C,F]) (by norm_num [A,B]) (by norm_num [A])
theorem pre8 {p:ℚ} (lo:3≤p) (hi:p≤523) : 0<difference 8 p := by
  rw [reflected]
  exact between (by norm_num : (3:ℚ)<523) lo hi (by norm_num [A,B,C,F]) (by norm_num [A,B,C,F])
    (by norm_num [A])
theorem post8 {p:ℚ} (p0:525≤p) : difference 8 p<0 := by
  rw [reflected]
  exact after p0 (by norm_num [A,B,C,F]) (by norm_num [A,B]) (by norm_num [A])
theorem pre10 {p:ℚ} (lo:3≤p) (hi:p≤817) : 0<difference 10 p := by
  rw [reflected]
  exact between (by norm_num : (3:ℚ)<817) lo hi (by norm_num [A,B,C,F]) (by norm_num [A,B,C,F])
    (by norm_num [A])
theorem post10 {p:ℚ} (p0:819≤p) : difference 10 p<0 := by
  rw [reflected]
  exact after p0 (by norm_num [A,B,C,F]) (by norm_num [A,B]) (by norm_num [A])
theorem census {l b:ℕ} (spin:l≤5) :
    (bit l b→0<difference (2*(l:ℚ)) (2*(b:ℚ)+3)) ∧
    (¬bit l b→difference (2*(l:ℚ)) (2*(b:ℚ)+3)<0) := by
  have bpos:0≤(b:ℚ):=Nat.cast_nonneg _
  rcases l with _|_|_|_|_|_|l
  · norm_num [bit];exact scalar (by positivity)
  · rw [show (2:ℚ)*((1:ℕ):ℚ)=2 by norm_num]
    change ((1≤b ∧ b≤10)→0<difference 2 (2*(b:ℚ)+3)) ∧
      (¬(1≤b ∧ b≤10)→difference 2 (2*(b:ℚ)+3)<0)
    constructor
    · rintro ⟨lo,hi⟩;apply pre2 <;> exact_mod_cast (show _ by omega)
    · intro h;by_cases H:b=0
      · subst b;norm_num;exact two_base
      · apply post2;exact_mod_cast (show 25≤2*b+3 by omega)
  · rw [show (2:ℚ)*((2:ℕ):ℚ)=4 by norm_num]
    change (b≤62→0<difference 4 (2*(b:ℚ)+3)) ∧
      (¬b≤62→difference 4 (2*(b:ℚ)+3)<0)
    constructor
    · intro bound;apply pre4 (by linarith);exact_mod_cast (show 2*b+3≤127 by omega)
    · intro bound;apply post4;exact_mod_cast (show 129≤2*b+3 by omega)
  · rw [show (2:ℚ)*((3:ℕ):ℚ)=6 by norm_num]
    change (b≤145→0<difference 6 (2*(b:ℚ)+3)) ∧
      (¬b≤145→difference 6 (2*(b:ℚ)+3)<0)
    constructor
    · intro bound;apply pre6 (by linarith);exact_mod_cast (show 2*b+3≤293 by omega)
    · intro bound;apply post6;exact_mod_cast (show 295≤2*b+3 by omega)
  · rw [show (2:ℚ)*((4:ℕ):ℚ)=8 by norm_num]
    change (b≤260→0<difference 8 (2*(b:ℚ)+3)) ∧
      (¬b≤260→difference 8 (2*(b:ℚ)+3)<0)
    constructor
    · intro bound;apply pre8 (by linarith);exact_mod_cast (show 2*b+3≤523 by omega)
    · intro bound;apply post8;exact_mod_cast (show 525≤2*b+3 by omega)
  · rw [show (2:ℚ)*((5:ℕ):ℚ)=10 by norm_num]
    change (b≤407→0<difference 10 (2*(b:ℚ)+3)) ∧
      (¬b≤407→difference 10 (2*(b:ℚ)+3)<0)
    constructor
    · intro bound;apply pre10 (by linarith);exact_mod_cast (show 2*b+3≤817 by omega)
    · intro bound;apply post10;exact_mod_cast (show 819≤2*b+3 by omega)
  · omega
theorem positive_iff {l b:ℕ} (spin:l≤5) :
    2*(b:ℚ)+3 < transfer (2*(l:ℚ)) (2*(b:ℚ)+3) ↔ bit l b := by
  rw [sign_above (by positivity) (by positivity)]
  have ⟨Y,N⟩:=census (b:=b) spin
  exact ⟨fun h=>by by_contra F;exact (not_lt_of_ge (N F).le) h,Y⟩
theorem negative_iff {l b:ℕ} (spin:l≤5) :
    transfer (2*(l:ℚ)) (2*(b:ℚ)+3)<2*(b:ℚ)+3 ↔ ¬bit l b := by
  rw [sign_below (by positivity) (by positivity)]
  have ⟨Y,N⟩:=census (b:=b) spin
  exact ⟨fun h B=>(not_lt_of_ge (Y B).le) h,N⟩
#print axioms positive_iff
end AdS4CFT3.MellinOddKKFirstRadialWindows
