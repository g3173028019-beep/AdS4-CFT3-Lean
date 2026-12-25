import AdS4CFT3.MellinOddKKFourthTriangle
/-!
# Strict positivity of the spin-by-radial two-coordinate CFT minors

For all regular p>1, the normalized Einstein primary entries increase
strictly in spin *relative* to any earlier radial row. This statement,
unlike positivity of the individual entries, survives independent
positive rescalings of the rows and columns. The six elementary
certificates cover all possible adjacent squares through q+l=4.
A finite-ratio transport proof gives every non-adjacent rectangle
without evaluating extra charges or postulating higher-level OPE data.
-/
namespace AdS4CFT3.MellinOddKKOrderedPrimaries
open MellinOddKKFourthTriangle (table spin8 spin6 spin4 spin2 scalar)
open MellinOddKKTriangularReplay (proposed)
set_option maxHeartbeats 3000000

def excess:ℕ→ℕ→ℚ→ℚ
  | 0,0,p=>4*(p^3+54*p^2+410*p+798)/(7*p*(p+5)*(2*p+11)*(3*p+10))
  | 0,1,p=>4*(p^3+178*p^2+2174*p+6710)/(11*(p+4)*(p+9)*(2*p+15)*(7*p+38))
  | 0,2,p=>4*(p^3+366*p^2+6018*p+24990)/(15*(p+8)*(p+13)*(2*p+19)*(11*p+82))
  | 1,0,p=>4*(20*p^8+1676*p^7+44921*p^6+601278*p^5+4641770*p^4+21665994*p^3+60428324*p^2+92680872*p+60067440)/((p+2)*(p+7)*(2*p+7)*(2*p+13)*(2*p+15)*(3*p+14)*(7*p+38)*(5*p^2+40*p+72))
  | 1,1,p=>4*(52*p^8+11244*p^7+469657*p^6+9049130*p^5+97775686*p^4+629777330*p^3+2400391644*p^2+4985431208*p+4327214736)/(13*(p+6)*(p+11)*(2*p+11)*(2*p+17)*(2*p+19)*(11*p+82)*(7*p^3+118*p^2+624*p+992))
  | 2,0,p=>4*(1540*p^11+173404*p^10+7415541*p^9+172905564*p^8+2522882202*p^7+24567518666*p^6+164284482908*p^5+757923768560*p^4+2370212902960*p^3+4791288452448*p^2+5637584515968*p+2925696651264)/(33*(p+4)*(p+9)*(2*p+9)*(2*p+17)*(2*p+19)*(7*p^3+118*p^2+624*p+992)*(35*p^4+770*p^3+6132*p^2+20680*p+24352))
  | _,_,_=>0

theorem positive {p:ℚ} (hp:1<p) {q l:ℕ} (r:q+l≤4):0<table p q l := by
  have xp:0<p:=zero_lt_one.trans hp
  have w:0<p-1:=sub_pos.mpr hp
  rcases q with _|_|_|_|_|q <;> rcases l with _|_|_|_|_|l
  all_goals try omega
  all_goals simp only [table,proposed,spin8,spin6,spin4,spin2,scalar,MellinOddKKThirdEdgeShape.thirdPrimary]
  all_goals positivity

theorem positive_excess {p:ℚ} (hp:1<p) {q l:ℕ} (r:q+l≤2):0<excess q l p := by
  have xp:0<p:=zero_lt_one.trans hp
  rcases q with _|_|_|q <;> rcases l with _|_|_|l
  all_goals try omega
  all_goals simp only [excess];positivity

theorem adjacent_identity {p:ℚ} (hp:1<p) {q l:ℕ} (r:q+l≤2):
    table p (q+1) (l+1)*table p q l=(1+excess q l p)*(table p (q+1) l*table p q (l+1)) := by
  have xp:0<p:=zero_lt_one.trans hp
  rcases q with _|_|_|q <;> rcases l with _|_|_|l
  all_goals try omega
  all_goals norm_num [table,proposed,spin8,spin6,spin4,spin2,scalar,MellinOddKKThirdEdgeShape.thirdPrimary,excess]
  all_goals field_simp (disch:=positivity) <;> ring

theorem adjacent {p:ℚ} (hp:1<p) {q l:ℕ} (r:q+l≤2):
    table p (q+1) l*table p q (l+1)<table p (q+1) (l+1)*table p q l := by
  rw [adjacent_identity hp r]
  apply lt_mul_of_one_lt_left (mul_pos (positive hp (by omega)) (positive hp (by omega)))
  linarith only [positive_excess hp r]

def increment (p:ℚ) (q l:ℕ):ℚ:=table p (q+1) l/table p q l

theorem next_column {p:ℚ} (hp:1<p) {q l:ℕ} (r:q+l≤2):
    increment p q l < increment p q (l+1) :=
  (div_lt_div_iff₀ (positive hp (by omega)) (positive hp (by omega))).2 (adjacent hp r)

theorem columns {p:ℚ} (hp:1<p) {q i j:ℕ} (strict:i<j) (r:q+1+j≤4):
    increment p q i < increment p q j := by
  induction j with
  | zero=>omega
  | succ j ih=>
    by_cases eq:i=j
    · subst i;exact next_column hp (by omega)
    · exact (ih (by omega) (by omega)).trans (next_column hp (by omega))

theorem separated_step {p:ℚ} (hp:1<p) {q i j:ℕ} (strict:i<j) (r:q+1+j≤4):
    table p q j/table p q i<table p (q+1) j/table p (q+1) i := by
  have s:=(div_lt_div_iff₀ (positive hp (by omega)) (positive hp (by omega))).1 (columns hp strict r)
  exact (div_lt_div_iff₀ (positive hp (by omega)) (positive hp (by omega))).2 (by linarith only [s])

/-- Every spin/radial 2×2 minor of this finite physical triangle is
strictly positive; contiguity of the four chosen levels is unnecessary. -/
theorem every_rectangle {p:ℚ} (hp:1<p) {a b i j:ℕ} (ab:a<b) (ij:i<j) (r:b+j≤4):
    table p a j*table p b i<table p b j*table p a i := by
  apply (div_lt_div_iff₀ (positive hp (by omega)) (positive hp (by omega))).1
  induction b with
  | zero=>omega
  | succ b ih=>
    by_cases eq:a=b
    · subst a;exact separated_step hp ij (by omega)
    · exact (ih (by omega) (by omega)).trans (separated_step hp ij (by omega))

#print axioms every_rectangle
end AdS4CFT3.MellinOddKKOrderedPrimaries
