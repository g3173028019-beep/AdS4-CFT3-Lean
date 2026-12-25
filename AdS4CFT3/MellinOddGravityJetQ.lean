import AdS4CFT3.MellinOddGravityJetBarnes
/-! # Executable rational core of every odd Einstein Mellin angular coefficient

The finite recursion's base Gamma arguments are positive integers. All
half-integers in the polynomial shifts are rational. The only remaining
transcendental factors are the explicit common external prefactors. -/
namespace AdS4CFT3.MellinOddGravityJetQ
open Real MellinOddGravityTower MellinOddGravityJetBarnes MellinOddGravityJetSum
open MellinEvenKKR4Sum (f)
open MellinOddKKSource (rising)
noncomputable section
def aQ (b:ℕ):ℚ:=b+7/2
def YN (b r n:ℕ):ℕ:=2*b+7+2*r+n
def R :ℕ→ℚ→ℚ
  | 0,_=>1
  | k+1,c=>(c+k)*R k c
def LQ (c:ℚ):ℕ→List ℚ
  | 0=>[]
  | n+1=>(c+n)::LQ c n
def SQ (x y:ℕ):List ℚ→ℚ
  | []=>f (x-1)/f (y-2)/((y:ℚ)-x-1)
  | c::l=>SQ (x+1) y l+(c-x)*SQ x y l
def ZQ (b y:ℕ):ℕ→ℕ→List ℚ→ℚ
  | 0,i,l=>SQ (b+3+i) y l
  | r+1,i,l=>ZQ b y r i ((aQ b+r+i)::(aQ b+r+i)::l)-ZQ b y r (i+1) (((i:ℚ)+1)::l)
def rZ (t:Bool)(b r n:ℕ):ℚ:=ZQ b (YN b r n) r 0 (if t then LQ (aQ b+r) n else [])
def Q (b r n:ℕ):ℚ:=let A:=aQ b;
    f (2*b+6)/(4*f (b+2))*
    (R (r+n) A*R r A*rZ true b r n+(R (r+n) A)^2*rZ false b r n)/(f r*R r A*f n)
theorem castA (b:ℕ):(aQ b:ℝ)=a b:=by unfold aQ a B;push_cast;ring
theorem castY (b r n:ℕ):((YN b r n:ℕ):ℝ)=Y b r n:=by unfold YN Y aR a B;push_cast;ring
theorem castR (c:ℚ)(n:ℕ):(R n c:ℝ)=rising n c:=by
  induction n with
  | zero=>simp [R,rising]
  | succ n ih=>rw [R,rising];push_cast;rw [ih]
theorem castL (c:ℚ)(n:ℕ):(LQ c n).map ((↑):ℚ→ℝ)=L c n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [LQ,L,List.map_cons,ih];push_cast;rfl
theorem gnat (n:ℕ)(hn:0<n):Gamma (n:ℝ)=(f (n-1):ℝ):=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  rw [Nat.cast_succ,Gamma_nat_eq_factorial];rfl
theorem castS (x y:ℕ)(hx:0<x)(hy:2≤y)(l:List ℚ):
    (SQ x y l:ℝ)=S x y (l.map ((↑):ℚ→ℝ)):=by
  induction l generalizing x with
  | nil=>
    simp only [SQ,S,List.map_nil];push_cast
    rw [gnat x hx,show (y:ℝ)-1=((y-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega:1≤y)];norm_num,
      gnat (y-1) (by omega),show y-1-1=y-2 by omega]
  | cons c l ih=>
    rw [SQ,List.map_cons,S];push_cast
    rw [←Nat.cast_succ,←ih (x+1) (by omega),←ih x hx]
theorem castZ (b y r i:ℕ)(hy:2≤y)(l:List ℚ):
    (ZQ b y r i l:ℝ)=Z b y r i (l.map ((↑):ℚ→ℝ)):=by
  induction r generalizing i l with
  | zero=>rw [ZQ,Z,castS _ _ (by omega) hy];unfold B;push_cast;rfl
  | succ r ih=>rw [ZQ,Z];push_cast;rw [ih,ih];simp only [List.map_cons];push_cast;rw [castA]
theorem castRZ (t:Bool)(b r n:ℕ):(rZ t b r n:ℝ)=Z b (Y b r n) r 0 (list t b r n):=by
  unfold rZ;rw [castZ _ _ _ _ (by unfold YN;omega),castY];cases t
  · rfl
  · simp only [list,ite_true,castL];push_cast;rw [castA];rfl
#print axioms castRZ
end
end AdS4CFT3.MellinOddGravityJetQ
