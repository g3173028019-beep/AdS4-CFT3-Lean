import AdS4CFT3.MellinEvenKKPosition2244
/-! # Independent 2244/2266/2288 scalar radial and angular measurements

The p=6,8 [0040] entries (16,22 D̄ terms) are the position-space input
in ACR's ancillary sugra22ppPOS, in the same conventions as p=4.
Shifting each D̄ block gives *all* its higher-shell Taylor moments. Angular
quadrature is exact and the radial residue has the additional n! denominator.
These are raw projected moments, before subtracting conformal descendants. -/
namespace AdS4CFT3.MellinEvenKKPositionData
open Finset MellinEvenKKDbAngular MellinEvenKKPosition2244 MellinEvenKKMackQ MellinProjection
noncomputable section
def table :ℕ→List Term
  | 1=>List.ofFn T
  | 2=>[
    ⟨2,10,2,4,0,-512,0,-1/2⟩ /- D̄(1,5,-3,1) -/,
    ⟨2,10,2,3,0,-256,0,-1/2⟩ /- D̄(1,5,-2,2) -/,
    ⟨4,10,2,4,0,-256,0,-1/2⟩ /- D̄(2,5,-3,2) -/,
    ⟨4,10,2,3,0,-192,0,-1/2⟩ /- D̄(2,5,-2,3) -/,
    ⟨2,10,2,2,0,-96,0,-1/2⟩ /- D̄(1,5,-1,3) -/,
    ⟨6,10,2,4,0,-96,0,-1/2⟩ /- D̄(3,5,-3,3) -/,
    ⟨4,10,2,2,0,-80,0,-1/2⟩ /- D̄(2,5,-1,4) -/,
    ⟨6,10,2,3,0,-80,0,-1/2⟩ /- D̄(3,5,-2,4) -/,
    ⟨2,9,2,4,0,512,1,-1/2⟩ /- D̄(1,9/2,-3,1/2) -/,
    ⟨2,10,2,1,0,-80/3,0,-1/2⟩ /- D̄(1,5,0,4) -/,
    ⟨8,10,2,4,0,-80/3,0,-1/2⟩ /- D̄(4,5,-3,4) -/,
    ⟨10,2,2,4,4,-1120,0,-1/2⟩ /- D̄(5,1,-3,1) -/,
    ⟨14,2,2,4,4,-336,0,-1/2⟩ /- D̄(7,1,-3,3) -/,
    ⟨2,9,9,4,1/2,512,1,-4⟩ /- D̄(1,9/2,1/2,-3) -/,
    ⟨12,2,2,4,4,1120,0,-1/2⟩ /- D̄(6,1,-3,2) -/,
    ⟨16,2,2,4,4,80/3,0,-1/2⟩ /- D̄(8,1,-3,4) -/]
  | 3=>[
    ⟨2,11,2,5,0,-16384/15,1,-1/2⟩ /- D̄(1,11/2,-4,1/2) -/,
    ⟨2,12,2,1,0,112/9,0,-1/2⟩ /- D̄(1,6,0,5) -/,
    ⟨10,12,2,5,0,112/9,0,-1/2⟩ /- D̄(5,6,-4,5) -/,
    ⟨6,12,2,3,0,224/3,0,-1/2⟩ /- D̄(3,6,-2,5) -/,
    ⟨4,12,2,2,0,448/9,0,-1/2⟩ /- D̄(2,6,-1,5) -/,
    ⟨8,12,2,4,0,448/9,0,-1/2⟩ /- D̄(4,6,-3,5) -/,
    ⟨4,12,2,3,0,512/3,0,-1/2⟩ /- D̄(2,6,-2,4) -/,
    ⟨6,12,2,4,0,512/3,0,-1/2⟩ /- D̄(3,6,-3,4) -/,
    ⟨2,12,2,2,0,512/9,0,-1/2⟩ /- D̄(1,6,-1,4) -/,
    ⟨8,12,2,5,0,512/9,0,-1/2⟩ /- D̄(4,6,-4,4) -/,
    ⟨2,12,2,3,0,1024/5,0,-1/2⟩ /- D̄(1,6,-2,3) -/,
    ⟨6,12,2,5,0,1024/5,0,-1/2⟩ /- D̄(3,6,-4,3) -/,
    ⟨4,12,2,4,0,2048/5,0,-1/2⟩ /- D̄(2,6,-3,3) -/,
    ⟨2,12,2,4,0,8192/15,0,-1/2⟩ /- D̄(1,6,-3,2) -/,
    ⟨4,12,2,5,0,8192/15,0,-1/2⟩ /- D̄(2,6,-4,2) -/,
    ⟨2,12,2,5,0,16384/15,0,-1/2⟩ /- D̄(1,6,-4,1) -/,
    ⟨14,2,2,5,5,-3584,0,-1/2⟩ /- D̄(7,1,-4,2) -/,
    ⟨18,2,2,5,5,-256,0,-1/2⟩ /- D̄(9,1,-4,4) -/,
    ⟨12,2,2,5,5,2688,0,-1/2⟩ /- D̄(6,1,-4,1) -/,
    ⟨2,11,11,5,1/2,-16384/15,1,-5⟩ /- D̄(1,11/2,1/2,-4) -/,
    ⟨20,2,2,5,5,112/9,0,-1/2⟩ /- D̄(10,1,-4,5) -/,
    ⟨16,2,2,5,5,8064/5,0,-1/2⟩ /- D̄(8,1,-4,3) -/]
  | _=>[]
def lift (t:Term)(d:ℕ):Term:={t with a:=t.a+2*d,b:=t.b+2*d,s:=t.s+2*d,L:=t.L+d,c:=t.c*(-1)^d/d.factorial}
theorem shiftGood (t:Term)(h:Good t)(d:ℕ):Good (lift t d):=by
  obtain ⟨a,b,s,hu,l,k,c,v,e⟩:=h
  unfold Good lift;dsimp only
  have t':0≤(d:ℚ):=Nat.cast_nonneg _
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,c,?_,?_⟩
  · push_cast;linarith
  · push_cast;linarith
  · push_cast;linarith
  · unfold U at *;dsimp only;omega
theorem ok (b:ℕ)(t:Term)(ht:t∈table b):Good t:=by
  have g (n:ℕ)(h:(table n).all (fun z=>decide (Good z))=true)(h':t∈table n):Good t:=
    of_decide_eq_true ((List.all_eq_true.mp h) t h')
  match b with
  | 0=>simp [table] at ht
  | 1=>exact g 1 (by decide +kernel) ht
  | 2=>exact g 2 (by decide +kernel) ht
  | 3=>exact g 3 (by decide +kernel) ht
  | n+4=>simp [table] at ht
def coeff (b d j:ℕ):ℂ:=((table b).map (fun t=>taylor (lift t d) j)).sum
def coeffQ (b d j:ℕ):ℚ:=((table b).map (fun t=>taylorQ (lift t d) j)).sum
theorem computes (b d j:ℕ):coeff b d j=(coeffQ b d j:ℂ):=by
  unfold coeff coeffQ
  rw [Rat.cast_list_sum,List.map_map]
  congr 1;apply List.map_congr_left;intro t ht
  simp only [Function.comp_apply,taylor,taylorQ,Rat.cast_sum,Rat.cast_mul]
  apply sum_congr rfl;intro z hz;rw [(angular _ (shiftGood _ (ok b t ht) d) _).2]
def A (b d j:ℕ):ℂ:=∑r∈range (j+1),(anti (b+d+2+j) (j-r):ℂ)*(-1)^r*coeff b d r
def A' (b d j:ℕ):ℚ:=∑r∈range (j+1),anti (b+d+2+j) (j-r)*(-1)^r*coeffQ b d r
theorem actual (b d j:ℕ):A b d j=(A' b d j:ℂ):=by simp only [A,A',Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,computes]
#print axioms actual
end
end AdS4CFT3.MellinEvenKKPositionData
