import AdS4CFT3.M2RankThreeMomentField
/-! # Executable rational arithmetic for the exact protected three-color moment -/
namespace AdS4CFT3.M2ExecutableMoment
open M2GapFourierAll M2RankThreeIntegral M2RationalJets M2ThreeGapMoments
abbrev Dense:=List ℚ
abbrev Pair:=Dense×Dense
/-- Low degree first. Intentionally keep zero padding: it never affects a spectral integral. -/
noncomputable def pol:Dense→RP | []=>0 | r::p=>Polynomial.C r+Polynomial.X*pol p
def add:Dense→Dense→Dense
| [],b=>b
| a,[]=>a
| a::p,b::q=>(a+b)::add p q
def scale (a:ℚ) (p:Dense):Dense:=p.map (a*·)
def sub (a b:Dense):Dense:=add a (scale (-1) b)
def mul:Dense→Dense→Dense
| [],_=>[]
| a::p,q=>add (scale a q) (0::mul p q)
lemma add_ok (a b:Dense):pol (add a b)=pol a+pol b:=by
  induction a generalizing b with | nil=>simp [add,pol] | cons x a ih=>cases b <;>simp [add,pol,ih] <;>ring
lemma scale_ok (s:ℚ) (a:Dense):pol (scale s a)=Polynomial.C s*pol a:=by
  induction a with | nil=>simp [scale,pol] | cons x a ih=>change pol ((s*x)::scale s a)=_;simp [pol,ih];ring
lemma sub_ok (a b:Dense):pol (sub a b)=pol a-pol b:=by rw [sub,add_ok,scale_ok];simp;ring
lemma mul_ok (a b:Dense):pol (mul a b)=pol a*pol b:=by
  induction a with | nil=>simp [mul,pol] | cons x a ih=>rw [mul,add_ok,scale_ok];simp [pol,ih];ring
def pairMul (a b:Pair):Pair:=(sub (mul a.1 b.1) (mul a.2 b.2),add (mul a.1 b.2) (mul a.2 b.1))
noncomputable def asCP (p:Pair):CP:=(pol p.1,pol p.2)
lemma pair_ok (a b:Pair):asCP (pairMul a b)=cpMul (asCP a) (asCP b):=by simp [asCP,pairMul,cpMul,sub_ok,add_ok,mul_ok]
def step (m:ℕ):Pair:=
  let d:ℚ:=(m:ℚ)*(m+1)
  ([((m:ℚ)^2-1/4)/d,0,1/d],[0,-1/d])
lemma step_ok (m:ℕ):asCP (step m)=stair m:=by
  simp [asCP,step,pol,stair,div_eq_mul_inv];constructor <;>ring
def legs:ℕ→Pair
| 0=>([1],[])
| 1=>([1/2],[0,1])
| n+2=>pairMul (step (n+1)) (legs n)
lemma legs_ok (i:ℕ):asCP (legs i)=ladderP i:=by
  induction i using Nat.twoStepInduction with
  | zero=>simp [legs,asCP,pol,ladderP]
  | one=>simp [legs,asCP,pol,ladderP,vPair]
  | more n ih _=>rw [legs,pair_ok,step_ok,ih,ladderP]
def cpol (n:ℕ):Dense:=(legs n).1
def spol (n:ℕ):Dense:=scale (-((-1:ℚ)^n)) (legs n).2
lemma cpol_ok (n:ℕ):pol (cpol n)=ccP n:=congrArg Prod.fst (legs_ok n)
lemma spol_ok (n:ℕ):pol (spol n)=ssP n:=by
  rw [spol,scale_ok,show pol (legs n).2=(ladderP n).2 from congrArg Prod.snd (legs_ok n)]
  simp [ssP]
def pos (n:ℕ):Dense:=add (sub (cpol n) (cpol (n+1))) (sub (spol n) (spol (n+1)))
def neg (n:ℕ):Dense:=sub (sub (cpol n) (cpol (n+1))) (sub (spol n) (spol (n+1)))
lemma half_twice:(Polynomial.C (1/2:ℚ):RP)*Polynomial.C 2=1:=by rw [←map_mul];norm_num
lemma pos_ok (n:ℕ):pol (pos n)=plus n:=by
  rw [pos,add_ok,sub_ok,sub_ok,cpol_ok,cpol_ok,spol_ok,spol_ok];simp only [plus,legP];rw [←mul_add,←mul_assoc,half_twice,one_mul]
lemma neg_ok (n:ℕ):pol (neg n)=minus n:=by
  rw [neg,sub_ok,sub_ok,sub_ok,cpol_ok,cpol_ok,spol_ok,spol_ok];simp only [minus,legP];rw [←mul_sub,←mul_assoc,half_twice,one_mul]
def times3 (p q r:Dense):Dense:=mul (mul p q) r
lemma three_ok (p q r:Dense):pol (times3 p q r)=pol p*pol q*pol r:=by rw [times3,mul_ok,mul_ok]
def emit (k:ℤ):ℕ→Dense→List Atom
| _,[]=>[]
| n,c::cs=>⟨k,n,c⟩::emit k (n+1) cs
lemma emit_safe {k:ℤ} {n:ℕ} {p:Dense} {x:Atom} (hx:x∈emit k n p):x.k=k:=by
  induction p generalizing n with
  | nil=>simp [emit] at hx
  | cons a p ih=>rcases List.mem_cons.mp hx with rfl|h;exact rfl;exact ih h
open M2RankThreeFourier M2RankThreeMeasure M2RankThreeMixed M2QuinticTransform
lemma emit_eval (m:ℕ) (k:ℤ) (p:Dense) (n:ℕ) (q:ℝ):eval m (emit k n p) q=
    (Dd q)⁻¹^m*E q^k*q^n*pe q (pol p):=by
  induction p generalizing n with
  | nil=>simp [emit,pol,eval]
  | cons a p ih=>simp only [emit,eval,monZ,ih,pol,map_add,map_mul,pc,px,pow_succ];ring
def lower (i j k:ℕ):Dense:=times3 (neg i) (neg j) (neg k)
def middleL (i j k:ℕ):Dense:=add (add (times3 (pos i) (neg j) (neg k)) (times3 (neg i) (pos j) (neg k))) (times3 (neg i) (neg j) (pos k))
def middleR (i j k:ℕ):Dense:=add (add (times3 (pos i) (pos j) (neg k)) (times3 (pos i) (neg j) (pos k))) (times3 (neg i) (pos j) (pos k))
def upper (i j k:ℕ):Dense:=times3 (pos i) (pos j) (pos k)
def instructions (i j k:ℕ):List Atom:=
    emit (-3) 0 (lower i j k)++emit (-1) 0 (middleL i j k)++emit 1 0 (middleR i j k)++emit 3 0 (upper i j k)
lemma safe (i j k:ℕ):∀x∈instructions i j k,admissible x:=by
  intro x hx;unfold instructions at hx;simp only [List.mem_append] at hx
  rcases hx with ((h|h)|h)|h <;>unfold admissible <;>rw [emit_safe h] <;>decide
lemma exact_instructions (i j k:ℕ) (q:ℝ):eval 3 (instructions i j k) q=eval 3 (packed i j k) q:=by
  simp only [instructions,packed,eval_join,emit_eval,evaluation,pow_zero,mul_one,low,oneUp,twoUp,high,lower,middleL,middleR,upper,add_ok,three_ok,pos_ok,neg_ok]
def run (i j k:ℕ):Triple:=(2:ℚ) • spectral (instructions i j k)
theorem exact_run (i j k:ℕ):Tri (leg i) (leg j) (leg k)=realize (run i j k):=by
  apply rational_master (lint i) (lint j) (lint k) (lcont k) (leven k) (leg_integrable k) (safe i j k)
  intro q;simp only [M2GapFourierAll.transform,←Complex.ofReal_mul];apply congrArg Complex.ofReal
  rw [exact_instructions,product_program];unfold rr amp;ring
#print axioms exact_run
end AdS4CFT3.M2ExecutableMoment

