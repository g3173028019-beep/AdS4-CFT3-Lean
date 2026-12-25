import AdS4CFT3.M2QuinticTransform
/-! # Unbounded exact rational coefficient certificates for all tilted mirror moments -/
namespace AdS4CFT3.M2RationalJets
noncomputable section
open Real MeasureTheory Finset M2RankThreeFourier M2RankThreeMeasure M2RankThreeMoments M2RankThreeIntegral M2QuinticTransform
open scoped BigOperators
abbrev Triple:=ℚ×ℚ×ℚ
/-- Represent Aπ²+Bπ+C with three exact rationals, never an approximate evaluation. -/
def realize:Triple→ₗ[ℚ]ℝ where
  toFun p:=(p.1:ℝ)*π^2+(p.2.1:ℝ)*π+p.2.2
  map_add' x y:=by simp only [Prod.fst_add,Prod.snd_add,Rat.cast_add];ring
  map_smul' r x:=by simp [Algebra.smul_def];ring
def tilt (b:Bool):ℝ:=if b then a₃ else a₁
def sg (b:Bool):ℚ:=if b then -1 else 1
def turn:ℕ→ℚ→ℚ×ℚ
| 0=>fun s=>(1,s)
| n+1=>fun s=>(-(turn n s).2,(turn n s).1)
lemma cast_turn (n:ℕ) (s:ℚ):((turn n s).1:ℝ)=(spin n (s:ℝ)).1 ∧ ((turn n s).2:ℝ)=(spin n (s:ℝ)).2:=by
  induction n with
  | zero=>simp [turn,spin]
  | succ n ih=>simp [turn,spin,ih.1,ih.2]
def qc (b:Bool) (d i:ℕ):ℚ:=(d.choose i:ℚ)/2^(d-i)*(turn (d-i) (sg b)).1
lemma real_qc (b:Bool) (d i:ℕ):((qc b d i):ℝ)=(d.choose i:ℝ)/(2:ℝ)^(d-i)*(spin (d-i) ((sg b):ℝ)).1:=by
  unfold qc;push_cast;rw [(cast_turn _ _).1]
lemma diag_qc (b:Bool) (d:ℕ):qc b d d=1:=by simp [qc,turn]
lemma recurrence (b:Bool) (d:ℕ):∑i∈range (d+1),((qc b d i):ℝ)*lead (tilt b) i=
    π^2*quad d (tilt b)/π^(d+1):=by
  simp_rw [real_qc]
  cases b
  · simp only [tilt,sg,Bool.false_eq_true,if_false,Rat.cast_one]
    rw [←rec₁];apply sum_congr rfl;intro i _;ring
  · simp only [tilt,sg,if_true,Rat.cast_neg,Rat.cast_one]
    rw [←rec₃];apply sum_congr rfl;intro i _;ring
lemma tail (b:Bool) (k:ℕ):lead (tilt b) (k+3)=
    -∑i:Fin (k+3),((qc b (k+3) i.val):ℝ)*lead (tilt b) i.val:=by
  have h:=recurrence b (k+3)
  rw [sum_range_succ,diag_qc,Rat.cast_one,one_mul] at h
  change _+_=π^2*0/_ at h
  rw [mul_zero,zero_div] at h
  rw [Fin.sum_univ_eq_sum_range (fun i=>((qc b (k+3) i):ℝ)*lead (tilt b) i)];linarith
/-- The recurrence uses only rational arithmetic. Degree unbounded. -/
def jets (b:Bool):(d:ℕ)→Triple
| 0=>if b then (-5/8,0,0) else (3/8,0,0)
| 1=>if b then (5/16,-24/16,0) else (3/16,-8/16,0)
| 2=>if b then (-15/32,48/32,-32/32) else (9/32,-16/32,-32/32)
| k+3=> -∑i:Fin (k+3),qc b (k+3) i.val • jets b i.val
termination_by d=>d
decreasing_by exact i.isLt
theorem rational_jet (b:Bool) (d:ℕ):realize (jets b d)=lead (tilt b) d:=by
  induction d using Nat.strong_induction_on with
  | ind d ih=>
    match d with
    | 0=>cases b <;>rw [jets] <;>norm_num [tilt,realize,v1_0,v3_0] <;>ring
    | 1=>cases b <;>rw [jets] <;>norm_num [tilt,realize,v1_1,v3_1] <;>ring
    | 2=>cases b <;>rw [jets] <;>norm_num [tilt,realize,v1_2,v3_2] <;>ring
    | k+3=>
      rw [jets,map_neg,map_sum,tail];congr 1;apply sum_congr rfl;intro i _
      rw [map_smul,ih i i.isLt];simp [Algebra.smul_def]
def atomCode (x:Atom):Triple:=if x.k=1 then jets false x.d else if x.k= -1 then
    ((-1:ℚ)^x.d) • jets false x.d else if x.k=3 then -(jets true x.d) else
      -(((-1:ℚ)^x.d) • jets true x.d)
lemma atom_realizes (x:Atom):realize (atomCode x)=mval x:=by
  unfold atomCode mval
  split_ifs <;>simp only [map_smul,map_neg,rational_jet,tilt,Bool.false_eq_true,if_true,if_false] <;>simp [Algebra.smul_def]
def spectral:List Atom→Triple
| []=>0
| x::xs=>(x.c:ℚ) • atomCode x+spectral xs
lemma fits_net (l:List Atom):realize (spectral l)=net l:=by
  induction l with
  | nil=>simp [spectral,net]
  | cons x xs ih=>rw [spectral,net,map_add,map_smul,atom_realizes,ih];simp [Algebra.smul_def]
theorem rational_master {a b c:ℝ→ℝ} {l:List Atom} (ha:Integrable a) (hb:Integrable b) (hc:Integrable c)
    (hC:Continuous c) (he:∀x,c (-x)=c x) (hF:Integrable (F c))
    (hl:∀x∈l,admissible x) (hp:∀q,F a q*F b q*F c q=((amp^3*eval 3 l q:ℝ):ℂ)):
    Tri a b c=realize ((2:ℚ) • spectral l):=by
  rw [master ha hb hc hC he hF hl hp,map_smul,fits_net];simp [Algebra.smul_def]
#print axioms rational_jet
#print axioms rational_master
end
end AdS4CFT3.M2RationalJets

