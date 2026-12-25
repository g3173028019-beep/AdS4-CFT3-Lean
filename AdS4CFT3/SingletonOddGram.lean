import AdS4CFT3.SingletonOrbifold
/-! The actual vacuum-to-one-quantum transition amplitudes of all 24
geometric odd basis elements. Their real Gram matrix is diagonal,
including the relative imaginary quarter-turn that is not visible by
counting individually vanishing basis elements. -/
noncomputable section
namespace AdS4CFT3.SingletonOddGram
open SuperchargeBasis FlavorCartans BPSSquares Orthosymplectic GravitinoClifford
open SingletonKets SingletonBosons SingletonFermions SingletonQuadratures
open SingletonRealization SingletonGeometric OscillatorAction
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def xrow (b:Bool) : Fiber:=if b then 1 else 0
def yrow (b:Bool) : Fiber:=if b then 2 else 3
def sign2 (b s r:Bool) : ℤ:=signZ b*signZ s*signZ r
def pickZ (a:A) : Matrix (Fin 2) Axis ℤ:=fun r j=>if j=(a,bit r) then 1 else 0
def prototypeZ (i:Idx) : Matrix Fiber Axis ℤ:=localZ i.2*pickZ i.1
private theorem cast_mul {I J K : Type*} [Fintype J] (X : Matrix I J ℤ) (Y : Matrix J K ℤ) :
    asR (X*Y)=asR X*asR Y := by ext i j;simp [asR,Matrix.mul_apply]
private theorem cast_pick (a:A) : asR (pickZ a)=pick a := by ext i j;simp [asR,pickZ,pick]
private theorem cast_single {I J:Type*} [DecidableEq I] [DecidableEq J] (i:I) (j:J) (c:ℤ) :
    asR (Matrix.single i j c)=Matrix.single i j (c:ℝ) := by ext u v;simp [asR,Matrix.single_apply]
private theorem cast_add {I J:Type*} (X Y:Matrix I J ℤ) : asR (X+Y)=asR X+asR Y := by ext i j;simp [asR]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem shape : ∀ a:A,∀ b s r:Bool,prototypeZ (a,b,s,r)=Matrix.single (xrow b) (a,r) 1+
    Matrix.single (yrow b) (a,!r) (sign2 b s r) := by decide

theorem transport (k:ℕ) (i:Idx) : eo k (member k i)=asR (prototypeZ i) := by
  change (asR (localZ i.2)*basis k i.1)*(B k).transpose=_
  rw [←pick_B,Matrix.mul_assoc,Matrix.mul_assoc,BBt,Matrix.mul_one,prototypeZ,cast_mul,cast_pick]

def excited (b:Bool) (s:S) : L S:=if b then (0,1,s) else (1,0,s)
def vacuum (s:S):E S:=ket (0,0,s)

theorem ux (b:Bool) (s:S) : u (xrow b) (vacuum s)=h • ket (excited b s) := by
  cases b <;> simp [xrow,u,X,vacuum,create,annihilate,coeff,occ,move,amp,excited]

theorem uy (b:Bool) (s:S) : u (yrow b) (vacuum s)=(-((signZ b:ℤ):ℂ)*Complex.I*h) • ket (excited b s) := by
  cases b <;> simp [yrow,u,P,vacuum,create,annihilate,coeff,occ,move,amp,excited,signZ,neg_smul]

def tip (i:Idx) (s:S) : L S:=excited i.2.1 (flip (i.1,false) s)
def coeffR (a:A) (t:Bool) (s:S) : ℤ:=edge (a,false) s+signZ t*edge (a,true) s
def coeffI (a:A) (t:Bool) (s:S) : ℤ:=edge (a,true) s+signZ t*edge (a,false) s
def parts (i:Idx) (s:S) : ℤ×ℤ:=if i.2.2.2 then (0,coeffI i.1 i.2.2.1 s) else (coeffR i.1 i.2.2.1 s,0)
def value (i:Idx) (s:S):ℂ:=((parts i s).1+(parts i s).2*Complex.I)/2

private theorem flip_same (a:A) (r:Bool) (s:S) : flip (a,r) s=flip (a,false) s := rfl

theorem cell_x (a:A) (r b:Bool) (s:S) :
    cell model (xrow b) (a,r) (vacuum s)=(z (a,r) s/2) • ket (excited b (flip (a,false) s)) := by
  change h • u (xrow b) (ferm (a,r) (ket (0,0,s)))=_
  rw [ket_action,map_smul,←vacuum,ux,smul_smul,smul_smul,flip_same]
  congr 1;calc
    _=(h*h)*z (a,r) s:=by ring
    _=_:=by rw [h2];ring

theorem cell_y (a:A) (r b:Bool) (s:S) :
    cell model (yrow b) (a,r) (vacuum s)=(-((signZ b:ℤ):ℂ)*Complex.I*z (a,r) s/2) • ket (excited b (flip (a,false) s)) := by
  change h • u (yrow b) (ferm (a,r) (ket (0,0,s)))=_
  rw [ket_action,map_smul,←vacuum,uy,smul_smul,smul_smul,flip_same]
  congr 1;calc
   _=(h*h)*(-((signZ b:ℤ):ℂ)*Complex.I*z (a,r) s):=by ring
   _=_:=by rw [h2];ring

theorem transition (a:A) (b t r:Bool) (s:S) :
    odd model (asR (prototypeZ (a,b,t,r))) (vacuum s)=value (a,b,t,r) s • ket (tip (a,b,t,r) s) := by
  rw [shape,cast_add,cast_single,cast_single,map_add,LinearMap.add_apply]
  change weighted (cell model) (Matrix.single _ _ ((1:ℤ):ℝ)) _+
    weighted (cell model) (Matrix.single _ _ ((sign2 b t r:ℤ):ℝ)) _=_
  rw [weighted_single,weighted_single]
  simp only [Int.cast_one,one_smul,LinearMap.smul_apply,cell_x,cell_y,←Complex.coe_smul,smul_smul,←add_smul]
  change _ • ket (excited b (flip (a,false) s))=_ • ket (excited b (flip (a,false) s))
  congr 1;cases r <;> cases b <;> cases t <;> simp [value,parts,coeffR,coeffI,z,ax,HopfClifford.phase,sign2,signZ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem tip_ne_vac (i:Idx) (s t:S) : tip i s≠(0,0,t) := by
  rcases i with ⟨a,b,d,r⟩;cases b <;> simp [tip,excited]

theorem overlap (i:Idx) (s:S) :
    pair (vacuum s) (odd model (asR (prototypeZ i)) (vacuum s))=0 := by
  rcases i with ⟨a,b,d,r⟩
  rw [transition,pair_smul_right];simp [vacuum,Ne.symm (tip_ne_vac (a,b,d,r) s s)]

private theorem value_re (i:Idx) (s:S) : (value i s).re=((parts i s).1:ℝ)/2 := by
  norm_num [value,Complex.div_re,Complex.mul_re,Complex.normSq_apply]
private theorem value_im (i:Idx) (s:S) : (value i s).im=((parts i s).2:ℝ)/2 := by
  norm_num [value,Complex.div_im,Complex.mul_im,Complex.normSq_apply]

private theorem equal_tip (a c:A) (b d:Bool) (s:S) :
    excited b (flip (a,false) s)=excited d (flip (c,false) s) → a=c ∧ b=d := by
  have h : ∀ (a c:A) (s:S),flip (a,false) s=flip (c,false) s→a=c:=by decide
  cases b <;> cases d <;> simp [excited] <;> apply h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem integral_ortho : ∀ (a:A) (t r u v:Bool) (s:S), (t,r)≠(u,v) →
    (parts (a,false,t,r) s).1*(parts (a,false,u,v) s).1+
    (parts (a,false,t,r) s).2*(parts (a,false,u,v) s).2=0 := by decide

/-- Distinct charge images are orthogonal over **ℝ**. The two
quarter-turns may be purely imaginary multiples over ℂ. -/
theorem orthogonal (i j:Idx) (ne:i≠j) (s:S) :
    (pair (odd model (asR (prototypeZ i)) (vacuum s)) (odd model (asR (prototypeZ j)) (vacuum s))).re=0 := by
  rcases i with ⟨a,b,t,r⟩;rcases j with ⟨c,d,u,v⟩
  rw [transition,transition,pair_smul_left,pair_smul_right,pair_ket]
  by_cases eq:tip (a,b,t,r) s=tip (c,d,u,v) s
  · obtain ⟨rfl,rfl⟩:=equal_tip _ _ _ _ _ eq
    have nr:(t,r)≠(u,v):=by rintro hh;apply ne;rw [Prod.mk.injEq] at hh;obtain ⟨rfl,rfl⟩:=hh;rfl
    have h:((parts (a,b,t,r) s).1:ℝ)*((parts (a,b,u,v) s).1:ℝ)+
        ((parts (a,b,t,r) s).2:ℝ)*((parts (a,b,u,v) s).2:ℝ)=0:=by exact_mod_cast integral_ortho a t r u v s nr
    rw [if_pos eq,mul_one,Complex.mul_re,Complex.conj_re,Complex.conj_im,value_re,value_re,value_im,value_im]
    linarith
  · simp [eq]

end AdS4CFT3.SingletonOddGram
#print axioms AdS4CFT3.SingletonOddGram.orthogonal
