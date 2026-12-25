import AdS4CFT3.MellinOddGravityJetSum
/-! # Exact all-shell, all-angle Barnes resolvents for 22pp Einstein exchange

Either placement of an arbitrary angular Taylor index n is kept:
in the direct term a negative-frequency Gamma is shifted, while in the
reflected term an unshifted positive-frequency Gamma different from the
resolvent leg moves.  Both actual Barnes contours and both infinite sums
converge; the answer is a finite Gamma recursion at every b,r,n. -/
namespace AdS4CFT3.MellinOddGravityJetBarnes
open Real Filter Finset MeasureTheory MellinOddGravityTower MellinOddGravityJetSum
open MellinOddGravityResolvent MellinOddGravityBarnes MellinOddKKThreshold
open MellinOddKKSource (rising)
open scoped Topology
noncomputable section
def aR (b r:ℕ):ℝ:=a b+r
def A0 (b r:ℕ):ℝ:=aR b r/2
def Y (b r n:ℕ):ℝ:=2*aR b r+n
def L (c:ℝ):ℕ→List ℝ
  | 0=>[]
  | n+1=>(c+n)::L c n
theorem len (c:ℝ)(n:ℕ):(L c n).length=n:=by induction n with
 | zero=>rfl
 | succ n h=>simp [L,h]
theorem linL (j n:ℕ)(c:ℝ):lin j (L c n)=rising n (c+j):=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [L,lin,rising,ih];ring
def list (t:Bool)(b r n:ℕ):List ℝ:=if t then L (aR b r) n else []
def const (t:Bool)(b r n:ℕ):ℝ:=Gamma (aR b r+n)*(if t then Gamma (aR b r) else Gamma (aR b r+n))
def beta (t:Bool)(b r n:ℕ):ℝ:=if t then A0 b r else A0 b r+n
def chi (t:Bool)(b r n:ℕ):ℝ:=if t then A0 b r+n else A0 b r
def X (b r m:ℕ):ℝ:=x b m+r
def F' (t:Bool)(b r n j m:ℕ):ℝ:=w b m*coef (A0 b r) (beta t b r n) (chi t b r n) (A0 b r) (X b r m) j
def V (t:Bool)(b r n j:ℕ):ℝ:=BarnesFirst.val (A0 b r+j) (beta t b r n) (chi t b r n) (A0 b r)
theorem ap (b r:ℕ):0<A0 b r:=by unfold A0 aR a B;positivity
theorem bp (t:Bool)(b r n:ℕ):0<beta t b r n:=by have :=ap b r;cases t <;>simp [beta] <;>positivity
theorem cp (t:Bool)(b r n:ℕ):0<chi t b r n:=by have :=ap b r;cases t <;>simp [chi] <;>positivity
theorem gap (b r m:ℕ):A0 b r+1≤X b r m:=by
  have t:=MellinOddGravityTower.dist b m;unfold A at t;unfold A0 aR X;linarith [Nat.cast_nonneg (α:=ℝ) r]
theorem Fpos (t:Bool)(b r n j m:ℕ):0≤F' t b r n j m:=
  mul_nonneg (wn b m) (pos (ap b r) (bp ..) (cp ..) (ap b r) (gap b r m) j).le
theorem Fval (t:Bool)(b r n j m:ℕ):F' t b r n j m=V t b r n j*I b r j m:=by
  have xx:0<x b m:=by unfold x B;positivity
  have xxr:0<X b r m:=by unfold X;positivity
  have sr:=positive_shift xx r;have sj:=positive_shift xxr (j+1)
  rw [show X b r m+(j+1:ℕ)=((m+(b+r+j+3):ℕ):ℝ)+1 by unfold X x B;push_cast;ring,
    Gamma_nat_eq_factorial] at sj
  change Gamma (X b r m)=_ at sr
  have fac (i:ℕ):(MellinEvenKKR4Sum.f i:ℝ)=(i.factorial:ℝ):=by rfl
  unfold F' V I w coef MellinOddGravityGauss.a
  push_cast;rw [fac (m+(b+r+j+3)),sj,sr,show (m:ℝ)+B b=x b m by unfold x;ring]
  have rm:=rp xx r
  field_simp [rm.ne',(Gamma_pos_of_pos xx).ne',(rp xxr (j+1)).ne'] <;>ring
theorem VN (t:Bool)(b r n j:ℕ):V t b r n j=
    const t b r n*lin j (list t b r n)*Gamma (aR b r+j)^2/Gamma (Y b r n+j):=by
  have u:0<aR b r+j:=by unfold aR a B;positivity
  cases t <;>simp only [V,BarnesFirst.val,beta,chi,const,list,if_true,if_false,Bool.false_eq_true,ite_false,ite_true,lin,linL,Y,A0]
  · convert_to Gamma (aR b r+j)*Gamma (aR b r+n)*Gamma (aR b r+j)*Gamma (aR b r+n)/
      Gamma (2*aR b r+n+j)=_ using 1 <;>try ring_nf
    <;>ring_nf
  · rw [show aR b r/2+j+(aR b r/2+n)=aR b r+j+n by ring,positive_shift u n]
    ring_nf
theorem colsum (t:Bool)(b r n j:ℕ):HasSum (F' t b r n j)
    (const t b r n*(lin j (list t b r n)*H b r j/Gamma (Y b r n+j))):=by
  have q:=((col b r j).mul_left (V t b r n j)).congr_fun (fun m=>Fval t b r n j m)
  convert q using 1
  rw [VN,←scaled];unfold aR;ring
def value (t:Bool)(b r n:ℕ):ℝ:=const t b r n*Z b (Y b r n) r 0 (list t b r n)
def measured' (t:Bool)(b r n m:ℕ):ℂ:=(w b m:ℂ)*
    BarnesFirst.B (U (A0 b r) (beta t b r n) (chi t b r n) (A0 b r) (X b r m) 0)
theorem all (t:Bool)(b r n:ℕ):HasSum (measured' t b r n) (value t b r n:ℂ):=by
  have g:B b+((0:ℕ):ℝ)+2*r+(list t b r n).length+2≤Y b r n:=by
    cases t <;>simp [list,len,Y,aR,a,B] <;>linarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) n]
  have out:HasSum (fun j=>const t b r n*(lin j (list t b r n)*H b r j/Gamma (Y b r n+j)))
      (value t b r n):=by simpa [value] using (outerSum b (Y b r n) r 0 (list t b r n) g).mul_left (const t b r n)
  have cc (j:ℕ):((∑'m,F' t b r n j m))=const t b r n*(lin j (list t b r n)*H b r j/Gamma (Y b r n+j)) :=(colsum ..).tsum_eq
  have comb:Summable (Function.uncurry (F' t b r n)):=by
    apply (summable_prod_of_nonneg (f:=Function.uncurry (F' t b r n)) (fun p=>Fpos t b r n p.1 p.2)).2
    exact ⟨fun j=>(colsum t b r n j).summable,by simpa only [Function.uncurry_apply_pair,cc] using out.summable⟩
  have ts:(∑'m,∑'j,F' t b r n j m)=value t b r n:=by rw [comb.tsum_comm];simp only [cc];exact out.tsum_eq
  have rr:HasSum (fun m=>∑'j,F' t b r n j m) (value t b r n):=ts ▸ comb.prod_symm.prod.hasSum
  have id (m:ℕ):measured' t b r n m=((∑'j,F' t b r n j m:ℝ):ℂ):=by
    unfold measured' F';rw [(measure (ap b r) (bp ..) (cp ..) (ap b r) (gap b r m)).2,tsum_mul_left,Complex.ofReal_mul]
  exact (Complex.ofRealCLM.hasSum rr).congr_fun (fun m=>by simpa using id m)
#print axioms all
end
end AdS4CFT3.MellinOddGravityJetBarnes
