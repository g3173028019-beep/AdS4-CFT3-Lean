import AdS4CFT3.MellinOddGravitySource
/-! # All radial depths of the nonlocal odd-charge Einstein Mellin tree

After the Barnes-resolvent expansion (index j) the actual crossed
exchange tower m has a non-terminating Gauss base. Increasing the
radial pole by one gives an exact *finite difference* of two such
columns, without assuming an OPE ansatz or discarding the infinite tower.
Multiplication by the Barnes gamma factors makes this a polynomial
recursion, so every angular Taylor row can be summed finitely. -/
namespace AdS4CFT3.MellinOddGravityJetSum
open Real Filter Finset MellinOddGravityTower MellinOddKKThreshold
open MellinOddKKSource (rising)
open scoped Topology
noncomputable section
def I (b r j m:ℕ):ℝ:=rising r ((m:ℝ)+B b)*(MellinOddGravityGauss.a (b+r+j+3) m:ℝ)
def G (b:ℕ):ℕ→ℕ→ℝ
  | 0,j=>Gamma (B b+j)/Gamma (a b+j)^2
  | r+1,j=>G b r j-((j:ℝ)+1)*G b r (j+1)
theorem ratioF (t m:ℕ):((m:ℝ)+t+1)*(MellinOddGravityGauss.a (t+1) m:ℝ)=(MellinOddGravityGauss.a t m:ℝ):=by
  have u:((m:ℚ)+t+1)*MellinOddGravityGauss.a (t+1) m=MellinOddGravityGauss.a t m:=by
    unfold MellinOddGravityGauss.a
    rw [show m+(t+1)=(m+t)+1 by omega,MellinKKPhaseGrowth.fs];push_cast
    field_simp [(MellinEvenKKR4Sum.fp _).ne',show (m:ℚ)+t+1≠0 by positivity] <;>ring
  exact_mod_cast u
theorem stepI (b r j m:ℕ):I b (r+1) j m=I b r j m-((j:ℝ)+1)*I b r (j+1) m:=by
  unfold I;rw [MellinOddKKSource.rising]
  have v:=ratioF (b+r+j+3) m
  rw [show b+(r+1)+j+3=(b+r+j+3)+1 by omega,show b+r+(j+1)+3=(b+r+j+3)+1 by omega]
  unfold B;push_cast at v
  linear_combination rising r ((m:ℝ)+(b+3))*v
theorem col (b r j:ℕ):HasSum (I b r j) (G b r j):=by
  induction r generalizing j with
  | zero=>
    have v:=MellinOddGravityGauss.gauss (b+j+2)
    convert! v using 1
    · funext m;unfold I;simp only [Nat.add_zero,MellinOddKKSource.rising,one_mul]
    · unfold G MellinOddGravityGauss.S B a B;push_cast
      rw [show (b:ℝ)+j+2+1=b+3+j by ring,show (b:ℝ)+j+2+3/2=b+3+1/2+j by ring]
  | succ r ih=>
    exact ((ih j).sub ((ih (j+1)).mul_left ((j:ℝ)+1))).congr_fun (stepI b r j)
def H (b:ℕ):ℕ→ℕ→ℝ
  | 0,j=>Gamma (B b+j)
  | r+1,j=>(a b+r+j)^2*H b r j-((j:ℝ)+1)*H b r (j+1)
theorem scaled (b r j:ℕ):Gamma (a b+r+j)^2*G b r j=H b r j:=by
  induction r generalizing j with
  | zero=>
    simp only [G,H,Nat.cast_zero,add_zero]
    have u:0<a b+j:=by unfold a B;positivity
    field_simp [(Gamma_pos_of_pos u).ne']
  | succ r ih=>
    rw [G,H,←ih j,←ih (j+1)]
    push_cast
    have p:0<a b+r+j:=by unfold a B;positivity
    rw [show a b+(r+1)+j=a b+r+j+1 by ring,show a b+r+(j+1)=a b+r+j+1 by ring,Gamma_add_one p.ne'];ring
/-- A product of ordinary monic linear factors, evaluated at exchange index j. -/
def lin (j:ℕ):List ℝ→ℝ
  | []=>1
  | c::l=>(j+c)*lin j l
def S (x y:ℝ):List ℝ→ℝ
  | []=>Gamma x/Gamma (y-1)/(y-x-1)
  | c::l=>S (x+1) y l+(c-x)*S x y l
theorem baseSum {x y:ℝ}(hx:0<x)(l:List ℝ)(gap:x+l.length+2≤y):
    HasSum (fun j=>lin j l*Gamma (x+j)/Gamma (y+j)) (S x y l):=by
  induction l generalizing x with
  | nil=>
    have t:=simple hx (show x+2≤y by simpa using gap)
    change HasSum (fun j:ℕ=>Gamma (x+j)/Gamma (y+j)) _ at t
    simpa [lin,S,tailR] using t
  | cons c l ih=>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at gap
    have h:= (ih (show 0<x+1 by positivity) (by linarith)).add ((ih hx (by linarith)).mul_left (c-x))
    apply h.congr_fun;intro j
    simp only [lin]
    rw [show x+1+(j:ℝ)=x+j+1 by ring,Gamma_add_one (by positivity:x+(j:ℝ)≠0)]
    ring
def Z (b:ℕ)(y:ℝ):ℕ→ℕ→List ℝ→ℝ
  | 0,i,l=>S (B b+i) y l
  | r+1,i,l=>Z b y r i ((a b+r+i)::(a b+r+i)::l)-Z b y r (i+1) (((i:ℝ)+1)::l)
theorem outerSum (b:ℕ)(y:ℝ)(r i:ℕ)(l:List ℝ)(gap:B b+i+2*r+l.length+2≤y):
    HasSum (fun j=>lin j l*H b r (i+j)/Gamma (y+j)) (Z b y r i l):=by
  induction r generalizing i l with
  | zero=>
    have t:=baseSum (x:=B b+i) (y:=y) (by unfold B;positivity) l (by simpa using gap)
    convert! t using 1;funext j;unfold H;push_cast;ring_nf
  | succ r ih=>
    push_cast at gap
    have t:=(ih i ((a b+r+i)::(a b+r+i)::l) (by simp;push_cast;linarith)).sub
      (ih (i+1) (((i:ℝ)+1)::l) (by simp;push_cast;linarith))
    apply t.congr_fun;intro j
    rw [H,show i+j+1=(i+1)+j by omega]
    simp only [lin];push_cast;ring
#print axioms col
#print axioms outerSum
end
end AdS4CFT3.MellinOddGravityJetSum
