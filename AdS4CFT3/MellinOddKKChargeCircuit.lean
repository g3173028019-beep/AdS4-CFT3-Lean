import AdS4CFT3.MellinChargeGermCertificate
/-!
# A symbolic charge circuit for odd 22pp primary extraction

This evaluator takes no OPE data as input. It implements the finite Barnes
source, both crossed terms, exact Newton quadrature of the four-index Mack
polynomial, and lexicographic conformal descendant subtraction. Every node's
symbolic fingerprint is sound at all sufficiently large rational charges,
by construction. For a concrete row, a reduced rational function obtained
from the output can therefore be checked without a finite-charge fit.

The node uses τ/4+v=−m and τ/4−v=a+d+m. The composition loops enumerate
k₀+k₁+k₂+k₃=J−2r once each. The phase and reduced block normalization
are those used by the odd [0040] Einstein channel in checkpoint42.
-/
namespace AdS4CFT3.MellinOddKKChargeCircuit
open Finset
open MellinChargeGermCertificate (Entry)
open MellinChargeGermCertificate.Entry (lit)
abbrev S := Entry

def N (n : ℕ) : S := lit n
def factorial (n : ℕ) : S := lit n.factorial
def half : S := lit (1/2)
def rising (x : S) : ℕ → S
  | 0 => 1
  | n+1 => (x+N n)*rising x n

def B (z : S) : S := (z+3)/2
def a (z : S) : S := (z+4)/2

/-- Positive-pole triangular resolution used before Newton projection. -/
def front (z : S) : ℕ → ℕ → S
  | 0,k => if k=0 then 1 else 0
  | i+1,0 => ((N i+half)^2)*front z i 0
  | i+1,k+1 => (N i-N (k+1)+half)^2*front z i (k+1)+(2*N i+B z-N k)*front z i k

def residue (z : S) (i k : ℕ) : S :=
  B z*rising (a z) i*front z i k*rising (B z) k /
    (factorial i*rising (2*B z) (2*i))

def oneSide (z : S) (i n : ℕ) : S :=
  let α:=a z+N i
  Entry.sum (fun k => residue z i k*rising α n^2/
    (factorial n*rising (2*α-1) n*(B z+2*N i-N k+N n))) (i+1)

def source (z : S) (i n : ℕ) : S :=
  let α:=a z+N i
  let osc (k:ℕ):S := lit ((-1:ℚ)^k)
  (oneSide z i n+Entry.sum (fun k =>
      osc k*rising (α+N k) (n-k)/factorial (n-k)*oneSide z i k) (n+1))/2

/-- Universal leading-block coefficient before taking ratios. -/
def W (t : S) (j : ℕ) : S :=
  128*(t+1)*(t-1)*(t+2*N j)*(t+2*N j+2)/
    (3*(t+2)*t*(t+2*N j+1)*(t+2*N j+3))

def head (z : S) (i J : ℕ) : S :=
  rising half J*W (z+2*N i) J/(lit ((4:ℚ)^(2*i+J))*factorial J*W z 0)

def mag (A : S) (J d : ℕ) : S :=
  let D:=2*A+N J
  rising (D-1) J*rising (2*A) (2*J)*rising A d^4/
    (lit ((2:ℚ)^J)*factorial d*rising (D-half) d*rising (2*A) (2*d)*rising A J^4)

/-- Numerator for a four-index composition at a Newton node m. -/
def angular (A : S) (J d m r k₀ k₁ k₂ k₃ : ℕ) : S :=
  let u:=A-half
  let w:=1-A-N J
  let v:=A+N d+N m
  let v':=lit (-(m:ℚ))
  lit ((-1:ℚ)^(k₀+k₃))*rising u (J-r-k₀-k₁)*rising u (J-r-k₂-k₃)*
    rising w (J-r-k₀-k₂)*rising w (J-r-k₁-k₃)*
    rising v k₀*rising v' k₁*rising v' k₂*rising v k₃/
    (factorial k₀*factorial k₁*factorial k₂*factorial k₃)

/-- Fourfold constrained sum via three nested finite universal coordinates.
If k₁>m or k₂>m the negative-integer Pochhammer vanishes exactly. The
explicit early cut below only avoids constructing those zero factors. -/
def angularSum (A : S) (J d m r : ℕ) : S :=
  let M:=J-2*r
  Entry.sum (fun k₀ =>
    Entry.sum (fun k₁ =>
      Entry.sum (fun k₂ => angular A J d m r k₀ k₁ k₂ (M-k₀-k₁-k₂))
        (min m (M-k₀-k₁)+1)) (min m (M-k₀)+1)) (M+1)

def radial (A : S) (J d r : ℕ) : S :=
  let wave:=lit ((-1:ℚ)^r)*factorial J/
    (rising (lit (3/2)+N J-1-N r) r*lit ((2:ℚ)^(2*r))*factorial r*factorial (J-2*r))
  wave*lit ((2:ℚ)^(J+2*r))*rising (lit (3/2)-2*A-N J-N d) r*
    rising (-(N d)) r*factorial (J-2*r)/
    (rising (2-2*A-N J) J*rising (2*A+N J-1) J)

def node (A : S) (J d m : ℕ) : S :=
  Entry.sum (fun r=>radial A J d r*angularSum A J d m r) (min d (J/2)+1)

def moment (α:S) (n k:ℕ) : S :=
  rising α (n+k)*rising α n*rising α k/
    (rising (2*α) (n+k)*factorial n)

def block (z:S) (i J d n : ℕ) : S :=
  let A:=a z+N i
  let nodes := ((List.range (J+1)).map (node A J d)).toArray
  let diff (k:ℕ) : S := Entry.sum (fun m =>
    lit ((-1:ℚ)^m*(k.choose m:ℚ))*nodes[m]?.getD (lit 0)) (k+1) / factorial k
  head z i J*mag A J d * Entry.sum (fun k=>diff k*moment (A+N d) n k) (J+1)

def finSum : (n:ℕ) → (Fin n→S) → S
  | 0,_ => 0
  | n+1,g => finSum n (fun i=>g i.castSucc)+g (Fin.last n)

@[simp] theorem finSum_eval (n:ℕ) (g:Fin n→S) (p:ℚ) :
    (finSum n g).phys p = ∑j : Fin n,(g j).phys p := by
  induction n with
  | zero => simp [finSum];rfl
  | succ n ih => rw [finSum,Entry.add_val,ih,Fin.sum_univ_castSucc]

/-- Relative primary after subtracting all ancestors in the triangular
window. The two sums remove lower radial shells and lower spin at the
current shell; raw angular Taylor jets cannot be used in place of this. -/
def primary (z:S) (q l:ℕ) : S :=
  (source z q (2*l) -
    finSum q (fun i => finSum (l+(q-i.val)+1) (fun j =>
      primary z i j*block z i (2*j) (q-i) (2*l))) -
    finSum l (fun j=>primary z q j*block z q (2*j) 0 (2*l))) / head z q (2*l)
termination_by (q,l)
decreasing_by
  all_goals first | apply Prod.Lex.left;exact Fin.is_lt _ | apply Prod.Lex.right;exact Fin.is_lt _

/-- The symbolic fraction is a theorem-backed view of the pointwise
finite calculation at every fixed pair of labels. -/
theorem fingerprint (q l:ℕ) :
    (primary Entry.charge q l).rf.at =ᶠ[Filter.atTop] (primary Entry.charge q l).phys :=
  (primary Entry.charge q l).sound.2

#print axioms fingerprint
end AdS4CFT3.MellinOddKKChargeCircuit
