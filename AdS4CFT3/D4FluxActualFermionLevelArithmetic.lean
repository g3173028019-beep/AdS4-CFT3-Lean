import AdS4CFT3.D4FluxActualClosedFormAllGradeDimension

/-! # Arithmetic of the six actual round fermionic KK families

This is solely the common-level rank arithmetic, separated
from the proof that the actual spherical coefficient kernels
have these ranks. The latter is supplied by the genuine
monogenic rank and two transverse rank theorems. No
supermultiplet dimension is assumed.

For an external spin-3/2 field we adopt the standard local
massless/massive helicity counts 2/4, and for a spin-1/2
field 2. The two ordinary gravitino families have angular
degree N and N−1. The two ordinary trace spinors have degree
N+1 and N−2; the two transverse vector-spinors have degrees
N and N−1. These degree assignments follow from the
original signed Freund–Rubin shifts and are joined to them
separately; in particular the low scalar-trace spinor branch
starts at ordinary degree 1, not the alternate degree-zero
singleton. Both transverse branches have p≥1.
-/
namespace AdS4CFT3.D4FluxActualFermionLevelArithmetic
open D4FluxActualClosedFormAllGradeDimension (harmonicPoly)

def ordinaryPolynomial (p:ℚ):ℚ:=(p+1)*(p+2)*(p+3)*(p+4)*(p+5)*(p+6)/90
def transversePolynomial (p:ℚ):ℚ:=p*(p+2)*(p+3)*(p+4)*(p+5)*(p+7)/18

def polarRS (N:ℕ):ℚ:=if N=0 then 2 else 4

def lightRS (ordinary:ℕ→ℚ) (N:ℕ):ℚ:=polarRS N*ordinary N
def heavyRS (ordinary:ℕ→ℚ) (N:ℕ):ℚ:=if 1≤N then 4*ordinary (N-1) else 0
def lightTrace (ordinary:ℕ→ℚ) (N:ℕ):ℚ:=2*ordinary (N+1)
def lightTransverse (transverse:ℕ→ℚ) (N:ℕ):ℚ:=if 1≤N then 2*transverse N else 0
def heavyTransverse (transverse:ℕ→ℚ) (N:ℕ):ℚ:=if 2≤N then 2*transverse (N-1) else 0
def heavyTrace (ordinary:ℕ→ℚ) (N:ℕ):ℚ:=if 2≤N then 2*ordinary (N-2) else 0

def total (ordinary transverse:ℕ→ℚ) (N:ℕ):ℚ:=
  lightRS ordinary N+heavyRS ordinary N+lightTrace ordinary N+
    lightTransverse transverse N+heavyTransverse transverse N+heavyTrace ordinary N

theorem ground {ordinary transverse:ℕ→ℚ}
    (ho:∀p,ordinary p=ordinaryPolynomial p):
    lightRS ordinary 0=16 ∧ heavyRS ordinary 0=0 ∧ lightTrace ordinary 0=112 ∧
      lightTransverse transverse 0=0 ∧ heavyTransverse transverse 0=0 ∧
      heavyTrace ordinary 0=0:=by
  norm_num [lightRS,heavyRS,lightTrace,lightTransverse,heavyTransverse,heavyTrace,
    polarRS,ho,ordinaryPolynomial]

theorem ground_total {ordinary transverse:ℕ→ℚ}
    (ho:∀p,ordinary p=ordinaryPolynomial p):total ordinary transverse 0=128:=by
  rcases ground (transverse:=transverse) ho with ⟨a,b,c,d,e,f⟩
  rw [total,a,b,c,d,e,f];norm_num

theorem first {ordinary transverse:ℕ→ℚ}
    (ho:∀p,ordinary p=ordinaryPolynomial p)
    (ht:∀p,0<p→transverse p=transversePolynomial p):
    lightRS ordinary 1=224 ∧heavyRS ordinary 1=32 ∧lightTrace ordinary 1=448 ∧
      lightTransverse transverse 1=320 ∧heavyTransverse transverse 1=0 ∧heavyTrace ordinary 1=0:=by
  have R:=ht 1 (by decide)
  norm_num [lightRS,heavyRS,lightTrace,lightTransverse,heavyTransverse,heavyTrace,
    polarRS,ho,R,ordinaryPolynomial,transversePolynomial]

theorem first_total {ordinary transverse:ℕ→ℚ}
    (ho:∀p,ordinary p=ordinaryPolynomial p)
    (ht:∀p,0<p→transverse p=transversePolynomial p):total ordinary transverse 1=1024:=by
  rcases first ho ht with ⟨a,b,c,d,e,f⟩
  rw [total,a,b,c,d,e,f];norm_num

theorem generic_total {ordinary transverse:ℕ→ℚ}
    (ho:∀p,ordinary p=ordinaryPolynomial p)
    (ht:∀p,0<p→transverse p=transversePolynomial p) (n:ℕ):
    total ordinary transverse (n+2)=128*harmonicPoly (n+2):=by
  unfold total lightRS heavyRS lightTrace lightTransverse heavyTransverse heavyTrace polarRS
  simp only [if_neg (by omega:n+2≠0),if_pos (by omega:1≤n+2),if_pos (by omega:2≤n+2),
    show n+2-1=n+1 by omega,show n+2-2=n by omega,ho,
    ht (n+2) (by omega),ht (n+1) (by omega)]
  unfold ordinaryPolynomial transversePolynomial harmonicPoly
  push_cast
  ring

theorem count {ordinary transverse:ℕ→ℚ}
    (ho:∀p,ordinary p=ordinaryPolynomial p)
    (ht:∀p,0<p→transverse p=transversePolynomial p) (N:ℕ):
    total ordinary transverse N=128*harmonicPoly N:=by
  rcases N with _|N
  · rw [ground_total ho];norm_num [harmonicPoly]
  rcases N with _|N
  · rw [first_total ho ht];norm_num [harmonicPoly]
  change total ordinary transverse (N+2)=128*harmonicPoly ((N+2:ℕ):ℚ)
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact generic_total ho ht N
end D4FluxActualFermionLevelArithmetic
#print axioms AdS4CFT3.D4FluxActualFermionLevelArithmetic.count
