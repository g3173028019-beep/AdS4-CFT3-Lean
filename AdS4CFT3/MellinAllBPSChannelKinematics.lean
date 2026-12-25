import AdS4CFT3.MellinAllBPSExchangeResidue
/-!
# Restoring the correct homogeneous polarizations under unequal-charge crossing

Alday–Zhou (2)–(7),(46)–(53),(60)–(62). Extremality is a property
of the four external charges, not of the chosen s-channel ordering.
Blindly evaluating the *ordered* extremality formula on the crossed
list can give a different answer. Here the original set of physical
SO(8) monomials is kept homogeneous at every step, including when
the two weight inequalities in the reference convention exchange roles.
-/
namespace AdS4CFT3.MellinAllBPSChannelKinematics
open Real
open MellinAllBPSExchangeSupport (Weights Chan pair E low high allowed)
open MellinAllBPSExchangeResidue (kt ku ks total K scale radial ends angular residue)
noncomputable section

/-- Independent of pair ordering, including the two inequivalent sorted
domains. It agrees with half the width of the common cubic support. -/
def degree (k:Weights):ℕ:=(high k-low k)/2

theorem degree_physical {k:Weights} (ok:allowed k) (x:Chan):
    degree (pair k x)=E k:=by
  rw [degree,MellinAllBPSExchangeSupport.common_width ok x];omega

/-- Crossed labels at 2347 are an example where re-applying the sorted
formula returns 2 rather than the actual extremality 1. No subextremal
multiplet is exchanged in this near-extremal correlator. -/
theorem ordered_not_covariant :
    let k:Weights:=⟨2,3,4,7⟩
    E k=1 ∧ E (pair k .t)=2 ∧ degree (pair k .t)=1 ∧
    ∀p,¬MellinAllBPSExchangeSupport.transmits (pair k .t) p:=by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro p
  simp [MellinAllBPSExchangeSupport.transmits,pair,high,low,Nat.dist];omega

structure Six where
  ab:ℕ
  ac:ℕ
  ad:ℕ
  bc:ℕ
  bd:ℕ
  cd:ℕ
  deriving DecidableEq,Repr

def valence (n:Six):Weights:=
  ⟨n.ab+n.ac+n.ad,n.ab+n.bc+n.bd,n.ac+n.bc+n.cd,n.ad+n.bd+n.cd⟩

/-- Forced powers of the six pairwise R-contractions that can be factored
before one writes down *any* tensor polynomial. No completed correlator
has negative powers of these contractions. -/
def bare (k:Weights):Six:=⟨0,0,(k.a+k.d-k.b-k.c)/2,(k.b+k.c-k.a-k.d)/2,
  (k.b+k.d-k.a-k.c)/2,(k.c+k.d-k.a-k.b)/2⟩

/-- The X=t12 t34, Y=t13 t24, Z=t14 t23 contractions of a degree-E
monomial. The natural value l=E-i-j is used only for i+j≤E. -/
def dress (n:Six) (l i j:ℕ):Six:=
  ⟨n.ab+l,n.ac+i,n.ad+j,n.bc+j,n.bd+i,n.cd+l⟩

theorem correct_valence {k:Weights} (ok:allowed k) {l i j:ℕ} (H:l+i+j=E k):
    valence (dress (bare k) l i j)=k:=by
  rcases k with ⟨a,b,c,d⟩
  rcases ok with ⟨ha,ab,bc,cd,quad,ev⟩
  simp only [E,Nat.min_def] at H
  dsimp at *
  split_ifs at H
  all_goals
    unfold valence dress bare
    congr 1 <;> dsimp <;> omega

/-- All nonnegative six-pair monomials with the physical external degrees
have this unique form. This is stronger than a generic polynomial
degree bound: it excludes spurious basis terms independent of dynamics. -/
theorem exhaust {k:Weights} (ok:allowed k) (n:Six) (H:valence n=k):
    ∃l i j,l+i+j=E k ∧ n=dress (bare k) l i j:=by
  rcases k with ⟨a,b,c,d⟩
  rcases n with ⟨x,y,z,v,w,r⟩
  rcases ok with ⟨ha,ab,bc,cd,quad,ev⟩
  simp only [valence,Weights.mk.injEq] at H
  dsimp at *
  refine ⟨x,y,min z v,?_,?_⟩
  · unfold E;simp only [Nat.min_def];split_ifs <;> omega
  · unfold dress bare
    congr 1 <;> simp only [Nat.min_def] <;> (try split_ifs) <;> omega

theorem polarization_unique (k:Weights) {l i j L I J:ℕ}
    (H:dress (bare k) l i j=dress (bare k) L I J):l=L ∧ i=I ∧ j=J:=by
  have A:=congrArg Six.ab H
  have B:=congrArg Six.ac H
  have C:=congrArg Six.ad H
  simp only [dress,Nat.add_left_cancel_iff] at A B C
  exact ⟨A,B,C⟩

def reindex (n:Six):Chan→Six
  | .s=>n
  | .t=>⟨n.ad,n.ab,n.ac,n.bd,n.cd,n.bc⟩
  | .u=>⟨n.ac,n.ab,n.ad,n.bc,n.cd,n.bd⟩

theorem external (n:Six) (x:Chan):valence (reindex n x)=pair (valence n) x:=by
  cases n;cases x <;> simp [reindex,valence,pair,Nat.add_comm,Nat.add_left_comm]

/-- Reindexing acts on the three homogeneous exponents. It also reorders
the external kinematic prefactor; this prefactor does not disappear when
two external charges are unequal. -/
theorem reindex_dress (n:Six) (l i j:ℕ):
    reindex (dress n l i j) .t=dress (reindex n .t) j l i ∧
    reindex (dress n l i j) .u=dress (reindex n .u) i l j:=by
  exact ⟨rfl,rfl⟩

def color (k:Weights) (e p i j:ℕ):ℝ:=
  let l:ℝ:=(e:ℝ)-i-j
  (1+(p:ℝ))*Gamma ((2*((p:ℝ)+2)+total k-ks k-4*l)/4)/
    (Gamma (((ku k:ℝ)+2+2*i)/2)*
     Gamma ((2*((p:ℝ)+2)-total k+ks k+4*l)/4)*
     Gamma (((kt k:ℝ)+2+2*j)/2))

def crossedCoefficient (N:ℝ) (k:Weights) (p m i j:ℕ) (t u:ℝ):ℝ:=
  K k p i j t u*scale N k*color k (degree k) p i j*
    ((-1:ℝ)^(i+j+(p-low k)/2)/((i.factorial:ℝ)*j.factorial*ends k p))*radial k p m

theorem sorted_residue (N:ℝ) {k:Weights} (ok:allowed k) (p m i j:ℕ) (t u:ℝ):
    crossedCoefficient N k p m i j t u=residue N k p m i j t u:=by
  have D:degree k=E k:=degree_physical ok .s
  simp only [crossedCoefficient,residue,D,angular,color]

theorem color_under_crossing {k:Weights} (ok:allowed k) (x:Chan) (p i j:ℕ):
    color (pair k x) (degree (pair k x)) p i j=color (pair k x) (E k) p i j:=by
  rw [degree_physical ok]

#print axioms correct_valence
#print axioms exhaust
#print axioms sorted_residue
end
end AdS4CFT3.MellinAllBPSChannelKinematics
