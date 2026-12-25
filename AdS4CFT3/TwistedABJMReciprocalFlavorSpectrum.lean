import AdS4CFT3.TwistedABJMMaximalCenterIndex
import AdS4CFT3.TwistedABJMCyclicActualTransverseEdges
import Mathlib.Data.Finset.Powerset
/-! # Entire finite-rank Bethe spectrum at reciprocal-pair fugacities
On the balanced fugacity surface (a,b,a⁻¹,b⁻¹) the four-chiral ratio
is exactly one **away from its divisors**. We solve the two original
Bethe equations without presupposing any fixed symmetry: each ordered
node independently occupies N out of k roots of unity, with a relative
twist τ⁻¹. Provided τ⁻¹ avoids a^k,b^k, every such pair is regular.
Hence every regular Weyl vacuum is listed and the exact count is
choose(k,N)^2. This is a special fugacity torus, not a generic
large-N black-hole chemical-potential chamber. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {k:ℕ}{ω:ℂ}
def reciprocalFlavor (a b:ℂ):Flavors:=![a,b,a⁻¹,b⁻¹]

theorem reciprocal_chiral_numerator (a b:ℂ)(ha:a≠0)(hb:b≠0)(r:ℂ):
    numerator (reciprocalFlavor a b) r=denominator (reciprocalFlavor a b) r/(a*b):=by
  simp [numerator,denominator,reciprocalFlavor];field_simp [ha,hb] <;>ring

theorem reciprocal_regular_iff (a b:ℂ)(ha:a≠0)(hb:b≠0)(r:ℂ):
    regular (reciprocalFlavor a b) r↔r≠a ∧ r≠b:=by
  rw [regular,reciprocal_chiral_numerator a b ha hb]
  simp [denominator,reciprocalFlavor,ha,hb,sub_ne_zero,ne_comm]

theorem no_force_reciprocal (a b:ℂ)(ha:a≠0)(hb:b≠0){r:ℂ}(R:regular (reciprocalFlavor a b) r):
    matter (reciprocalFlavor a b) r=1:=by
  have den:=R.2
  rw [matter,reciprocal_chiral_numerator a b ha hb]
  change a*b*(denominator (reciprocalFlavor a b) r/(a*b)/denominator (reciprocalFlavor a b) r)=1
  field_simp [ha,hb,den]

theorem no_tangent_force_reciprocal (a b:ℂ)(ha:a≠0)(hb:b≠0){r:ℂ}(R:regular (reciprocalFlavor a b) r):
    tangentEdge (reciprocalFlavor a b) r=0:=by
  have nz(i):reciprocalFlavor a b i≠0:=by fin_cases i <;>simp [reciprocalFlavor,ha,hb]
  rw [actual_slope_orientations _ _ R nz];simp [fourSlope,orientationDifference,normalizedLetter,reciprocalFlavor,
    div_eq_mul_inv,mul_comm] <;>ring

theorem paired_Bethe_no_cross_interaction (a b:ℂ)(ha:a≠0)(hb:b≠0)(τ:ℂ)(nt:τ≠0)(U V:Finset ℂ)
    (R:setRegular (reciprocalFlavor a b) U V):
    setRows k τ (reciprocalFlavor a b) U V↔(∀x∈U,x^k=1)∧(∀y∈V,y^k=τ⁻¹):=by
  have A(x)(h:x∈U):(∏y∈V,matter (reciprocalFlavor a b) (y/x))=1:=
    prod_eq_one (fun y hy=>no_force_reciprocal a b ha hb (R x h y hy))
  have B(y)(h:y∈V):(∏x∈U,matter (reciprocalFlavor a b) (y/x))=1:=
    prod_eq_one (fun x hx=>no_force_reciprocal a b ha hb (R x hx y h))
  constructor
  · rintro ⟨L,H⟩;constructor
    · intro x hx;simpa only [A x hx,mul_one] using L x hx
    · intro y hy;have p:=H y hy;rw [B y hy,mul_one] at p
      exact (mul_right_inj' nt).mp (p.trans (mul_inv_cancel₀ nt).symm)
  · rintro ⟨L,H⟩;constructor
    · intro x hx;rw [A x hx,mul_one,L x hx]
    · intro y hy;rw [B y hy,mul_one,H y hy,mul_inv_cancel₀ nt]

def phaseCircle (ω:ℂ)(k:ℕ)(hk:0<k)(c:ℂ):Finset ℂ:=allLifts ω k hk {c}

theorem phase_circle_membership (w:IsPrimitiveRoot ω k)(hk:0<k){c:ℂ}(nc:c≠0)(p:ℂ):
    p∈phaseCircle ω k hk c↔p^k=c:=by
  have no:noZero {c}:=by simpa [noZero] using nc
  simpa only [phaseCircle,mem_singleton] using upper_mem w hk no p

theorem phase_circle_size (w:IsPrimitiveRoot ω k)(hk:0<k){c:ℂ}(nc:c≠0):
    (phaseCircle ω k hk c).card=k:=by
  have no:noZero {c}:=by simpa [noZero] using nc
  have e:=Fintype.card_congr (Equiv.ofBijective _ (labels_bijective w hk no))
  simpa only [phaseCircle,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,card_singleton,one_mul] using e.symm

def twoRootLists (ω:ℂ)(k:ℕ)(hk:0<k)(N:ℕ)(τ:ℂ):Finset (Finset ℂ × Finset ℂ):=
  (phaseCircle ω k hk 1).powersetCard N ×ˢ (phaseCircle ω k hk τ⁻¹).powersetCard N

theorem genuine_phase_roots_safe {a b τ:ℂ}(na:a≠0)(nb:b≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k)
    {x y:ℂ}(X:x^k=1)(Y:y^k=τ⁻¹):regular (reciprocalFlavor a b) (y/x):=by
  have ratio:(y/x)^k=τ⁻¹:=by rw [div_pow,Y,X,div_one]
  rw [reciprocal_regular_iff a b na nb]
  exact ⟨fun e=>A (ratio.symm.trans (congrArg (fun z:ℂ=>z^k) e)),
    fun e=>B (ratio.symm.trans (congrArg (fun z:ℂ=>z^k) e))⟩

theorem genuine_occupation_iff (w:IsPrimitiveRoot ω k)(hk:0<k)(N:ℕ){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k)(P:Finset ℂ × Finset ℂ):
    P∈twoRootLists ω k hk N τ ↔ (noZero P.1∧noZero P.2)∧
      setRows k τ (reciprocalFlavor a b) P.1 P.2∧
      setRegular (reciprocalFlavor a b) P.1 P.2∧bothRanks N P:=by
  simp only [twoRootLists,mem_product,mem_powersetCard]
  constructor
  · rintro ⟨⟨us,n⟩,⟨vs,m⟩⟩
    have L(x)(hx:x∈P.1):x^k=1:=(phase_circle_membership w hk one_ne_zero x).mp (us hx)
    have H(y)(hy:y∈P.2):y^k=τ⁻¹:=(phase_circle_membership w hk (inv_ne_zero nt) y).mp (vs hy)
    have nu:noZero P.1:=by intro x hx eq;have E:=L x hx;rw [eq,zero_pow hk.ne'] at E;exact zero_ne_one E
    have nv:noZero P.2:=by intro x hx eq;have E:=H x hx;rw [eq,zero_pow hk.ne'] at E;exact (inv_ne_zero nt) E.symm
    have R:setRegular (reciprocalFlavor a b) P.1 P.2:=fun x hx y hy=>genuine_phase_roots_safe na nb A B (L x hx) (H y hy)
    exact ⟨⟨nu,nv⟩,(paired_Bethe_no_cross_interaction a b na nb τ nt _ _ R).mpr ⟨L,H⟩,R,⟨n,m⟩⟩
  · rintro ⟨_,rows,R,n,m⟩
    obtain ⟨L,H⟩:=(paired_Bethe_no_cross_interaction a b na nb τ nt _ _ R).mp rows
    exact ⟨⟨fun x hx=>(phase_circle_membership w hk one_ne_zero x).mpr (L x hx),n⟩,
      ⟨fun y hy=>(phase_circle_membership w hk (inv_ne_zero nt) y).mpr (H y hy),m⟩⟩

def occupationEquiv (w:IsPrimitiveRoot ω k)(hk:0<k)(N:ℕ){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k):
    EqualReduced N k τ (reciprocalFlavor a b) ≃ ↥(twoRootLists ω k hk N τ) where
  toFun p:=⟨p.val.val,(genuine_occupation_iff w hk N na nb nt A B _).mpr
    ⟨p.val.property.1,p.val.property.2.1,p.val.property.2.2,p.property⟩⟩
  invFun p:=by
    obtain ⟨nz,sol,R,size⟩:=(genuine_occupation_iff w hk N na nb nt A B _).mp p.property
    exact ⟨⟨p.val,nz,sol,R⟩,size⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem full_paired_regular_vacuum_count (w:IsPrimitiveRoot ω k)(hk:0<k)(N:ℕ){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k):
    Nat.card (EqualReduced N k τ (reciprocalFlavor a b))=(k.choose N)^2:=by
  rw [Nat.card_congr (occupationEquiv w hk N na nb nt A B),Nat.card_eq_fintype_card,Fintype.card_coe,
    twoRootLists,Finset.card_product,card_powersetCard,card_powersetCard,
    phase_circle_size w hk one_ne_zero,phase_circle_size w hk (inv_ne_zero nt),pow_two]

#print axioms no_tangent_force_reciprocal
#print axioms full_paired_regular_vacuum_count
end AdS4CFT3.Twisted.CyclicSector
