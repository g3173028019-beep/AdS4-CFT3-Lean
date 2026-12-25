import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Direct substitution of conformal kinematics into the general Mack node

Use h=3/2, iν=h−(2A+J), τ=2(A+d), v=−(A+d)/2−m.
At these values the two crossed external factors are exactly the
negative integer −m; the second radial prefactor is exactly −d.
All identities below are rational equalities at each charge (including
Lean's totalized divisions), not a germ statement about large charge.
The general-kinematics definitions retain the original four external
Pochhammers and their factorials, prior to any use of the Newton mesh.
-/
namespace AdS4CFT3.MellinOddKKNodeKinematics
open Finset
open MellinOddKKChargeCircuit MellinOddKKCompositionQuadrature
open MellinChargeGermCertificate (Entry)

abbrev Quad (J:ℕ) := Fin 4 → Fin (J+1)

def spinPart (H η : ℚ) (J r a b c e:ℕ) : ℚ :=
  let u:=1-(H+η+J)/2
  let w:=1-(H-η+J)/2
  (-1:ℚ)^(a+e)*poch u (J-r-a-b)*poch u (J-r-c-e)*poch w (J-r-a-c)*
    poch w (J-r-b-e)/(a.factorial*b.factorial*c.factorial*e.factorial:ℚ)

def external (τ v:ℚ) (a b c e:ℕ) : ℚ :=
  poch (τ/4-v) a*poch (τ/4+v) b*poch (τ/4+v) c*poch (τ/4-v) e

def wave (H:ℚ) (J r:ℕ) : ℚ :=
  (-1:ℚ)^r*J.factorial/
    (poch (H+J-1-r) r*(2:ℚ)^(2*r)*r.factorial*(J-2*r).factorial)

def radialPart (H η τ:ℚ) (J r:ℕ) : ℚ :=
  wave H J r*(2:ℚ)^(J+2*r)*poch ((H+η-J-τ)/2) r*
    poch ((H-η-J-τ)/2) r*(J-2*r).factorial /
    (poch (H+η-1) J*poch (H-η-1) J)

/-- Generic rational four-leg Mack polynomial at arbitrary angular v. -/
def original (H η τ v:ℚ) (J:ℕ) : ℚ :=
  ∑r∈range (J/2+1),radialPart H η τ J r *
    ∑K : Quad J with (K 0).val+(K 1).val+(K 2).val+(K 3).val=J-2*r,
      spinPart H η J r (K 0) (K 1) (K 2) (K 3)*
        external τ v (K 0) (K 1) (K 2) (K 3)

def eta (A:ℚ) (J:ℕ) : ℚ := 3/2-(2*A+J)
def tau (A:ℚ) (d:ℕ) : ℚ := 2*(A+d)
def abscissa (A:ℚ) (d m:ℕ) : ℚ := -(A+d)/2-m

theorem spin_kinematics (u:ℚ) (J:ℕ) :
    1-(3/2+eta u J+J)/2=u-1/2 ∧
    1-(3/2-eta u J+J)/2=1-u-J := by
  unfold eta;constructor <;> ring

theorem leg_kinematics (u:ℚ) (d m:ℕ) :
    tau u d/4-abscissa u d m=u+d+m ∧
    tau u d/4+abscissa u d m= -(m:ℚ) := by
  unfold tau abscissa;constructor <;> ring

theorem radial_kinematics (u:ℚ) (J d:ℕ) :
    ((3/2)+eta u J-J-tau u d)/2=3/2-2*u-J-d ∧
    ((3/2)-eta u J-J-tau u d)/2= -(d:ℚ) ∧
    (3/2)+eta u J-1=2-2*u-J ∧
    (3/2)-eta u J-1=2*u+J-1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [tau,eta] <;> ring

@[simp] theorem N_phys (k:ℕ) (p:ℚ) : (N k).phys p=(k:ℚ):=rfl
@[simp] theorem factorial_phys (k:ℕ) (p:ℚ) : (factorial k).phys p=(k.factorial:ℚ):=rfl
@[simp] theorem half_phys (p:ℚ) : half.phys p=1/2:=rfl
@[simp] theorem ofNat_phys (n:ℕ) [n.AtLeastTwo] (p:ℚ) :
    (ofNat(n):Entry).phys p=(n:ℚ):=rfl
@[simp] theorem zero_phys (p:ℚ) : (0:Entry).phys p=0:=rfl
@[simp] theorem one_phys (p:ℚ) : (1:Entry).phys p=1:=rfl

/-- Termwise identity, without dividing by an external-field or spin
Pochhammer that could vanish at one of the nodes. -/
theorem angular_term (U:Entry) (J d m r a b c e:ℕ) (p:ℚ) :
    (angular U J d m r a b c e).phys p =
    spinPart (3/2) (eta (U.phys p) J) J r a b c e *
      external (tau (U.phys p) d) (abscissa (U.phys p) d m) a b c e := by
  unfold angular spinPart external
  simp only [Entry.div_val,Entry.mul_val,Entry.lit_val,Entry.add_val,Entry.sub_val,
    N_phys,factorial_phys,half_phys,one_phys,rising_phys,
    (spin_kinematics _ _).1,(spin_kinematics _ _).2,
    (leg_kinematics _ _ _).1,(leg_kinematics _ _ _).2]
  ring

theorem radial_term (U:Entry) (J d r:ℕ) (p:ℚ) :
    (radial U J d r).phys p =
    radialPart (3/2) (eta (U.phys p) J) (tau (U.phys p) d) J r := by
  unfold radial radialPart wave
  simp only [Entry.div_val,Entry.mul_val,Entry.lit_val,Entry.add_val,Entry.sub_val,
    Entry.neg_val,N_phys,factorial_phys,one_phys,ofNat_phys,rising_phys,
    (radial_kinematics (U.phys p) J d).1,(radial_kinematics (U.phys p) J d).2.1,
    (radial_kinematics (U.phys p) J d).2.2.1,(radial_kinematics (U.phys p) J d).2.2.2,Nat.cast_ofNat]

/-- The cached reduced executor computes the unabridged four-coordinate
conformal polynomial exactly at every mesh index and external charge. -/
theorem mesh_node (U:Entry) (J d m:ℕ) (p:ℚ) :
    (node U J d m).phys p =
    original (3/2) (eta (U.phys p) J) (tau (U.phys p) d)
      (abscissa (U.phys p) d m) J := by
  rw [original_domain]
  unfold original
  simp only [radial_term,angular_term]

#print axioms mesh_node
end AdS4CFT3.MellinOddKKNodeKinematics
