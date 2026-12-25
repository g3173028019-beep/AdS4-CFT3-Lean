import AdS4CFT3.D4CollectivePotentialGauge
import AdS4CFT3.D4CollectiveSymmetricMultiplicity

/-! # Double-form sections as a concrete linear image

We construct a map *into* the simultaneous closed, pair-symmetric double
forms and an explicit polynomial inverse modulo gauge. We also prove
that degree zero and one have no nonzero double forms, where blindly
substituting a negative potential degree into the positive formula fails.
-/
noncomputable section
namespace AdS4CFT3.D4CollectiveCurvatureSpace
open MvPolynomial
open D4CollectiveSymmetricCore (F P H unpack pack)
open D4CollectiveDoubleKoszul (Four Two Horizontal x doubleWedge potential)

def space (n : ℕ) : Submodule ℂ Four where
  carrier := {r | Horizontal n r}
  zero_mem' := {
    homogeneous := fun _ _ _ _ => (homogeneousSubmodule F ℂ n).zero_mem
    alternating := by intros; simp
    exchange := by intros; rfl
    closed := by intros k l i j s; simp }
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i j k l => (ha.homogeneous i j k l).add (hb.homogeneous i j k l), ?_,?_,?_⟩
    · intro i j k l
      change a i j k l+b i j k l = -(a j i k l+b j i k l)
      rw [ha.alternating i j k l,hb.alternating i j k l]; abel
    · intro i j k l; exact congrArg₂ (·+·) (ha.exchange i j k l) (hb.exchange i j k l)
    · intro k l i j s
      simp only [Pi.add_apply,mul_add]
      linear_combination ha.closed k l i j s + hb.closed k l i j s
  smul_mem' := by
    intro c a ha
    refine ⟨fun i j k l => (homogeneousSubmodule F ℂ n).smul_mem c (ha.homogeneous i j k l), ?_,?_,?_⟩
    · intro i j k l
      change c • a i j k l = -(c • a j i k l)
      rw [ha.alternating i j k l, smul_neg]
    · intro i j k l; exact congrArg (c • ·) (ha.exchange i j k l)
    · intro k l i j s
      simpa only [Pi.smul_apply,mul_smul_comm,← smul_sub,← smul_add,ha.closed k l i j s,smul_zero]

def phi {d : ℕ} (u : Fin 10 → H d) : Two := fun i j => (unpack u i j).1

theorem phi_hom {d : ℕ} (u : Fin 10 → H d) (i j : F) :
    (phi u i j).IsHomogeneous d := (unpack u i j).2

theorem phi_sym {d : ℕ} (u : Fin 10 → H d) (i j : F) :
    phi u i j = phi u j i := congrArg Subtype.val (D4CollectiveSymmetricCore.symmetric u i j)

theorem x_hom {d : ℕ} {p : P} (hp : p.IsHomogeneous d) (i : F) :
    (x i*p).IsHomogeneous (d+1) := by
  rw [mul_comm]; exact hp.mul (isHomogeneous_X ℂ i)

theorem wedge_hom {d : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous d) (i j k l : F) :
    (doubleWedge s i j k l).IsHomogeneous (d+2) := by
  have inner (u k l : F) : (x k*s u l - x l*s u k).IsHomogeneous (d+1) :=
    (homogeneousSubmodule F ℂ (d+1)).sub_mem (x_hom (hs u l) _) (x_hom (hs u k) _)
  exact (homogeneousSubmodule F ℂ (d+2)).sub_mem
    (x_hom (inner j k l) _) (x_hom (inner i k l) _)

theorem wedge_horizontal {d : ℕ} {s : Two} (hs : ∀ i j, (s i j).IsHomogeneous d)
    (sy : ∀ i j, s i j = s j i) : Horizontal (d+2) (doubleWedge s) := by
  refine ⟨wedge_hom hs, ?_, ?_, ?_⟩
  · intro i j k l; simp only [doubleWedge]; ring
  · intro i j k l
    simp only [doubleWedge]
    rw [sy l j, sy l i, sy k j, sy k i]
    ring
  · intro k l i j t; simp only [doubleWedge]; ring

def curvature (d : ℕ) : (Fin 10 → H d) →ₗ[ℂ] space (d+2) where
  toFun a := ⟨doubleWedge (phi a), wedge_horizontal (phi_hom a) (phi_sym a)⟩
  map_add' a b := by
    apply Subtype.ext; funext i j k l
    change doubleWedge (phi (a+b)) i j k l = doubleWedge (phi a) i j k l + doubleWedge (phi b) i j k l
    have add (k l : F) : phi (a+b) k l = phi a k l + phi b k l :=
      congrArg Subtype.val (D4CollectiveSymmetricCore.map₂_unpack (·+·) a b k l).symm
    simp only [doubleWedge, add]; ring
  map_smul' c a := by
    apply Subtype.ext; funext i j k l
    change doubleWedge (phi (c • a)) i j k l = c • doubleWedge (phi a) i j k l
    have sm (i j : F) : phi (c • a) i j = c • phi a i j :=
      congrArg Subtype.val (D4CollectiveSymmetricCore.map_unpack (c • ·) a i j).symm
    simp only [doubleWedge,sm,← smul_sub,mul_smul_comm]

def synth (d : ℕ) (t : space (d+2)) : Fin 10 → H d :=
  pack fun i j => ⟨potential t.1 i j, by
    simpa using D4CollectiveDoubleKoszul.potential_hom t.2 i j⟩

theorem synth_value (d : ℕ) (t : space (d+2)) (i j : F) :
    phi (synth d t) i j = potential t.1 i j := by
  let m : F → F → H d := fun k l => ⟨potential t.1 k l, by
    simpa using D4CollectiveDoubleKoszul.potential_hom t.2 k l⟩
  have h (k l : F) : m k l = m l k :=
    Subtype.ext (D4CollectiveDoubleKoszul.potential_symmetric t.2 k l)
  exact congrArg Subtype.val (congrFun (congrFun (D4CollectiveSymmetricCore.reconstruct m h) i) j)

def normalization (d : ℕ) : ℂ := ((d:ℂ)+4)*((d:ℂ)+3)

theorem normalization_ne (d : ℕ) : normalization d ≠ 0 := by
  exact mul_ne_zero (by exact_mod_cast (by omega : d+4≠0)) (by exact_mod_cast (by omega : d+3≠0))

theorem reconstruct (d : ℕ) (t : space (d+2)) :
    curvature d (synth d t) = normalization d • t := by
  apply Subtype.ext; funext i j k l
  change doubleWedge (phi (synth d t)) i j k l = normalization d • t.1 i j k l
  have f : phi (synth d t) = potential t.1 := funext fun i => funext (synth_value d t i)
  rw [f,MvPolynomial.smul_eq_C_mul]
  have h := D4CollectiveDoubleKoszul.double_reconstruct t.2 i j k l
  rw [show d+2-1=d+1 by omega] at h
  simp only [normalization,map_mul,map_add,map_natCast,map_ofNat]
  push_cast at h
  linear_combination -h

theorem onto (d : ℕ) : Function.Surjective (curvature d) := by
  intro t
  refine ⟨(normalization d)⁻¹ • synth d t, ?_⟩
  rw [map_smul,reconstruct,inv_smul_smul₀ (normalization_ne d)]

theorem small_degrees {n : ℕ} (hn : n < 2) : space n = ⊥ := by
  apply eq_bot_iff.mpr
  intro r h
  change r = 0
  have z : potential r = 0 := by
    funext i j
    unfold potential D4CollectiveDoubleKoszul.divergence
    apply Finset.sum_eq_zero
    intro k _
    have a := D4CollectiveDoubleKoszul.first_hom h i k j
    rw [show n-1=0 by omega] at a
    exact D4CollectiveSymmetricCore.zero_deriv ⟨_,a⟩ _
  funext i j k l
  have H := D4CollectiveDoubleKoszul.double_reconstruct h i j k l
  rw [z] at H
  simp only [doubleWedge,Pi.zero_apply,mul_zero,sub_zero] at H
  have h1 : (n:P)+2 ≠ 0 := by exact_mod_cast (by omega : n+2≠0)
  have h2 : ((n-1:ℕ):P)+2 ≠ 0 := by exact_mod_cast (by omega : n-1+2≠0)
  exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero h1 h2)

end AdS4CFT3.D4CollectiveCurvatureSpace
#print axioms AdS4CFT3.D4CollectiveCurvatureSpace.onto
#print axioms AdS4CFT3.D4CollectiveCurvatureSpace.small_degrees
