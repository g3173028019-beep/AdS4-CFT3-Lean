import AdS4CFT3.D4VacuumEdgeTorus

/-! # Finite-rank color flow and Chern–Simons dressing for matrix letters

An oriented actual matrix entry, or the reversed conjugate entry, has the same
oriented color character under the residual diagonal torus of a brane vacuum.
Products of such entries transform with their signed incidence at each color.
A standard CS flux input supplies charge k(m_L-m_R): a torus singlet exists at
the charge level precisely when every net incidence is divisible by k. This is
a necessary gauge-selection rule, not existence of a monopole in a given
interacting spectrum and not sufficiency for invariance under nonabelian color.
-/
noncomputable section
namespace AdS4CFT3.D4VacuumPhysicalEdgeDressing
open D4VacuumEdgeTorus (cartan charge)
open D4VacuumBiunitaryHessian (transform)
open D4VacuumMatterVariation (Field)
abbrev Weight (n : ℕ) := Fin n → ℤ
def character {n : ℕ} (q:Weight n) (g:Fin n→Circle) : Circle := ∏ a,g a^q a

theorem character_zero {n : ℕ} (g:Fin n→Circle) : character (0:Weight n) g=1 := by simp [character]
theorem character_add {n : ℕ} (q r:Weight n) (g:Fin n→Circle) :
    character (q+r) g=character q g * character r g := by simp [character,zpow_add,Finset.prod_mul_distrib]
theorem character_neg {n : ℕ} (q:Weight n) (g:Fin n→Circle) :
    character (-q) g=(character q g)⁻¹ := by simp [character,Finset.prod_inv_distrib]
def atColor {n : ℕ} (a:Fin n) (p:ℤ) : Weight n :=fun v=>if v=a then p else 0
theorem eval_color {n : ℕ} (a:Fin n) (p:ℤ) (g:Fin n→Circle) :
    character (atColor a p) g=(g a)^p := by simp [character,atColor,apply_ite]
def localized {n : ℕ} (a:Fin n) (z:Circle) : Fin n→Circle:=fun v=>if v=a then z else 1
theorem eval_local {n : ℕ} (q:Weight n) (a:Fin n) (z:Circle) :
    character q (localized a z)=z^(q a) := by simp [character,localized,apply_ite]
theorem faithful_int (p:ℤ) (h:∀z:Circle,z^p=1) : p=0 := by
  by_contra hn
  let d:=p.natAbs+1
  haveI : NeZero d:=⟨by simp [d]⟩
  have div:((d:ℕ):ℤ)∣p:=(ABJM.residual_int_character_iff d p).mp (fun z=>by
    simpa only [←Circle.coe_zpow,Circle.coe_eq_one] using h z.val)
  have less:=Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (show d∣p.natAbs by simpa using Int.natAbs_dvd_natAbs.mpr div)
  dsimp [d] at less;omega

theorem complete {n : ℕ} (q:Weight n) : (∀g,character q g=1) ↔ q=0 := by
  constructor
  · intro h;funext a;apply faithful_int;intro z
    simpa only [eval_local] using h (localized a z)
  · rintro rfl;exact character_zero

structure Letter (n : ℕ) where
  flavor : Fin 4
  src : Fin n
  dst : Fin n
  dagger : Bool
def value {n : ℕ} (e:Letter n) (Y:Field n) : ℂ :=
  if e.dagger then star (Y e.flavor e.dst e.src) else Y e.flavor e.src e.dst
def incidence {n : ℕ} (i j:Fin n) : Weight n := atColor i 1-atColor j 1
theorem weight_charge {n : ℕ} (g:Fin n→Circle) (i j:Fin n) :
    (character (incidence i j) g:ℂ)=charge g i j := by
  rw [incidence,sub_eq_add_neg,character_add,character_neg,eval_color,eval_color]
  simp only [zpow_one,Circle.coe_mul,Circle.coe_inv_eq_conj,charge,Complex.star_def]
theorem letter_covariant {n : ℕ} (e:Letter n) (Y:Field n) (g:Fin n→Circle) :
    value e (transform (cartan g) Y)=(character (incidence e.src e.dst) g:ℂ)*value e Y := by
  rw [weight_charge];unfold value;split
  · rw [D4VacuumEdgeTorus.acts,star_mul,D4VacuumEdgeTorus.reversed,mul_comm]
  · apply D4VacuumEdgeTorus.acts

def boundary {n : ℕ} : List (Letter n)→Weight n
  | []=>0
  | e::es=>incidence e.src e.dst+boundary es
def word {n : ℕ} : List (Letter n)→Field n→ℂ
  | [],_=>1
  | e::es,Y=>value e Y*word es Y
theorem word_covariant {n : ℕ} (es:List (Letter n)) (Y:Field n) (g:Fin n→Circle) :
    word es (transform (cartan g) Y)=(character (boundary es) g:ℂ)*word es Y := by
  induction es with
  | nil=>simp [word,boundary,character_zero]
  | cons e es ih=>rw [word,word,boundary,character_add,Circle.coe_mul,letter_covariant,ih];ring

def flux {n : ℕ} (k:ℤ) (left right:Weight n):Weight n:=fun p=>k*(left p-right p)
def Singlet {n : ℕ} (k:ℤ) (q left right : Weight n):Prop:=∀g,character q g*character (flux k left right) g=1
theorem gauss {n : ℕ} (k:ℤ) (q left right : Weight n) :
    Singlet k q left right ↔ ∀p,q p+k*(left p-right p)=0 := by
  unfold Singlet;simpa only [←character_add,complete,funext_iff,Pi.add_apply,Pi.zero_apply,flux]

theorem dressable {n : ℕ} (k:ℤ) (q:Weight n) :
    (∃left right,Singlet k q left right) ↔ ∀p,k∣q p := by
  constructor
  · rintro ⟨a,b,h⟩ p;have e:=(gauss ..).mp h p
    exact ⟨b p-a p,by linear_combination e⟩
  · intro h;choose d hd using h
    refine ⟨0,d,(gauss ..).mpr ?_⟩;intro p;simp only [Pi.zero_apply,zero_sub];rw [hd];ring

def bundle {n : ℕ} (i j:Fin n) (p:ℤ) : Weight n := atColor i p-atColor j p
theorem same_direction {n : ℕ} {i j:Fin n} (ne:i≠j) (p k:ℤ) :
    (∃a b,Singlet k (bundle i j p) a b) ↔ k∣p := by
  rw [dressable];constructor
  · intro h;simpa [bundle,atColor,ne] using h i
  · intro h v;dsimp [bundle,atColor];split_ifs <;> simp_all

theorem closed_pair {n : ℕ} (i j:Fin n) : incidence i j+incidence j i=0 := by
  unfold incidence;abel
theorem join_edges {n : ℕ} (i j k:Fin n) : incidence i j+incidence j k=incidence i k := by
  unfold incidence;abel

/-- Any nonzero value of a genuine tensor-product word detects its character;
thus the charge selection rule is necessary for an invariant dressed word
and not just the sufficient direction from assigning signs to arrows. -/
theorem detectable {n : ℕ} (es:List (Letter n)) (Y:Field n) (hy:word es Y≠0)
    (k:ℤ) (left right:Weight n) :
    (∀g, (character (flux k left right) g:ℂ)*word es (transform (cartan g) Y)=word es Y) ↔
      Singlet k (boundary es) left right := by
  constructor
  · intro h g
    have e:=h g;rw [word_covariant,←mul_assoc] at e
    have u:=mul_right_cancel₀ hy (e.trans (one_mul _).symm)
    exact Circle.coe_eq_one.mp (by simpa only [Circle.coe_mul,mul_comm] using u)
  · intro h g;rw [word_covariant,←mul_assoc,mul_comm (character (flux k left right) g:ℂ)]
    have e:=congrArg (fun z:Circle=>(z:ℂ)) (h g)
    rw [Circle.coe_mul,Circle.coe_one] at e;rw [e,one_mul]

end AdS4CFT3.D4VacuumPhysicalEdgeDressing
#print axioms AdS4CFT3.D4VacuumPhysicalEdgeDressing.detectable
#print axioms AdS4CFT3.D4VacuumPhysicalEdgeDressing.same_direction
