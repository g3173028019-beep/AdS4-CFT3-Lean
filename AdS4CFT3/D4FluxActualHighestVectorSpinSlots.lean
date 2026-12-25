import AdS4CFT3.D4FluxActualHighestVectorSpinTangentAlgebra
import AdS4CFT3.D4FluxActualHighestSpinHaarEquivalence
import AdS4CFT3.D4FluxActualVectorSpinContinuousCharge

/-! # Actual highest vector-spinor slot decomposition

An actual homogeneous ordinary spinor of degree n cannot carry
total Hopf charge above n+2. Thus at total vector-spinor charge
n+3 the negative null vector slots are zero and every positive
slot is exactly the actual ordinary maximal edge. In the genuine
vector coframe this is four copies of the highest scalar coefficient
space times the unique fully occupied Weyl ket. Construct the
actual linear isomorphism in both directions, before imposing the
physical Cartesian tangency equation. No assumed spin branching
multiplicity enters the construction.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestVectorSpinSlots
open D4FluxActualHighestVectorSpinTangentAlgebra (nullTop nullTop_mem support_iff nullTop_rank)
open D4FluxActualHighestSpinHopfEdge (topKet highest_lift highest_null_factorization polynomial_upper fock_upper)
open D4FluxActualHighestSpinHaarEquivalence (spinChargedSpace)
open D4FluxActualPureFockDiracSelection (ketField)
open D4FluxActualVectorSpinContinuousCharge (vectorCharged vector_charge_iff)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged coefficient_character)
open D4FluxActualSpinVectorSlotCoordinates (readMono writeMono readSlots writeSlots mono_read_formula mono_write_formula mono_read_write mono_write_read)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values)
open D4FluxActualSpinNullCharacter (toNull toCart null_cart cart_null)
open D4FluxActualSpinDeckProjection (toNull_hom)
open D4FluxActualSpinDeckDiracCovariance (lift_agrees)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualNullCoframeTransform (weight positive evenAxis plane positive_even plane_even axis_cases)
open D4FluxActualFermionCentralCharacter (character fockWeight)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_apply)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaPolynomialGrades (hom)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

theorem excess_charge_zero {n:ℕ} {q:ℤ} {f:F}
    (H:hom actual (n:ℂ) f) (Q:totalCharged q f) (h:(n:ℤ)+2<q):f=0:=by
  have N:=toNull_hom H
  have C: D4FluxActualScalarSpinChargeCoupling.charged q (toNull f):=
    (coefficient_character _ _).mp Q
  have Z:toNull f=0:=by
    funext b s
    apply MvPolynomial.ext
    intro e
    change (toNull f b s).coeff e=0
    by_contra T
    have E:e.degree=n:=by
      rw [Finsupp.degree_eq_weight_one]
      exact (actual_hom_iff _ _).mp N b s T
    have W:=polynomial_upper e
    have R:=fock_upper b s
    have S:=C b s e T
    unfold character at S
    rw [E] at W
    omega
  rw [←cart_null f,Z,map_zero]

def ketLift (n:ℕ):nullTop n→ₗ[ℂ]MS false n where
  toFun f:=⟨liftSubst (ketField false topKet f.val),by
    have H:=(nullTop_mem n f.val).mp f.2
    have W:=highest_lift n H.1 ((support_iff H.1).mp H.2)
    apply (MS_mem false n _).mpr
    exact ⟨W.1,by intro c J t;simp [lift_apply,ketField,J]⟩⟩
  map_add' f g:=by
    apply Subtype.ext
    change liftSubst (ketField false topKet (f.val+g.val))=_
    have E:ketField false topKet (f.val+g.val)=
        ketField false topKet f.val+ketField false topKet g.val:=by
      funext c t
      by_cases H:c=false∧t=topKet <;>simp [ketField,H]
    rw [E,map_add];rfl
  map_smul' a f:=by
    apply Subtype.ext
    change liftSubst (ketField false topKet (a • f.val))=_
    have E:ketField false topKet (a • f.val)=a • ketField false topKet f.val:=by
      funext c t
      by_cases H:c=false∧t=topKet <;>simp [ketField,H]
    rw [E,map_smul];rfl

theorem ketLift_charge (n:ℕ) (f:nullTop n):totalCharged ((n:ℤ)+2) (ketLift n f).val:=by
  have H:=(nullTop_mem n f.val).mp f.2
  exact (coefficient_character _ _).mpr (highest_lift n H.1 ((support_iff H.1).mp H.2)).2

def vectorTopSource (n:ℕ):Submodule ℂ (MonoVector false n) where
  carrier:={w|∀i:Axis,totalCharged ((n:ℤ)+3-weight i) (readMono false n w i).val}
  zero_mem':=by intro i t c s;simp
  add_mem':=by
    intro u v hu hv i
    have H:(readMono false n (u+v) i).val=
        (readMono false n u i).val+(readMono false n v i).val:=by rw [map_add];rfl
    rw [H]
    exact (spinChargedSpace _).add_mem (hu i) (hv i)
  smul_mem':=by
    intro a u hu i
    have H:(readMono false n (a • u) i).val=a • (readMono false n u i).val:=by rw [map_smul];rfl
    rw [H]
    exact (spinChargedSpace _).smul_mem a (hu i)

theorem vectorTopSource_mem (n:ℕ) (w:MonoVector false n):
    w∈vectorTopSource n↔vectorCharged ((n:ℤ)+3) (values false n w):=by
  rw [vector_charge_iff]
  constructor
  · intro H i
    have Q:=H i
    rw [←mono_read_formula]
    exact Q
  · intro H i
    rw [show (readMono false n w i).val=readSlots (values false n w) i from
      congrFun (mono_read_formula false n w) i]
    exact H i

def slots (n:ℕ):(Fin 4→nullTop n)→ₗ[ℂ]MonoVector false n where
  toFun w i:=if positive i then ketLift n (w (plane i)) else 0
  map_add' u v:=by
    funext i
    by_cases H:positive i=true <;>simp [H]
  map_smul' a u:=by
    funext i
    by_cases H:positive i=true <;>simp [H]

theorem slots_charged (n:ℕ) (w:Fin 4→nullTop n) (i:Axis):
    totalCharged ((n:ℤ)+3-weight i) (slots n w i).val:=by
  by_cases H:positive i=true
  · have E:(n:ℤ)+3-weight i=(n:ℤ)+2:=by simp [weight,H];ring
    simpa only [slots,LinearMap.coe_mk,AddHom.coe_mk,if_pos H,E] using ketLift_charge n (w (plane i))
  · have E:(slots n w i).val=0:=by simp [slots,H]
    rw [E]
    intro t c s
    simp

def assembleTop (n:ℕ):(Fin 4→nullTop n)→ₗ[ℂ]vectorTopSource n where
  toFun u:=⟨writeMono false n (slots n u),by
    intro i
    rw [mono_read_write]
    exact slots_charged n u i⟩
  map_add' u v:=Subtype.ext (by simp)
  map_smul' a u:=Subtype.ext (by simp)

theorem slot_parent (n:ℕ) (w:vectorTopSource n) (a:Fin 4):
    toNull (readMono false n w.val (evenAxis a)).val false topKet∈nullTop n:=by
  let v:= (readMono false n w.val (evenAxis a)).val
  have H:hom actual (n:ℂ) v:=((MS_mem false n _).mp (readMono false n w.val (evenAxis a)).2).1.1
  have N:=toNull_hom H
  have Q:=w.2 (evenAxis a)
  rw [D4FluxActualNullCoframeTransform.weight_even,show (n:ℤ)+3-1=(n:ℤ)+2 by ring] at Q
  have W:=highest_null_factorization N ((coefficient_character _ _).mp Q)
  have U:(toNull v false topKet).IsHomogeneous n:=(actual_hom_iff _ _).mp N false topKet
  exact (nullTop_mem n _).mpr ⟨U,(support_iff U).mpr W.2⟩

def readTop (n:ℕ):vectorTopSource n→ₗ[ℂ](Fin 4→nullTop n) where
  toFun w a:=⟨toNull (readMono false n w.val (evenAxis a)).val false topKet,slot_parent n w a⟩
  map_add' u v:=by
    funext a
    apply Subtype.ext
    change toNull (readMono false n (u.val+v.val) (evenAxis a)).val false topKet=_
    rw [map_add]
    change toNull ((readMono false n u.val (evenAxis a)).val+(readMono false n v.val (evenAxis a)).val) false topKet=_
    rw [map_add];rfl
  map_smul' r u:=by
    funext a
    apply Subtype.ext
    change toNull (readMono false n (r • u.val) (evenAxis a)).val false topKet=_
    rw [map_smul]
    change toNull (r • (readMono false n u.val (evenAxis a)).val) false topKet=_
    rw [map_smul];rfl

theorem read_assemble (n:ℕ) (u:Fin 4→nullTop n):
    readTop n (assembleTop n u)=u:=by
  funext a
  apply Subtype.ext
  change toNull (readMono false n (writeMono false n (slots n u)) (evenAxis a)).val false topKet=_
  rw [mono_read_write]
  change toNull ((if positive (evenAxis a) then ketLift n (u (plane (evenAxis a))) else 0):MS false n).val false topKet=_
  rw [if_pos (positive_even a),plane_even]
  change toNull (liftSubst (ketField false topKet (u a).val)) false topKet=_
  rw [lift_agrees,null_cart]
  simp [ketField]

theorem assemble_read (n:ℕ) (w:vectorTopSource n):
    assembleTop n (readTop n w)=w:=by
  apply Subtype.ext
  change writeMono false n (slots n (readTop n w))=w.val
  apply (show Function.Injective (readMono false n) from by
    intro u v E
    rw [←mono_write_read false n u,←mono_write_read false n v,E])
  rw [mono_read_write]
  funext i
  apply Subtype.ext
  let v:= (readMono false n w.val i).val
  have H:hom actual (n:ℂ) v:=((MS_mem false n _).mp (readMono false n w.val i).2).1.1
  have Q:=w.2 i
  by_cases J:positive i=true
  · have K:evenAxis (plane i)=i:=by simpa [J] using axis_cases i
    have E:(n:ℤ)+3-weight i=(n:ℤ)+2:=by simp [weight,J];ring
    rw [E] at Q
    have W:=highest_null_factorization (toNull_hom H) ((coefficient_character _ _).mp Q)
    change ((if positive i then ketLift n (readTop n w (plane i)) else 0):MS false n).val=v
    rw [if_pos J]
    change liftSubst (ketField false topKet (toNull (readMono false n w.val (evenAxis (plane i))).val false topKet))=v
    rw [K]
    change liftSubst (ketField false topKet (toNull v false topKet))=v
    rw [←W.1,lift_agrees,cart_null]
  · have E:(n:ℤ)+3-weight i=(n:ℤ)+4:=by simp [weight,J];ring
    rw [E] at Q
    have Z:=excess_charge_zero H Q (by omega)
    change ((if positive i then ketLift n (readTop n w (plane i)) else 0):MS false n).val=v
    rw [if_neg J]
    exact Z.symm

def vectorParentEquiv (n:ℕ):(Fin 4→nullTop n)≃ₗ[ℂ]vectorTopSource n:=
  LinearEquiv.ofLinear (assembleTop n) (readTop n) (LinearMap.ext (assemble_read n)) (LinearMap.ext (read_assemble n))

theorem vector_top_rank (n:ℕ):Module.finrank ℂ (vectorTopSource n)=4*(n+3).choose 3:=by
  rw [←(vectorParentEquiv n).finrank_eq,Module.finrank_pi_fintype]
  simp [nullTop_rank]

end D4FluxActualHighestVectorSpinSlots
#print axioms AdS4CFT3.D4FluxActualHighestVectorSpinSlots.vectorParentEquiv
