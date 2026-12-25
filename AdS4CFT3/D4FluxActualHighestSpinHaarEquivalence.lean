import AdS4CFT3.D4FluxActualHighestSpinHopfEdge
import AdS4CFT3.D4FluxActualSpinContinuousSpectrumCharge
import AdS4CFT3.D4FluxActualPureHopfHaarSpan
import AdS4CFT3.D4FluxActualOrdinaryHaarDeckRank

/-! # The genuine highest-Hopf scalar to ordinary spinor linear equivalence

The actual scalar degree-n positive charge edge and ordinary spinor
degree-n maximal total charge n+2 edge are related by tensoring with
the completely occupied constant Weyl ket. The inverse reads that
one actual scalar component. Their entire genuine coefficient spaces
and round Haar images are linearly equivalent, not simply two
independently matching character dimensions. In particular the
actual highest ordinary spinor edge has rank choose(n+3,3).
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestSpinHaarEquivalence
open D4FluxActualHighestSpinHopfEdge (topKet top_iff highest_lift highest_null_factorization)
open D4FluxActualPureFockDiracSelection (ketField)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged coefficient_character)
open D4FluxActualScalarCubicHopfSelection (Charged)
open D4FluxActualScalarChargeCubicDictionary (exact_actual_charge)
open D4FluxActualTensorVectorHarmonic (H H_mem)
open D4FluxActualScalarSpinHarmonicCoupling (supported)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarRep_injective_hom scalarHaar_rep)
open D4FluxActualPureHopfHaarSpan (pureLayer pure_mem poly_charge_of_haar exact_rank)
open D4FluxActualScalarWeakLensTower (scalarRep_turn)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualSpinNullCharacter (toCart toNull cart_null null_cart)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse poly_right)
open D4FluxActualSpinDeckProjection (inverse_hom toNull_hom)
open D4FluxActualSpinDeckDiracCovariance (lift_agrees)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualOrdinaryHaarRankFromFischer (WeylHilbert negativeRep negative_inj)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem scalar_component)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxRaritaHopfPolynomialDirac (liftSubst)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaPolynomialGrades (hom)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

def scalarChargedSpace (n:ℕ):Submodule ℂ P where
  carrier:={f|Charged n f}
  zero_mem':=by intro t;simp
  add_mem':=by
    intro f g hf hg t
    rw [map_add,hf t,hg t,smul_add]
  smul_mem':=by
    intro a f hf t
    rw [map_smul,hf t,smul_comm]

def scalarTop (n:ℕ):Submodule ℂ P:=H n⊓scalarChargedSpace n
theorem scalarTop_mem (n:ℕ) (f:P):f∈scalarTop n↔f∈H n∧Charged n f:=Iff.rfl

def spinChargedSpace (q:ℤ):Submodule ℂ F where
  carrier:={f|totalCharged q f}
  zero_mem':=by intro t c s;simp
  add_mem':=by
    intro f g hf hg t c s
    change polyRotate t (f c s+g c s)=_ • (f c s+g c s)
    rw [map_add,hf t c s,hg t c s,smul_add]
  smul_mem':=by
    intro a f hf t c s
    change polyRotate t (a • f c s)=_ • (a • f c s)
    rw [map_smul,hf t c s,smul_comm]

def spinTop (n:ℕ):Submodule ℂ F:=MS false n⊓spinChargedSpace ((n:ℤ)+2)
theorem spinTop_mem (n:ℕ) (f:F):
    f∈spinTop n↔f∈MS false n∧totalCharged ((n:ℤ)+2) f:=Iff.rfl

def liftLinear : P→ₗ[ℂ]F where
  toFun:=ketField false topKet
  map_add' f g:=by
    funext c s
    by_cases E:c=false∧s=topKet <;>simp [ketField,E]
  map_smul' a f:=by
    funext c s
    by_cases E:c=false∧s=topKet <;>simp [ketField,E]

theorem lift_null_identity (f:P):
    liftSubst (ketField false topKet (polynomialInverse f))=liftLinear f:=by
  rw [lift_agrees]
  funext c s
  by_cases E:c=false∧s=topKet
  · obtain ⟨rfl,rfl⟩:=E
    change polynomialTransform (ketField false topKet (polynomialInverse f) false topKet)=_
    simp only [ketField,and_self,if_true,liftLinear,LinearMap.coe_mk,AddHom.coe_mk,poly_right]
  · change polynomialTransform (ketField false topKet (polynomialInverse f) c s)=_
    simp [ketField,E,liftLinear]

theorem lift_top (n:ℕ) (p:scalarTop n):liftLinear p.val∈spinTop n:=by
  have H:=(H_mem n _).mp p.2.1
  have h:=inverse_hom ((homogeneous_iff _ _).mp H.1)
  have Q:=(exact_actual_charge (n:ℤ) p.val).mp p.2.2
  have W:=highest_lift n h Q
  rw [lift_null_identity] at W
  apply (spinTop_mem n _).mpr
  refine ⟨(MS_mem false n _).mpr ⟨W.1,?_⟩,(coefficient_character _ _).mpr W.2⟩
  intro c hc s
  simp [liftLinear,ketField,hc]

def liftTop (n:ℕ):scalarTop n→ₗ[ℂ]spinTop n where
  toFun p:=⟨liftLinear p.val,lift_top n p⟩
  map_add' p q:=Subtype.ext (map_add liftLinear p.val q.val)
  map_smul' a p:=Subtype.ext (map_smul liftLinear a p.val)

theorem top_read (n:ℕ) (u:spinTop n):u.val false topKet∈scalarTop n:=by
  have h:=(HS_mem false n u.val).mp u.2.1.1
  apply (scalarTop_mem n _).mpr
  refine ⟨scalar_component n u.val h.1 false topKet,?_⟩
  intro t
  have Q:totalCharged ((n:ℤ)+2) u.val:=u.2.2
  have E:=Q t false topKet
  rw [(top_iff false topKet).mpr ⟨rfl,rfl⟩,add_sub_cancel_right] at E
  exact E

def readTop (n:ℕ):spinTop n→ₗ[ℂ]scalarTop n where
  toFun u:=⟨_,top_read n u⟩
  map_add' u v:=Subtype.ext rfl
  map_smul' a u:=Subtype.ext rfl

theorem read_lift (n:ℕ) (p:scalarTop n):readTop n (liftTop n p)=p:=by
  apply Subtype.ext
  change ketField false topKet p.val false topKet=p.val
  simp [ketField]

theorem lift_read (n:ℕ) (u:spinTop n):liftTop n (readTop n u)=u:=by
  have H:hom actual (n:ℂ) u.val:=((MS_mem false n u.val).mp u.2.1).1.1
  have Q:totalCharged ((n:ℤ)+2) u.val:=u.2.2
  have R:=highest_null_factorization (toNull_hom H) ((coefficient_character _ _).mp Q)
  have W:liftLinear (u.val false topKet)=u.val:=by
    rw [←lift_null_identity,lift_agrees]
    change toCart (ketField false topKet (toNull u.val false topKet))=u.val
    rw [←R.1,cart_null]
  exact Subtype.ext W

def parentEquiv (n:ℕ):scalarTop n≃ₗ[ℂ]spinTop n:=
  LinearEquiv.ofLinear (liftTop n) (readTop n) (LinearMap.ext (lift_read n)) (LinearMap.ext (read_lift n))

def scalarHaarTop (n:ℕ):scalarTop n→ₗ[ℂ]pureLayer n where
  toFun f:=⟨scalarRep f.val,(pure_mem _ _).mpr
    ⟨(scalarHaar_rep n _).mpr ⟨_,(H_mem _ _).mp f.2.1,rfl⟩,
      fun t=>by rw [scalarRep_turn,f.2.2 t,map_smul]⟩⟩
  map_add' f g:=Subtype.ext (map_add scalarRep f.val g.val)
  map_smul' a f:=Subtype.ext (map_smul scalarRep a f.val)

theorem scalarHaar_bijective (n:ℕ):Function.Bijective (scalarHaarTop n):=by
  constructor
  · intro f g E
    apply Subtype.ext
    apply scalarRep_injective_hom ((H_mem _ _).mp f.2.1).1 ((H_mem _ _).mp g.2.1).1
    exact congrArg (fun x:pureLayer n=>x.val) E
  · intro v
    obtain ⟨H,C⟩:v.val∈D4FluxActualHaarHarmonicOrthogonality.layer 0 n∧
        ∀t:ℝ,D4FluxActualHaarFormCircleAction.turn 0 t v.val=phase n t • v.val:=
      (pure_mem _ _).mp v.2
    obtain ⟨f,hf,E⟩:=(scalarHaar_rep n _).mp H
    have Q:Charged n f:=poly_charge_of_haar hf (by simpa only [E] using C)
    exact ⟨⟨f,⟨(H_mem _ _).mpr hf,Q⟩⟩,Subtype.ext E⟩

def scalarHaarEquiv (n:ℕ):scalarTop n≃ₗ[ℂ]pureLayer n:=
  LinearEquiv.ofBijective (scalarHaarTop n) (scalarHaar_bijective n)

theorem exact_top_rank (n:ℕ):Module.finrank ℂ (spinTop n)=(n+3).choose 3:=by
  rw [←(parentEquiv n).finrank_eq,(scalarHaarEquiv n).finrank_eq,exact_rank]

def spinHaarTop (n:ℕ):spinTop n→ₗ[ℂ]WeylHilbert:=
  (negativeRep false n).comp (Submodule.inclusion (show spinTop n≤MS false n from inf_le_left))

theorem spinHaar_inj (n:ℕ):Function.Injective (spinHaarTop n):=by
  intro u v E
  have W:((Submodule.inclusion (show spinTop n≤MS false n from inf_le_left)) u)=
      (Submodule.inclusion (show spinTop n≤MS false n from inf_le_left)) v:=
    negative_inj false n E
  exact Subtype.ext (congrArg (fun x:MS false n=>x.val) W)

theorem exact_actual_Haar_top_rank (n:ℕ):
    Module.finrank ℂ (LinearMap.range (spinHaarTop n))=(n+3).choose 3:=by
  rw [LinearMap.finrank_range_of_inj (spinHaar_inj n),exact_top_rank]

end D4FluxActualHighestSpinHaarEquivalence
#print axioms AdS4CFT3.D4FluxActualHighestSpinHaarEquivalence.exact_actual_Haar_top_rank
