import AdS4CFT3.TwistedABJMActualNaturalAggregateAngleGauge
import AdS4CFT3.TwistedABJMActualNaturalArcLift

/-! # Actual enlarged natural arc count at fixed level

Original Weyl-distinct holonomies exclude repeated aggregate
integer labels. Combined with the sharp common center budget,
any distinct physical center-reduced active spectrum in this
full coherent arc injects into two N-element subsets of
N+ceil(k/2) integers. Thus the full enlarged arc's cardinal
growth is polynomial at fixed k. This is independent of all
matter-factor sign assumptions on the old principal chart.
No mixed/wall count, no signed pressure conclusion follows
from this alone.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_split_lower_label_injective(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)
    (n:CoeffIndex N→ℤ)(S:actualSplitCartanStrip θ w)(L:actualSplitIntegerLabel k η θ w n)
    (W:actualLogChartDistinct w):
    Function.Injective (fun i:Fin N=>n (.inl i)):=by
  intro i j H
  let σ:=Equiv.swap i j
  let π:Equiv.Perm (Fin N):=Equiv.refl _
  let v:=actualPrincipalWeylRelabel σ π w
  have A:actualSplitCartanStrip θ v:=actual_split_weyl_strip θ σ π w S
  have E:actualPrincipalWeylLabel σ π n=n:=by
    funext u
    cases u with
    | inl u=>exact actual_swap_equal_labels (fun i:Fin N=>n (.inl i)) i j H u
    | inr u=>rfl
  have V:actualSplitIntegerLabel k η θ v n:=by
    rw [←E]
    exact actual_split_weyl_label k η θ σ π w n L
  have F:v=w:=actual_split_cartan_rows_injective θ P Bal hk η A S
    (funext fun u=>(V u).trans (L u).symm)
  have P:=congrFun F (Sum.inl i)
  change w (.inl (σ i))=w (.inl i) at P
  rw [show σ i=j from Equiv.swap_apply_left i j] at P
  apply W.1
  change Complex.exp (w (.inl i))=Complex.exp (w (.inl j))
  rw [P]

theorem actual_split_upper_label_injective(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)
    (n:CoeffIndex N→ℤ)(S:actualSplitCartanStrip θ w)(L:actualSplitIntegerLabel k η θ w n)
    (W:actualLogChartDistinct w):
    Function.Injective (fun j:Fin N=>n (.inr j)):=by
  intro i j H
  let σ:Equiv.Perm (Fin N):=Equiv.refl _
  let π:=Equiv.swap i j
  let v:=actualPrincipalWeylRelabel σ π w
  have A:actualSplitCartanStrip θ v:=actual_split_weyl_strip θ σ π w S
  have E:actualPrincipalWeylLabel σ π n=n:=by
    funext u
    cases u with
    | inl u=>rfl
    | inr u=>exact actual_swap_equal_labels (fun j:Fin N=>n (.inr j)) i j H u
  have V:actualSplitIntegerLabel k η θ v n:=by
    rw [←E]
    exact actual_split_weyl_label k η θ σ π w n L
  have F:v=w:=actual_split_cartan_rows_injective θ P Bal hk η A S
    (funext fun u=>(V u).trans (L u).symm)
  have P:=congrFun F (Sum.inr i)
  change w (.inr (π i))=w (.inr i) at P
  rw [show π i=j from Equiv.swap_apply_left i j] at P
  apply W.2
  change Complex.exp (w (.inr i))=Complex.exp (w (.inr j))
  rw [P]


def actualSplitLabelSubsets(N k:ℕ):Finset (Finset (Fin (N+(k+1)/2))):=
  (Finset.univ:Finset (Fin (N+(k+1)/2))).powersetCard N

theorem actual_split_canonical_subset_count {A:Type*}[Fintype A]
    (hk:0<k)(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(i0:Fin N)(w:A→CoeffPoint N)
    (S:∀a,actualSplitCartanStrip θ (w a))(n:A→CoeffIndex N→ℤ)
    (L:∀a,actualSplitIntegerLabel k 0 θ (w a) (n a))
    (Regular:∀a,actualLogChartDistinct (w a))
    (Distinct:∀a b,actualPrincipalActiveWeylCenterRelated k (actualExpCartanLogPoint (w a))
        (actualExpCartanLogPoint (w b))→a=b):
    Fintype.card A≤(Nat.choose (N+(k+1)/2) N)^2∧Fintype.card A≤(N+1)^(2*((k+1)/2)):=by
  have H(a:A):∃r:ℤ,∀u,-(N:ℤ)+1≤n a u+r∧n a u+r≤((k:ℤ)+1)/2:=
    actual_split_centered_label_budget hk θ P Bal (w a) (S a) i0 (L a)
  choose r R using H
  have pos(a:A)(u:CoeffIndex N):0≤n a u+r a+(N:ℤ)-1:=by have :=(R a u).1;omega
  have bound(a:A)(u:CoeffIndex N):(n a u+r a+(N:ℤ)-1).toNat<N+(k+1)/2:=by
    have h:=Int.toNat_of_nonneg (pos a u)
    have U:= (R a u).2
    omega
  let code(a:A)(u:CoeffIndex N):Fin (N+(k+1)/2):=
    ⟨(n a u+r a+(N:ℤ)-1).toNat,bound a u⟩
  have eqcode(a b:A)(u v:CoeffIndex N)(E:code a u=code b v):n a u+r a=n b v+r b:=by
    have V:=congrArg Fin.val E
    change (n a u+r a+(N:ℤ)-1).toNat=(n b v+r b+(N:ℤ)-1).toNat at V
    have A:=Int.toNat_of_nonneg (pos a u)
    have B:=Int.toNat_of_nonneg (pos b v)
    omega
  have C1(a:A):Function.Injective (fun i:Fin N=>code a (.inl i)):=by
    intro i j E
    apply actual_split_lower_label_injective hk 0 θ P Bal (w a) (n a) (S a) (L a) (Regular a)
    exact add_right_cancel (eqcode a a (.inl i) (.inl j) E)
  have C2(a:A):Function.Injective (fun j:Fin N=>code a (.inr j)):=by
    intro i j E
    apply actual_split_upper_label_injective hk 0 θ P Bal (w a) (n a) (S a) (L a) (Regular a)
    exact add_right_cancel (eqcode a a (.inr i) (.inr j) E)
  let low(a:A):actualSplitLabelSubsets N k:=
    ⟨Finset.univ.image (fun i:Fin N=>code a (.inl i)),by
      unfold actualSplitLabelSubsets
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by rw [Finset.card_image_of_injective _ (C1 a)];simp⟩⟩
  let up(a:A):actualSplitLabelSubsets N k:=
    ⟨Finset.univ.image (fun j:Fin N=>code a (.inr j)),by
      unfold actualSplitLabelSubsets
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by rw [Finset.card_image_of_injective _ (C2 a)];simp⟩⟩
  let f(a:A):(actualSplitLabelSubsets N k)×(actualSplitLabelSubsets N k):=(low a,up a)
  have F:Function.Injective f:=by
    intro a b E
    have EL:Finset.univ.image (fun i:Fin N=>code a (.inl i))=
        Finset.univ.image (fun i:Fin N=>code b (.inl i)):=
      congrArg Subtype.val (congrArg Prod.fst E)
    have EU:Finset.univ.image (fun j:Fin N=>code a (.inr j))=
        Finset.univ.image (fun j:Fin N=>code b (.inr j)):=
      congrArg Subtype.val (congrArg Prod.snd E)
    obtain ⟨σ,LS⟩:=actual_equal_injective_label_sets_permutation _ _ (C1 a) (C1 b) EL
    obtain ⟨π,US⟩:=actual_equal_injective_label_sets_permutation _ _ (C2 a) (C2 b) EU
    apply Distinct a b
    apply actual_split_labels_imply_physical_center θ P Bal hk 0 (S b) (S a) (L b) (L a)
      σ π (r b-r a)
    intro u
    cases u with
    | inl i=>
      change n a (.inl i)=n b (.inl (σ i))+(r b-r a)
      have H:=eqcode a b (.inl i) (.inl (σ i)) (congrFun LS i)
      omega
    | inr j=>
      change n a (.inr j)=n b (.inr (π j))+(r b-r a)
      have H:=eqcode a b (.inr j) (.inr (π j)) (congrFun US j)
      omega
  have E:=Fintype.card_le_of_injective f F
  have C:Fintype.card (actualSplitLabelSubsets N k)=Nat.choose (N+(k+1)/2) N:=by
    rw [Fintype.card_coe]
    unfold actualSplitLabelSubsets
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  rw [Fintype.card_prod,C,←pow_two] at E
  refine ⟨E,E.trans ?_⟩
  rw [Nat.choose_symm_add]
  calc
    _≤((N+1)^((k+1)/2))^2:=Nat.pow_le_pow_left (Nat.choose_add_le_add_one_pow N ((k+1)/2)) _
    _=_:=by rw [←pow_mul,mul_comm]

theorem actual_split_forward_torus_orbit_count {A:Type*}[Fintype A]
    (hk:0<k)(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(i0:Fin N)(z:A→CoeffPoint N)
    (V:∀a,ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (z a))
    (S:∀a,actualForwardPointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (z a))
    (Distinct:∀a b,actualPrincipalActiveWeylCenterRelated k (z a) (z b)→a=b):
    Fintype.card A≤(Nat.choose (N+(k+1)/2) N)^2∧Fintype.card A≤(N+1)^(2*((k+1)/2)):=by
  have D:∀a u,z a u≠0:=by
    intro a u
    cases u with
    | inl i=>exact (V a).1.2.2.1.1 i
    | inr j=>exact (V a).1.2.2.1.2.1 j
  have G(a:A):∃w:CoeffPoint N,actualExpCartanLogPoint w=z a∧actualSplitCartanStrip θ w:=
    actual_forward_arc_has_natural_lift (actual_split_centered_parameters θ P Bal).1.2.1
      (actual_split_centered_parameters θ P Bal).1.2.2.2 i0 (z a) (D a) (S a)
  choose w E T using G
  have W(a:A):actualLogChartDistinct (w a):=by
    have Va:=V a
    rw [←E a] at Va
    exact ⟨Va.1.1,Va.1.2.1⟩
  have L(a:A):∃n,actualSplitIntegerLabel k 0 θ (w a) n:=by
    apply (actual_split_cartan_vacuum_iff_labels θ P Bal k 0 (w a) (T a)).mp
    rw [Complex.exp_zero,E a]
    exact (V a).1.2.2.2
  choose n nL using L
  exact actual_split_canonical_subset_count hk θ P Bal i0 w T n nL W (fun a b Q=>Distinct _ _ (by simpa only [E] using Q))

#print axioms actual_split_forward_torus_orbit_count
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
