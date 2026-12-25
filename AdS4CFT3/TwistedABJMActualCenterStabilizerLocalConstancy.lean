import AdS4CFT3.TwistedABJMActualDeterminantCenterMultiplicity
import AdS4CFT3.TwistedABJMStrictPrincipalSmoothOriginalEnumeration
/-! # Genuine center stabilizer is locally constant on an exhaustive regular germ

A genuine finite complete active Weyl enumeration has distinct
characteristic coefficients at its regular base. The finite
center rotation permutes the entire original active spectrum
and all characteristic coefficients are continuous. A rotated
branch cannot switch its matching branch locally: every other
base characteristic is distinct, and finite continuity-based
separation preserves that distinction. Thus every center
stabilizer predicate, and hence its actual multiplicity, is locally
constant along the enumerated regular branch. This uses actual
active center invariance, not a generic assumption of freeness,
and does not assert continuation through boundary degeneration. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}

def actualCenterCoefficientStabilizer(z:CoeffPoint N):Set (rootsOfUnity k ℂ):=
  {b|coefficientMap (actualCenterPoint (b.val:ℂ) z)=coefficientMap z}

theorem actual_center_coefficient_stabilizer_is_actual {τ:ℂ}{Y:Flavors}(z:ActiveOriginalPoint N k τ Y):
    actualCenterCoefficientStabilizer (k:=k) z.val=
      (ActualCenterStabilizer (Quotient.mk (activeWeylSetoid N k τ Y) z):Set (rootsOfUnity k ℂ)):=by
  ext b
  change coefficientMap (actualCenterPoint (b.val:ℂ) z.val)=coefficientMap z.val↔
    b•(Quotient.mk (activeWeylSetoid N k τ Y) z)=Quotient.mk (activeWeylSetoid N k τ Y) z
  let z':ActiveOriginalPoint N k τ Y:=actualCenterActiveRoot (Units.ne_zero b.val) (actual_center_root_phase b) z
  change coefficientMap z'.val=coefficientMap z.val↔
    Quotient.mk (activeWeylSetoid N k τ Y) z'=Quotient.mk (activeWeylSetoid N k τ Y) z
  constructor
  · intro E
    exact Quotient.sound E
  · intro E
    exact Quotient.exact E

theorem actual_center_coefficient_continuousAt {J:Type*}[TopologicalSpace J]{t₀:J}
    {zt:J→CoeffPoint N}(C:ContinuousAt zt t₀)(b:ℂ):
    ContinuousAt (fun t=>coefficientMap (actualCenterPoint b (zt t))) t₀:=by
  have E:ContinuousAt (fun t=>actualCenterPoint b (zt t)) t₀:=by
    apply continuousAt_pi.mpr
    intro a
    exact continuousAt_const.mul ((continuous_apply a).continuousAt.comp C)
  exact (coefficient_map_contDiff N).continuous.continuousAt.comp E

theorem actual_center_branch_match_germ_constant {I J:Type*}[Fintype I][TopologicalSpace J]{t₀:J}
    {Yt:J→Flavors}{τt:J→ℂ}(zt:I→J→CoeffPoint N)(C:∀i:I,ContinuousAt (zt i) t₀)
    (C0:Function.Injective (fun i:I=>coefficientMap (zt i t₀)))
    (Enum:∀ᶠt in 𝓝 t₀,∃A:∀i:I,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t),
      Function.Bijective (fun i:I=>(Quotient.mk (activeWeylSetoid N k (τt t) (Yt t))
        (⟨zt i t,A i⟩:ActiveOriginalPoint N k (τt t) (Yt t)))))
    (b:rootsOfUnity k ℂ)(i j:I)
    (E0:coefficientMap (actualCenterPoint (b.val:ℂ) (zt i t₀))=coefficientMap (zt j t₀)):
    ∀ᶠt in 𝓝 t₀,coefficientMap (actualCenterPoint (b.val:ℂ) (zt i t))=coefficientMap (zt j t):=by
  let f:J→CoeffPoint N:=fun t=>coefficientMap (actualCenterPoint (b.val:ℂ) (zt i t))
  let g(q:I)(t:J):CoeffPoint N:=coefficientMap (zt q t)
  have F:ContinuousAt f t₀:=actual_center_coefficient_continuousAt (C i) b.val
  have G(q:I):ContinuousAt (g q) t₀:=(coefficient_map_contDiff N).continuous.continuousAt.comp (C q)
  have E:f t₀=g j t₀:=E0
  have Separ(q:I):∀ᶠt in 𝓝 t₀,q≠j→f t≠g q t:=by
    by_cases h:q=j
    · exact .of_forall fun t Q=>False.elim (Q h)
    · have NE:f t₀≠g q t₀:=fun E'=>h (C0 (E'.symm.trans E))
      have W:= (F.sub (G q)).eventually_ne (y:=0) (sub_ne_zero.mpr NE)
      exact W.mono (fun _ Q _=>sub_ne_zero.mp Q)
  have AllSepar:∀ᶠt in 𝓝 t₀,∀q:I,q≠j→f t≠g q t:=eventually_all.mpr Separ
  filter_upwards [Enum,AllSepar] with t Enum Separ'
  obtain ⟨A,bij⟩:=Enum
  let zi:ActiveOriginalPoint N k (τt t) (Yt t):=⟨zt i t,A i⟩
  let zb:=actualCenterActiveRoot (Units.ne_zero b.val) (actual_center_root_phase b) zi
  obtain ⟨q,Q⟩:=bij.surjective (Quotient.mk (activeWeylSetoid N k (τt t) (Yt t)) zb)
  have E':g q t=f t:=Quotient.exact Q
  by_cases eq:q=j
  · simpa only [eq] using E'.symm
  · exact False.elim ((Separ' q eq) E'.symm)

theorem actual_center_branch_stabilizer_germ_constant(hk:0<k){I J:Type*}[Fintype I][TopologicalSpace J]{t₀:J}
    {Yt:J→Flavors}{τt:J→ℂ}(zt:I→J→CoeffPoint N)(C:∀i:I,ContinuousAt (zt i) t₀)
    (C0:Function.Injective (fun i:I=>coefficientMap (zt i t₀)))
    (Enum:∀ᶠt in 𝓝 t₀,∃A:∀i:I,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t),
      Function.Bijective (fun i:I=>(Quotient.mk (activeWeylSetoid N k (τt t) (Yt t))
        (⟨zt i t,A i⟩:ActiveOriginalPoint N k (τt t) (Yt t)))))
    (i:I):
    ∀ᶠt in 𝓝 t₀,actualCenterCoefficientStabilizer (k:=k) (zt i t)=
      actualCenterCoefficientStabilizer (k:=k) (zt i t₀):=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  have E(b:rootsOfUnity k ℂ):∀ᶠt in 𝓝 t₀,
    (coefficientMap (actualCenterPoint (b.val:ℂ) (zt i t))=coefficientMap (zt i t))↔
    (coefficientMap (actualCenterPoint (b.val:ℂ) (zt i t₀))=coefficientMap (zt i t₀)):=by
    by_cases H:coefficientMap (actualCenterPoint (b.val:ℂ) (zt i t₀))=coefficientMap (zt i t₀)
    · exact (actual_center_branch_match_germ_constant zt C C0 Enum b i i H).mono
        (fun t T=>⟨fun _=>H,fun _=>T⟩)
    · have F:=actual_center_coefficient_continuousAt (C i) b.val
      have G:ContinuousAt (fun t=>coefficientMap (zt i t)) t₀:=(coefficient_map_contDiff N).continuous.continuousAt.comp (C i)
      have W:=(F.sub G).eventually_ne (y:=0) (sub_ne_zero.mpr H)
      exact W.mono (fun t T=>⟨fun E=>False.elim ((sub_ne_zero.mp T) E),fun E=>False.elim (H E)⟩)
  have All:∀ᶠt in 𝓝 t₀,∀b:rootsOfUnity k ℂ,
    (coefficientMap (actualCenterPoint (b.val:ℂ) (zt i t))=coefficientMap (zt i t))↔
    (coefficientMap (actualCenterPoint (b.val:ℂ) (zt i t₀))=coefficientMap (zt i t₀)):=eventually_all.mpr E
  exact All.mono fun t T=>Set.ext T

theorem actual_center_branch_multiplicity_germ_constant(hk:0<k){I J:Type*}[Fintype I][TopologicalSpace J]{t₀:J}
    {Yt:J→Flavors}{τt:J→ℂ}(zt:I→J→CoeffPoint N)(C:∀i:I,ContinuousAt (zt i) t₀)
    (C0:Function.Injective (fun i:I=>coefficientMap (zt i t₀)))
    (A0:∀i:I,ActiveOriginalVacuum k (τt t₀) (Yt t₀) (zt i t₀))
    (Enum:∀ᶠt in 𝓝 t₀,∃A:∀i:I,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t),
      Function.Bijective (fun i:I=>(Quotient.mk (activeWeylSetoid N k (τt t) (Yt t))
        (⟨zt i t,A i⟩:ActiveOriginalPoint N k (τt t) (Yt t)))))
    (i:I):
    ∀ᶠt in 𝓝 t₀,∀A:ActiveOriginalVacuum k (τt t) (Yt t) (zt i t),
      Nat.card (MulAction.orbit (rootsOfUnity k ℂ)
        (Quotient.mk (activeWeylSetoid N k (τt t) (Yt t)) (⟨zt i t,A⟩:ActiveOriginalPoint N k (τt t) (Yt t))))=
      Nat.card (MulAction.orbit (rootsOfUnity k ℂ)
        (Quotient.mk (activeWeylSetoid N k (τt t₀) (Yt t₀)) (⟨zt i t₀,A0 i⟩:ActiveOriginalPoint N k (τt t₀) (Yt t₀)))):=by
  filter_upwards [actual_center_branch_stabilizer_germ_constant hk zt C C0 Enum i] with t E
  intro A
  let zi:ActiveOriginalPoint N k (τt t) (Yt t):=⟨zt i t,A⟩
  let z0:ActiveOriginalPoint N k (τt t₀) (Yt t₀):=⟨zt i t₀,A0 i⟩
  rw [actual_center_block_card_is_level_div_stabilizer hk,actual_center_block_card_is_level_div_stabilizer hk]
  have E':(ActualCenterStabilizer (Quotient.mk _ zi):Set (rootsOfUnity k ℂ))=
      (ActualCenterStabilizer (Quotient.mk _ z0):Set (rootsOfUnity k ℂ)):=by
    rw [←actual_center_coefficient_stabilizer_is_actual zi,←actual_center_coefficient_stabilizer_is_actual z0]
    exact E
  exact congrArg (fun S:Set (rootsOfUnity k ℂ)=>k/Nat.card S) E'

#print axioms actual_center_branch_stabilizer_germ_constant
#print axioms actual_center_branch_multiplicity_germ_constant
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
