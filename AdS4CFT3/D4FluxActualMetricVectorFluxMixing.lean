import AdS4CFT3.D4FluxActualRoundCoexactVectorRanks
import AdS4CFT3.D4FluxActualWeakHodgeLaplaceSpectrum

/-! # Coupled metric/C₃ vector mass branches with actual one-form angular eigenvalue

Use the standard local linearized Freund–Rubin mixed Einstein
and Maxwell equations on a true internal coexact one-form Y.
In units R=1, the external FR flux is f=6. The mixed metric
one-form B and external two-form potential have Hodge-dual
one-form V (its external field strength). The Einstein
cross equation has K B+(λ−12)B−6V=0: the angular rough
one-form shift −6, external Ricci shift, FR stress variation
combine to λ−12 in the de Rham kinetic convention K=δd.
The Maxwell cross equation after exterior Hodge dualization is
K V+λV+6 K B=0, with orientation fixed by the sign of V.
These standard local equations are the explicit physical
input of this module, not an asserted unproved complete
nonlinear reduction. The genuine angular λ is determined
by the checked Haar polynomial one-form spectrum, not a
mass fit. An exact invertible row/field transformation gives
the light and heavy Proca equations including the massless
Killing-vector endpoint n=0, where dividing by n would fail. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualMetricVectorFluxMixing
open D4FluxActualCoexactFormLayers (Source coexactLayer eigenvalue actual_source_laplace)
open D4FluxActualWeakHodgeLaplaceSpectrum (frequency)
open D4FluxActualRoundCoexactVectorRanks (oneform_multiplicity)
variable {E:Type*} [AddCommGroup E] [Module ℝ E]

/-- The genuine one-form homogeneous degree is ℓ=n+1. -/
def angular (n:ℕ):ℝ:=frequency n 1
def a (n:ℕ):ℝ:=angular n-12
def light (n:ℕ):ℝ:=(n:ℝ)*(n+2)
def heavy (n:ℕ):ℝ:=((n:ℝ)+8)*(n+6)
theorem angular_formula (n:ℕ):angular n=((n:ℝ)+2)*(n+6):=by unfold angular frequency;ring
theorem a_formula (n:ℕ):a n=(n:ℝ)*(n+8):=by unfold a;rw [angular_formula];ring
theorem angular_eigen_cast (n:ℕ):(angular n:ℂ)=eigenvalue n 1:=by
  rw [angular_formula]
  unfold eigenvalue
  push_cast
  ring

def einstein (K:E→ₗ[ℝ] E) (n:ℕ) (B V:E):E:=K B+a n • B-(6:ℝ) • V
def maxwell (K:E→ₗ[ℝ] E) (n:ℕ) (B V:E):E:=K V+angular n • V+(6:ℝ) • K B
def rowTwo (K:E→ₗ[ℝ] E) (n:ℕ) (B V:E):E:=K V-(6*a n) • B+(angular n+36) • V
theorem row_operation (K:E→ₗ[ℝ] E) (n:ℕ) (B V:E):
    rowTwo K n B V=maxwell K n B V-(6:ℝ) • einstein K n B V:=by
  unfold rowTwo maxwell einstein
  module
theorem row_equivalent (K:E→ₗ[ℝ] E) (n:ℕ) (B V:E):
    (einstein K n B V=0∧maxwell K n B V=0)↔einstein K n B V=0∧rowTwo K n B V=0:=by
  rw [row_operation]
  constructor
  · rintro ⟨h,g⟩;rw [h,g];simp
  · rintro ⟨h,g⟩;rw [h,smul_zero,sub_zero] at g;exact ⟨h,g⟩

def lightField (n:ℕ) (B V:E):E:=B+(1/((n:ℝ)+8)) • V
def heavyField (n:ℕ) (B V:E):E:=(n:ℝ) • B-V
def proca (K:E→ₗ[ℝ] E) (mu:ℝ) (B:E):E:=K B+mu • B

theorem light_diagonal (K:E→ₗ[ℝ] E) (n:ℕ) (B V:E):
    proca K (light n) (lightField n B V)=einstein K n B V+
      (1/((n:ℝ)+8)) • rowTwo K n B V:=by
  let g:ℝ:=1/((n:ℝ)+8)
  have N:(n:ℝ)+8≠0:=by positivity
  have A:a n-g*(6*a n)=light n:=by
    unfold g;rw [a_formula];unfold light;field_simp [N];ring
  have C: -6+g*(angular n+36)=light n*g:=by
    unfold g;rw [angular_formula];unfold light;field_simp [N];ring
  calc
    _=K B+g • K V+light n • B+(light n*g) • V:=by
      unfold proca lightField
      change K (B+g • V)+light n • (B+g • V)=_
      simp only [map_add,map_smul,smul_add,smul_smul]
      module
    _=K B+g • K V+(a n-g*(6*a n)) • B+(-6+g*(angular n+36)) • V:=by rw [A,C]
    _=_:=by
      unfold einstein rowTwo
      change _=(K B+a n • B-(6:ℝ) • V)+g • (K V-(6*a n) • B+(angular n+36) • V)
      module
theorem heavy_diagonal (K:E→ₗ[ℝ] E) (n:ℕ) (B V:E):
    proca K (heavy n) (heavyField n B V)=(n:ℝ) • einstein K n B V-rowTwo K n B V:=by
  unfold proca heavyField einstein rowTwo heavy
  rw [a_formula,angular_formula]
  simp only [map_sub,map_smul]
  module <;>ring
theorem recover_einstein (n:ℕ) (X Y:E)
    (h:X+(1/((n:ℝ)+8)) • Y=0) (g:(n:ℝ) • X-Y=0):X=0:=by
  have N:(n:ℝ)+8≠0:=by positivity
  have E:(1+(n:ℝ)/((n:ℝ)+8)) • X=0:=by
    have H:((n:ℝ) • X)=Y:=sub_eq_zero.mp g
    rw [←H,smul_smul,one_div,mul_comm,←div_eq_mul_inv] at h
    rw [add_smul,one_smul,h]
  have P:1+(n:ℝ)/((n:ℝ)+8)≠0:=by positivity
  exact (smul_eq_zero.mp E).resolve_left P
theorem diagonal_equiv (K:E→ₗ[ℝ] E) (n:ℕ) (B V:E):
    (einstein K n B V=0∧maxwell K n B V=0)↔
    proca K (light n) (lightField n B V)=0∧proca K (heavy n) (heavyField n B V)=0:=by
  rw [row_equivalent,light_diagonal,heavy_diagonal]
  constructor
  · rintro ⟨h,g⟩;simp [h,g]
  · rintro ⟨h,g⟩
    have H:=recover_einstein n _ _ h g
    refine ⟨H,?_⟩
    simpa [H] using g
theorem field_injective (n:ℕ):Function.Injective (fun p:E×E=>(lightField n p.1 p.2,heavyField n p.1 p.2)):=by
  rintro ⟨B,V⟩ ⟨B',V'⟩ h
  have L:=congrArg Prod.fst h
  have H:=congrArg Prod.snd h
  change lightField n B V=lightField n B' V' at L
  change heavyField n B V=heavyField n B' V' at H
  have X:lightField n (B-B') (V-V')=0:=by
    have E:lightField n (B-B') (V-V')=lightField n B V-lightField n B' V':=by
      unfold lightField;module
    rw [E,L,sub_self]
  have Y:heavyField n (B-B') (V-V')=0:=by
    have E:heavyField n (B-B') (V-V')=heavyField n B V-heavyField n B' V':=by
      unfold heavyField;module
    rw [E,H,sub_self]
  have Z:=recover_einstein n _ _ X Y
  have F:B=B':=sub_eq_zero.mp Z
  have G:V=V':=by
    have W:V'-V=0:=by simpa [heavyField,Z] using Y
    exact (sub_eq_zero.mp W).symm
  exact Prod.ext F G

def inverseB (n:ℕ) (U W:E):E:=(((n:ℝ)+8)/(2*((n:ℝ)+4))) • U+
    (1/(2*((n:ℝ)+4))) • W
def inverseV (n:ℕ) (U W:E):E:=(n:ℝ) • inverseB n U W-W
theorem inverse_fields (n:ℕ) (U W:E):
    lightField n (inverseB n U W) (inverseV n U W)=U∧
    heavyField n (inverseB n U W) (inverseV n U W)=W:=by
  let b:ℝ:=((n:ℝ)+8)/(2*((n:ℝ)+4))
  let c:ℝ:=1/(2*((n:ℝ)+4))
  let g:ℝ:=1/((n:ℝ)+8)
  have N:(n:ℝ)+8≠0:=by positivity
  have M:(n:ℝ)+4≠0:=by positivity
  have E:b+g*((n:ℝ)*b)=1:=by unfold b g;field_simp [N,M];ring
  have F:c+g*((n:ℝ)*c-1)=0:=by unfold c g;field_simp [N,M];ring
  constructor
  · calc
      _=(b+g*((n:ℝ)*b)) • U+(c+g*((n:ℝ)*c-1)) • W:=by
        unfold lightField inverseV inverseB
        change (b • U+c • W)+g • ((n:ℝ) • (b • U+c • W)-W)=_
        module
      _=U:=by rw [E,F,one_smul,zero_smul,add_zero]
  · unfold heavyField inverseV
    abel
theorem field_surjective (n:ℕ):Function.Surjective (fun p:E×E=>(lightField n p.1 p.2,heavyField n p.1 p.2)):=by
  rintro ⟨U,W⟩
  exact ⟨(inverseB n U W,inverseV n U W),Prod.ext (inverse_fields n U W).1 (inverse_fields n U W).2⟩
def field_equiv (n:ℕ):(E×E)≃(E×E):=Equiv.ofBijective _ ⟨field_injective n,field_surjective n⟩

def lightDelta (n:ℕ):ℝ:=2+(n:ℝ)/2
def heavyDelta (n:ℕ):ℝ:=5+(n:ℝ)/2
theorem light_boundary (n:ℕ):(lightDelta n-1)*(lightDelta n-2)=light n/4:=by
  unfold lightDelta light;ring
theorem heavy_boundary (n:ℕ):(heavyDelta n-1)*(heavyDelta n-2)=heavy n/4:=by
  unfold heavyDelta heavy;ring
theorem light_massless (n:ℕ):light n=0↔n=0:=by
  unfold light
  have P:(n:ℝ)+2≠0:=by positivity
  rw [mul_eq_zero]
  simp [P]
theorem heavy_positive (n:ℕ):0<heavy n:=by unfold heavy;positivity
theorem lowest_branches:light 0=0∧heavy 0=48∧lightDelta 0=2∧heavyDelta 0=5:=by
  norm_num [light,heavy,lightDelta,heavyDelta]
end D4FluxActualMetricVectorFluxMixing
#print axioms AdS4CFT3.D4FluxActualMetricVectorFluxMixing.diagonal_equiv
