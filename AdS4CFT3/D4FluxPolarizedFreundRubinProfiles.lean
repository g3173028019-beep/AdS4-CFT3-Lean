import AdS4CFT3.D4FluxProtectedLensEnergy

/-! # Actual separated angular waves in the coupled Freund–Rubin scalar equations

A nonzero lens wave gives an injective separation of any complex
AdS profile. For p=k|m|≥2 the undiagonalized metric-trace/flux
equations are explicit inputs, not assumed values of the masses.
Both propagating mass branches are obtained for these very angular
profiles. Their BPS branch uses the measured R value p/2, alternate
for p=2, BF-saturated for p=3, and standard for p≥4. The k=1,
|m|=1 singleton is not imported into this bulk table: the genuine
degree-one reduced equation sees only the heavy 91/4 combination. -/
noncomputable section
namespace AdS4CFT3.D4FluxPolarizedFreundRubinProfiles
open ABJM Gravity
open D4FluxExtremalKKDoublet (Mode level wave lens_independent)
def lift {X:Type*} (k:ℕ) [NeZero k] (m:ℤ) (u:Mode k m) (f:X→ℂ) (x:Lens k):X→ℂ:=wave k m u x • f
theorem detects {X:Type*} (k:ℕ) [NeZero k] (m:ℤ) (u:Mode k m):Function.Injective (lift (X:=X) k m u) := by
  intro f g H
  have h:wave k m u≠0:=(lens_independent k m).ne_zero u
  obtain ⟨x,n⟩:=Function.ne_iff.mp h;change wave k m u x≠0 at n
  funext t;exact mul_left_cancel₀ n (congrFun (congrFun H x) t)
def shell {X:Type*} (k:ℕ) [NeZero k] (m:ℤ) (u:Mode k m) (L M:ℝ) (D:(X→ℂ)→ₗ[ℂ](X→ℂ)) (f:X→ℂ):Prop:=
  ∀x:Lens k,L^2 • D (lift k m u f x)=M • lift k m u f x
theorem radial_iff {X:Type*} (k:ℕ) [NeZero k] (m:ℤ) (u:Mode k m) (L M:ℝ) (D:(X→ℂ)→ₗ[ℂ](X→ℂ)) (f:X→ℂ):
    shell k m u L M D f ↔ L^2 • D f=M • f := by
  constructor
  · intro H;apply detects k m u;funext x
    have A:=H x;simpa only [lift,map_smul,smul_comm (L^2) (wave k m u x),smul_comm M (wave k m u x)] using A
  · intro H x;unfold lift;rw [map_smul,smul_comm (L^2) (wave k m u x),smul_comm M (wave k m u x),H]
theorem separated_towers {X:Type*} (k:ℕ) [NeZero k] (m:ℤ) (u:Mode k m) (active:2≤level k m)
    (L R e:ℝ) (hL:0<L) (r:R=2*L) (E:e^2*R^2=18)
    (D:(X→ℂ)→ₗ[ℂ](X→ℂ)) (h b:X→ℂ)
    (H:D h=(angularEigenvalue (level k m)/R^2+4*e^2) • h-
      ((28/3:ℝ)*(angularEigenvalue (level k m)/R^2)) • b)
    (B:D b=(angularEigenvalue (level k m)/R^2) • b-((6/7:ℝ)*e^2) • h):
    let p:=level k m
    shell k m u L (chiralMassL2 p) D (h+((7/9:ℝ)*((p:ℝ)+6)) • b) ∧
    shell k m u L (heavyMassL2 p) D (h-((7/9:ℝ)*(p:ℝ)) • b) ∧
    (p=2 ↔ (p:ℝ)/2<3-(p:ℝ)/2) ∧ (p=3 ↔ (p:ℝ)/2=3-(p:ℝ)/2) ∧
    (4≤p ↔ (p:ℝ)/2>3-(p:ℝ)/2) := by
  dsimp only
  obtain ⟨A,C⟩:=m2_metric_flux_decouple (D.restrictScalars ℝ) L R e hL r E (level k m) h b H B
  exact ⟨(radial_iff ..).mpr A,(radial_iff ..).mpr C,(chiral_quantization_branches _ active).2⟩
theorem mass_and_R (k:ℕ) (m:ℤ):
    let p:=level k m;let Δ:ℝ:=(p:ℝ)/2
    Δ*(Δ-3)=chiralMassL2 p ∧ (Δ+6)*(Δ+6-3)=heavyMassL2 p := by
  dsimp;unfold chiralMassL2 heavyMassL2;constructor <;>ring
theorem exceptional_one {X:Type*} (m:ℤ) (u:Mode 1 m) (h:level 1 m=1)
    (D:(X→ℂ)→ₗ[ℂ](X→ℂ)) (p b:X→ℂ)
    (H:D p+((19/7:ℝ)*(-7)-72) • p-(1/18:ℝ) • (D ((-7:ℝ) • b)+((-7:ℝ)-84) • ((-7:ℝ) • b))=0):
    (m=1 ∨ m= -1) ∧ ∀x:Lens 1,(1/4:ℝ) • D (lift 1 m u (p+(7/18:ℝ) • b) x)=
      (91/4:ℝ) • lift 1 m u (p+(7/18:ℝ) • b) x := by
  refine ⟨((D4FluxProtectedLensEnergy.singleton m).mp h).2,?_⟩
  have A:=m2_degree_one_exception (D.restrictScalars ℝ) p b H
  have B:(1/4:ℝ) • D (p+(7/18:ℝ) • b)=(91/4:ℝ) • (p+(7/18:ℝ) • b):=by
    rw [show heavyMassL2 1=(91/4:ℝ) by norm_num [heavyMassL2]] at A;exact A
  intro x;unfold lift;rw [map_smul,smul_comm (1/4:ℝ) (wave 1 m u x),smul_comm (91/4:ℝ) (wave 1 m u x),B]
theorem exceptional_zero {X:Type*} (k:ℕ) [NeZero k] (u:Mode k 0) (D:(X→ℂ)→ₗ[ℂ](X→ℂ)) (p:X→ℂ)
    (H:D p=(2*(7-1:ℝ)^2) • p):
    ∀x:Lens k,(1/4:ℝ) • D (lift k 0 u p x)=(18:ℝ) • lift k 0 u p x := by
  have A:=m2_degree_zero_breathing (D.restrictScalars ℝ) p H
  have B:(1/4:ℝ) • D p=(18:ℝ) • p:=by rw [show heavyMassL2 0=(18:ℝ) by norm_num [heavyMassL2]] at A;exact A
  intro x;unfold lift;rw [map_smul,smul_comm (1/4:ℝ) (wave k 0 u x),smul_comm (18:ℝ) (wave k 0 u x),B]
end AdS4CFT3.D4FluxPolarizedFreundRubinProfiles
#print axioms AdS4CFT3.D4FluxPolarizedFreundRubinProfiles.separated_towers
#print axioms AdS4CFT3.D4FluxPolarizedFreundRubinProfiles.exceptional_one
