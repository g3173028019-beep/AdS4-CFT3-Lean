import AdS4CFT3.ThermalHairPolarStaticPhysicalSourcePencil
import AdS4CFT3.ThermalHairPolarStaticBrownYorkReciprocity

/-!
# Exact static double-trace threshold and finite-hair mixed inversion

The physical Dirichlet scalar susceptibility at zero metric source
determines the unique mixed-static threshold coupling. A pole as a
function of the *coupling* κ at fixed z=0 is not a pole as a function
of frequency. The metric/scalar source matrices are both taken
from actual traced static solutions; inverting or nulling the source
matrix therefore produces the true regular EKG waves.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology ComplexConjugate

def fixedPencil (m n a c : ℂ):SourceMap:=⟨m,n,a,c⟩
def robinPencil (m n a c β δ κ : ℂ):SourceMap:=⟨m,n,κ*a-β,κ*c-δ⟩

theorem exact_threshold_det (m n a c β δ κ : ℂ):
    (robinPencil m n a c β δ κ).det=
      κ*(fixedPencil m n a c).det-(fixedPencil m n β δ).det:=by
  dsimp [robinPencil,fixedPencil,SourceMap.det];ring

def thresholdCoupling (m n a c β δ : ℂ):=
  (fixedPencil m n β δ).det/(fixedPencil m n a c).det

theorem robin_threshold_iff {m n a c β δ : ℂ} (reg : (fixedPencil m n a c).det≠0) (κ : ℂ):
    (robinPencil m n a c β δ κ).det=0 ↔ κ=thresholdCoupling m n a c β δ:=by
  rw [exact_threshold_det,sub_eq_zero,thresholdCoupling,eq_div_iff reg]

theorem dirichlet_response_equals_threshold {m n a c β δ : ℂ} (reg : (fixedPencil m n a c).det≠0):
    let S:=fixedPencil m n a c
    S.size 0 1*β+S.matter 0 1*δ=thresholdCoupling m n a c β δ:=by
  dsimp [thresholdCoupling,fixedPencil,SourceMap.size,SourceMap.matter,SourceMap.det]
  ring

theorem actual_threshold_mode {R : ℝ} {d s Z p b M L W : ℝ→ℂ} {γ lam : ℂ}
    {u v : ℝ→State} {m h a β n k c δ : ℂ}
    (U : Packet R d s Z p b M L W γ lam 1 0 m h a β u)
    (V : Packet R d s Z p b M L W γ lam 0 1 n k c δ v)
    (reg : (fixedPencil m n a c).det≠0):
    ∃w : ℝ→State,∃C D h', (C≠0 ∨ D≠0) ∧
      Packet R d s Z p b M L W γ lam C D 0 h' 1 (thresholdCoupling m n a c β δ) w :=by
  let S:=fixedPencil m n a c
  let x:=S.size 0 1;let y:=S.matter 0 1
  have Wp:=static_dirichlet_driven U V reg 0 1
  have B:=dirichlet_response_equals_threshold (β:=β) (δ:=δ) reg
  change x*β+y*δ=thresholdCoupling m n a c β δ at B
  have q:S.sources x y=(0,1):=S.cramer reg 0 1
  have nonzero:x≠0 ∨ y≠0:=by
    by_contra! bad
    have h:(1:ℂ)=0:=by simpa [SourceMap.sources,bad.1,bad.2] using congrArg Prod.snd q
    exact one_ne_zero h
  change Packet R d s Z p b M L W γ lam x y 0 (x*h+y*k) 1 (x*β+y*δ) (blend x y u v) at Wp
  rw [B] at Wp
  exact ⟨blend x y u v,x,y,x*h+y*k,nonzero,Wp⟩

structure StaticSusceptibilities where
  hm : ℂ
  hs : ℂ
  βm : ℂ
  βs : ℂ

def dirReading (D : StaticSusceptibilities) (m a : ℂ) :=
  (D.hm*m+D.hs*a,D.βm*m+D.βs*a)

def mixedScalarDrive (D : StaticSusceptibilities) (κ m j : ℂ):=(j+D.βm*m)/(κ-D.βs)

theorem mixed_drive_correct {D : StaticSusceptibilities} {κ : ℂ} (n : κ≠D.βs) (m j : ℂ):
    let a:=mixedScalarDrive D κ m j
    κ*a-(dirReading D m a).2=j:=by
  dsimp [mixedScalarDrive,dirReading]
  field_simp [sub_ne_zero.mpr n] <;> ring

theorem mixed_drive_unique {D : StaticSusceptibilities} {κ : ℂ} (n : κ≠D.βs) {m j a : ℂ}
    (h : κ*a-(dirReading D m a).2=j):a=mixedScalarDrive D κ m j:=by
  apply (eq_div_iff (sub_ne_zero.mpr n)).mpr
  dsimp [dirReading] at h
  linear_combination (norm:=ring) h

theorem exact_unit_robin_susceptibility (D : StaticSusceptibilities) (κ A : ℂ):
    staticMixedScalar A 0 (mixedScalarDrive D κ 0 1)=(κ-D.βs)⁻¹:=by
  simp [staticMixedScalar,mixedScalarDrive,one_div]

theorem unit_coupling_pole (D : StaticSusceptibilities) (A : ℂ):
    Tendsto (fun κ=>(κ-D.βs)*staticMixedScalar A 0 (mixedScalarDrive D κ 0 1)) (𝓝[≠]D.βs) (𝓝 1):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s:={D.βs}ᶜ) (a:=D.βs)] with κ h
  rw [exact_unit_robin_susceptibility,mul_inv_cancel₀ (sub_ne_zero.mpr h)]

#print axioms actual_threshold_mode
#print axioms unit_coupling_pole
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
