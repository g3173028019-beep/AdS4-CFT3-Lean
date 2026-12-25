import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# The genuine compact EKG Schur chart is analytic in the sup norm

The radial interval (including its horizon) is a compact space X. Its
positive radius is represented by the continuous path ρ=1/r. Products
below are products of paths, so Banach-algebra analyticity is stronger
than pointwise holomorphy at each radius. The two original Einstein rows
contain a single common determinant and no 1/S singularity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
abbrev Path (X : Type*) [TopologicalSpace X] := C(X,ℂ)

def lift (z : ℂ) : Path X := ContinuousMap.const X z
@[simp] theorem lift_at (z : ℂ) (x : X) : (lift z : Path X) x=z := rfl

@[fun_prop] theorem lift_analytic (z₀ : ℂ) : AnalyticAt ℂ (lift (X:=X)) z₀ := by
  have E:(lift (X:=X))=fun z : ℂ=>z • (1:Path X):=by funext z;ext x;simp [lift]
  rw [E];fun_prop

structure Chart (X : Type*) [TopologicalSpace X] where
  invRadius : Path X
  lapse : Path X
  speed : Path X
  redshift : Path X
  profile : Path X
  potentialSlope : Path X

def half (f : Path X) := (1/2:ℂ) • f
def hGap (G : Chart X) (lam : ℂ) (z : ℂ) :=
  half (lift lam*G.lapse*G.invRadius^2)+lift z*G.invRadius
def gCoef (G : Chart X) (γ : ℂ) := G.invRadius^2-lift γ*G.profile^2
def schur (G : Chart X) (γ lam z : ℂ) :=
  hGap G lam z*(G.redshift+2*lift z)-2*lift z*G.speed*gCoef G γ

def metricForce (G : Chart X) (γ lam z : ℂ) (C v Y : Path X) :=
  lift z*(2*lift z-G.redshift+2*G.speed*G.invRadius)*C+
  2*lift γ*lift z*G.speed*G.profile*v-half (lift lam*G.lapse*G.speed^2*G.invRadius^2*Y)
def areaForce (G : Chart X) (γ lam z : ℂ) (C v Y u : Path X) :=
  (G.lapse*(lift lam+2)*G.invRadius^2-2*lift z*G.invRadius)*C+
  G.speed*(half (lift lam*G.lapse*G.invRadius^2)-lift z*G.invRadius)*Y-
  (2*lift γ*G.lapse*G.potentialSlope-4*lift γ*G.speed*G.profile*G.invRadius)*v+
  2*lift γ*G.speed*G.profile*u

def metricSlot (G : Chart X) (γ lam z : ℂ) (C v Y u : Path X) :=
  Ring.inverse (schur G γ lam z)*((G.redshift+2*lift z)*metricForce G γ lam z C v Y+
    2*lift z*G.speed*areaForce G γ lam z C v Y u)
def areaSlot (G : Chart X) (γ lam z : ℂ) (C v Y u : Path X) :=
  Ring.inverse (schur G γ lam z)*(gCoef G γ*metricForce G γ lam z C v Y+
    hGap G lam z*areaForce G γ lam z C v Y u)

theorem nonvanishing_gives_unit (f : Path X) (h : ∀x,f x≠0) : IsUnit f := by
  let g : Path X:=⟨fun x=>(f x)⁻¹,f.continuous.inv₀ h⟩
  refine ⟨⟨f,g,?_,?_⟩,rfl⟩
  · ext x;change f x*(f x)⁻¹=1;exact mul_inv_cancel₀ (h x)
  · ext x;change (f x)⁻¹*f x=1;exact inv_mul_cancel₀ (h x)

theorem schur_analytic (G : Chart X) (γ lam z : ℂ) : AnalyticAt ℂ (schur G γ lam) z := by
  unfold schur hGap;fun_prop

theorem chart_window {G : Chart X} {γ lam z₀ : ℂ} (n : ∀x,schur G γ lam z₀ x≠0) :
    ∀ᶠ z in 𝓝 z₀,IsUnit (schur G γ lam z) :=
  (schur_analytic G γ lam z₀).continuousAt.eventually (Units.isOpen.mem_nhds (nonvanishing_gives_unit _ n))

theorem original_schur_rows (G : Chart X) {γ lam z : ℂ} (n : IsUnit (schur G γ lam z)) (C v Y u : Path X) :
    hGap G lam z*metricSlot G γ lam z C v Y u-2*lift z*G.speed*areaSlot G γ lam z C v Y u=
      metricForce G γ lam z C v Y ∧
    (G.redshift+2*lift z)*areaSlot G γ lam z C v Y u-gCoef G γ*metricSlot G γ lam z C v Y u=
      areaForce G γ lam z C v Y u := by
  have k:=Ring.mul_inverse_cancel _ n
  unfold metricSlot areaSlot
  constructor
  · calc _ = (schur G γ lam z*Ring.inverse (schur G γ lam z))*metricForce G γ lam z C v Y:=by
          conv_rhs=>arg 1;arg 1;unfold schur
          ring
         _= _ :=by rw [k,one_mul]
  · calc _ = (schur G γ lam z*Ring.inverse (schur G γ lam z))*areaForce G γ lam z C v Y u:=by
          conv_rhs=>arg 1;arg 1;unfold schur
          ring
         _= _ :=by rw [k,one_mul]

theorem physical_chart_spectral_analytic {G : Chart X} {γ lam z₀ : ℂ} (n : ∀x,schur G γ lam z₀ x≠0)
    {C v Y u : ℂ→Path X} (c : AnalyticAt ℂ C z₀) (h : AnalyticAt ℂ v z₀)
    (y : AnalyticAt ℂ Y z₀) (s : AnalyticAt ℂ u z₀) :
    AnalyticAt ℂ (fun z=>metricSlot G γ lam z (C z) (v z) (Y z) (u z)) z₀ ∧
    AnalyticAt ℂ (fun z=>areaSlot G γ lam z (C z) (v z) (Y z) (u z)) z₀ := by
  have U:=nonvanishing_gives_unit _ n
  have iv : AnalyticAt ℂ Ring.inverse (schur G γ lam z₀):=analyticAt_inverse U.unit
  have E:AnalyticAt ℂ (fun z=>Ring.inverse (schur G γ lam z)) z₀ :=iv.comp (schur_analytic G γ lam z₀)
  have hz:=lift_analytic (X:=X) z₀
  have m:AnalyticAt ℂ (fun z=>metricForce G γ lam z (C z) (v z) (Y z)) z₀:=by
    unfold metricForce half;fun_prop
  have a:AnalyticAt ℂ (fun z=>areaForce G γ lam z (C z) (v z) (Y z) (u z)) z₀:=by
    unfold areaForce half;fun_prop
  constructor
  · unfold metricSlot;fun_prop
  · unfold areaSlot hGap;fun_prop

#print axioms original_schur_rows
#print axioms physical_chart_spectral_analytic
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
