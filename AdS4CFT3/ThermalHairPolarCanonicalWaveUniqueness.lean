import AdS4CFT3.ThermalHairPolarPhysicalSlabGluing
import AdS4CFT3.ThermalHairPolarTrueSeedLocalField

/-!
# Global uniqueness in the regular advanced Einstein horizon chart

A physically meaningful wave lives on the open exterior; its artificial
values behind the horizon need not agree. On that exterior the genuine
radial initial-value system is first order. Once the regular advanced
boundary problem with prescribed amplitudes has a unique seed, two
admitted Einstein waves coincide first on the ordinary near-horizon
slab and then on the full asymptotic ray. This is uniqueness of the
whole wave, not just uniqueness of the two source coefficients.
The admissible class explicitly uses the uneliminated regular horizon
equations; no assertion about singular or distributional extensions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer Frequency ConstraintLift
open scoped Topology

def AdmittedWave {R t k : ℝ} (rt : R<t) (H : SlabChart R t) (g γ lam : ℝ)
    (d s Z φ p τ : ℝ→ℝ) (C V z : ℂ) (w : ℝ→Cell) : Prop :=
  OnShell R (reField d) (reField s) (reField Z) (reField p) (reField (fun r=>quarticPrime g (φ r)))
    (reField (fun r=>quarticHessian g (φ r))) γ lam z w ∧
  ∃P : Seed R t,SeedODE rt H d s k γ lam z C V P ∧ EqOn w (seedWave rt.le s τ z P) (Ioo R t)

theorem exterior_unique_after_match {R a g γ lam : ℝ} {d s Z φ p : ℝ→ℝ}
    (G : RealExterior a d s Z φ p g) (ra : R<a) {z : ℂ} {w v : ℝ→Cell}
    (W : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField (fun r=>quarticPrime g (φ r)))
        (reField (fun r=>quarticHessian g (φ r))) γ lam z w)
    (U : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField (fun r=>quarticPrime g (φ r)))
        (reField (fun r=>quarticHessian g (φ r))) γ lam z v) (matched : w a=v a) :
    EqOn w v (Ici a) :=by
  intro r ar
  have E₁:=G.same_actual_wave (v:=fun _=>w a) ra W rfl r ar
  have E₂:=G.same_actual_wave (v:=fun _=>w a) ra U matched.symm r ar
  have eq:physicalState r (w r)=physicalState r (v r):=E₁.symm.trans E₂
  have rp:=G.chart.positive.trans_le ar
  have j:=congrArg (fun u=>unscale r (unJordan u)) eq
  simpa only [unscaled_physical rp] using j

theorem admitted_uniqueness {R t k a g γ lam : ℝ} {H : SlabChart R t} {d s Z φ p τ : ℝ→ℝ}
    (rt : R<t) (x : a∈Ioo R t) (G : RealExterior a d s Z φ p g) {z C V : ℂ}
    (unique : ∀P Q : Seed R t,SeedODE rt H d s k γ lam z C V P → SeedODE rt H d s k γ lam z C V Q → P=Q)
    {v w : ℝ→Cell} (Y : AdmittedWave (k:=k) rt H g γ lam d s Z φ p τ C V z v)
    (W : AdmittedWave (k:=k) rt H g γ lam d s Z φ p τ C V z w) : EqOn v w (Ioi R) :=by
  obtain ⟨y,P,Y,y₀⟩:=Y;obtain ⟨w₁,Q,W,w₀⟩:=W
  obtain rfl:=unique P Q Y W
  have near:EqOn v w (Ioo R t):=fun r h=>(y₀ h).trans (w₀ h).symm
  have far:=exterior_unique_after_match G x.1 y w₁ (near x)
  intro r er;by_cases ar:a≤r
  · exact far ar
  · exact near ⟨er,(lt_of_not_ge ar).trans x.2⟩

theorem admitted_existence {R t a k g γ lam : ℝ} {H : SlabChart R t} {d s Z φ p τ : ℝ→ℝ}
    (rt : R<t) (x : a∈Ioo R t) (G : RealExterior a d s Z φ p g)
    (F : PhysicalSlab H d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)) τ γ)
    {z C V : ℂ} (zn : z≠0) (rank : ∀r∈Ioo R t,ConstraintLift.gap r (d r) (s r) (Z r) (p r) γ lam z≠0)
    {P : Seed R t} (S : SeedODE rt H d s k γ lam z C V P) :
    ∃w : ℝ→Cell,AdmittedWave (k:=k) rt H g γ lam d s Z φ p τ C V z w :=by
  obtain ⟨_,_,_,cons⟩:=actual_horizon_packet (Z:=Z) (p:=p) (b:=fun r=>quarticPrime g (φ r)) (τ:=τ) S F.radius F.speed zn F.rows
  have j(r : ℝ)(e : r∈Ioo R t):=local_polynomial_equation S F zn e (rank r e)
  obtain ⟨w,_,near,E⟩:=graft_adm G x.1 x.2 zn j F.geometry (fun r h=>⟨ofReal_ne_zero.mpr (F.radius.trans h).ne',
    ofReal_ne_zero.mpr (F.speed r h),ofReal_ne_zero.mpr (F.red r h)⟩) (cons a x)
  exact ⟨w,E,P,S,near⟩

#print axioms admitted_uniqueness
#print axioms admitted_existence
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
