import AdS4CFT3.ThermalHairPolarStaticAdvancedReduction
import AdS4CFT3.ThermalHairPolarTrueSeedLocalField
import AdS4CFT3.ThermalHairPolarPhysicalSlabGluing

/-!
# Static seed bridge to the archived physical regular horizon system

This bridge uses the already existing uneliminated six SeedODE rows
at z=0 and only nonzero background geometric coefficients. The dynamic
OnShell record contains a divided off-diagonal constraint and is
therefore deliberately NOT used as the static admissibility notion.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer ConstraintLift
open scoped Topology

def staticInput (u : Advanced) : StaticCore.Advanced :=
  ⟨u.size,u.matter,u.shift,u.normal,u.lapse,u.volumeJet⟩

def staticOut (u : StaticCore.State) : Cell :=pack u.lapse 0 u.area u.matter u.normal
def staticIn (u : Cell) : StaticCore.State:=⟨u 0,u 2,u 3,u 4⟩

theorem physical_static_velocity (r d s Z p b M γ lam : ℂ) (u : StaticCore.State) :
    polynomialVelocity r d s Z p b M γ lam 0 (staticOut u)=
      staticOut (StaticCore.evolution r d s Z p b M γ lam u):=by
  funext i;fin_cases i <;> dsimp [polynomialVelocity,staticOut,StaticCore.evolution,
    StaticCore.areaVelocity,hamiltonLoad,pack] <;> ring

theorem staticOut_jet {r : ℝ} {u : ℝ→StaticCore.State} {v : StaticCore.State} (J : StaticCore.Jets r u v) :
    HasDerivAt (fun t=>staticOut (u t)) (staticOut v) r:=by
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · exact J.lapse
  · exact hasDerivAt_const r (0:ℂ)
  · exact J.area
  · exact J.matter
  · exact J.normal

theorem exact_static_regular_rows {R t k : ℝ} {H : SlabChart R t} {d s Z p b M τ : ℝ→ℝ} {γ lam C V : ℂ}
    {P : Seed R t} {rt : R<t} (S : SeedODE rt H d s k γ lam 0 C V P)
    (F : PhysicalSlab H d s Z p b M τ γ) {r : ℝ} (er : r∈Ioo R t) :
    StaticCore.RegularRows r (d r) (s r) (Z r) (p r) (b r) (M r)
      ((deriv s r:ℝ):ℂ) (((deriv d r:ℝ):ℂ)/(d r:ℂ)) γ lam (fun t=>staticInput (smoothAdvanced rt.le P t)) :=by
  let x:Domain R t:=⟨r,Ioo_subset_Icc_self er⟩
  have rn:(r:ℂ)≠0:=ofReal_ne_zero.mpr (F.radius.trans er.1).ne'
  have eq:=advanced_value rt.le P x.property
  have Ad:=seed_exterior_jets S er (F.rows x er.1) (F.hessian x er.1) rfl (F.radial x er.1)
  obtain ⟨s1,j,h⟩:=Ad.shift;obtain ⟨s2,k,h'⟩:=Ad.normal
  obtain ⟨q,Q⟩:=polynomial_seed_rows S (F.rows x er.1) rn
  refine ⟨Ad.size,Ad.scalar,?_,?_,?_,?_⟩
  · refine ⟨s1,j,?_⟩;dsimp [staticInput];simpa using h
  · refine ⟨s2,k,?_⟩
    dsimp [staticInput];rw [F.mixing x er.1] at h';simpa using h'
  · dsimp [staticInput,StaticCore.mixedRow]
    rw [eq];dsimp [shiftPoly] at q;linear_combination (norm:=ring) q
  · dsimp [staticInput,StaticCore.areaRow]
    rw [eq];dsimp [areaPoly] at Q;linear_combination (norm:=ring) Q

theorem stationary_seed_reduction {R t k : ℝ} {H : SlabChart R t} {d s Z p b M τ : ℝ→ℝ} {γ lam C V : ℂ}
    {P : Seed R t} {rt : R<t} (S : SeedODE rt H d s k γ lam 0 C V P)
    (F : PhysicalSlab H d s Z p b M τ γ) (ln : lam≠0) {r : ℝ} (er : r∈Ioo R t) (dn : (d r:ℂ)≠0) :
    HasDerivAt (fun t=>staticOut (StaticCore.stationary (reField s) (fun x=>staticInput (smoothAdvanced rt.le P x)) t))
      (polynomialVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam 0
        (staticOut (StaticCore.stationary (reField s) (fun x=>staticInput (smoothAdvanced rt.le P x)) r))) r:=by
  have rn:(r:ℂ)≠0:=ofReal_ne_zero.mpr (F.radius.trans er.1).ne'
  have sn:(s r:ℂ)≠0:=ofReal_ne_zero.mpr (F.speed r er.1)
  have zn:(Z r:ℂ)≠0:=ofReal_ne_zero.mpr (F.red r er.1)
  have rs:(Z r:ℂ)=((deriv s r:ℝ):ℂ)+(s r:ℂ)*(((deriv d r:ℝ):ℂ)/(d r:ℂ)):=by exact_mod_cast F.redshift r er.1
  have d:=StaticCore.actual_regular_rows_to_static rn zn dn ln sn (F.sJet r er.1).hasDerivAt.ofReal_comp rs (exact_static_regular_rows S F er)
  rw [physical_static_velocity];exact staticOut_jet d

theorem residual_static {r d s Z p b γ lam : ℂ} (w : Cell) :
    residual r d s Z p b γ lam 0 w=s*lam*d*Z*w 1:=by
  dsimp [residual,dot,cov];ring

/-- A physical static exterior trajectory is grafted at one ordinary
radius; its undivided shift constraint is propagated without 1/z. -/
theorem static_exterior_glue {R a t g γ lam : ℝ} {d s Z φ p : ℝ→ℝ}
    (G : RealExterior a d s Z φ p g) (ra : R<a) (at' : a<t) (lp : 0<lam)
    (reg : ∀r,R<r → (r:ℂ)≠0 ∧ (s r:ℂ)≠0 ∧ (Z r:ℂ)≠0 ∧ (d r:ℂ)≠0)
    (geo : ∀r,R<r → GeometricJet r (reField d) (reField s) (reField Z) (reField p)
      (reField (fun x=>quarticPrime g (φ x))) (reField (fun x=>quarticHessian g (φ x))) γ)
    {w : ℝ→Cell} (J : ∀r∈Ioo R t,HasDerivAt w (PhysicalDirection d s Z φ p g γ lam 0 r (w r)) r)
    (init : w a 1=0) :
    ∃v : ℝ→Cell,v a=w a ∧ EqOn v w (Ioo R t) ∧
      (∀r>R,HasDerivAt v (PhysicalDirection d s Z φ p g γ lam 0 r (v r)) r) ∧
      ∀r>R,v r 1=0:=by
  obtain ⟨v,h,co,eq,jet⟩:=extends_locally_physical G ra at' J
  have i:residual a (d a) (s a) (Z a) (p a) (quarticPrime g (φ a)) γ lam 0 (v a)=0:=by
    rw [residual_static,h,init,mul_zero]
  have out:=preserves_exterior_kernel (lam:=(lam:ℂ)) ra geo (fun r h=>⟨(reg r h).1,(reg r h).2.1,(reg r h).2.2.1⟩) jet i
  refine ⟨v,h,co,jet,?_⟩
  intro r hr
  have q:=out r hr;dsimp only [reField] at q;rw [residual_static] at q
  have n:=mul_ne_zero (mul_ne_zero (mul_ne_zero (reg r hr).2.1 (ofReal_ne_zero.mpr lp.ne')) (reg r hr).2.2.2) (reg r hr).2.2.1
  exact (mul_eq_zero.mp q).resolve_left n

#print axioms stationary_seed_reduction
#print axioms static_exterior_glue
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
