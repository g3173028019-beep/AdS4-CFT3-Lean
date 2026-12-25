import AdS4CFT3.ThermalHairPolarFiniteTransfer
import AdS4CFT3.ThermalHairPolarExteriorPolynomial
import AdS4CFT3.ThermalHairPolarFrequencySeedGerm
import AdS4CFT3.ThermalHairPolarADMFlux

/-!
# The true Einstein–Klein–Gordon finite propagator is holomorphic

Use the Hamiltonian equation to remove the false 1/z singularity.
Only three continuous matrix samples of the *same radial geometry*
are assembled, not three guessed frequency evolutions. The analytic
ingoing jet gives the actual five-component exterior Cauchy data at any
nonsingular matching radius, including the exponentiated tortoise factor.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Set Filter Complex Flux Frequency
open scoped Topology ContDiff

variable {a b : ℝ}

structure ExteriorChart (a b : ℝ) where
  radius : C(Icc a b,ℂ)
  lapse : C(Icc a b,ℂ)
  speed : C(Icc a b,ℂ)
  redshift : C(Icc a b,ℂ)
  slope : C(Icc a b,ℂ)
  potential : C(Icc a b,ℂ)
  mass : C(Icc a b,ℂ)
  radiusNZ : ∀x,radius x≠0
  speedNZ : ∀x,speed x≠0
  redshiftNZ : ∀x,redshift x≠0

def ExteriorChart.atFrequency (H : ExteriorChart a b) (γ lam z : ℂ) (x : Icc a b) (v : V) : V :=
  polynomialVelocity (H.radius x) (H.lapse x) (H.speed x) (H.redshift x) (H.slope x) (H.potential x) (H.mass x) γ lam z v

theorem frame_continuous (H : ExteriorChart a b) (γ lam z : ℂ) (v : V) :
    Continuous (fun x=>H.atFrequency γ lam z x v) := by
  have r:=H.radiusNZ;have s:=H.speedNZ;have n:=H.redshiftNZ
  apply continuous_pi;intro i;fin_cases i <;> dsimp [ExteriorChart.atFrequency,polynomialVelocity,hamiltonLoad,pack] <;>
    fun_prop (disch:=first | assumption | intro x;simp [r,s,n])

def lineSlot (i : Fin 5) : V→L[ℂ]Mat := StrongDual.smulRightL ℂ V V (ContinuousLinearMap.proj i)
def matSample (H : ExteriorChart a b) (γ lam z : ℂ) : Coeff a b :=
  ⟨fun x=>∑ i : Fin 5,lineSlot i (H.atFrequency γ lam z x (Pi.single i 1)),
    continuous_finsetSum _ (fun i _=>(lineSlot i).continuous.comp (frame_continuous H γ lam z _))⟩

def ExteriorChart.physicalLinear (H : ExteriorChart a b) (γ lam z : ℂ) (x : Icc a b) : V→ₗ[ℂ]V where
  toFun:=H.atFrequency γ lam z x
  map_add' u v:=by simpa [ExteriorChart.atFrequency] using
    exterior_preserves_linear (H.radius x) (H.lapse x) (H.speed x) (H.redshift x) (H.slope x) (H.potential x) (H.mass x) γ lam z 1 1 u v
  map_smul' c u:=by
    have k:=exterior_preserves_linear (H.radius x) (H.lapse x) (H.speed x) (H.redshift x) (H.slope x) (H.potential x) (H.mass x) γ lam z c 0 u u
    simpa [ExteriorChart.atFrequency] using k

theorem matSample_actual (H : ExteriorChart a b) (γ lam z : ℂ) (x : Icc a b) (v : V) :
    matSample H γ lam z x v=H.atFrequency γ lam z x v := by
  have e:(∑i : Fin 5,v i • Pi.single i (1:ℂ):V)=v:=by funext j;simp [Pi.single_apply]
  let L:=H.physicalLinear γ lam z x
  change (ContinuousLinearMap.apply ℂ V v) (∑i : Fin 5,lineSlot i (L (Pi.single i 1)))=L v
  rw [map_sum]
  change (∑i : Fin 5,v i • L (Pi.single i 1))=L v
  simpa only [map_sum,map_smul] using congrArg L e

def actualMatrix (H : ExteriorChart a b) (γ lam z : ℂ) : Coeff a b :=
  ∑ j : Fin 3,weights z j • matSample H γ lam (samplePt j)

theorem matrix_exterior_actual (H : ExteriorChart a b) (γ lam z : ℂ) (x : Icc a b) (v : V) :
    actualMatrix H γ lam z x v=H.atFrequency γ lam z x v := by
  unfold actualMatrix;rw [Fin.sum_univ_three]
  change weights z 0 • (matSample H γ lam (samplePt 0) x v)+weights z 1 • (matSample H γ lam (samplePt 1) x v)+
    weights z 2 • (matSample H γ lam (samplePt 2) x v)=_
  simp only [matSample_actual]
  have h:=exterior_three_samples (H.radius x) (H.lapse x) (H.speed x) (H.redshift x)
    (H.slope x) (H.potential x) (H.mass x) γ lam z v
  rw [Fin.sum_univ_three] at h;exact h.symm

theorem matrix_exterior_entire (H : ExteriorChart a b) (γ lam z : ℂ) : AnalyticAt ℂ (actualMatrix H γ lam) z := by
  unfold actualMatrix;apply Finset.analyticAt_fun_sum
  intro i _;have w:AnalyticAt ℂ (fun z=>weights z i) z:=by fin_cases i <;> dsimp [weights] <;> fun_prop
  exact w.smul (analyticAt_const (v:=matSample H γ lam (samplePt i)) (x:=z))

theorem actual_action_entire (H : ExteriorChart a b) (γ lam z₀ : ℂ) :
    AnalyticAt ℂ (fun z=>times (actualMatrix H γ lam z)) z₀ := by
  have e (z : ℂ) : times (actualMatrix H γ lam z)=∑ j : Fin 3,weights z j • times (matSample H γ lam (samplePt j)):=by
    change multiplyMatrixLinear (∑j : Fin 3,weights z j • matSample H γ lam (samplePt j))=_
    rw [map_sum];simp only [map_smul];rfl
  simp_rw [e];apply Finset.analyticAt_fun_sum;intro i _
  have w:AnalyticAt ℂ (fun z=>weights z i) z₀:=by fin_cases i <;> dsimp [weights] <;> fun_prop
  exact w.smul analyticAt_const

def advancedAt {R c : ℝ} (P : Seed R c) (x : Domain R c) : Advanced :=
  ⟨P.area x,P.scalar x,P.shift x,P.scalarNormal x,P.metric x,P.areaNormal x⟩

theorem real_ingoing_jet_analytic {R c : ℝ} {S : ℂ→Seed R c} {z₀ : ℂ} (E : AnalyticSeedAt S z₀)
    (x : Domain R c) (speed clock : ℝ) :
    AnalyticAt ℂ (fun z=>stationary x (speed:ℂ) z (Complex.exp (z*(clock:ℂ))) (advancedAt (S z) x)) z₀ := by
  obtain ⟨C,V',X,B,u,Y⟩:=E.finite_radius_jet x
  apply ContDiffAt.analyticAt;apply contDiffAt_pi.mpr;intro i;fin_cases i <;>
    dsimp [stationary,pack,advancedAt] <;> exact (by fun_prop : AnalyticAt ℂ _ z₀).contDiffAt

theorem physical_finite_radius {R c : ℝ} {S : ℂ→Seed R c} {z₀ : ℂ} (E : AnalyticSeedAt S z₀)
    (x : Domain R c) (speed clock : ℝ) (H : ExteriorChart a b) (γ lam : ℂ) (ab : a≤b) :
    ∃ w : ℂ→Traj a b,AnalyticAt ℂ w z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      w z ⟨a,⟨le_rfl,ab⟩⟩=stationary x (speed:ℂ) z (Complex.exp (z*(clock:ℂ))) (advancedAt (S z) x) ∧
      ∀r : ℝ,∀e : r∈Ioo a b,HasDerivAt (extRad ab (w z)) (H.atFrequency γ lam z ⟨r,Ioo_subset_Icc_self e⟩ (w z ⟨r,Ioo_subset_Icc_self e⟩)) r := by
  obtain ⟨w,h,q⟩:=finite_exterior_germ ab (actual_action_entire H γ lam z₀) (real_ingoing_jet_analytic E x speed clock)
  refine ⟨w,h,?_⟩;filter_upwards [q] with z h
  exact ⟨h.1,fun r e=>by simpa only [matrix_exterior_actual] using h.2 r e⟩

#print axioms physical_finite_radius
end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
