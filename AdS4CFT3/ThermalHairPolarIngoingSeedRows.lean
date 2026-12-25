import AdS4CFT3.ThermalHairPolarIngoingMotherChart

/-!
# Extracting the actual differential ingoing rows from the constructed fixed point

Input C_H,v_H are arbitrary complex numbers. The two slow paths start at
precisely these values. The incoming scalar and shift are differentiated
through the weighted primitives, so there is no presupposed admissible
mode, nor a formal Frobenius series being counted as a solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Set Filter
open scoped Topology

lemma lift_value {R b : ℝ} (rb : R≤b) (f : Jost.Path R b) {t : ℝ} (ht : t∈Icc R b) :
    Jost.lift rb f t=f ⟨t,ht⟩:=by simp [Jost.lift,projIcc_of_mem _ ht]

def slowPaths {R b : ℝ} (rb : R≤b) (C V : ℂ) (q : Trial R b) : Fin 2→ℝ→ℂ :=
  ![Jost.lift rb (primitivePath rb C (q 0)),Jost.lift rb (primitivePath rb V (q 1))]

def fastPaths {R b : ℝ} (rb : R≤b) (q : Trial R b) (i : Fin 3) := Jost.lift rb (q i)

def sourceAmp (γ lam z : ℂ) (P : Packet) (c v Y u : ℂ) :=
  physicalDrives (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) (P 7) γ lam z c v Y u

def metricAmp (γ lam z : ℂ) (P : Packet) (c v Y u : ℂ) :=
  solvedX (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) γ lam z c v Y u

lemma slow_paths_jet {R b : ℝ} (rb : R<b) (C V : ℂ) (q : Trial R b) {t : ℝ} (e : t∈Ioo R b) :
    HasDerivAt (slowPaths rb.le C V q 0) (fastPaths rb.le q 0 t) t ∧
    HasDerivAt (slowPaths rb.le C V q 1) (fastPaths rb.le q 1 t) t :=
  ⟨primitive_jet rb C (q 0) e,primitive_jet rb V (q 1) e⟩

lemma exact_source_at {g γ R k d v p lam b : ℝ} {D S φ τ : ℝ→ℝ} {z : ℂ}
    (M : Mother g γ R k d v p lam D S φ τ z) (rb : R<b) (cut : b≤M.right)
    (C V : ℂ) (q : Trial R b) (i : Fin 3) {t : ℝ} (et : t∈Ioc R b) :
    let f:=drivingPath rb.le C V (cutPath cut M.speed) (cutCoeffs cut M.slow) (cutCoeffs cut M.fast) q i
    let h:=slowPaths rb.le C V q;let a:=fastPaths rb.le q
    Jost.lift rb.le f t=sourceAmp γ lam z (actualPoint g D S φ t) (h 0 t) (h 1 t) (a 2 t) (a 1 t) i := by
  let x:Icc R b:=⟨t,⟨et.1.le,et.2⟩⟩
  let y:Icc R M.right:=⟨t,⟨et.1.le,et.2.trans cut⟩⟩
  have s:=M.speedValue y et.1
  have a (i : Fin 3) (j : Fin 2):=M.value i j y et.1
  dsimp only [sourceAmp]
  rw [lift_value rb.le _ x.property,separated_columns]
  dsimp only [slowPaths,fastPaths,Matrix.cons_val_zero,Matrix.cons_val_one]
  have unpack (f : Jost.Path R b):Jost.lift rb.le f t=f x:=lift_value rb.le f x.property
  simp only [unpack]
  change M.slow i 0 y*_+M.slow i 1 y*_+M.speed y*(M.fast i 0 y*_+M.fast i 1 y*_)=_
  rw [(a i 0).1,(a i 1).1,(a i 0).2,(a i 1).2,s];rfl

structure SeedRows (g γ R b lam : ℝ) (D S φ τ : ℝ→ℝ) (z C V : ℂ) (h : Fin 2→ℝ→ℂ) (a : Fin 3→ℝ→ℂ) : Prop where
  sizeContinuous : Continuous (h 0)
  scalarContinuous : Continuous (h 1)
  normalContinuous : ∀ i,Continuous (a i)
  atTip : h 0 R=C ∧ h 1 R=V
  sizeJet : ∀ t∈Ioo R b,HasDerivAt (h 0) (a 0 t) t
  scalarJet : ∀ t∈Ioo R b,HasDerivAt (h 1) (a 1 t) t
  sizeDrive : ∀ t∈Ioc R b,a 0 t=sourceAmp γ lam z (actualPoint g D S φ t) (h 0 t) (h 1 t) (a 2 t) (a 1 t) 0
  scalarWeighted : ∀ t∈Ioo R b,HasDerivAt (fun x=>Jost.phase z τ x*(Jost.principal S x:ℂ)*a 1 x)
    (Jost.phase z τ t*sourceAmp γ lam z (actualPoint g D S φ t) (h 0 t) (h 1 t) (a 2 t) (a 1 t) 1) t
  shiftWeighted : ∀ t∈Ioo R b,HasDerivAt (fun x=>shiftWeight D S τ z x*(S x:ℂ)*a 2 x)
    (shiftWeight D S τ z t*sourceAmp γ lam z (actualPoint g D S φ t) (h 0 t) (h 1 t) (a 2 t) (a 1 t) 2) t

theorem fixed_seed {g γ R k d v p lam b : ℝ} {D S φ τ : ℝ→ℝ} {z : ℂ}
    (M : Mother g γ R k d v p lam D S φ τ z) (rb : R<b) (cut : b≤M.right)
    (C V : ℂ) (q : Trial R b)
    (fixed : coupledStep (M.scalar.shrink rb cut) (M.gauge.shrink rb cut) C V (cutPath cut M.speed)
      (cutCoeffs cut M.slow) (cutCoeffs cut M.fast) q=q) :
    SeedRows g γ R b lam D S φ τ z C V (slowPaths rb.le C V q) (fastPaths rb.le q) := by
  let src:=drivingPath rb.le C V (cutPath cut M.speed) (cutCoeffs cut M.slow) (cutCoeffs cut M.fast) q
  have eq0:src 0=q 0:=congrFun fixed 0
  have eq1:(M.scalar.shrink rb cut).applyPath (src 1)=q 1:=congrFun fixed 1
  have eq2:(M.gauge.shrink rb cut).applyPath (src 2)=q 2:=congrFun fixed 2
  have tip (n : Fin 3) (K : ℂ) : Jost.lift rb.le (primitivePath rb.le K (q n)) R=K:=by
    rw [lift_value _ _ (show R∈Icc R b from ⟨le_rfl,rb.le⟩)];simp [primitivePath]
  refine ⟨Jost.lift_cont ..,Jost.lift_cont ..,fun i=>Jost.lift_cont ..,⟨tip 0 C,tip 1 V⟩,
    fun t e=>(slow_paths_jet rb C V q e).1,fun t e=>(slow_paths_jet rb C V q e).2,?_,?_,?_⟩
  · intro t e
    calc fastPaths rb.le q 0 t=Jost.lift rb.le (src 0) t:=congrArg (fun f=>Jost.lift rb.le f t) eq0.symm
         _ = _ := exact_source_at M rb cut C V q 0 e
  · intro t e
    have j:=(M.scalar.shrink rb cut).weighted_jet (src 1) e
    rw [eq1] at j;apply j.congr_deriv
    exact congrArg (fun v=>Jost.phase z τ t*v) (exact_source_at M rb cut C V q 1 ⟨e.1,e.2.le⟩)
  · intro t e
    have j:=(M.gauge.shrink rb cut).weighted_jet (src 2) e
    rw [eq2] at j;apply j.congr_deriv
    exact congrArg (fun v=>shiftWeight D S τ z t*v) (exact_source_at M rb cut C V q 2 ⟨e.1,e.2.le⟩)

#print axioms fixed_seed
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
