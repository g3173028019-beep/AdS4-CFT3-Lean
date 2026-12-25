import AdS4CFT3.ThermalHairPolarSeedGenuineIngoing
import AdS4CFT3.ThermalHairPolarNormalUniqueness

/-!
# Restricting a genuine horizon solution preserves its complete indicial boundary problem

A regular source space must not depend on a chosen artificial outer
edge of the near-horizon interval. The endpoint conditions remain
unchanged, and ordinary radial jets agree in a neighborhood of each
interior point. Both original algebraic rows and both weighted normal
equations then commute with restricting to any shorter positive slab,
without assuming a Schur inverse or uniqueness on the larger slab.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

def cutSeed {R u t : ℝ} (ut : u≤t) (P : Seed R t) : Seed R u:=
  ⟨restrictPath ut P.area,restrictPath ut P.scalar,restrictPath ut P.metric,restrictPath ut P.areaNormal,
    restrictPath ut P.scalarNormal,restrictPath ut P.shift⟩

theorem restricted_extension {R u t : ℝ} (ru : R<u) (ut : u≤t) (v : SlabPath R t) {r : ℝ} (er : r∈Ioo R u) :
    extendPath ru.le (restrictPath ut v)=ᶠ[𝓝 r]extendPath (ru.le.trans ut) v :=by
  filter_upwards [Ioo_mem_nhds er.1 er.2] with x ex
  rw [extend_at _ (Ioo_subset_Icc_self ex),extend_at _ (show x∈Icc R t from ⟨ex.1.le,ex.2.le.trans ut⟩)]
  rfl

theorem restrict_primitive {R u t : ℝ} (ru : R<u) (ut : u≤t) {C : ℂ} {p v : SlabPath R t}
    (P : PrimitiveEquation (ru.le.trans ut) C p v) : PrimitiveEquation ru.le C (restrictPath ut p) (restrictPath ut v) :=by
  refine ⟨P.1,?_⟩
  intro r er
  have pe:extendPath (ru.le.trans ut) p r=extendPath ru.le (restrictPath ut p) r:=(restricted_extension ru ut p er).self_of_nhds.symm
  exact ((P.2 r ⟨er.1,er.2.trans_le ut⟩).congr_deriv pe).congr_of_eventuallyEq (restricted_extension ru ut v er)

def cutNormal {R u t : ℝ} (ru : R<u) (ut : u≤t) (N : NormalData R t) : NormalData R u :=
  ⟨ru,N.principal,N.drift,restrictPath ut N.weight,N.indicial⟩

theorem restrict_normal_row {R u t : ℝ} (ru : R<u) (ut : u≤t) {N : NormalData R t} {z : ℂ} {p v : SlabPath R t}
    (P : RegularRow N z p v) : RegularRow (cutNormal ru ut N) z (restrictPath ut p) (restrictPath ut v) :=by
  refine ⟨P.endpoint,?_⟩;intro r er
  obtain ⟨j,f,g⟩:=P.exterior r ⟨er.1,er.2.trans_le ut⟩
  exact ⟨j,f.congr_of_eventuallyEq (restricted_extension ru ut v er),g⟩

theorem SeedODE.restrict {R u t k : ℝ} {H : SlabChart R t} {d s : ℝ→ℝ} {γ lam z C V : ℂ} {P : Seed R t}
    (ru : R<u) (ut : u≤t) (S : SeedODE (ru.trans_le ut) H d s k γ lam z C V P) :
    SeedODE ru (restrictChart ut H) d s k γ lam z C V (cutSeed ut P) :=by
  refine ⟨restrict_primitive ru ut S.areaPrimitive,restrict_primitive ru ut S.scalarPrimitive,?_,?_,?_,?_⟩
  · ext x;exact congrArg (fun w : SlabPath R t=>w (restrictPoint ut x)) S.mixed
  · ext x;exact congrArg (fun w : SlabPath R t=>w (restrictPoint ut x)) S.hamiltonian
  · exact restrict_normal_row ru ut S.kleinGordon
  · exact restrict_normal_row ru ut S.longitudinalShift

theorem restricted_advanced {R u t : ℝ} (ut : u≤t) (S : Seed R t) (x : Domain R u) :
    FiniteTransfer.advancedAt (cutSeed ut S) x=FiniteTransfer.advancedAt S (restrictPoint ut x):=rfl

theorem restricted_stationary {R u t : ℝ} (ru : R<u) (ut : u≤t) (P : Seed R t) (s τ : ℝ→ℝ) (z : ℂ) {r : ℝ} (h : r∈Icc R u) :
    Flux.Window.seedWave ru.le s τ z (cutSeed ut P) r=Flux.Window.seedWave (ru.le.trans ut) s τ z P r :=by
  dsimp only [Flux.Window.seedWave];rw [Flux.Window.advanced_value _ _ h,Flux.Window.advanced_value _ _ (show r∈Icc R t from ⟨h.1,h.2.trans ut⟩)]
  rfl

#print axioms SeedODE.restrict
#print axioms restricted_stationary
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
