import AdS4CFT3.D4VacuumHorizontalSplit
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Six complex scalar polarizations at a separated color pair

Do not infer multiplicity by subtracting two formal equations. The
two gauge directions embed in the eight complex matter entries;
their adjoint is onto, with explicit inverse after Gram correction.
Rank-nullity hence gives six. The zero-discriminant locus instead
has eight quadratic null directions, prior to dividing by gauge.
All dimensions here are complex, not real spin-state counts. -/
noncomputable section
namespace AdS4CFT3.D4VacuumSixPolarizations
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (gap)
open D4VacuumPairKernel (Pair gauge)
open D4VacuumFlavorMetric (dot_add dot_scale)
open D4VacuumMatterDiscriminant
open D4VacuumHorizontalSplit

abbrev GaugeScalars := ℂ × ℂ

def orbit (a b : V) : GaugeScalars→ₗ[ℂ]Pair where
  toFun p:=gauge a b p.1 p.2
  map_add' _ _:=by apply Prod.ext <;> funext i <;> simp [gauge] <;> ring
  map_smul' _ _:=by apply Prod.ext <;> funext i <;> simp [gauge,smul_eq_mul] <;> ring

def constraints (a b : V) : Pair→ₗ[ℂ]GaugeScalars where
  toFun x:=(leftOverlap a b x,rightOverlap a b x)
  map_add' _ _:=by
    apply Prod.ext <;> simp [leftOverlap,rightOverlap,pOne,pTwo,dot_add] <;> ring
  map_smul' _ _:=by
    apply Prod.ext <;> simp [leftOverlap,rightOverlap,pOne,pTwo,dot_scale,smul_eq_mul] <;> ring

def horizontalSpace (a b : V) : Submodule ℂ Pair := (constraints a b).ker
def orbitSpace (a b : V) : Submodule ℂ Pair := (orbit a b).range
theorem mem_horizontal {a b : V} {x : Pair} : x∈horizontalSpace a b ↔ Horizontal a b x := by
  change (leftOverlap a b x,rightOverlap a b x)=(0:GaugeScalars) ↔ _
  exact ⟨fun e=>⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun h=>Prod.ext h.1 h.2⟩

theorem mem_orbit {a b : V} {x : Pair} : x∈orbitSpace a b ↔ ∃ α β:ℂ,x=gauge a b α β := by
  constructor
  · rintro ⟨p,h⟩;exact ⟨_,_,h.symm⟩
  · rintro ⟨α,β,rfl⟩;exact ⟨(α,β),rfl⟩

theorem orbit_injective {a b : V} (h : gap a b≠0) : Function.Injective (orbit a b) := by
  intro p q eq
  have u:=congrArg (gaugeLeft a b) eq
  have w:=congrArg (gaugeRight a b) eq
  change gaugeLeft a b (gauge a b p.1 p.2)=gaugeLeft a b (gauge a b q.1 q.2) at u
  change gaugeRight a b (gauge a b p.1 p.2)=gaugeRight a b (gauge a b q.1 q.2) at w
  obtain ⟨pa,pb⟩:=coefficients h p.1 p.2
  obtain ⟨qa,qb⟩:=coefficients h q.1 q.2
  exact Prod.ext (pa.symm.trans (u.trans qa)) (pb.symm.trans (w.trans qb))

theorem constraints_onto {a b : V} (h : gap a b≠0) : Function.Surjective (constraints a b) := by
  intro p
  refine ⟨gauge a b ((rho a b*p.1+2*star (D4CollectiveHiggsGram.overlap a b)*p.2)/(gap a b:ℂ))
    ((2*D4CollectiveHiggsGram.overlap a b*p.1+rho a b*p.2)/(gap a b:ℂ)),?_⟩
  have n:(gap a b:ℂ)≠0:=by exact_mod_cast h
  apply Prod.ext <;> simp only [constraints,LinearMap.coe_mk,AddHom.coe_mk,left_gauge,right_gauge] <;>
    field_simp [n] <;> rw [determinant] <;> ring

theorem eight : Module.finrank ℂ Pair=8 := by simp [Pair,V,Module.finrank_prod,Module.finrank_pi_fintype]
theorem two : Module.finrank ℂ GaugeScalars=2 := by simp [GaugeScalars,Module.finrank_prod]

theorem six {a b : V} (h : gap a b≠0) : Module.finrank ℂ (horizontalSpace a b)=6 := by
  have R:=(constraints a b).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (constraints_onto h),finrank_top,two,eight] at R
  change Module.finrank ℂ (constraints a b).ker=6;omega

theorem two_orbit {a b : V} (h : gap a b≠0) : Module.finrank ℂ (orbitSpace a b)=2 := by
  have R:=(orbit a b).finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (orbit_injective h),finrank_bot,add_zero,two] at R;exact R

theorem disjoint {a b : V} (h : gap a b≠0) :
    Disjoint (horizontalSpace a b) (orbitSpace a b) := by
  rw [Submodule.disjoint_def]
  intro x H O
  obtain ⟨α,β,e⟩:=mem_orbit.mp O
  obtain ⟨l,r⟩:=mem_horizontal.mp H
  have c:=coefficients h α β
  rw [← e] at c
  simp [gaugeLeft,gaugeRight,l,r] at c
  obtain ⟨pa,pb⟩:=c
  rw [e,← pa,← pb];apply Prod.ext <;> funext i <;> simp [gauge]

theorem spans {a b : V} (h : gap a b≠0) : horizontalSpace a b⊔orbitSpace a b=⊤ := by
  rw [eq_top_iff];intro x _
  apply Submodule.mem_sup.mpr
  refine ⟨rest a b x,mem_horizontal.mpr (horizontal h x),gauge a b (gaugeLeft a b x) (gaugeRight a b x),
    mem_orbit.mpr ⟨_,_,rfl⟩,?_⟩
  exact sub_add_cancel x _

theorem complement {a b : V} (h : gap a b≠0) : IsCompl (horizontalSpace a b) (orbitSpace a b) :=
  ⟨disjoint h,codisjoint_iff.mpr (spans h)⟩

/-- Spectrum and multiplicity are both derived, with no quadratic
pole or nonperturbative operator assertion. -/
theorem scalar_packet {a b : V} (h : gap a b≠0) :
    Module.finrank ℂ (horizontalSpace a b)=6 ∧ Module.finrank ℂ (orbitSpace a b)=2 ∧
    IsCompl (horizontalSpace a b) (orbitSpace a b) ∧
    (∀ x∈horizontalSpace a b,energy a b x=6*gap a b*lengthSq x) ∧
    (∀ x,energy a b x=0 ↔ x∈orbitSpace a b) :=
  ⟨six h,two_orbit h,complement h,fun _ hx=>horizontal_mass (mem_horizontal.mp hx),
    fun x=>(zero_iff_gauge h x).trans mem_orbit.symm⟩

end AdS4CFT3.D4VacuumSixPolarizations
#print axioms AdS4CFT3.D4VacuumSixPolarizations.scalar_packet
