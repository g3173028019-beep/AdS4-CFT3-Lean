import AdS4CFT3.FockDictionary

/-! # Ordered vacuum Weyl functional from the physical Klein–Gordon flux
For every finite ordered list of complex-weighted *actual global modes*, the
boundary and bulk vacuum expectations coincide with a Gaussian whose entries
are integrals of the Klein–Gordon current on the geometric Cauchy surface.
The antisymmetric imaginary phase is retained, not discarded by commuting the sources. -/
namespace AdS4CFT3.FockWightman
open QIQTH.Fock FockDictionary HilbertPackets OneParticleUnitary GramPositivity FullGram
open PhysicalGram AngularNormDictionary RadialNormDictionary CartesianHarmonics
open scoped InnerProductSpace BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def word : List E → Fock E → Fock E
  | [],v => v
  | x::xs,v => W x (word xs v)

def exponent {I : Type*} (g : I→I→ℂ) : List I→ℂ
  | [] => 0
  | x::xs => exponent g xs-(1/2:ℂ)*g x x-(xs.map (g x)).sum

theorem inner_list (x : E) (xs : List E) : inner ℂ x xs.sum=(xs.map (inner ℂ x)).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [inner_add_right,ih]

theorem vacuum_word {I : Type*} (f : I→E) (L : List I) :
    word (L.map f) Fock.vacuum=
      Complex.exp (exponent (fun i j=>inner ℂ (f i) (f j)) L) • Fock.expVec (L.map f).sum := by
  induction L with
  | nil => simp [word,exponent,Fock.vacuum]
  | cons x xs ih =>
    simp only [List.map_cons,word,ih,map_smul,W_atom,smul_smul,exponent,List.sum_cons]
    rw [Weyl.weylCoeff,←Complex.exp_add,inner_list,List.map_map,add_comm (xs.map f).sum (f x)]
    change _ = _
    simp only [Function.comp_def];congr 2;ring

/-- This retains the ordering-dependent Weyl phase even for noncommuting sources. -/
theorem characteristic {I : Type*} (f : I→E) (L : List I) :
    inner ℂ (Fock.vacuum:Fock E) (word (L.map f) Fock.vacuum)=Complex.exp (exponent (fun i j=>inner ℂ (f i) (f j)) L) := by
  rw [vacuum_word,inner_smul_right,Fock.vacuum,Fock.inner_expVec,inner_zero_left,Complex.exp_zero,mul_one]

abbrev Source := ModeSeed × ℂ
def seed (d : Dimension) (u : ModeSeed) : Boundary d := src u
def operatorPacket (d : Dimension) (q : Source) : Boundary d := q.2 • seed d q.1
def source (d : Dimension) (q : Source) : UniformSpace.Completion (Boundary d) := ↑(operatorPacket d q)
def solution (d : Dimension) (q : Source) : bulkSpace := into d (operatorPacket d q)
def cov (d : Dimension) (q r : Source) : ℂ :=
  star q.2*r.2*KG d.val q.1 r.1 / (vacuumWeight d.val:ℂ)

theorem seed_inner (d : Dimension) (u v : ModeSeed) :
    inner ℂ (seed d u) (seed d v)=KG d.val u v/(vacuumWeight d.val:ℂ) := by
  have H := canonical_physical_gram d.property ({()}:Finset Unit) ({()}:Finset Unit)
    (fun _=>u) (fun _=>v) (fun _=>1) (fun _=>1)
  simp only [Finset.sum_singleton,one_smul,star_one,one_mul,pair_as_real] at H
  apply (eq_div_iff (by exact_mod_cast (vac_pos d.property).ne')).mpr
  change CanonicalShapovalov.B _ (src u) (src v)*(vacuumWeight d.val:ℂ)=_
  rw [vacuumWeight,Complex.ofReal_mul,mul_comm]
  exact H

theorem source_cov (d : Dimension) (q r : Source) :
    inner ℂ (source d q) (source d r)=cov d q r := by
  rw [source,source,UniformSpace.Completion.inner_coe]
  change inner ℂ (q.2 • seed d q.1) (r.2 • seed d r.1)=_
  rw [inner_smul_left,inner_smul_right,seed_inner,cov];change star q.2 * _=_
  ring

theorem solution_cov (d : Dimension) (q r : Source) :
    inner ℂ (solution d q) (solution d r)=cov d q r := by
  rw [solution,solution,(into d).inner_map_map,←source_cov d q r];exact (UniformSpace.Completion.inner_coe _ _).symm

/-- Arbitrary length, arbitrary weights, and arbitrary trace and spin labels:
both vacuum answers are the identical exponential built from the actual KG integral. -/
theorem physical_characteristic (d : Dimension) (L : List Source) :
    inner ℂ (Fock.vacuum:Fock (UniformSpace.Completion (Boundary d))) (word (L.map (source d)) Fock.vacuum)=Complex.exp (exponent (cov d) L) ∧
    inner ℂ (Fock.vacuum:Fock bulkSpace) (word (L.map (solution d)) Fock.vacuum)=Complex.exp (exponent (cov d) L) := by
  constructor
  · rw [characteristic];simp_rw [source_cov]
  · rw [characteristic];simp_rw [solution_cov]

#print axioms physical_characteristic
end
end AdS4CFT3.FockWightman
