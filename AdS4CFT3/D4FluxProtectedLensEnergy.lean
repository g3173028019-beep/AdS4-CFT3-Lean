import AdS4CFT3.D4FluxMultiKKMetric
import AdS4CFT3.D4FluxSignedIndexGroundWitness

/-! # Geometrically measured R-energy versus the actual CS/Gauss index ground

The trace-free rotation diag(q,q,q⁻¹,q⁻¹) acts on lens points.
Both the holomorphic and the oppositely charged antiholomorphic
occupations rotate with the *same* R eigenvalue k|m|, despite their
opposite signed Hopf momenta. With q=exp(it/2) every multi-brane
linear combination acquires exactly exp(it kΣ|mᵢ|/2); its energy
is the actual two-node Gauss-selected index ground. The one-particle
p=0 and p=1 exceptions are distinguished from the propagating
Freund–Rubin light tower (p≥2). -/
noncomputable section
namespace AdS4CFT3.D4FluxProtectedLensEnergy
open ABJM Gravity
open scoped ComplexConjugate
open D4FluxExtremalKKDoublet (Mode level reverse wave poly left right)
open D4FluxMultiKKMetric (Choices product packet)
open D4FluxAllRankSignedIndexGround (Flux indexDegree4)
open D4FluxSignedIndexGroundWitness (witness ground)
local instance : MulAction Circle SevenSphere:=inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
def diagonal (q:Circle):Fin 4→Circle:=![q,q,q⁻¹,q⁻¹]
def point (q:Circle) (x:SevenSphere):SevenSphere:=SphereInvariance.onSphere (HarmonicNorm.torusRotation (diagonal q)) x
theorem entry (q:Circle) (x:SevenSphere) (i:Fin 4):(point q x).val i=(diagonal q i:ℂ)*x.val i := by
  simp [point,SphereInvariance.onSphere,HarmonicNorm.torusRotation,LinearIsometryEquiv.piLpCongrRight_apply,rotation_apply]
theorem equivariant {k:ℕ} (q:Circle) (g:HopfGroup k) (x:SevenSphere):point q (g • x)=g • point q x := by
  apply Subtype.ext;ext i
  change (point q (g • x)).val i=(g.val:ℂ)*(point q x).val i
  rw [entry,entry];change (diagonal q i:ℂ)*((g.val:ℂ)*x.val i)=_;ring
def orbit (k:ℕ) (q:Circle):Lens k→Lens k:=Quotient.map (point q) (by
  rintro x y ⟨g,e⟩;exact ⟨g,(equivariant q g y).symm.trans (congrArg (point q) e)⟩)
theorem weights (q x y:ℂ) {p:ℕ} (u:Fin (p+1)):
    (q*x)^(p-u.val)*(q*y)^u.val=q^p*(x^(p-u.val)*y^u.val) := by
  rw [mul_pow,mul_pow]
  calc _=q^(p-u.val+u.val)*(x^(p-u.val)*y^u.val):=by rw [pow_add];ring
       _=_:=by rw [show p-u.val+u.val=p by omega]
theorem on_single (k:ℕ) [NeZero k] (m:ℤ) (q:Circle) (u:Mode k m) (x:Lens k):
    wave k m u (orbit k q x)=(q:ℂ)^level k m*wave k m u x := by
  induction x using Quotient.inductionOn with | _ x=>
    change mixedEval (fun i=>(point q x).val i) (poly (reverse m) (level k m) u)=
      (q:ℂ)^level k m*mixedEval (fun i=>x.val i) (poly (reverse m) (level k m) u)
    cases e:reverse m <;>simp [poly,left,right,entry,mixedEval,diagonal,Complex.star_def,←Circle.coe_inv_eq_conj,weights]
def occupationSum {n:ℕ} (k:ℕ) (m:Flux n):ℕ:=∑i,level k (m i)
def dimension {n:ℕ} (k:ℕ) (m:Flux n):ℝ:=(occupationSum k m:ℝ)/2
theorem on_product {n:ℕ} (k:ℕ) [NeZero k] (m:Flux n) (u:Choices k m) (q:Circle) (x:Fin n→Lens k):
    product k m u (orbit k q ∘ x)=(q:ℂ)^occupationSum k m*product k m u x := by
  simp only [product,Function.comp_apply,on_single,Finset.prod_mul_distrib,occupationSum,Finset.prod_pow_eq_pow_sum]
theorem simultaneous {n:ℕ} (k:ℕ) [NeZero k] (m:Flux n) (c:Choices k m→ℂ) (q:Circle) (x:Fin n→Lens k):
    packet k m c (orbit k q ∘ x)=(q:ℂ)^occupationSum k m*packet k m c x := by
  simp only [packet,on_product,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro _ _;ring
theorem measured {n:ℕ} (k:ℕ) [NeZero k] (m:Flux n) (c:Choices k m→ℂ) (t:ℝ) (x:Fin n→Lens k):
    packet k m c (orbit k (Circle.exp (t/2)) ∘ x)=(Circle.exp (dimension k m*t):ℂ)*packet k m c x := by
  rw [simultaneous,←Circle.coe_pow,←Circle.exp_natCast_mul];congr 3;unfold dimension;ring
theorem energy_eq_ground {n:ℕ} (k:ℕ) (m:Flux n):4*dimension k m=(indexDegree4 m (witness k m):ℝ) := by
  have I:(occupationSum k m:ℤ)=(k:ℤ)*∑i,|m i|:=by simp [occupationSum,level,Finset.mul_sum,Int.natCast_natAbs]
  have G:indexDegree4 m (witness k m)=2*(occupationSum k m:ℤ):=by rw [ground,I];ring
  have R:(indexDegree4 m (witness k m):ℝ)=2*(occupationSum k m:ℝ):=by exact_mod_cast G
  rw [R];unfold dimension;ring
theorem vacuum {k:ℕ} (K:0<k) (m:ℤ):level k m=0 ↔ m=0 := by simp [level,K.ne']
theorem singleton {k:ℕ} (m:ℤ):level k m=1 ↔ k=1 ∧ (m=1 ∨ m= -1) := by
  have E:m.natAbs=1 ↔ m=1 ∨ m= -1:=by cases m <;>simp [Int.natAbs] <;>omega
  constructor
  · intro h
    have K:k=1:=Nat.eq_one_of_dvd_one ⟨m.natAbs,h.symm⟩
    refine ⟨K,E.mp ?_⟩
    simpa [level,K] using h
  · rintro ⟨rfl,H⟩;simp [level,E.mpr H]
theorem propagating {k:ℕ} (K:0<k) (m:ℤ):2≤level k m ↔ m≠0 ∧ ¬(k=1 ∧ (m=1 ∨ m= -1)) := by
  have A:=vacuum K m;have B:=singleton (k:=k) m;omega
theorem short_root (k:ℕ) (m:ℤ):
    let Δ:ℝ:=(level k m:ℝ)/2
    Δ*(Δ-3)=chiralMassL2 (level k m) := by dsimp;unfold chiralMassL2;ring
end AdS4CFT3.D4FluxProtectedLensEnergy
#print axioms AdS4CFT3.D4FluxProtectedLensEnergy.measured
#print axioms AdS4CFT3.D4FluxProtectedLensEnergy.energy_eq_ground
