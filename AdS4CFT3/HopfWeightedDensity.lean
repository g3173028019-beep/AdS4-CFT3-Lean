import AdS4CFT3.LensFischer
import AdS4CFT3.SpinorWeightCoordinates
/-! Character-weighted Stone–Weierstrass on the actual sphere covering
S⁷→S⁷/μₖ. Unlike scalar lens averaging, every Hopf character occurs:
this is the density input needed for nontrivial spinor-bundle components. -/
noncomputable section
namespace AdS4CFT3.HopfWeightedDensity
open Gravity ABJM SpherePolynomialDensity LensReynolds LensFischer SpinorWeightCoordinates
open scoped BigOperators
local instance : MulAction Circle SevenSphere:=inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k
local instance (k:ℕ):ContinuousConstSMul (HopfGroup k) SevenSphere:=
  ⟨fun g=>(isometry_iff_dist_eq.mpr (LensCover.hopf_preserves_distance k g)).continuous⟩
abbrev SFun:=C(SevenSphere,ℂ)
def weight {k:ℕ} (m:ℤ) (g:HopfGroup k):ℂ:=(g.val:ℂ)^m
theorem wmul {k:ℕ} (m:ℤ) (g h:HopfGroup k):weight m (g*h)=weight m g*weight m h:=mul_zpow _ _ _
theorem winv {k:ℕ} (m:ℤ) (g:HopfGroup k):weight m g⁻¹=(weight m g)⁻¹:=by unfold weight;change ((g.val:ℂ)⁻¹)^m=_;rw [inv_zpow]
theorem wne {k:ℕ} (m:ℤ) (g:HopfGroup k):weight m g≠0:=zpow_ne_zero _ (Circle.coe_ne_zero _)
theorem wnorm {k:ℕ} (m:ℤ) (g:HopfGroup k):‖weight m g‖=1:=by simp [weight,norm_zpow]

def sector (k:ℕ) (m:ℤ):Submodule ℂ SFun where
  carrier:={f|∀ (g:HopfGroup k) (u:SevenSphere),f (g • u)=weight m g*f u}
  zero_mem':=by simp
  add_mem':=by intro f q hf hq g u;change f (g • u)+q (g • u)=_* (f u+q u);rw [hf,hq];ring
  smul_mem':=by intro c f hf g u;change c*f (g • u)=_*(c*f u);rw [hf];ring

def av (k:ℕ) [NeZero k] (m:ℤ) (f:SFun):SFun where
  toFun u:=𝔼 g:HopfGroup k,weight m g⁻¹*f (g • u)
  continuous_toFun:=by unfold Finset.expect;exact (continuous_finsetSum _ (fun g _=>(f.continuous.comp (continuous_const_smul g)).const_mul _)).const_smul _

theorem av_mem (k:ℕ) [NeZero k] (m:ℤ) (f:SFun):av k m f∈sector k m:=by
  intro h u
  change (𝔼 g:HopfGroup k,weight m g⁻¹*f (g • (h • u)))=weight m h*(𝔼 g:HopfGroup k,weight m g⁻¹*f (g • u))
  rw [Finset.mul_expect]
  apply Fintype.expect_equiv (Equiv.mulRight h)
  intro g;change _=weight m h*(weight m ((g*h)⁻¹)*f ((g*h) • u))
  rw [mul_smul,winv,winv,wmul];field_simp [wne]

theorem av_fixed {k:ℕ} [NeZero k] {m:ℤ} {f:SFun} (hf:f∈sector k m):av k m f=f:=by
  ext u;change (𝔼 g:HopfGroup k,weight m g⁻¹*f (g • u))=f u
  have h (g:HopfGroup k):weight m g⁻¹*f (g • u)=f u:=by rw [hf g u,winv,←mul_assoc,inv_mul_cancel₀ (wne _ _),one_mul]
  simp_rw [h];exact Fintype.expect_const _

def lin (k:ℕ) [NeZero k] (m:ℤ):SFun→ₗ[ℂ]SFun where
  toFun:=av k m
  map_add' f q:=by ext u;change (𝔼 g:HopfGroup k,weight m g⁻¹*(f (g • u)+q (g • u)))=_;simp_rw [mul_add,Finset.expect_add_distrib];rfl
  map_smul' c f:=by
    ext u;change (𝔼 g:HopfGroup k,weight m g⁻¹*(c*f (g • u)))=c*(𝔼 g:HopfGroup k,weight m g⁻¹*f (g • u))
    simp_rw [mul_left_comm (weight m _)] ;rw [Finset.mul_expect]

def proj (k:ℕ) [NeZero k] (m:ℤ):SFun→L[ℂ]SFun:=(lin k m).mkContinuous 1 (by
  intro f;rw [one_mul];apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro u;change ‖𝔼 g:HopfGroup k,weight m g⁻¹*f (g • u)‖≤‖f‖
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro g _;rw [norm_mul,wnorm,one_mul];exact f.norm_coe_le_norm _)

theorem projected_dense {k:ℕ} [NeZero k] {m:ℤ} {f:SFun} (hf:f∈sector k m):
    f∈closure ((proj k m) '' Set.range spherePoly):=by
  have h:=mem_closure_image ((proj k m).continuous.continuousAt (x:=f)) (dense_sphere_polynomials f)
  change av k m f∈_ at h;simpa only [av_fixed hf] using h

end AdS4CFT3.HopfWeightedDensity
#print axioms AdS4CFT3.HopfWeightedDensity.projected_dense
