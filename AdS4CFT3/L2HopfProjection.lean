import AdS4CFT3.HopfChargedHarmonics
import AdS4CFT3.HarmonicNorm
import Mathlib.MeasureTheory.Function.ContinuousMapDense
/-! Pullback by the genuine Hopf isometry, and finite-group weighted
projection on L²(S⁷). Equivariance is imposed on actual ae classes,
not by defining the space as the completion of smooth modes. -/
noncomputable section
namespace AdS4CFT3.L2HopfProjection
open Gravity MeasureTheory HopfWeightedDensity SphereInvariance LensReynolds
open scoped BigOperators NNReal
local instance : MulAction Circle SevenSphere:=inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k
local instance : IsFiniteMeasure sphereAngular:=inferInstanceAs (IsFiniteMeasure (volume:Measure Transverse).toSphere)
abbrev H:=Lp ℂ 2 sphereAngular
def embed:SFun→L[ℂ]H:=ContinuousMap.toLp 2 sphereAngular ℂ

def turn {k:ℕ} (g:HopfGroup k):SevenSphere≃ₜSevenSphere:=onSphere (HarmonicNorm.torusRotation (fun _=>g.val))
theorem turn_action {k:ℕ} (g:HopfGroup k) (u:SevenSphere):turn g u=g • u:=by apply Subtype.ext;apply PiLp.ext;intro i;rfl
theorem preserves {k:ℕ} (g:HopfGroup k):MeasurePreserving (turn g) sphereAngular sphereAngular:=angular_preserving _
def U {k:ℕ} (g:HopfGroup k):H→ₗᵢ[ℂ]H:=Lp.compMeasurePreservingₗᵢ ℂ (turn g) (preserves g)
def orbit {k:ℕ} (g:HopfGroup k) (f:SFun):SFun:=f.comp (turn g).toContinuousMap

theorem Uembed {k:ℕ} (g:HopfGroup k) (f:SFun):U g (embed f)=embed (orbit g f):=by
  apply Lp.ext
  have h₁:=Lp.coeFn_compMeasurePreserving (embed f) (preserves g)
  have h₂:=(preserves g).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) sphereAngular f)
  exact h₁.trans (h₂.trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) sphereAngular (orbit g f)).symm)

def project (k:ℕ) [NeZero k] (m:ℤ) (v:H):H:=(Fintype.card (HopfGroup k):ℂ)⁻¹ • ∑ g:HopfGroup k,weight m g⁻¹ • U g v
theorem project_continuous (k:ℕ) [NeZero k] (m:ℤ):Continuous (project k m):=by
  unfold project;exact (continuous_finsetSum _ (fun g _=>(U g).continuous.const_smul (weight m g⁻¹))).const_smul ((Fintype.card (HopfGroup k):ℂ)⁻¹)

theorem project_fixed {k:ℕ} [NeZero k] {m:ℤ} {v:H} (hv:∀g:HopfGroup k,U g v=weight m g • v):project k m v=v:=by
  unfold project
  have e (g:HopfGroup k):weight m g⁻¹ • U g v=v:=by rw [hv,smul_smul,winv,inv_mul_cancel₀ (wne _ _),one_smul]
  simp_rw [e,Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul ℂ,smul_smul];rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_smul]

theorem av_eq (k:ℕ) [NeZero k] (m:ℤ) (f:SFun):av k m f=𝔼 g:HopfGroup k,weight m g⁻¹ • orbit g f:=by
  ext u
  have h:=map_expect (ContinuousMap.evalCLM (R:=ℚ≥0) (M:=ℂ) u) (fun g:HopfGroup k=>weight m g⁻¹ • orbit g f) Finset.univ
  change (𝔼 g:HopfGroup k,weight m g⁻¹*f (g • u))=(𝔼 g:HopfGroup k,weight m g⁻¹ • orbit g f) u
  rw [show ((𝔼 g:HopfGroup k,weight m g⁻¹ • orbit g f) u)=(𝔼 g:HopfGroup k,(weight m g⁻¹ • orbit g f) u) from h]
  apply Finset.expect_congr rfl;intro g _
  change _=weight m g⁻¹*f (turn g u);rw [turn_action]

theorem project_embed (k:ℕ) [NeZero k] (m:ℤ) (f:SFun):project k m (embed f)=embed (av k m f):=by
  have h:av k m f=(Fintype.card (HopfGroup k):ℂ)⁻¹ • ∑ g:HopfGroup k,weight m g⁻¹ • orbit g f:=by
    rw [av_eq];ext u
    simp [Finset.expect,ContinuousMap.smul_apply,NNRat.smul_def]
  rw [h];simp only [project,map_smul,map_sum,Uembed]

theorem embed_dense:DenseRange embed:=ContinuousMap.toLp_denseRange ℂ sphereAngular ℂ (by norm_num)
end AdS4CFT3.L2HopfProjection
#print axioms AdS4CFT3.L2HopfProjection.project_embed
