import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import AdS4CFT3.DibaryonNormalCore
import AdS4CFT3.DibaryonModuliMotion
/-! Every zero-Jacobi field, not just a subfamily of examples, integrates
at first order to a moving projective hyperplane. The normal profile is
the exact linear form producing that hyperplane's velocity. -/
noncomputable section
namespace AdS4CFT3.DibaryonZeroModes
open ProjectiveBiform ProjectiveBochner ProjectiveSectionL2 ProjectiveSectionBasis DibaryonNormalSpectrum DibaryonHyperplanes DibaryonModuliMotion DibaryonAngularAverage ToricLift MvPolynomial
open scoped BigOperators
abbrev W:=Fin 3→ℂ
def lin (c:W):MixedPolynomial 2:=∑i,c i • X (.inl i)
theorem bi (c:W):lin c∈biSpace 2 1 0:=by
  apply Submodule.sum_mem;intro i _
  apply Submodule.smul_mem
  exact isWeightedHomogeneous_X ℂ (biWeight 2) (.inl i)
def mk (c:W):harmonicBiforms 2 1 0:=⟨⟨lin c,bi c⟩,mixed_axis_trace_zero 2 (bi c) (Or.inr rfl)⟩
def encode:W→ₗ[ℂ]harmonicBiforms 2 1 0 where
  toFun:=mk
  map_add' c d:=by apply Subtype.ext;apply Subtype.ext;change lin (c+d)=lin c+lin d;simp [lin,add_smul,Finset.sum_add_distrib]
  map_smul' s c:=by apply Subtype.ext;apply Subtype.ext;change lin (s • c)=s • lin c;simp [lin,Finset.smul_sum,mul_smul]
theorem evaluate_linear (c:W) (w:E 2):mixedEval 2 w.ofLp (lin c)=test c w:=by
  simp [lin,test,mixedEval,MvPolynomial.smul_eq_C_mul]
theorem injective:Function.Injective encode:=by
  intro c b H;funext i
  let w:E 2:=WithLp.toLp 2 (Pi.single i 1)
  have D:=congrArg (fun z:harmonicBiforms 2 1 0=>mixedEval 2 w.ofLp z.val.val) H
  change mixedEval 2 w.ofLp (lin c)=mixedEval 2 w.ofLp (lin b) at D
  rw [evaluate_linear c w,evaluate_linear b w] at D
  simpa [test,w,Pi.single_apply] using D
/-- The inverse is given without any basis choices by the three constant
Wirtinger derivatives of the linear normal section. -/
def recover (p:harmonicBiforms 2 1 0):W:=fun i=>(pderiv (.inl i) p.val.val).coeff 0
theorem recovery (p:harmonicBiforms 2 1 0):encode (recover p)=p:=by
  apply Subtype.ext;apply Subtype.ext
  change lin (recover p)=p.val.val
  have e:=((ProjectiveSectionDifferential.eulers 2 p.val.property).1)
  rw [one_smul] at e;rw [←e];unfold lin ProjectiveSectionDifferential.eu
  apply Finset.sum_congr rfl;intro i _
  have H:p.val.val.IsHomogeneous 1:=biform_homogeneous 2 p.val.property
  have z:(pderiv (.inl i) p.val.val).IsHomogeneous 0:=H.pderiv
  have C0:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr z)
  change ((pderiv (.inl i) p.val.val).coeff 0) • X (.inl i)=X (.inl i)*pderiv (.inl i) p.val.val
  rw [MvPolynomial.smul_eq_C_mul,mul_comm,←C0]
theorem surjective:Function.Surjective encode:=fun p=>⟨recover p,recovery p⟩
theorem exact_zero (u:Space 2 1):u∈eigenspace 0↔∃c:W,mapBlock 2 1 0 (mk c)=u:=by
  have e:((band 0:ℝ):ℂ)=0:=by simp [band]
  rw [←e,exact_eigenspace]
  constructor
  · rintro ⟨p,rfl⟩;obtain ⟨c,rfl⟩:=surjective p;exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩;exact ⟨mk c,rfl⟩
theorem integrates {x:Mods} (F:Frame x) (u:Space 2 1) (h:u∈eigenspace 0):
    ∃c:W,mapBlock 2 1 0 (mk c)=u ∧ ∀w:E 2,HasDerivAt (fun r:ℝ=>tilt F ((r:ℂ) • c) w)
      ((-mixedEval 2 w.ofLp (lin c)) • F.n) 0:=by
  obtain ⟨c,hc⟩:=(exact_zero u).mp h
  exact ⟨c,hc,fun w=>by rw [evaluate_linear];exact speed F c w⟩
end AdS4CFT3.DibaryonZeroModes
#print axioms AdS4CFT3.DibaryonZeroModes.integrates
