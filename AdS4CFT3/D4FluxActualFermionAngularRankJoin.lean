import AdS4CFT3.D4FluxOrdinarySmoothSpectralResolution
import AdS4CFT3.D4FluxRaritaActualTowerPhysicalResidual
import AdS4CFT3.D4FluxActualFermionLevelArithmetic

/-! # True physical ordinary and transverse spinor angular ranks

Each ordinary branch is the actual fixed-output-Weyl Haar
Hilbert layer, for which the two geometric polynomial
representations have been proved to exhaust smooth
eigenfields with uniform rotation jets. Establish that
both representation maps are injective: the negative
branch follows from real-sphere homogeneous restriction;
the positive branch first cancels the geometric normal
Clifford involution. This ensures the Hilbert dimensions
are the actual monogenic counts and not larger abstract
coefficient shell dimensions.

The actual transverse RS families are the genuine real
sphere polynomial images whose smooth spectral exhaustion
and signed local residual were checked separately. The
two signs use opposite ambient input chiralities to retain
one fixed physical output chirality. Their ranks are
supplied by the true Dirac/tangency Fischer sequence.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFermionAngularRankJoin
open D4FluxOrdinarySphereHilbertCore (B negRep posRep project)
open D4FluxOrdinarySmoothSpectralResolution (poly_support normal_support project_inj_supported)
open D4FluxOrdinarySphereContinuousCore (evF evF_apply N N_square)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify field_injective)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaChiralKernelRank (CM CM_mem)
open D4FluxRaritaPolynomialFieldJets (evaluate)
open D4FluxRaritaActualMonogenicRank (monogenic_rank)
open D4FluxRaritaActualTowerRank (choose6 field_rank valueMap)
open D4FluxRaritaActualTowerPhysicalResidual (positiveMap positive_rank)
open D4FluxActualFermionLevelArithmetic
set_option backward.isDefEq.respectTransparency false

theorem ev_monogenic_inj (b:Bool) (p:ℕ) {f g:CM grading b (p:ℂ)}
    (E:evF f.1=evF g.1):f=g:=by
  apply Subtype.ext
  have F:=(CM_mem grading b (p:ℂ) _).mp f.2
  have G:=(CM_mem grading b (p:ℂ) _).mp g.2
  apply field_injective p F.1.1 G.1.1
  intro n
  funext c s
  exact (by
    simpa only [evF_apply] using congrArg (fun v=>v c s n) E)
theorem negRep_inj (b:Bool) (p:ℕ):Function.Injective (negRep b p):=by
  intro f g H
  have F:=(CM_mem grading b (p:ℂ) _).mp f.2
  have G:=(CM_mem grading b (p:ℂ) _).mp g.2
  exact ev_monogenic_inj b p (project_inj_supported b
    (poly_support b _ F.2) (poly_support b _ G.2) H)
theorem posRep_inj (b:Bool) (p:ℕ):Function.Injective (posRep b p):=by
  intro f g H
  have F:=(CM_mem grading (!b) (p:ℂ) _).mp f.2
  have G:=(CM_mem grading (!b) (p:ℂ) _).mp g.2
  have E:=project_inj_supported b (normal_support b _ F.2) (normal_support b _ G.2) H
  apply ev_monogenic_inj (!b) p
  have A:=congrArg N E
  simpa only [N_square] using A

def ordinary (b:Bool) (p:ℕ) (s:Bool):ℚ:=Module.finrank ℂ (B b (p,s))
def transverse (b:Bool) (p:ℕ) (s:Bool):ℚ:=
  if s then Module.finrank ℂ (LinearMap.range (positiveMap p b))
  else Module.finrank ℂ (LinearMap.range (valueMap p b))
theorem ordinary_exact (b:Bool) (p:ℕ) (s:Bool):
    ordinary b p s=ordinaryPolynomial p:=by
  cases s
  · change (Module.finrank ℂ (LinearMap.range (negRep b p)):ℚ)=ordinaryPolynomial p
    rw [LinearMap.finrank_range_of_inj (negRep_inj b p),monogenic_rank,choose6]
    rfl
  · change (Module.finrank ℂ (LinearMap.range (posRep b p)):ℚ)=ordinaryPolynomial p
    rw [LinearMap.finrank_range_of_inj (posRep_inj b p),monogenic_rank,choose6]
    rfl
theorem transverse_exact (b:Bool) (p:ℕ) (hp:0<p) (s:Bool):
    transverse b p s=transversePolynomial p:=by
  cases s
  · change (Module.finrank ℂ (LinearMap.range (valueMap p b)):ℚ)=transversePolynomial p
    exact field_rank hp b
  · change (Module.finrank ℂ (LinearMap.range (positiveMap p b)):ℚ)=transversePolynomial p
    exact positive_rank hp b

theorem ordinary_sign_rank (b:Bool) (p:ℕ):ordinary b p true=ordinary b p false:=by
  rw [ordinary_exact,ordinary_exact]
theorem transverse_sign_rank (b:Bool) (p:ℕ) (hp:0<p):transverse b p true=transverse b p false:=by
  rw [transverse_exact b p hp,transverse_exact b p hp]

def actualLightRS (b:Bool) (n:ℕ):ℚ:=lightRS (fun p=>ordinary b p false) n
def actualHeavyRS (b:Bool) (n:ℕ):ℚ:=heavyRS (fun p=>ordinary b p true) n
def actualLightTrace (b:Bool) (n:ℕ):ℚ:=lightTrace (fun p=>ordinary b p true) n
def actualLightTransverse (b:Bool) (n:ℕ):ℚ:=lightTransverse (fun p=>transverse b p true) n
def actualHeavyTransverse (b:Bool) (n:ℕ):ℚ:=heavyTransverse (fun p=>transverse b p false) n
def actualHeavyTrace (b:Bool) (n:ℕ):ℚ:=heavyTrace (fun p=>ordinary b p false) n

def actualFermion (b:Bool) (n:ℕ):ℚ:=
  actualLightRS b n+actualHeavyRS b n+actualLightTrace b n+
    actualLightTransverse b n+actualHeavyTransverse b n+actualHeavyTrace b n

theorem level_count (b:Bool) (n:ℕ):actualFermion b n=
    128*D4FluxActualClosedFormAllGradeDimension.harmonicPoly n:=by
  have E:actualFermion b n=total (fun p=>ordinary b p false) (fun p=>transverse b p true) n:=by
    unfold actualFermion total actualLightRS actualHeavyRS actualLightTrace
      actualLightTransverse actualHeavyTransverse actualHeavyTrace
      heavyRS lightTrace heavyTransverse
    simp only [ordinary_sign_rank]
    by_cases H:2≤n
    · rw [if_pos H,if_pos H,←transverse_sign_rank b (n-1) (by omega)]
    · rw [if_neg H,if_neg H]
  rw [E]
  apply count (fun p=>ordinary_exact b p false) (fun p hp=>transverse_exact b p hp true)
end D4FluxActualFermionAngularRankJoin
#print axioms AdS4CFT3.D4FluxActualFermionAngularRankJoin.level_count
