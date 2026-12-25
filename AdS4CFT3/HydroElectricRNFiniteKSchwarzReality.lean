import AdS4CFT3.HydroElectricRNFiniteKAnalyticResponse
/-!
# Reality of the actual finite-real-k axial retarded master response

Complex conjugation of the real coefficient radial equation and its
strong EF horizon domain takes s to conjugate s, preserving the
unit Dirichlet source. True response uniqueness identifies the
conjugate value on the whole causal domain, including the real
Fourier boundary. No frequency-series or conjugation of the
chosen integral normalization is needed.
-/
noncomputable section
open Complex Real Set
open scoped ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

lemma reflect_diff {Y:ℝ→ℂ} {v:ℂ} {u:ℝ} (D:HasDerivAt Y v u):
    HasDerivAt (fun x=>conj (Y x)) (conj v) u:=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u D

theorem regular_reflection {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a K c s Y D):
    RegularEF a K c (conj s) (fun u=>conj (Y u)) (fun u=>conj (D u)):=by
  refine ⟨Complex.continuous_conj.comp_continuousOn A.fieldC,
    Complex.continuous_conj.comp_continuousOn A.slopeC,?_⟩
  intro u U;obtain ⟨p,y,d,e⟩:=A.equation u U
  refine ⟨conj p,reflect_diff y,reflect_diff d,?_⟩
  have H:=congrArg (fun x:ℂ=>conj x) e
  simpa only [map_zero,map_mul,map_add,map_sub,map_ofNat,Complex.conj_ofReal] using H

theorem named_reality {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (root:rootEq a K c) (causal:0≤s.re):
    response (K:=K) (c:=c) ha hot (s:=conj s) (by simpa using causal)=
      conj (response (K:=K) (c:=c) ha hot causal):=by
  obtain ⟨A,src,_⟩:=unit_spec ha hot hK root causal
  have B:=regular_reflection A
  have eq:=physical_response ha hot hK root (s:=conj s) (by simpa using causal) _ _ B
  have E:canonical (conj s) (fun u=>conj (unitField (K:=K) (c:=c) ha hot causal u))
      (fun u=>conj (unitSlope (K:=K) (c:=c) ha hot causal u))=
      conj (response (K:=K) (c:=c) ha hot causal):=by
    unfold response canonical;simp only [map_sub,map_mul]
  rw [E,src,map_one,one_mul] at eq
  exact eq.symm

theorem actual_green_reality {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (root:rootEq a K c) (causal:0≤s.re):
    greenCurve a K c ha hot (conj s)=conj (greenCurve a K c ha hot s):=by
  rw [actual_green ha hot hK root (show conj s∈closedRight by change 0≤(conj s).re;simpa using causal),
    actual_green ha hot hK root (show s∈closedRight from causal)]
  exact named_reality ha hot hK root causal

theorem euclidean_green_real {a K c v:ℝ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (root:rootEq a K c) (V:0≤v):
    (greenCurve a K c ha hot (v:ℂ)).im=0:=by
  have e:=actual_green_reality ha hot hK root (s:=(v:ℂ)) (by simpa using V)
  rw [Complex.conj_ofReal] at e
  have H:=congrArg Complex.im e
  simp only [Complex.conj_im] at H;linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability
