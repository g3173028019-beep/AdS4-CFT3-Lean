import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticFullMatrix
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticResponse
/-!
# Exact contact-subtracted longitudinal normal response form

The scalar energy and charge readouts have distinct
normalizations, and the metric charge Ward term is local.
Subtract that term and weight the charge row by 8ν²/9.
The resulting Hermitian pairing factorizes into the actual
two Robin traces, with positive weights and independent
linear source combinations. This gives static negative
definiteness and dynamic strict positive-real paired response
from the true radial energy identities. No continuation
of a static or finite-temperature trace is assumed.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
open scoped ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def normalPairing (K ν:ℝ) (R:Readout) (h z:ℂ):ℂ:=
  conj h*R.energy h z+(8*ν^2/9:ℝ)*conj z*
    (R.charge h z-3/(2*(ν:ℂ)*(K:ℂ))*h)

def normalWeightP (K c e:ℝ):ℝ:=K*c/(6*(c-e))
def normalWeightM (K c e:ℝ):ℝ:= -K*e/(6*(c-e))
def normalSource (ν c:ℝ) (h z:ℂ):ℂ:=h+(8*ν/c:ℝ)*z

lemma normal_weights_positive {K c e:ℝ} (K0:0<K) (C:0<c) (E:e<0):
    0<normalWeightP K c e∧0<normalWeightM K c e:=by
  have gap:0<c-e:=by linarith
  unfold normalWeightP normalWeightM
  constructor
  · positivity
  · apply div_pos _ (by positivity)
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos K0) E

lemma normal_source_injective {ν c e:ℝ} (ν0:ν≠0) (c0:c≠0) (e0:e≠0)
    (ce:c≠e) {h z:ℂ}
    (A:normalSource ν c h z=0) (B:normalSource ν e h z=0):h=0∧z=0:=by
  have cC:(c:ℂ)≠0:=ofReal_ne_zero.mpr c0
  have eC:(e:ℂ)≠0:=ofReal_ne_zero.mpr e0
  have nC:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have ceC:(c:ℂ)-(e:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast ce)
  unfold normalSource at A B
  push_cast at A B
  have S:(8:ℂ)*(ν:ℂ)*((c:ℂ)-(e:ℂ))*z=0:=by
    field_simp [cC] at A
    field_simp [eC] at B
    linear_combination (norm:=ring) (c:ℂ)*B-(e:ℂ)*A
  have Z:z=0:=(mul_eq_zero.mp S).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) nC) ceC)
  rw [Z,mul_zero,add_zero] at A
  exact ⟨A,Z⟩

lemma normal_conj_product (z:ℂ):(normSq z:ℂ)=conj z*z:=by
  apply Complex.ext <;>simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;>ring

lemma normal_response_weighted_coeffs {K ν c e:ℝ} (K0:K≠0) (ν0:ν≠0)
    (c0:c≠0) (e0:e≠0) (ce:c≠e) (prod:c*e= -12*K) (x y:ℂ):
    let R:=Longitudinal.response 3 (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ) x y
    let p:ℂ:=normalWeightP K c e
    let m:ℂ:=normalWeightM K c e
    let A:ℂ:=((8*ν/c:ℝ):ℂ)
    let B:ℂ:=((8*ν/e:ℝ):ℂ)
    R.energyMetric=p*x+m*y∧
    R.energyElectric=p*A*x+m*B*y∧
    (8*ν^2/9:ℝ)*(R.densityMetric-3/(2*(ν:ℂ)*(K:ℂ)))=p*A*x+m*B*y∧
    (8*ν^2/9:ℝ)*R.densityElectric=p*A^2*x+m*B^2*y:=by
  have k0:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0
  have n0:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have cp:(c:ℂ)≠0:=ofReal_ne_zero.mpr c0
  have cm:(e:ℂ)≠0:=ofReal_ne_zero.mpr e0
  have cc:(c:ℂ)-(e:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast ce)
  have pc:(c:ℂ)*(e:ℂ)= -12*(K:ℂ):=by exact_mod_cast prod
  dsimp [Longitudinal.response,normalWeightP,normalWeightM]
  push_cast
  refine ⟨?_,?_,?_,?_⟩
  · ring
  · field_simp [cp,cm,cc];ring
  · have Z:(c:ℂ)*(e:ℂ)= -4*3*(K:ℂ):=by rw [pc];ring
    rw [show 3/(2*(ν:ℂ)*(K:ℂ))+(c:ℂ)*(e:ℂ)/(8*(ν:ℂ)*((c:ℂ)-(e:ℂ)))*(y-x)-
      3/(2*(ν:ℂ)*(K:ℂ))=(c:ℂ)*(e:ℂ)/(8*(ν:ℂ)*((c:ℂ)-(e:ℂ)))*(y-x) by ring,pc]
    field_simp [cp,cm,cc,n0] <;>ring
  · calc
      _ = ((K:ℂ)/((c:ℂ)*(e:ℂ)))*(64*(ν:ℂ)^2/(6*((c:ℂ)-(e:ℂ))))*((e:ℂ)*x-(c:ℂ)*y):=by
        rw [pc];field_simp [k0,cc];ring
      _ = _ :=by field_simp [cp,cm,cc];ring

theorem normal_pairing_diagonal {K ν c e:ℝ} (K0:K≠0) (ν0:ν≠0) (c0:c≠0)
    (e0:e≠0) (ce:c≠e) (prod:c*e= -12*K) (x y h z:ℂ):
    normalPairing K ν (Longitudinal.response 3 (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ) x y) h z=
      (normalWeightP K c e:ℂ)*x*(normSq (normalSource ν c h z):ℂ)+
      (normalWeightM K c e:ℂ)*y*(normSq (normalSource ν e h z):ℂ):=by
  let R:=Longitudinal.response 3 (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ) x y
  obtain ⟨A,B,C,D⟩:=normal_response_weighted_coeffs K0 ν0 c0 e0 ce prod x y
  change normalPairing K ν R h z=_
  unfold normalPairing Readout.energy Readout.charge
  rw [show R.densityMetric*h+R.densityElectric*z-3/(2*(ν:ℂ)*(K:ℂ))*h=
    (R.densityMetric-3/(2*(ν:ℂ)*(K:ℂ)))*h+R.densityElectric*z by ring]
  rw [show (8*ν^2/9:ℝ)*conj z*((R.densityMetric-3/(2*(ν:ℂ)*(K:ℂ)))*h+R.densityElectric*z)=
    conj z*((8*ν^2/9:ℝ)*(R.densityMetric-3/(2*(ν:ℂ)*(K:ℂ))))*h+
    conj z*((8*ν^2/9:ℝ)*R.densityElectric)*z by ring]
  rw [A,B,C,D,normal_conj_product,normal_conj_product]
  unfold normalSource
  simp only [map_add,map_mul,Complex.conj_ofReal]
  ring

theorem normal_pairing_strict_positive {K ν c e:ℝ} (K0:0<K) (ν0:ν≠0)
    (C:0<c) (E:e<0) (prod:c*e= -12*K) (x y s:ℂ)
    (X:0<(s*x).re) (Y:0<(s*y).re) {h z:ℂ} (src:h≠0∨z≠0):
    0<(s*normalPairing K ν (Longitudinal.response 3 (K:ℂ) (ν:ℂ) (c:ℂ) (e:ℂ) x y) h z).re:=by
  rw [normal_pairing_diagonal K0.ne' ν0 C.ne' E.ne (show c≠e by linarith) prod]
  rw [show s*((normalWeightP K c e:ℂ)*x*(normSq (normalSource ν c h z):ℂ)+
      (normalWeightM K c e:ℂ)*y*(normSq (normalSource ν e h z):ℂ))=
      (normalWeightP K c e:ℂ)*((s*x)*(normSq (normalSource ν c h z):ℂ))+
      (normalWeightM K c e:ℂ)*((s*y)*(normSq (normalSource ν e h z):ℂ)) by ring]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_zero]
  obtain ⟨p,m⟩:=normal_weights_positive K0 C E
  have p0:=mul_pos p X
  have m0:=mul_pos m Y
  have hp:0≤normSq (normalSource ν c h z):=normSq_nonneg _
  have hm:0≤normSq (normalSource ν e h z):=normSq_nonneg _
  by_cases H:normalSource ν c h z=0
  · have N:normalSource ν e h z≠0:=by
      intro T
      obtain ⟨a,b⟩:=normal_source_injective ν0 C.ne' E.ne (by linarith) H T
      exact src.elim (fun n=>n a) (fun n=>n b)
    rw [H,normSq_zero,mul_zero,mul_zero,zero_add]
    exact mul_pos m (mul_pos Y (lt_of_le_of_ne (normSq_nonneg _) (fun e=>N (normSq_eq_zero.mp e.symm))))
  · exact add_pos_of_pos_of_nonneg (mul_pos p (mul_pos X (lt_of_le_of_ne (normSq_nonneg _) (fun e=>H (normSq_eq_zero.mp e.symm)))))
      (mul_nonneg m.le (mul_nonneg Y.le hm))

theorem actual_dynamic_longitudinal_pairing_positive {K ν:ℝ} {s:ℂ} (K0:0<K)
    (ν0:ν≠0) (S:0≤s.re) (s0:s≠0) {h z:ℂ} (src:h≠0∨z≠0)
    {M:MetricSources} {N:NormalCoefficients} {ψ ψd v vd:ℝ→ℂ}
    (I:InvariantPair 3 K (rootP 3 K) (rootM 3 K) s ψ ψd v vd)
    (U:CoupledUV 3 K ν s h z M N ψ ψd v vd):
    0<(-s*(conj h*extremalEnergyReadout M N+(8*ν^2/9:ℝ)*conj z*extremalChargeReadout K ν M N)).re:=by
  have ha:0≤(3:ℝ):=by norm_num
  obtain ⟨rp,rm⟩:=roots ha K0.le
  obtain ⟨C,E⟩:=root_signs (by norm_num:0<(3:ℝ)) K0
  obtain ⟨x,y,hx,hy,R⟩:=actual_extremal_longitudinal_matrix K0 ν0 S s0
  obtain ⟨Y,D,A,ys,Y0⟩:=hx
  obtain ⟨X,Q,B,xs,X0⟩:=hy
  have H:0<(-s*x).re:=Y0 ▸ actual_extremal_polar_positive_real K0 rp S s0 A ys
  have J:0<(-s*y).re:=X0 ▸ actual_extremal_polar_positive_real K0 rm S s0 B xs
  have prod:rootP 3 K*rootM 3 K= -12*K:=by rw [root_product ha K0.le];ring
  obtain ⟨a,b⟩:=R h z M N ψ ψd v vd I U
  rw [a,b]
  exact normal_pairing_strict_positive K0 ν0 C E prod x y (-s) H J src

theorem actual_static_longitudinal_pairing_negative {K ν:ℝ} (K0:0<K) (ν0:ν≠0)
    {Y D P X E Q:ℝ→ℂ}
    (A:StaticOuterRegular K (rootP 3 K) Y D P) (ys:P 0+((rootP 3 K/K:ℝ):ℂ)*Y 0=1)
    (B:StaticOuterRegular K (rootM 3 K) X E Q) (xs:Q 0+((rootM 3 K/K:ℝ):ℂ)*X 0=1)
    {h z:ℂ} (src:h≠0∨z≠0) {M:MetricSources} {N:NormalCoefficients}
    {ψ ψd v vd:ℝ→ℂ}
    (I:StaticInvariantPair K (rootP 3 K) (rootM 3 K) ψ ψd v vd)
    (U:CoupledUV 3 K ν 0 h z M N ψ ψd v vd):
    (conj h*extremalEnergyReadout M N+(8*ν^2/9:ℝ)*conj z*extremalChargeReadout K ν M N).re<0:=by
  have ha:0≤(3:ℝ):=by norm_num
  obtain ⟨rp,rm⟩:=roots ha K0.le
  obtain ⟨C,E⟩:=root_signs (by norm_num:0<(3:ℝ)) K0
  obtain ⟨H,_⟩:=static_extremal_unit_response_positive K0 rp A ys
  obtain ⟨J,_⟩:=static_extremal_unit_response_positive K0 rm B xs
  have hp:0<((-1:ℂ)*Y 0).re:=by simpa using H
  have hm:0<((-1:ℂ)*X 0).re:=by simpa using J
  have prod:rootP 3 K*rootM 3 K= -12*K:=by rw [root_product ha K0.le];ring
  obtain ⟨a,b⟩:=actual_static_longitudinal_matrix_of_masters K0 ν0 A ys B xs h z M N ψ ψd v vd I U
  rw [a,b]
  have W:=normal_pairing_strict_positive K0 ν0 C E prod (Y 0) (X 0) (-1) hp hm src
  unfold normalPairing at W
  simpa only [neg_one_mul,Complex.neg_re,neg_pos] using W

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
