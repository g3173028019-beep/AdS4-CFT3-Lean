import AdS4CFT3.ThermalHairBaldRealGeneralSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Schwarz reflection of the actual retarded general-radius scalar family

Conjugation acts on the true Volterra kernel, its finite-slab
integrals, and the unique global normalized seed. Therefore the
complex ingoing field at conjugate Laplace exponent is the actual
conjugate field, not an analytic continuation convention. Uniqueness
of the BF leading and finite traces gives the same symmetry for α
and β. At real growth exponents both actual complex data are real.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real MeasureTheory Complex ComplexConjugate
open scoped Topology Interval

def conjugateField (h : ℝ→ℂ) (r : ℝ):ℂ:=conj (h r)

theorem conjugate_inner (R b : ℝ) (w V h : ℝ→ℂ) (r : ℝ):
    Jost.inner R b (conjugateField w) (conjugateField V) (conjugateField h) r=
      conj (Jost.inner R b w V h r):=by
  unfold Jost.inner
  rw [←intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro t ht
  unfold Jost.driving Jost.trim conjugateField
  by_cases e:t∈Ioc R b
  · simp only [if_pos e,map_mul]
  · simp only [if_neg e,map_zero]

theorem conjugate_flux (R b : ℝ) (w V h : ℝ→ℂ) (p : ℝ→ℝ) (r : ℝ):
    Jost.flux R b (conjugateField w) (conjugateField V) p (conjugateField h) r=
      conj (Jost.flux R b w V p h r):=by
  unfold Jost.flux Jost.trim
  split_ifs
  · dsimp only
    rw [conjugate_inner];simp [conjugateField,map_div₀,map_mul]
  · simp

theorem conjugate_integral (R b : ℝ) (w V h : ℝ→ℂ) (p : ℝ→ℝ) (r : ℝ):
    Jost.integral R b (conjugateField w) (conjugateField V) p (conjugateField h) r=
      conj (Jost.integral R b w V p h r):=by
  unfold Jost.integral
  rw [←intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro t ht
  exact conjugate_flux R b w V h p t

theorem conjugate_slab {R b : ℝ} {w V h : ℝ→ℂ} {p : ℝ→ℝ} {a : ℂ}
    (E : Jost.Solves R b w V p a h):
    Jost.Solves R b (conjugateField w) (conjugateField V) p (conj a) (conjugateField h):=by
  refine ⟨Complex.continuous_conj.comp E.continuous,?_⟩
  intro r hr
  rw [conjugate_integral]
  unfold conjugateField
  rw [E.equation r hr,map_add]

theorem conjugate_seed {R : ℝ} {w V h : ℝ→ℂ} {p : ℝ→ℝ} {a : ℂ}
    (E : Jost.ExteriorSeed R w V p a h):
    Jost.ExteriorSeed R (conjugateField w) (conjugateField V) p (conj a) (conjugateField h):=
  ⟨Complex.continuous_conj.comp E.continuous,by unfold conjugateField;rw [E.horizon],
    fun b h=>conjugate_slab (E.slab b h)⟩

theorem conjugate_kernel (R lam : ℝ) (z : ℂ):
    conjugateField (Jost.phase z (optical R))=Jost.phase (conj z) (optical R) ∧
      conjugateField (Jost.load z (load lam))=Jost.load (conj z) (load lam):=by
  constructor
  · funext r
    unfold conjugateField Jost.phase
    rw [←Complex.exp_conj,map_mul,map_mul,Complex.conj_ofReal,map_ofNat]
  · funext r
    unfold conjugateField Jost.load
    rw [map_sub,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,map_ofNat]

theorem selected_conjugate {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2) {z : ℂ} (zp : 0≤z.re):
    EqOn (Jost.selected (actual_background (lam:=lam) rp hot) 1 (conj z))
      (conjugateField (Jost.selected (actual_background (lam:=lam) rp hot) 1 z)) (Ici R):=by
  let G:=actual_background (lam:=lam) rp hot
  have Z:0≤(conj z).re:=by simpa
  have c:=conjugate_seed (Jost.selected_spec G 1 zp).1
  rw [(conjugate_kernel R lam z).1,(conjugate_kernel R lam z).2,map_one] at c
  exact Jost.exterior_seed_unique (G.admissible Z) (Jost.selected_spec G 1 Z).1 c

theorem outgoing_conjugate {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2) {z : ℂ} (zp : 0≤z.re)
    {r : ℝ} (hr : R≤r):
    Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 (conj z) r=
      conj (Jost.outgoingField (actual_background (lam:=lam) rp hot) 1 z r):=by
  unfold Jost.outgoingField Jost.staticField Jost.clockFactor
  rw [selected_conjugate rp hot zp hr,conjugateField,map_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal]

theorem ResponseFamily.conjugate_data {R lam : ℝ} {rp : 0<R} {hot : 1<3*R^2}
    (F : ResponseFamily R lam rp hot) {z : ℂ} (zp : 0≤z.re):
    F.source (conj z)=conj (F.source z) ∧ F.response (conj z)=conj (F.response z):=by
  let G:=actual_background (lam:=lam) rp hot
  have Z:0≤(conj z).re:=by simpa
  have A:=F.trace z zp
  have B:=F.trace (conj z) Z
  have AX:Tendsto (fun r=>conj (Jost.bfX (Jost.outgoingField G 1 z) r/Jost.logC r)) atTop (𝓝 (conj (F.source z))):=
    Complex.continuous_conj.continuousAt.tendsto.comp A.leading
  have lead:Tendsto (fun r=>Jost.bfX (Jost.outgoingField G 1 (conj z)) r/Jost.logC r) atTop
      (𝓝 (conj (F.source z))):=by
    apply AX.congr'
    filter_upwards [eventually_ge_atTop R] with r h
    dsimp [Jost.bfX,Jost.bfWeight,Jost.logC]
    rw [outgoing_conjugate rp hot zp h];simp [map_div₀,map_mul]
  have e:=tendsto_nhds_unique B.leading lead
  have AB:Tendsto (fun r=>conj (Jost.bfX (Jost.outgoingField G 1 z) r-F.source z*Jost.logC r))
      atTop (𝓝 (conj (F.response z))):=Complex.continuous_conj.continuousAt.tendsto.comp A.response
  have res:Tendsto (fun r=>Jost.bfX (Jost.outgoingField G 1 (conj z)) r-F.source (conj z)*Jost.logC r)
      atTop (𝓝 (conj (F.response z))):=by
    apply AB.congr'
    filter_upwards [eventually_ge_atTop R] with r h
    dsimp [Jost.bfX,Jost.bfWeight,Jost.logC]
    rw [outgoing_conjugate rp hot zp h,e];simp [map_sub,map_mul]
  exact ⟨e,tendsto_nhds_unique B.response res⟩

theorem ResponseFamily.real_data {R lam : ℝ} {rp : 0<R} {hot : 1<3*R^2}
    (F : ResponseFamily R lam rp hot) {z : ℝ} (zp : 0≤z):
    F.source (z:ℂ)=(F.α z:ℂ) ∧ F.response (z:ℂ)=((F.response (z:ℂ)).re:ℂ):=by
  have C:=F.conjugate_data (z:=(z:ℂ)) (by simpa)
  rw [Complex.conj_ofReal] at C
  have A:=Complex.conj_eq_iff_re.mp C.1.symm
  have B:=Complex.conj_eq_iff_re.mp C.2.symm
  exact ⟨by simpa [ResponseFamily.α] using A.symm,B.symm⟩

#print axioms selected_conjugate
#print axioms ResponseFamily.conjugate_data
#print axioms ResponseFamily.real_data
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
