import AdS4CFT3.FullModeBridge
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Polynomial

/-! # Linear independence of the actual full separated waves
A finite relation is examined at its lowest angular order using u=sinρ.
The leading radial coefficient is one. Genuine independent angular
functions resolve m at fixed ℓ; distinct time characters resolve n.
Nothing in this argument assumes spectral completeness. -/
namespace AdS4CFT3.ModeIndependence
open Dictionary FullModeBridge SphereRotation CartesianHarmonics MeasureTheory Filter Set
open scoped BigOperators Topology Polynomial
noncomputable section

private def eChar (ω : ℝ) : Multiplicative ℝ →* ℂ where
  toFun u := GlobalWave.phase ω u.toAdd
  map_one' := by change GlobalWave.phase ω 0 = 1; simp [GlobalWave.phase]
  map_mul' u v := by
    change GlobalWave.phase ω (u.toAdd+v.toAdd)=GlobalWave.phase ω u.toAdd*GlobalWave.phase ω v.toAdd
    unfold GlobalWave.phase; push_cast; rw [←Complex.exp_add]; congr 1; ring

private theorem eChar_injective : Function.Injective eChar := by
  intro a b h
  have he : GlobalWave.phase a=GlobalWave.phase b := funext (fun t => DFunLike.congr_fun h (Multiplicative.ofAdd t))
  have hd := congrArg (fun f : ℝ→ℂ => deriv f 0) he
  change deriv (GlobalWave.phase a) 0=deriv (GlobalWave.phase b) 0 at hd
  rw [(GlobalWave.phase_hasDerivAt a 0).deriv,(GlobalWave.phase_hasDerivAt b 0).deriv] at hd
  simp [GlobalWave.phase,Complex.I_ne_zero] at hd
  exact hd

/-- Continuous real-time characters at pairwise different frequencies
are linearly independent as actual complex-valued functions. -/
theorem phase_independent : LinearIndependent ℂ GlobalWave.phase :=
  (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp eChar eChar_injective

/-- Grouping repeated labels inside a finite linear relation among an
independent family annihilates the sum of coefficients in each fiber. -/
private theorem grouped_zero {ι κ V : Type*} [DecidableEq κ] [AddCommGroup V] [Module ℂ V]
    {v : κ→V} (hv : LinearIndependent ℂ v) (s : Finset ι) (q : ι→κ) (a : ι→ℂ)
    (h : ∑ i∈s,a i • v (q i)=0) {j : κ} (hj : j∈s.image q) :
    ∑ i∈s.filter (fun i => q i=j),a i=0 := by
  classical
  let c := fun j => ∑ i∈s.filter (fun i => q i=j),a i
  have he : ∑ j∈s.image q,c j • v j=0 := by
    rw [←h]
    calc
      _ = ∑ j∈s.image q,∑ i∈s.filter (fun i => q i=j),a i • v (q i) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [show c j=∑ i∈s.filter (fun i=>q i=j),a i from rfl,Finset.sum_smul]
        apply Finset.sum_congr rfl; intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem q hi) _
  exact (linearIndependent_iff'.mp hv) _ c he _ hj

theorem radial_center_chart (Δ : ℝ) (l : ℕ) (p : ℝ[X]) {u : ℝ} (h0 : 0<u) (h1 : u<1) :
    GlobalWave.radialMode Δ l p (Real.arcsin u)=u^l*(1-u^2)^(Δ/2)*p.eval (u^2) := by
  unfold GlobalWave.radialMode GlobalSpectrum.radialX GlobalSpectrum.prefactor
  rw [Real.sin_arcsin (by linarith) h1.le]
  have h : (u^2)^((l:ℝ)/2)=u^l := by
    calc
      _ = (u^(2:ℝ))^((l:ℝ)/2) := by rw [Real.rpow_two]
      _ = u^((2:ℝ)*((l:ℝ)/2)) := (Real.rpow_mul h0.le _ _).symm
      _ = u^l := by rw [show (2:ℝ)*((l:ℝ)/2)=(l:ℝ) by ring,Real.rpow_natCast]
  rw [h]

def wave (Δ : ℝ) (p : Mode→ℝ[X]) (b : Mode) : ℝ→ℝ→TwoSphere→ℂ :=
  GlobalWave.separated (Δ+(b.level:ℝ)) (GlobalWave.radialMode Δ b.spin (p b)) (angular b)

/-- Extract the first nonvanishing angular-order group of a hypothetical
finite spacetime relation. No choice of a common nonzero radial point or
of earlier basis vectors is assumed. -/
private theorem leading_group (Δ : ℝ) (p : Mode→ℝ[X]) (hp : ∀ i,(p i).coeff 0=1)
    (s : Finset Mode) (a : Mode→ℂ) (l : ℕ) (hmin : ∀ i∈s,l ≤ i.spin)
    (hrel : ∑ i∈s,a i • wave Δ p i=0) (t : ℝ) (v : TwoSphere) :
    ∑ i∈s.filter (fun i=>i.spin=l),a i*GlobalWave.phase (Δ+(i.level:ℝ)) t*angular i v=0 := by
  let coeff := fun i : Mode => a i*GlobalWave.phase (Δ+(i.level:ℝ)) t*angular i v
  let H := fun u : ℝ => ∑ i∈s,coeff i*((u^(i.spin-l)*(p i).eval (u^2):ℝ):ℂ)
  have hc : Continuous H := by
    apply continuous_finsetSum; intro i hi
    apply continuous_const.mul
    apply Complex.continuous_ofReal.comp
    exact (continuous_id.pow _).mul ((Polynomial.continuous (p i)).comp (continuous_id.pow 2))
  have hz (u : ℝ) (hu : 0<u) (hv : u<1) : H u=0 := by
    let D := (1-u^2)^(Δ/2)
    have hd : 0<D := Real.rpow_pos_of_pos (by nlinarith) _
    have he := congrFun (congrFun (congrFun hrel t) (Real.arcsin u)) v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    change (∑ i∈s, a i*wave Δ p i t (Real.arcsin u) v)=0 at he
    have hmul : ((u^l*D:ℝ):ℂ)*H u=0 := by
      rw [←he]
      unfold H; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro i hi
      have hpow : u^l*u^(i.spin-l)=u^i.spin := by rw [←pow_add,Nat.add_sub_of_le (hmin i hi)]
      have hcast := congrArg Complex.ofReal hpow
      push_cast at hcast
      unfold wave GlobalWave.separated; rw [radial_center_chart Δ i.spin (p i) hu hv]
      change _= a i*(GlobalWave.phase _ t*((u^i.spin*D*(p i).eval (u^2):ℝ):ℂ)*angular i v)
      dsimp only [coeff]; push_cast
      rw [←hcast]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast (mul_pos (pow_pos hu _) hd).ne')
  have hlim : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht ht'
    exact (hz t ht ht').symm
  have he := tendsto_nhds_unique (hc.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi 0) |>.tendsto) hlim
  rw [←he,Finset.sum_filter]; unfold H
  apply Finset.sum_congr rfl
  intro i hi; by_cases hs : i.spin=l
  · simp [coeff,hs,←Polynomial.coeff_zero_eq_eval_zero,hp]
  · have hpos : 0 < i.spin-l := by have := hmin i hi; omega
    simp [coeff,hs,zero_pow hpos.ne']

private def tag (l : ℕ) (b : Mode) : Fin (2*l+1) := ⟨min b.shifted (2*l), by omega⟩
private def Yn (l : ℕ) (i : Fin (2*l+1)) : TwoSphere→ℂ :=
  restrictSphere (cartesianHarmonic (SphericalHarmonics.magneticIndex l i) l)

private theorem tag_val {l : ℕ} {b : Mode} (h : b.spin=l) : (tag l b).val=b.shifted := by
  have hb := b.inRange; simp [tag,min_eq_left (by omega : b.shifted≤2*l)]

private theorem Yn_tag {l : ℕ} {b : Mode} (h : b.spin=l) : Yn l (tag l b)=angular b := by
  unfold Yn angular SphericalHarmonics.magneticIndex Mode.weight
  rw [tag_val h,←h]

private theorem mode_ext' {a b : Mode} (hl : a.spin=b.spin) (hm : a.shifted=b.shifted)
    (hk : a.level=b.level) : a=b := by
  obtain ⟨n,l,m,r⟩ := a
  obtain ⟨n',l',m',r'⟩ := b
  change l=l' at hl; change m=m' at hm
  change 2*n+l=2*n'+l' at hk
  subst l'; subst m'
  have hn : n=n' := by omega
  subst n'; rfl

/-- Global independence for *any* choice of normalized radial polynomials.
The radial field equations are not needed for the independence step. -/
theorem wave_independent (Δ : ℝ) (p : Mode→ℝ[X]) (hp : ∀ b,(p b).coeff 0=1) :
    LinearIndependent ℂ (wave Δ p) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a h0 j hj
  by_contra hne
  let S := s.filter (fun i => a i≠0)
  have hS : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hne⟩⟩
  obtain ⟨b,hb,hmin⟩ := S.exists_min_image Mode.spin hS
  have h0s : ∑ i∈S,a i • wave Δ p i=0 := by
    rw [←h0]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have ha : a i=0 := by simpa [S,hi] using hn
    rw [ha,zero_smul]
  let l := b.spin
  let T := S.filter (fun i=>i.spin=l)
  let U := T.filter (fun i=>tag l i=tag l b)
  have hbT : b∈T := Finset.mem_filter.mpr ⟨hb,rfl⟩
  have hbU : b∈U := Finset.mem_filter.mpr ⟨hbT,rfl⟩
  have hY (t : ℝ) : ∑ i∈T,(a i*GlobalWave.phase (Δ+(i.level:ℝ)) t) • Yn l (tag l i)=0 := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have h := leading_group Δ p hp S a l hmin h0s t x
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl; intro i hi
    rw [Yn_tag (Finset.mem_filter.mp hi).2]
  have hU (t : ℝ) : ∑ i∈U,a i*GlobalWave.phase (Δ+(i.level:ℝ)) t=0 :=
    grouped_zero (sphere_multiplet_independent l) T (tag l) _ (hY t) (Finset.mem_image_of_mem _ hbT)
  have htime : ∑ i∈U,a i • GlobalWave.phase (Δ+(i.level:ℝ))=0 := by
    funext t; simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hU t
  have hL := grouped_zero phase_independent U (fun i=>Δ+(i.level:ℝ)) a htime (Finset.mem_image_of_mem _ hbU)
  have hlast : U.filter (fun i=>Δ+(i.level:ℝ)=Δ+(b.level:ℝ))={b} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · intro ⟨hi,hlevel⟩
      have hT := (Finset.mem_filter.mp hi).1
      have htag := (Finset.mem_filter.mp hi).2
      have hs : i.spin=l := (Finset.mem_filter.mp hT).2
      have hshift := congrArg (fun k : Fin (2*l+1) => k.val) htag
      change (tag l i).val=(tag l b).val at hshift
      rw [tag_val hs,tag_val (b:=b) (l:=l) rfl] at hshift
      apply mode_ext' hs hshift
      exact_mod_cast (add_left_cancel hlevel : (i.level:ℝ)=(b.level:ℝ))
    · rintro rfl; exact ⟨hbU,rfl⟩
  rw [hlast,Finset.sum_singleton] at hL
  exact (Finset.mem_filter.mp hb).2 hL

/-- One representative chosen from the separately proved radial solution
space for every actual spherical harmonic label. -/
def chosen (Δ : ℝ) (hΔ : 1/2<Δ) (b : Mode) : ℝ[X] :=
  Classical.choose (FullModeBridge.mode_realized hΔ b)

theorem chosen_spec (Δ : ℝ) (hΔ : 1/2<Δ) (b : Mode) :
    FullModeBridge.Witness Δ (Δ+(b.level:ℝ)) b (chosen Δ hΔ b) :=
  Classical.choose_spec (FullModeBridge.mode_realized hΔ b)

theorem bulk_modes_independent {Δ : ℝ} (hΔ : 1/2<Δ) :
    LinearIndependent ℂ (wave Δ (chosen Δ hΔ)) :=
  wave_independent Δ (chosen Δ hΔ) (fun b => (chosen_spec Δ hΔ b).radial.normalized)

def indexMode (k : ℕ) (m : ℤ) (i : Fin (sectorMultiplicity k m)) : Mode :=
  (Dictionary.sectorEquiv k m ((Dictionary.sectorEquivFin k m).symm i)).val

private theorem index_injective (k : ℕ) (m : ℤ) : Function.Injective (indexMode k m) :=
  Subtype.val_injective.comp ((Dictionary.sectorEquiv k m).injective.comp (Dictionary.sectorEquivFin k m).symm.injective)

/-- The exact k,m multiplicity is now the dimension of an actual
finite-dimensional span of complex spacetime functions, rather than
only a count of labels carrying witnesses. It is not asserted to
exhaust a Hilbert or spectral subspace. -/
theorem sector_span_dimension {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (m : ℤ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin (sectorMultiplicity k m) =>
      wave Δ (chosen Δ hΔ) (indexMode k m i))))=sectorMultiplicity k m := by
  simpa [Function.comp_def] using finrank_span_eq_card ((bulk_modes_independent hΔ).comp (indexMode k m) (index_injective k m))

/-- The chosen, globally independent functions actually solve the
spacetime equation and not only the separated label/radial conditions. -/
theorem chosen_solves {Δ : ℝ} (hΔ : 1/2<Δ) (b : Mode) (t ρ : ℝ)
    (hs : Real.sin ρ≠0) (hc : Real.cos ρ≠0) (x : TwoSphere) :
    GlobalWave.normalizedKG (Δ*(Δ-3)) (wave Δ (chosen Δ hΔ) b) t ρ x=0 := by
  let p := chosen Δ hΔ b
  have H := chosen_spec Δ hΔ b
  obtain ⟨hr,hrr⟩ := GlobalWave.radialMode_regular Δ b.spin p ρ hs hc
  exact GlobalWave.separated_klein_gordon Δ (Δ+(b.level:ℝ)) _ _ _ t ρ x hr hrr H.rotationCasimir
    (H.radial.equation ρ hs hc)

/-- A genuine injective linear map on finite linear combinations of PBW
descendants. This does not assert Hilbert-space completion, inclusion of
null relations outside the long module, or a full conformal intertwiner. -/
def boundaryMap {Δ : ℝ} (hΔ : 1/2<Δ) :
    (Desc →₀ ℂ) →ₗ[ℂ] (ℝ→ℝ→TwoSphere→ℂ) :=
  Finsupp.linearCombination ℂ (fun d => wave Δ (chosen Δ hΔ) (toBulk d))

theorem boundaryMap_injective {Δ : ℝ} (hΔ : 1/2<Δ) :
    Function.Injective (boundaryMap hΔ) := by
  have hinj : Function.Injective toBulk := by
    intro d e h
    simpa only [boundary_roundtrip] using congrArg toBoundary h
  exact (bulk_modes_independent hΔ).comp toBulk hinj

#print axioms bulk_modes_independent
#print axioms sector_span_dimension
#print axioms boundaryMap_injective
end
end AdS4CFT3.ModeIndependence
