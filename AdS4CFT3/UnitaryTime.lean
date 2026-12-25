import AdS4CFT3.OneParticleUnitary
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Strongly continuous global-time action on the true packet Hilbert space
The unitary multiplier is determined by the phases of the spacetime
solutions. Its restriction to the CFT domain is independently given
by a polynomial substitution, not merely defined by conjugation. -/
namespace AdS4CFT3.UnitaryTime
open MvPolynomial CartesianHarmonics BoundaryFischer BallEquation GlobalWave HilbertPackets GramPositivity
open OneParticleUnitary FullGram PhysicalGram JacobiNorm BallJacobi SphereHilbertCasimir
open Filter Set
open scoped Topology BigOperators ENNReal
noncomputable section

def ω (d : Dimension) (k : Key) := d.val+freq k.1 k.2

theorem phase_abs (w t : ℝ) : ‖phase w t‖=1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
theorem phase_time (w s t : ℝ) : phase w (s+t)=phase w s*phase w t := by
  unfold phase;rw [←Complex.exp_add];push_cast;congr 1;ring
theorem phase_energy (w v t : ℝ) : phase (w+v) t=phase w t*phase v t := by
  unfold phase;rw [←Complex.exp_add];push_cast;congr 1;ring
theorem phase_nat (n : ℕ) (t : ℝ) : phase (n:ℝ) t=(phase 1 t)^n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [Nat.cast_succ,phase_energy,ih,pow_succ]
theorem phase_neg_mul (w t : ℝ) : phase w (-t)*phase w t=1 := by rw [←phase_time];simp [phase]

def shift (d : Dimension) (t : ℝ) (x : Ambient) : Ambient :=
  ⟨fun k => phase (ω d k) t • x k,x.memℓp.mono' (fun k=>by rw [norm_smul,phase_abs,one_mul])⟩
theorem shift_coord (d : Dimension) (t : ℝ) (x : Ambient) (k : Key) :
    shift d t x k=phase (ω d k) t • x k := rfl
theorem shift_add (d : Dimension) (s t : ℝ) (x : Ambient) :
    shift d (s+t) x=shift d s (shift d t x) := by
  apply lp.ext;funext k;simp only [shift_coord,phase_time,smul_smul]
theorem shift_zero (d : Dimension) (x : Ambient) : shift d 0 x=x := by
  apply lp.ext;funext k;simp [shift_coord,phase]
theorem normsq (x : Ambient) : ‖x‖^2=∑' k,‖x k‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) x
theorem norm_shift (d : Dimension) (t : ℝ) (x : Ambient) : ‖shift d t x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [normsq,shift_coord,norm_smul,phase_abs,one_mul]
def group (d : Dimension) (t : ℝ) : Ambient ≃ₗᵢ[ℂ] Ambient where
  toFun := shift d t
  invFun := shift d (-t)
  left_inv x := by rw [←shift_add,neg_add_cancel,shift_zero]
  right_inv x := by rw [←shift_add,add_neg_cancel,shift_zero]
  map_add' x y := by apply lp.ext;funext k;change phase (ω d k) t • (x k+y k)=phase (ω d k) t • x k+phase (ω d k) t • y k;rw [smul_add]
  map_smul' c x := by apply lp.ext;funext k;change phase (ω d k) t • (c • x k)=c • (phase (ω d k) t • x k);rw [smul_comm]
  norm_map' := norm_shift d t

theorem group_single (d : Dimension) (t : ℝ) (k : Key) (a : AngularL2) :
    group d t (lp.single 2 k a)=phase (ω d k) t • lp.single 2 k a := by
  apply lp.ext;funext j
  change phase (ω d j) t • (lp.single (E:=fun _:Key=>AngularL2) 2 k a j)=phase (ω d k) t • (lp.single (E:=fun _:Key=>AngularL2) 2 k a j)
  by_cases h : j=k
  · subst j;rfl
  · rw [lp.single_apply_ne _ _ _ h,smul_zero,smul_zero]

/-- Strong continuity for arbitrary square-summable packets, not a hypothesis. -/
theorem strong (d : Dimension) (x : Ambient) : Continuous (fun t=>group d t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  let f (s : ℝ) (k : Key) := ‖phase (ω d k) s • x k-phase (ω d k) t • x k‖^2
  have hsum : Summable (fun k:Key=>4*‖x k‖^2) := by
    have h := (lp.hasSum_norm (p:=2) (by norm_num) x).summable
    norm_num only [ENNReal.toReal_ofNat,Real.rpow_two] at h
    exact h.mul_left 4
  have hpt (k : Key) : Tendsto (fun s=>f s k) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun s:ℝ=>‖phase (ω d k) s • x k-phase (ω d k) t • x k‖^2) := by
      unfold phase;fun_prop
    simpa [f,_root_.norm_zero] using (hc.continuousAt (x:=t)).tendsto
  have hb (s : ℝ) (k : Key) : ‖f s k‖≤4*‖x k‖^2 := by
    have hh := norm_sub_le (phase (ω d k) s • x k) (phase (ω d k) t • x k)
    simp only [norm_smul,phase_abs,one_mul] at hh
    have hpos := norm_nonneg (phase (ω d k) s • x k-phase (ω d k) t • x k)
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖x k‖+‖x k‖-‖phase (ω d k) s • x k-phase (ω d k) t • x k‖),
        mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (add_nonneg (norm_nonneg (x k)) (norm_nonneg (x k))) hpos)]
  have h := tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ : Key=>(0:ℝ)) hsum hpt
    (Eventually.of_forall hb)
  have he (s : ℝ) : (∑' k,f s k)=‖group d s x-group d t x‖^2 := by rw [normsq];rfl
  simp only [tsum_zero] at h
  have ht : Tendsto (fun s=>‖group d s x-group d t x‖^2) (𝓝 t) (𝓝 0) := by simpa only [←he] using h
  have hh:=Real.continuous_sqrt.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using hh

def boundaryTime (d : Dimension) (t : ℝ) : CPoly →ₗ[ℂ] CPoly :=
    phase d.val t • (aeval ((phase 1 t) • (X : Fin 3→CPoly))).toLinearMap
theorem boundary_hom (d : Dimension) (t : ℝ) (k : ℕ) (p : CPoly) (hp : p.IsHomogeneous k) :
    boundaryTime d t p=phase (d.val+k) t • p := by
  change phase d.val t • aeval (phase 1 t • (X : Fin 3→CPoly)) p=_
  rw [hp.aeval_smul,aeval_X_left_apply,smul_smul,phase_energy,phase_nat]

theorem source_packet (d : Dimension) (u : ModeSeed) :
    bulkMap d (src u)=lp.single 2 (u.l,u.n) ((scale d.val (u.l,u.n):ℂ) • vector u.h) := by
  let k : Key := (u.l,u.n)
  let f : Coef := Finsupp.single k u.h
  have hm : f∈sectors := by
    intro j
    by_cases hh : j=k
    · subst j;simpa [f,k] using And.intro u.homogeneous u.harmonic
    · simp only [f,Finsupp.single_eq_of_ne hh]
      exact ⟨isHomogeneous_zero _ _ _,by simp [lap,AngularCasimir.flatLaplacian]⟩
  let v : sectors := ⟨f,hm⟩
  have hsrc : synthL v=src u := by change synth (Finsupp.single k u.h)=_;rw [synth,Finsupp.lsum_single];rfl
  have he : unpack d (src u)=v := by rw [←hsrc];exact (synthEquiv d.property).symm_apply_apply v
  change pack d.val (unpack d (src u)).val=_
  rw [he];exact pack_single _ _ _

theorem source_time (d : Dimension) (t : ℝ) (u : ModeSeed) :
    bulkMap d (boundaryTime d t (src u))=group d t (bulkMap d (src u)) := by
  have hh : (src u).IsHomogeneous (freq u.l u.n) := (Singleton.radius_homogeneous.pow _).mul u.homogeneous
  rw [boundary_hom d t _ _ hh]
  change bulkMap d ((phase (d.val+freq u.l u.n) t) • (src u:Boundary d))=_
  have hmap := (bulkMap d).map_smul (phase (d.val+freq u.l u.n) t) (src u:Boundary d)
  exact hmap.trans (by rw [source_packet,group_single];rfl)

/-- The complete unitary's time action agrees on the CFT polynomial
core with p(P) ↦ e^(−iΔt)p(e^(−it)P). -/
theorem intertwine (d : Dimension) (t : ℝ) (p : Boundary d) :
    bulkMap d (boundaryTime d t p)=group d t (bulkMap d p) := by
  let f:=unpack d p
  have he : (p:CPoly)=∑ j∈f.val.support,src (modeOf f j) := (reconstruction d p).symm.trans (synth_is_sum f)
  let L : CPoly →ₗ[ℂ] Ambient := (bulkMap d).comp (boundaryTime d t)
  let R : CPoly →ₗ[ℂ] Ambient := (group d t).toLinearMap.comp (bulkMap d)
  change L (p:CPoly)=R (p:CPoly)
  rw [he,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi=>source_time d t (modeOf f i)

theorem spacetime_shift {Δ : ℝ} (hΔ : 0<Δ) (u : ModeSeed) (t τ ρ : ℝ) (s : S2) :
    wave Δ u (t+τ) ρ s=phase (Δ+freq u.l u.n) τ*wave Δ u t ρ s := by
  rw [wave_phase hΔ,wave_phase hΔ,phase_time];ring


def bdLin (d : Dimension) (t : ℝ) : Boundary d →ₗ[ℂ] Boundary d := boundaryTime d t

def bdShift (d : Dimension) (t : ℝ) : Boundary d →ₗᵢ[ℂ] Boundary d where
  toLinearMap := bdLin d t
  norm_map' p :=
    (norm_preserved d (bdLin d t p)).symm.trans ((congrArg (fun z:Ambient=>‖z‖) (intertwine d t p)).trans
       (((group d t).norm_map _).trans (norm_preserved d p)))

/-- The explicit CFT polynomial time translation extends to the
completion and the *surjective* KG/unitary map intertwines it there. -/
theorem completed (d : Dimension) (t : ℝ) (x : UniformSpace.Completion (Boundary d)) :
    ((unitary d ((bdShift d t).completion x):bulkSpace):Ambient)=group d t (((unitary d x):bulkSpace):Ambient) := by
  let lhs := fun q : UniformSpace.Completion (Boundary d)=>((unitary d ((bdShift d t).completion q):bulkSpace):Ambient)
  let rhs := fun q : UniformSpace.Completion (Boundary d)=>group d t (((unitary d q):bulkSpace):Ambient)
  have hl : Continuous lhs := continuous_subtype_val.comp ((unitary d).continuous.comp (bdShift d t).completion.continuous)
  have hr : Continuous rhs := (group d t).continuous.comp (continuous_subtype_val.comp (unitary d).continuous)
  apply UniformSpace.Completion.ext' hl hr _ x
  intro p;unfold lhs rhs
  rw [LinearIsometry.completion_apply_coe,unitary_on_polynomial,unitary_on_polynomial]
  exact intertwine d t p

theorem completed_strong (d : Dimension) (x : UniformSpace.Completion (Boundary d)) :
    Continuous (fun t:ℝ=>(bdShift d t).completion x) := by
  have h : Continuous (fun t:ℝ=>unitary d ((bdShift d t).completion x)) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t:ℝ=>((unitary d ((bdShift d t).completion x):bulkSpace):Ambient))
    simp_rw [completed];exact strong d _
  simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using (unitary d).symm.continuous.comp h

theorem phase_one_period : phase 1 (2*Real.pi)=1 := by
  unfold phase
  rw [show -Complex.I*((1:ℝ):ℂ)*((2*Real.pi:ℝ):ℂ)= -(2*Real.pi*Complex.I) by push_cast;ring,
    Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]

/-- Global time is on the covering group: a 2π excursion gives
exp(−2πiΔ), not in general the identity. -/
theorem monodromy (d : Dimension) (x : Ambient) :
    group d (2*Real.pi) x=phase d.val (2*Real.pi) • x := by
  apply lp.ext;funext k
  change phase (ω d k) (2*Real.pi) • x k=phase d.val (2*Real.pi) • x k
  rw [ω,phase_energy,phase_nat,phase_one_period,one_pow,mul_one]

#print axioms completed_strong

#print axioms strong
#print axioms intertwine
end
end AdS4CFT3.UnitaryTime

