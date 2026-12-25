import AdS4CFT3.ModeIndependence

/-! # The finite PBW map lands in true global KG solutions
Ordinary derivatives in mathlib are totalized, so it does not suffice
to call the displayed differential expression formally linear. The
radial, time and angular curve regularity needed for the second
derivatives is established and propagated under finite sums here. -/
namespace AdS4CFT3.WaveSuperposition
open Dictionary CartesianHarmonics SphereRotation FullModeBridge ModeIndependence GlobalWave
open Filter
open scoped Topology BigOperators Polynomial
noncomputable section

abbrev WaveFn := ℝ→ℝ→TwoSphere→ℂ

private structure Jet (f : ℝ→ℂ) (x : ℝ) : Prop where
  first : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f y
  second : DifferentiableAt ℝ (deriv f) x

private theorem Jet.const_mul {f : ℝ→ℂ} {x : ℝ} (h : Jet f x) (c : ℂ) :
    Jet (fun y=>c*f y) x := by
  constructor
  · filter_upwards [h.first] with y hy; exact hy.const_mul c
  · have he : deriv (fun y=>c*f y)=(fun y=>c*deriv f y) := by
      funext q; rw [deriv_const_mul_field]
    rw [he]; exact h.second.const_mul c

private theorem second_sum {ι : Type*} (s : Finset ι) (f : ι→ℝ→ℂ) (x : ℝ)
    (h : ∀ i∈s,Jet (f i) x) :
    deriv (deriv (fun y => ∑ i∈s,f i y)) x=∑ i∈s,deriv (deriv (f i)) x := by
  have hfst : ∀ᶠ y in 𝓝 x,∀ i∈s,DifferentiableAt ℝ (f i) y :=
    (Filter.eventually_all_finset s).mpr fun i hi => (h i hi).first
  have he : deriv (fun y => ∑ i∈s,f i y) =ᶠ[𝓝 x] fun y=>∑ i∈s,deriv (f i) y := by
    filter_upwards [hfst] with y hy
    exact deriv_fun_sum hy
  exact he.deriv_eq.trans (deriv_fun_sum fun i hi => (h i hi).second)

private structure Regular (u : WaveFn) (t ρ : ℝ) (x : TwoSphere) : Prop where
  radial : Jet (fun q => u t q x) ρ
  time : Jet (fun q => u q ρ x) t
  angular : ∀ i j : Fin 3,Jet (fun q => u t ρ (rotateSphere i j q x)) 0

private theorem reg_family (Δ : ℝ) (family : Mode→ℝ[X]) (b : Mode) (t ρ : ℝ)
    (hs : Real.sin ρ≠0) (hc : Real.cos ρ≠0) (x : TwoSphere) :
    Regular (wave Δ family b) t ρ x := by
  let ω := Δ+(b.level:ℝ)
  let p := family b
  let r := radialMode Δ b.spin p
  let Y := angular b
  obtain ⟨h1,h2⟩ := radialMode_regular Δ b.spin p ρ hs hc
  refine ⟨?_,?_,?_⟩
  · have hJ : Jet (fun q => (r q:ℂ)) ρ := by
      constructor
      · filter_upwards [h1] with y hy
        exact hy.hasDerivAt.ofReal_comp.differentiableAt
      · have he : deriv (fun q => (r q:ℂ)) =ᶠ[𝓝 ρ] (fun q => Complex.ofReal (deriv r q)) := by
          filter_upwards [h1] with q hq; exact radial_cast_deriv hq
        exact h2.hasDerivAt.ofReal_comp.differentiableAt.congr_of_eventuallyEq he
    change Jet (fun q => phase ω t*(r q:ℂ)*Y x) ρ
    have he : (fun q => phase ω t*(r q:ℂ)*Y x)=(fun q => (phase ω t*Y x)*(r q:ℂ)) :=
      funext fun q => by ring
    rw [he]; exact hJ.const_mul _
  · have hJ : Jet (phase ω) t := by
      constructor
      · exact Eventually.of_forall fun q => (phase_hasDerivAt ω q).differentiableAt
      · rw [phase_deriv]; exact (phase_hasDerivAt ω t).differentiableAt.const_mul _
    change Jet (fun q => phase ω q*(r ρ:ℂ)*Y x) t
    have he : (fun q => phase ω q*(r ρ:ℂ)*Y x)=(fun q => ((r ρ:ℂ)*Y x)*phase ω q) :=
      funext fun q => by ring
    rw [he]; exact hJ.const_mul _
  · intro i j
    let P := cartesianHarmonic b.weight b.spin
    have hJ : Jet (fun q => restrictSphere P (rotateSphere i j q x)) 0 := by
      constructor
      · exact Eventually.of_forall fun q => (rotation_eval_hasDerivAt P i j x q).differentiableAt
      · have he : deriv (fun q => restrictSphere P (rotateSphere i j q x))=
            (fun q => restrictSphere (AngularCasimir.planeRotation i j P) (rotateSphere i j q x)) :=
          funext fun q => (rotation_eval_hasDerivAt P i j x q).deriv
        rw [he]; exact (rotation_eval_hasDerivAt (AngularCasimir.planeRotation i j P) i j x 0).differentiableAt
    exact hJ.const_mul (phase ω t*(r ρ:ℂ))

private theorem reg_scale {u : WaveFn} {t ρ : ℝ} {x : TwoSphere} (h : Regular u t ρ x) (c : ℂ) :
    Regular (fun t ρ x => c*u t ρ x) t ρ x :=
  ⟨h.radial.const_mul c,h.time.const_mul c,fun i j => (h.angular i j).const_mul c⟩

private theorem scale_KG (μ : ℝ) (c : ℂ) (u : WaveFn) (t ρ : ℝ) (x : TwoSphere) :
    normalizedKG μ (fun t ρ x => c*u t ρ x) t ρ x=c*normalizedKG μ u t ρ x := by
  unfold normalizedKG
  simp only [deriv_const_mul_field,deriv_const_mul_field',angular_const_mul]
  ring

private theorem sum_KG {ι : Type*} (s : Finset ι) (μ : ℝ) (u : ι→WaveFn)
    (t ρ : ℝ) (x : TwoSphere) (h : ∀ i∈s,Regular (u i) t ρ x) :
    normalizedKG μ (fun t ρ x=>∑ i∈s,u i t ρ x) t ρ x =
      ∑ i∈s,normalizedKG μ (u i) t ρ x := by
  have ha : angularOperator (fun y=>∑ i∈s,u i t ρ y) x=
      ∑ i∈s,angularOperator (u i t ρ) x := by
    unfold angularOperator
    simp_rw [second_sum s _ 0 (fun k hk => (h k hk).angular _ _)]
    rw [←Finset.mul_sum]
    apply congrArg (fun q : ℂ => -(1/2:ℂ)*q)
    let D := fun (k : ι) (i j : Fin 3) => deriv (deriv (fun q=>u k t ρ (rotateSphere i j q x))) 0
    change (∑ i : Fin 3,∑ j : Fin 3,∑ k∈s,D k i j)=∑ k∈s,∑ i : Fin 3,∑ j : Fin 3,D k i j
    calc
      _ = ∑ i : Fin 3,∑ k∈s,∑ j : Fin 3,D k i j := by
        apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  unfold normalizedKG
  rw [second_sum s _ ρ (fun i hi => (h i hi).radial),
    deriv_fun_sum (fun i hi => (h i hi).radial.first.self_of_nhds),
    second_sum s _ t (fun i hi => (h i hi).time),ha]
  simp only [Finset.mul_sum,Finset.sum_div,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]

/-- Every finite complex linear combination in the PBW embedding solves
the exact normalized global AdS KG equation. -/
theorem boundaryMap_solves {Δ : ℝ} (hΔ : 1/2<Δ) (v : Desc→₀ℂ) (t ρ : ℝ)
    (hs : Real.sin ρ≠0) (hc : Real.cos ρ≠0) (x : TwoSphere) :
    normalizedKG (Δ*(Δ-3)) (boundaryMap hΔ v) t ρ x=0 := by
  let w := fun d => wave Δ (chosen Δ hΔ) (toBulk d)
  have he : boundaryMap hΔ v=fun t ρ x=>∑ d∈v.support,v d*w d t ρ x := by
    funext t ρ x
    simp [boundaryMap,Finsupp.linearCombination_apply,Finsupp.sum,w,Finset.sum_apply]
  rw [he,sum_KG v.support (Δ*(Δ-3)) (fun d t ρ x => v d*w d t ρ x) t ρ x
    (fun d _ => reg_scale (reg_family Δ (chosen Δ hΔ) (toBulk d) t ρ hs hc x) (v d))]
  apply Finset.sum_eq_zero; intro d hd
  rw [scale_KG,chosen_solves hΔ (toBulk d) t ρ hs hc x,mul_zero]

/-- Diagonal boundary action on the formal finite PBW basis.
Each single is sent to its own weight times that single. -/
def diagonal (e : Desc→ℂ) : (Desc→₀ℂ) →ₗ[ℂ] (Desc→₀ℂ) :=
  Finsupp.linearCombination ℂ (fun d => Finsupp.single d (e d))

abbrev energy (Δ : ℝ) (d : Desc) : ℝ := Δ+(d.level:ℝ)

private def W {Δ : ℝ} (hΔ : 1/2<Δ) (d : Desc) := wave Δ (chosen Δ hΔ) (toBulk d)

private theorem map_expand {Δ : ℝ} (hΔ : 1/2<Δ) (v : Desc→₀ℂ) (t ρ : ℝ) (x : TwoSphere) :
    boundaryMap hΔ v t ρ x=∑ d∈v.support,v d*W hΔ d t ρ x := by
  simp [boundaryMap,W,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply]

private theorem diagonal_expand {Δ : ℝ} (hΔ : 1/2<Δ) (v : Desc→₀ℂ) (e : Desc→ℂ)
    (t ρ : ℝ) (x : TwoSphere) :
    boundaryMap hΔ (diagonal e v) t ρ x=∑ d∈v.support,v d*e d*W hΔ d t ρ x := by
  unfold diagonal
  rw [Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [boundaryMap,Finsupp.linearCombination_single,Pi.smul_apply,smul_eq_mul,W]
  ring

private theorem phase_add (ω q t : ℝ) : phase ω (q+t)=phase ω q*phase ω t := by
  unfold phase; push_cast; rw [←Complex.exp_add]; congr 1; ring

/-- The boundary map intertwines finite global time translations with
the boundary complex energy phases on arbitrary finite PBW states. -/
theorem time_translation {Δ : ℝ} (hΔ : 1/2<Δ) (v : Desc→₀ℂ) (s t ρ : ℝ) (x : TwoSphere) :
    boundaryMap hΔ v (s+t) ρ x =
      boundaryMap hΔ (diagonal (fun d => phase (energy Δ d) s) v) t ρ x := by
  rw [map_expand,diagonal_expand]
  apply Finset.sum_congr rfl; intro d hd
  unfold W wave separated; rw [phase_add,mode_level_eq]; dsimp only [energy]; ring

/-- The actual finite azimuthal SO(2) action is likewise intertwined;
the boundary action here is defined independently from its integer
PBW weight and not by evaluation of the bulk function. -/
theorem azimuth_rotation {Δ : ℝ} (hΔ : 1/2<Δ) (v : Desc→₀ℂ) (t ρ φ : ℝ) (x : TwoSphere) :
    boundaryMap hΔ v t ρ (rotateSphere 0 1 φ x)=
      boundaryMap hΔ (diagonal (fun d=>Complex.exp (Complex.I*(d.weight:ℂ)*(φ:ℂ))) v) t ρ x := by
  rw [map_expand,diagonal_expand]
  apply Finset.sum_congr rfl; intro d hd
  unfold W wave separated; rw [angular_character,mode_weight_eq]; ring

/-- Infinitesimal global Hamiltonian generator on arbitrary finite PBW
states: ∂ₜ emb(v)=−i emb(Ev). -/
theorem time_generator {Δ : ℝ} (hΔ : 1/2<Δ) (v : Desc→₀ℂ) (t ρ : ℝ) (x : TwoSphere) :
    HasDerivAt (fun q=> boundaryMap hΔ v q ρ x)
      (-Complex.I*boundaryMap hΔ (diagonal (fun d => (energy Δ d:ℂ)) v) t ρ x) t := by
  let g := fun d : Desc => v d*W hΔ d t ρ x
  have hd (d : Desc) : HasDerivAt (fun q=>v d*W hΔ d q ρ x) (-Complex.I*(energy Δ d:ℂ)*g d) t := by
    unfold W wave separated g
    rw [mode_level_eq]
    have h := (((phase_hasDerivAt (energy Δ d) t).mul_const
      (radialMode Δ (toBulk d).spin (chosen Δ hΔ (toBulk d)) ρ:ℂ)).mul_const
        (FullModeBridge.angular (toBulk d) x)).const_mul (v d)
    apply h.congr_deriv
    unfold W wave separated; rw [mode_level_eq]; ring
  simp_rw [map_expand hΔ v]
  apply (HasDerivAt.fun_sum (u:=v.support) (fun d _ => hd d)).congr_deriv
  rw [diagonal_expand,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d hd
  unfold g; ring

/-- Infinitesimal axial angular momentum: derivatives are along the
ordinary rotation curve on the real sphere, giving +i emb(J_z v). -/
theorem azimuth_generator {Δ : ℝ} (hΔ : 1/2<Δ) (v : Desc→₀ℂ) (t ρ φ : ℝ) (x : TwoSphere) :
    HasDerivAt (fun q=> boundaryMap hΔ v t ρ (rotateSphere 0 1 q x))
      (Complex.I*boundaryMap hΔ (diagonal (fun d=>(d.weight:ℂ)) v) t ρ (rotateSphere 0 1 φ x)) φ := by
  let g := fun d : Desc => v d*W hΔ d t ρ (rotateSphere 0 1 φ x)
  have hd (d : Desc) : HasDerivAt (fun q=>v d*W hΔ d t ρ (rotateSphere 0 1 q x))
      (Complex.I*(d.weight:ℂ)*g d) φ := by
    let b := toBulk d
    let F := phase (Δ+(b.level:ℝ)) t*(radialMode Δ b.spin (chosen Δ hΔ b) ρ:ℂ)
    have h := ((angular_weight_jet b x φ).const_mul F).const_mul (v d)
    apply h.congr_deriv
    dsimp only [g,W,wave,separated,F,b]
    rw [mode_weight_eq]; ring
  simp_rw [map_expand hΔ v]
  apply (HasDerivAt.fun_sum (u:=v.support) (fun d _ => hd d)).congr_deriv
  rw [diagonal_expand,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d hd
  unfold g; ring


/-- Finite sourced-normal-mode superposition, with arbitrary (in
particular magnetic-index-independent) radial polynomial choices.
Differentiability is established separately, so linearity does not
rely on totalized-derivative identities without hypotheses. -/
theorem finite_modes_solve {ι : Type*} {μ Δ : ℝ} (p : Mode→ℝ[X]) (b : ι→Mode)
    (c : ι→₀ℂ) (t ρ : ℝ) (hs : Real.sin ρ≠0) (hc : Real.cos ρ≠0) (x : TwoSphere)
    (h : ∀ i,normalizedKG μ (wave Δ p (b i)) t ρ x=0) :
    normalizedKG μ (Finsupp.linearCombination ℂ (fun i => wave Δ p (b i)) c) t ρ x=0 := by
  let w := fun i => wave Δ p (b i)
  have he : Finsupp.linearCombination ℂ w c=fun t ρ x=>∑ i∈c.support,c i*w i t ρ x := by
    funext t ρ x
    simp [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply]
  change normalizedKG μ (Finsupp.linearCombination ℂ w c) t ρ x=0
  rw [he,sum_KG c.support μ (fun i t ρ x => c i*w i t ρ x) t ρ x
    (fun i _ => reg_scale (reg_family Δ p (b i) t ρ hs hc x) (c i))]
  apply Finset.sum_eq_zero; intro i _
  rw [scale_KG,h i,mul_zero]

#print axioms finite_modes_solve
#print axioms boundaryMap_solves
#print axioms time_generator
#print axioms azimuth_generator
end
end AdS4CFT3.WaveSuperposition

