import AdS4CFT3.HydroElectricRNFiniteKExtremalOuterUV
/-!
# Real and node-free physical static extremal outer modes

Real coefficients preserve the exact global Volterra fixed-point
normalization. Its selected solution is real. Strict static
coercivity and the vanishing extremal-tip flux exclude interior
nodes: any zero would force vanishing on the entire remaining
exterior toward the horizon, contradicting the normalized
power coefficient. Thus the physical branch is strictly
positive before and at the UV (for positive tip amplitude).
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology ComplexConjugate Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
open AdS4CFT3.Scalar.Thermal

lemma driving_conj (c l:ℝ) (H:ℝ→ℂ):
    Jost.driving 0 1 (w l) (W c l) (fun x=>conj (H x))=
      fun x=>conj (Jost.driving 0 1 (w l) (W c l) H x):=by
  funext x
  unfold Jost.driving Jost.trim w W
  split_ifs with X <;>simp [map_mul]

lemma inner_conj (c l:ℝ) (H:ℝ→ℂ) (x:ℝ):
    Jost.inner 0 1 (w l) (W c l) (fun x=>conj (H x)) x=
      conj (Jost.inner 0 1 (w l) (W c l) H x):=by
  unfold Jost.inner
  rw [driving_conj,intervalIntegral.intervalIntegral_conj]

lemma flux_conj (c l:ℝ) (H:ℝ→ℂ):
    Jost.flux 0 1 (w l) (W c l) p (fun x=>conj (H x))=
      fun x=>conj (Jost.flux 0 1 (w l) (W c l) p H x):=by
  funext x
  unfold Jost.flux Jost.trim
  split_ifs with X
  · dsimp only;rw [inner_conj]
    simp [w,map_div₀,map_mul]
  · simp

lemma integral_conj (c l:ℝ) (H:ℝ→ℂ) (x:ℝ):
    Jost.integral 0 1 (w l) (W c l) p (fun x=>conj (H x)) x=
      conj (Jost.integral 0 1 (w l) (W c l) p H x):=by
  unfold Jost.integral;rw [flux_conj,intervalIntegral.intervalIntegral_conj]

lemma H_real {c l x:ℝ} (h:0≤l) (X:x∈Icc 0 1):
    conj (outerH (c:=c) h x)=outerH (c:=c) h x:=by
  have A:=solves_outer (c:=c) h
  have B:Jost.Solves 0 1 (w l) (W c l) p 1 (fun x=>conj (outerH (c:=c) h x)):=by
    refine ⟨Complex.continuous_conj.comp A.continuous,?_⟩
    intro t T
    rw [integral_conj,A.equation t T,map_add,map_one]
  exact (outer_patch (c:=c) h).unique_on_slab B A X

lemma real_Y {c l u:ℝ} (h:0≤l) (U:u∈Icc 0 1):conj (uY (c:=c) h u)=uY (c:=c) h u:=by
  unfold uY outerY field
  rw [map_mul,Complex.conj_ofReal,H_real h ⟨sub_nonneg.mpr U.2,sub_le_self _ U.1⟩]

lemma real_D {c l u:ℝ} (h:0≤l) (U:u∈Ico 0 1):conj (uD (c:=c) h u)=uD (c:=c) h u:=by
  have X:1-u∈Ioc 0 1:=⟨sub_pos.mpr U.2,sub_le_self _ U.1⟩
  have E:conj (outerD (c:=c) h (1-u))=outerD (c:=c) h (1-u):=by
    unfold outerD
    simp only [map_div₀,map_mul,Complex.conj_ofReal]
    rw [←inner_conj]
    have q: Jost.driving 0 1 (w l) (W c l) (fun x=>conj (outerH (c:=c) h x))=
        Jost.driving 0 1 (w l) (W c l) (outerH (c:=c) h):=by
      funext x
      unfold Jost.driving Jost.trim
      split_ifs with xh
      · dsimp only;rw [H_real h ⟨xh.1.le,xh.2⟩]
      · rfl
    unfold Jost.inner
    rw [q]
    simp [w]
  unfold uD waveD
  simp only [map_neg,map_mul,map_add,Complex.conj_ofReal]
  rw [H_real h ⟨X.1.le,X.2⟩,E]

lemma no_node {K c l u:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)) (U:u∈Ioo 0 1):
    uY (c:=c) h.le u≠0:=by
  let Y:=uY (c:=c) h.le
  let D:=uD (c:=c) h.le
  let P:=uP (c:=c) h.le
  have A:=actual_outer_wave h.le mass
  have M:=extreme_static_monotone K0 rt A
  have right:=actual_tip_flux (c:=c) h
  intro eq
  have atNode:zeroFlux 3 Y P u=0:=by unfold zeroFlux Y;rw [eq];simp [dot]
  have flux0:∀v∈Ioo u 1,zeroFlux 3 Y P v=0:=by
    intro v V
    have vI:v∈Ioo 0 1:=⟨U.1.trans V.1,V.2⟩
    have lo:=M U vI V.1.le
    change zeroFlux 3 Y P u≤zeroFlux 3 Y P v at lo
    rw [atNode] at lo
    have hi:zeroFlux 3 Y P v≤0:=by
      apply ge_of_tendsto right
      filter_upwards [Ioo_mem_nhdsLT V.2] with x X
      exact M vI ⟨vI.1.trans X.1,X.2⟩ X.1.le
    exact le_antisymm hi lo
  have vanish:∀v∈Ioo u 1,Y v=0:=by
    intro v V
    by_contra n
    have E:zeroFlux 3 Y P=ᶠ[𝓝 v]fun _=>0:=by
      filter_upwards [Ioo_mem_nhds V.1 V.2] with x X using flux0 x X
    have e:=((hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq E).deriv
    have vI:v∈Ioo 0 1:=⟨U.1.trans V.1,V.2⟩
    rw [(extreme_static_energyD A vI).deriv] at e
    exact (static_density_pos K0 rt vI n).ne' e
  have T:=outer_tip_amplitude (c:=c) h.le
  have Z:Tendsto (fun x:ℝ=>outerY (c:=c) h.le x/(x^l:ℝ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr U.2)] with x X
    have V:=vanish (1-x) (by constructor <;>linarith [X.1,X.2])
    unfold Y uY at V
    rw [show 1-(1-x)=x by ring] at V
    rw [V,zero_div]
  exact one_ne_zero (tendsto_nhds_unique T Z)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
