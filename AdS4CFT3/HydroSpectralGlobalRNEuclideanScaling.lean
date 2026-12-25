import AdS4CFT3.HydroSpectralGlobalRNEuclideanChart
import AdS4CFT3.HydroSpectralGlobalRNMatsubaraGap

/-!
# Exact joint Euclidean hydrodynamic crossovers of the physical matrix

At x=σq² the heat contribution interpolates between the static
susceptibility and the acoustic plateau. At x=σq the plateau itself
resolves the sound cone. These positive Euclidean rays never meet a
genuine pole. The algebraic raw Robin zero can occur at finite q;
its polynomial guard is proved eventually nonzero, including at the
exceptional slope where the limiting guard's constant term vanishes.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed Sound Charge Variation Density

def acousticPlateau (a ν : ℝ) (u v : Source) := 2*RN.soundWeight a*acousticCharge a ν u*acousticCharge a ν v

def heatCrossover (a ν σ : ℝ) (u v : Source) :=
  acousticPlateau a ν u v+(u.2*v.2)*(RN.horizonOverlap a)^2/(RN.diffWidth a+σ)

def acousticCrossover (a ν σ : ℝ) (u v : Source) :=
  RN.soundWeight a*(acousticCharge a ν u*acousticCharge a ν v)/(σ^2+1/2)

private theorem qg : Tendsto (fun q:ℝ=>q) (𝓝[>](0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
private theorem cpunc : Tendsto (fun q:ℝ=>(q:ℂ)) (𝓝[>](0:ℝ)) (𝓝[≠](0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp qg,?_⟩
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q h
  exact Complex.ofReal_ne_zero.mpr (show 0<q from h).ne'

theorem quadratic_guard (a σ : ℝ) :
    ∀ᶠ q:ℝ in 𝓝[>]0,exceptionalGuard a (q^2) (q^2*σ)≠0 := by
  let b:=16*a*σ^2-2*traceRoot a*σ
  have t:Tendsto (fun q:ℝ=>q^2) (𝓝[>]0) (𝓝 0) := by simpa only [zero_pow (by decide : 2≠0)] using qg.pow 2
  have nz:∀ᶠ q:ℝ in 𝓝[>]0,q^2≠b := by
    by_cases h:b=0
    · rw [h]; filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q p
      exact pow_ne_zero 2 (show 0<q from p).ne'
    · exact t.eventually_ne (Ne.symm h)
  filter_upwards [nz,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q h qp
  rw [show exceptionalGuard a (q^2) (q^2*σ)=q^4*(q^2-b) by unfold exceptionalGuard b; ring]
  exact mul_ne_zero (pow_ne_zero 4 (show 0<q from qp).ne') (sub_ne_zero.mpr h)

theorem linear_guard {a σ : ℝ} (ap : 0<a) (sp : 0<σ) :
    ∀ᶠ q:ℝ in 𝓝[>]0,exceptionalGuard a (q^2) (q*σ)≠0 := by
  let g:=fun q:ℝ=>q^4+2*traceRoot a*σ*q-16*a*σ^2
  have C:Continuous g := by unfold g; fun_prop
  have n:g 0≠0 := by simp only [g,zero_pow (by decide : 4≠0),mul_zero,add_zero,zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) ap.ne') (pow_ne_zero 2 sp.ne'))
  filter_upwards [(C.tendsto 0).eventually_ne n |>.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q h qp
  rw [show exceptionalGuard a (q^2) (q*σ)=q^2*g q by unfold exceptionalGuard g; ring]
  exact mul_ne_zero (pow_ne_zero 2 (show 0<q from qp).ne') h

theorem applied_row_limit {ι : Type*} {l : Filter ι} {a ν : ℝ} (ap : 0<a) (ha : a<3)
    (vn : ν≠0) (u v : Source) (p : ι → E) {D V : ℂ}
    (lim : Tendsto (fun i=>drive ha (ν:ℂ) (p i) (embed v)) l (𝓝 (shape a (ν:ℂ) (embed v) D V))) :
    Tendsto (fun i=>response ha (ν:ℂ) (p i) (embed u) (embed v)) l
      (𝓝 ((DC.b a:ℂ)*((acousticCharge a ν u*acousticCharge a ν v:ℝ):ℂ)*D-
        (embed u).2*(embed v).2*V)) := by
  let read:=fun z:E=>calibration a (ν:ℂ)*(embed u).1*z.1-(embed u).2*(z.2+(a:ℂ)*(embed v).1/(2*(ν:ℂ)))
  have C:Continuous read := by unfold read; fun_prop
  have L:=(C.tendsto _).comp lim
  change Tendsto _ l (𝓝 (calibration a (ν:ℂ)*(embed u).1*(shape a (ν:ℂ) (embed v) D V).1-
    (embed u).2*((shape a (ν:ℂ) (embed v) D V).2+(a:ℂ)*(embed v).1/(2*(ν:ℂ))))) at L
  rw [heat_row ap (Complex.ofReal_ne_zero.mpr vn),real_vertex a vn] at L
  exact L

private theorem globalize {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source)
    {x : ℝ → ℝ} (x0 : Tendsto x (𝓝[>](0:ℝ)) (𝓝 0)) (xp : ∀q:ℝ,0<q→0≤x q)
    (guard : ∀ᶠ q:ℝ in 𝓝[>]0,exceptionalGuard a (q^2) (x q)≠0) {D : ℝ}
    (old : Tendsto (fun q:ℝ=>response ha (ν:ℂ) (patch ap ha q (x q)) (embed u) (embed v)) (𝓝[>]0) (𝓝 (D:ℂ))) :
    Tendsto (fun q:ℝ=>euclidean ha ν u v q (x q)) (𝓝[>]0) (𝓝 D) := by
  have xy:Tendsto (fun q:ℝ=>(q,x q)) (𝓝[>]0) (𝓝 (0:Source)) := qg.prodMk_nhds x0
  have L:=Complex.continuous_re.continuousAt.tendsto.comp old
  rw [Complex.ofReal_re] at L; apply L.congr'
  filter_upwards [xy.eventually (patch_transfer ap ha vn u v),guard,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q h g pos
  have qp:0<q := pos
  exact congrArg Complex.re (h qp.ne' (xp q qp) g).symm

theorem diffusive_euclidean_ray {a ν σ : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (sp : 0≤σ)
    (u v : Source) :
    Tendsto (fun q:ℝ=>euclidean ha ν u v q (q^2*σ)) (𝓝[>]0) (𝓝 (heatCrossover a ν σ u v)) := by
  let y:ℂ:=(σ:ℂ)
  have sep:y+(dc a:ℂ)≠0 := by unfold y; exact_mod_cast (add_pos_of_nonneg_of_pos sp (dcp ap)).ne'
  have sub : Ioi (0:ℝ) ⊆ ({0}ᶜ:Set ℝ) := fun q h=>(show 0<q from h).ne'
  have sqp:Tendsto (fun q:ℝ=>(q:ℂ)^2) (𝓝[>]0) (𝓝[≠](0:ℂ)) := real_qsq.mono_left (nhdsWithin_mono _ sub)
  have seed:=((all_diffusive_frequencies ap ha sep (Complex.ofReal_ne_zero.mpr vn) (embed v)).1).comp sqp
  have L:=applied_row_limit ap ha vn u v (fun q:ℝ=>Charge.Iso.pp ap ha (dif y ((q:ℂ)^2))) seed
  have D0 : dc a=RN.diffWidth a := dc_formula ap
  have eq:(DC.b a:ℂ)*((acousticCharge a ν u*acousticCharge a ν v:ℝ):ℂ)*2-
    (embed u).2*(embed v).2*(-(DC.h a:ℂ)^2/(y+(dc a:ℂ)))=(heatCrossover a ν σ u v:ℂ) := by
    unfold heatCrossover acousticPlateau embed y; dsimp only; rw [D0]; push_cast
    change _=(2*(DC.b a:ℂ)*(acousticCharge a ν u:ℂ)*(acousticCharge a ν v:ℂ)+
      (u.2:ℂ)*(v.2:ℂ)*(DC.h a:ℂ)^2/((RN.diffWidth a:ℂ)+(σ:ℂ)))
    ring
  rw [eq] at L
  apply globalize ap ha vn u v (by simpa only [zero_pow (by decide : 2≠0),zero_mul] using (qg.pow 2).mul_const σ)
    (fun q _=>mul_nonneg (sq_nonneg _) sp) (quadratic_guard a σ)
  apply L.congr; intro q; unfold patch dif; push_cast; rfl

theorem propagating_euclidean_ray {a ν σ : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (sp : 0<σ)
    (u v : Source) :
    Tendsto (fun q:ℝ=>euclidean ha ν u v q (q*σ)) (𝓝[>]0) (𝓝 (acousticCrossover a ν σ u v)) := by
  let z:ℂ:=(σ:ℂ)
  have dn:z^2+1/2≠0 := by
    rw [show z^2+1/2=((σ^2+1/2:ℝ):ℂ) by unfold z; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (sq_nonneg σ) (by norm_num : (0:ℝ)<1/2)).ne'
  have seed:=((acoustic_response ap ha (Complex.ofReal_ne_zero.mpr sp.ne') dn (Complex.ofReal_ne_zero.mpr vn) (embed v)).1).comp cpunc
  have L:=applied_row_limit ap ha vn u v (fun q:ℝ=>Charge.Iso.pp ap ha (ac z (q:ℂ))) seed
  have eq:(DC.b a:ℂ)*((acousticCharge a ν u*acousticCharge a ν v:ℝ):ℂ)*(1/(z^2+1/2))-
    (embed u).2*(embed v).2*0=(acousticCrossover a ν σ u v:ℂ) := by
    unfold acousticCrossover z; push_cast
    change _=(DC.b a:ℂ)*((acousticCharge a ν u:ℂ)*(acousticCharge a ν v:ℂ))/((σ:ℂ)^2+1/2)
    ring
  rw [eq] at L
  apply globalize ap ha vn u v (by simpa only [zero_mul] using qg.mul_const σ)
    (fun _ h=>mul_nonneg h.le sp.le) (linear_guard ap sp)
  apply L.congr; intro q; unfold patch ac; push_cast; rfl

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
