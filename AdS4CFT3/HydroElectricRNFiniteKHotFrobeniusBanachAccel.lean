import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusBanachUniform
/-!
# The actual nonsingular polar acceleration as a bounded path expression

Away from the future horizon the exact coefficient functions
of the ordinary polar ODE are continuous on the compact radius.
The acceleration is jointly continuous in the actual continuous
field, slope and spectral parameter in the path norm.
-/
noncomputable section
set_option maxHeartbeats 175000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar

abbrev ShortRadial (R:ℝ):=C(Icc (0:ℝ) R,ℂ)

def shortInclusion {R:ℝ} (R1:R≤1):C(Icc (0:ℝ) R,Icc (0:ℝ) 1):=
  ⟨fun u=>⟨u,⟨u.2.1,u.2.2.trans R1⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

def shortRestrict {R:ℝ} (R1:R≤1):FullRadial→L[ℂ]ShortRadial R:=
  ContinuousMap.compCLM ℂ ℂ (shortInclusion R1)

def shortInvF (a R:ℝ) (ha:0≤a) (hot:a<3) (R1:R<1):ShortRadial R:=
  ⟨fun u=>(f a u:ℂ)⁻¹,by
    apply Continuous.inv₀
    · unfold f;fun_prop
    · intro u
      exact ofReal_ne_zero.mpr (exterior_positive ha hot ⟨u.2.1,u.2.2.trans_lt R1⟩).ne'⟩

def shortFp (a R:ℝ):ShortRadial R:=
  ⟨fun u=>(fp a u:ℂ),by unfold fp;fun_prop⟩

def shortPotential (a K c R:ℝ) (ha:0≤a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    (R1:R<1):ShortRadial R:=
  ⟨fun u=>(potential a K c u:ℂ),by
    have C:ContinuousOn (fun u:ℝ=>(potential a K c u:ℂ)) (Icc 0 R):=by
      intro u U
      have H:=denom_positive ha hot.le K0 Rt ⟨U.1,U.2.trans R1.le⟩
      exact (potential_differentiable (a:=a) (H.1.trans_le H.2).ne').ofReal_comp.continuousAt.continuousWithinAt
    exact continuousOn_iff_continuous_restrict.mp C⟩

def shortAccel (a K c R:ℝ) (ha:0≤a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    (R1:R<1) (s:ℂ) (Y D:FullRadial):ShortRadial R:=
  (shortPotential a K c R ha hot K0 Rt R1*shortRestrict R1.le Y-
    (shortFp a R-ContinuousMap.const _ (2*s))*shortRestrict R1.le D)*shortInvF a R ha hot R1

theorem short_accel_continuous {a K c R:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    (R1:R<1):Continuous (fun z:ℂ×FullRadial×FullRadial=>shortAccel a K c R ha hot K0 Rt R1 z.1 z.2.1 z.2.2):=by
  unfold shortAccel
  have C:Continuous (fun z:ℂ×FullRadial×FullRadial=>
      (ContinuousMap.const (Icc (0:ℝ) R) (2*z.1):ShortRadial R)):=
    (show ℂ→L[ℂ]ShortRadial R from ContinuousLinearMap.const ℂ _).continuous.comp (continuous_fst.const_mul 2)
  have Y:Continuous (fun z:ℂ×FullRadial×FullRadial=>shortRestrict R1.le z.2.1):=
    (shortRestrict R1.le).continuous.comp continuous_snd.fst
  have D:Continuous (fun z:ℂ×FullRadial×FullRadial=>shortRestrict R1.le z.2.2):=
    (shortRestrict R1.le).continuous.comp continuous_snd.snd
  exact ((continuous_const.mul Y).sub ((continuous_const.sub C).mul D)).mul continuous_const

lemma short_accel_value {a K c R:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    (R1:R<1) (s:ℂ) (Y D:FullRadial) {u:ℝ} (U:u∈Icc 0 R):
    shortAccel a K c R ha hot K0 Rt R1 s Y D ⟨u,U⟩=
      masterAccel a K c s (fullPathAt Y) (fullPathAt D) u:=by
  unfold masterAccel
  rw [show fullPathAt Y u=Y ⟨u,⟨U.1,U.2.trans R1.le⟩⟩ from full_path_at _ _,
    show fullPathAt D u=D ⟨u,⟨U.1,U.2.trans R1.le⟩⟩ from full_path_at _ _]
  change ((potential a K c u:ℂ)*Y ⟨u,⟨U.1,U.2.trans R1.le⟩⟩-
    ((fp a u:ℂ)-2*s)*D ⟨u,⟨U.1,U.2.trans R1.le⟩⟩)*(f a u:ℂ)⁻¹=_
  rfl

theorem actual_short_accel_uniform {a K c R:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    (R0:0≤R) (R1:R<1) {ι:Type*} {L:Filter ι}
    {s:ι→ℂ} {Y D:ι→FullRadial} {s₀:ℂ} {Y₀ D₀:FullRadial}
    (S:Tendsto s L (𝓝 s₀)) (F:Tendsto Y L (𝓝 Y₀)) (G:Tendsto D L (𝓝 D₀)):
    TendstoUniformlyOn (fun n=>masterAccel a K c (s n) (fullPathAt (Y n)) (fullPathAt (D n)))
      (masterAccel a K c s₀ (fullPathAt Y₀) (fullPathAt D₀)) L (Icc 0 R):=by
  have T:=((short_accel_continuous ha hot K0 Rt R1).tendsto (s₀,Y₀,D₀)).comp (S.prodMk_nhds (F.prodMk_nhds G))
  have E:=interval_path_uniform R0 T
  have H:=E.tendstoUniformlyOn (s:=Icc 0 R)
  apply (H.congr_right (fun u U=>interval_path_at R0 _ U |>.trans
    (short_accel_value ha hot K0 Rt R1 _ _ _ U))).congr
  exact Filter.Eventually.of_forall (fun n u U=>interval_path_at R0 _ U |>.trans
    (short_accel_value ha hot K0 Rt R1 _ _ _ U))

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
