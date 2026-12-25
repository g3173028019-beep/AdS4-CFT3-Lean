import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentBoundedSources
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentPhysicalPath
/-!
# Actual bounded original sources and finite-momentum incoherent density limit
The original finite metric/electric source family has no large
amplitudes as q→0. The physical energy trace tends to zero and
the contact-normalized density has the finite diffusion
response for every causal ratio. This module uses the
separately verified actual unit Robin normalization.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar HotAxial HotShearHydro HomogeneousStatic

theorem actual_hot_incoherent_bounded_voltage_limit {ι:Type*} {l:Filter ι}
    {μ:ℝ} (μ0:0<μ) (hot:μ^2<3) {q:ι→ℝ} (q0:∀i,q i≠0) (QL:Tendsto q l (𝓝 0)) (h₀:ℂ):
    Tendsto (fun i=>(incoherentElectricRaw (incoherentPhysicalPath μ (q i) μ0 hot (q0 i)) h₀).atSource)
      l (𝓝 (-(c0 (μ^2):ℂ)*h₀/(8*(μ:ℂ)))):=by
  have T:=incoherent_actual_path_plus_root μ0 hot q0 QL
  exact (T.neg.mul_const h₀).div_const (8*(μ:ℂ))

theorem actual_hot_incoherent_bounded_energy_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {μ:ℝ} (μ0:0<μ) (hot:μ^2<3) {q:ι→ℝ} (q0:∀i,q i≠0) (QL:Tendsto q l (𝓝 0))
    {ell:ℂ} (C:ell∈closedRight) (h₀:ℂ):
    let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
    let S:=fun i=>incoherent_path_causal C (F i)
    Tendsto (fun i=>((F i).normal (S i) (incoherentMetricRaw h₀) (incoherentElectricRaw (F i) h₀)).tt)
      l (𝓝 0):=by
  let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
  let K:=fun i=>((F i).K:ℂ)
  let S:=fun i=>incoherent_path_causal C (F i)
  let P:=fun i=>polarMinus (F i).apos.le (F i).hot (F i).Kpos (S i)
  have KC:Tendsto K l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (incoherent_path_K_limit μ0 hot q0 QL)
  have T:Tendsto (fun i=>K i*P i) l (𝓝 (limitingIncoherentPolar (μ^2) ell)):=
    incoherent_actual_path_fixed_ray μ0 hot q0 QL C
  have U:=(((KC.mul T).mul_const h₀).div_const 6)
  simp only [zero_mul,zero_div] at U
  apply U.congr'
  exact Eventually.of_forall (fun i=>by
    change K i*(K i*P i)*h₀/6=((F i).normal (S i) _ _).tt
    have H:((F i).normal (S i) (incoherentMetricRaw h₀) (incoherentElectricRaw (F i) h₀)).tt=
      K i^2*P i*h₀/6:=(actual_hot_incoherent_normal_raw (F i) (S i) h₀).1
    calc
      K i*(K i*P i)*h₀/6=K i^2*P i*h₀/6:=by ring
      _=_:=H.symm)

theorem actual_hot_incoherent_bounded_density_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {μ:ℝ} (μ0:0<μ) (hot:μ^2<3) {q:ι→ℝ} (q0:∀i,q i≠0) (QL:Tendsto q l (𝓝 0))
    {ell:ℂ} (C:ell∈closedRight) (h₀:ℂ):
    let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
    let S:=fun i=>incoherent_path_causal C (F i)
    let M:=incoherentMetricRaw h₀
    let N:=fun i=>(F i).normal (S i) M (incoherentElectricRaw (F i) h₀)
    Tendsto (fun i=> -hotChargeReadout (F i) M (N i)) l
      (𝓝 (-(c0 (μ^2):ℂ)*opticalIncoherentResidue (μ^2)*h₀/
        (8*(μ:ℂ)*(ell+(incoherentD (μ^2):ℂ))))) :=by
  let F:=fun i=>incoherentPhysicalPath μ (q i) μ0 hot (q0 i)
  let K:=fun i=>((F i).K:ℂ)
  let S:=fun i=>incoherent_path_causal C (F i)
  let P:=fun i=>polarMinus (F i).apos.le (F i).hot (F i).Kpos (S i)
  let M:=incoherentMetricRaw h₀
  let N:=fun i=>(F i).normal (S i) M (incoherentElectricRaw (F i) h₀)
  let R:=fun i=>(rootP (F i).a (F i).K:ℂ)
  have T:Tendsto (fun i=>K i*P i) l (𝓝 (limitingIncoherentPolar (μ^2) ell)):=
    incoherent_actual_path_fixed_ray μ0 hot q0 QL C
  have RP:Tendsto R l (𝓝 (c0 (μ^2):ℂ)):=incoherent_actual_path_plus_root μ0 hot q0 QL
  have U:=((RP.mul T).mul_const h₀).div_const (8*(μ:ℂ))
  have D:=incoherent_den_nonzero (sq_pos_of_pos μ0) hot C
  have Z:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0.ne'
  have E:(c0 (μ^2):ℂ)*limitingIncoherentPolar (μ^2) ell*h₀/(8*(μ:ℂ))=
      -(c0 (μ^2):ℂ)*opticalIncoherentResidue (μ^2)*h₀/(8*(μ:ℂ)*(ell+(incoherentD (μ^2):ℂ))):=by
    unfold limitingIncoherentPolar
    field_simp [D,Z] <;>ring
  rw [E] at U
  apply U.congr'
  exact Eventually.of_forall (fun i=>by
    change R i*(K i*P i)*h₀/(8*(μ:ℂ))= -hotChargeReadout (F i) M (N i)
    have H:hotChargeReadout (F i) M (N i)= -(R i)*K i*P i*h₀/(8*(μ:ℂ)):=
      (actual_hot_incoherent_normal_raw (F i) (S i) h₀).2
    calc
      R i*(K i*P i)*h₀/(8*(μ:ℂ))= -(-(R i)*K i*P i*h₀/(8*(μ:ℂ))):=by ring
      _=_:=congrArg Neg.neg H.symm)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
