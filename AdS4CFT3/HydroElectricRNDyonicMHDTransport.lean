import AdS4CFT3.HydroElectricRNDyonicMHDBranches
import AdS4CFT3.HydroElectricRNDyonicGrandElectricThermal
/-!
# RN susceptibilities inside the two magnetic hydrodynamic poles

The established first-gradient MHD input is σ=(sT/w)², η=s/(4π).
The grand susceptibilities below are derivatives of the actual bulk
state functions. The resulting diffusion eigenvalue D does *not* equal
the independently measured κ_xx/c_n at nonzero density and B. This
distinction matters before taking a specified strong-field scaling limit.
-/
noncomputable section
set_option maxHeartbeats 355000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
namespace Magnetofluid
open MHD GrandResponse

def enthalpy (h μ b:ℝ):ℝ:=entropy h*temperature h (μ*h) b+μ*(μ*h)
def intrinsic (h μ b:ℝ):ℝ:=(entropy h*temperature h (μ*h) b/enthalpy h μ b)^2
def rn (h μ b:ℝ):Data:=
  let t:=temperature h (μ*h) b
  ⟨t,μ,μ*h,b,entropy h,intrinsic h μ b,h^2,et h t μ b,em h t μ b,nt h μ b,chi h μ b⟩

theorem positive_w {h μ b:ℝ} (hp:0<h) (tp:0<temperature h (μ*h) b):0<enthalpy h μ b:=by
  unfold enthalpy entropy;have a:0<4*Real.pi*h^2*temperature h (μ*h) b:=by positivity
  nlinarith only [a,mul_nonneg (sq_nonneg μ) hp.le]

theorem intrinsic_range {h μ b:ℝ} (hp:0<h) (tp:0<temperature h (μ*h) b):
    0 < intrinsic h μ b ∧ intrinsic h μ b≤1 ∧ (intrinsic h μ b=1 ↔ μ=0):=by
  have wp:=positive_w hp tp;let W:=enthalpy h μ b;let st:=entropy h*temperature h (μ*h) b
  have s:0<st:=by dsimp [st,entropy];positivity
  have gap:W-st=μ^2*h:=by unfold W st enthalpy;ring
  have ge:st≤W:=by nlinarith only [gap,mul_nonneg (sq_nonneg μ) hp.le]
  have pos:0<st/W:=div_pos s wp
  have le:st/W≤1:=(div_le_one wp).mpr ge
  change 0<(st/W)^2 ∧ (st/W)^2≤1 ∧ ((st/W)^2=1 ↔ μ=0)
  refine ⟨sq_pos_of_pos pos,by nlinarith only [le,pos,mul_nonneg (sub_nonneg.mpr le) (add_nonneg pos.le zero_le_one)],?_⟩
  constructor
  · intro H;have eq:st/W=1:=by nlinarith only [H,pos]
    have eq':st=W:=(div_eq_one_iff_eq wp.ne').mp eq
    have H':μ^2*h=0:=by linarith only [gap,eq']
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp H').resolve_right hp.ne')
  · intro H;rw [H,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul] at gap
    rw [show st=W by linarith only [gap],div_self wp.ne',one_pow]

theorem susceptibilities {h μ b:ℝ} (hp:0<h) (hot:0<temperature h (μ*h) b):
    let a:=rn h μ b
    0<a.chi ∧ 0<a.jac ∧ a.jac/a.chi=Caloric.capacity h (μ*h) b:=by
  have p:0<ht h μ b:=div_pos (by positivity) (lt_of_lt_of_le (by norm_num) (slope_lower hp μ b))
  dsimp only
  refine ⟨positive_chi hp μ b,?_,canonical_jacobian hp μ b⟩
  change 0<et h (temperature h (μ*h) b) μ b*chi h μ b-em h (temperature h (μ*h) b) μ b*nt h μ b
  rw [jacobian hp];positivity

theorem laboratory_inputs {t:ℝ} (tp:0<t) (μ b:ℝ):
    let a:=rn (horizon t μ b) μ b
    HasDerivAt (fun y=>GrandResponse.density y μ b) a.nT t ∧
    HasDerivAt (fun y=>GrandResponse.density t y b) a.chi μ ∧
    HasDerivAt (fun y=>GrandResponse.grandEnergy y μ b) a.eT t ∧
    HasDerivAt (fun y=>GrandResponse.grandEnergy t y b) a.eM μ:=by
  let h:=horizon t μ b
  have T:temperature h (μ*h) b=t:=(source_values tp μ b).1
  have G:=actual_partials tp μ b;dsimp only at G
  dsimp only [rn];rw [T];exact G

theorem hydrodynamic_modes {h μ b:ℝ} (hp:0<h) (hot:0<temperature h (μ*h) b) (bn:b≠0) {ε:ℝ} (ep:0<ε):
    let a:=rn h μ b
    ∀ᶠ q in 𝓝 (0:ℝ),
      (∃D,0<D ∧ |D-a.diffusion|<ε ∧ a.hasMode q D) ∧
      (∃S,0<S ∧ |S-a.subdiffusion|<ε ∧ a.hasMode q (q*S)):=by
  have J:=susceptibilities hp hot
  exact (rn h μ b).both_branches (positive_w hp hot) hot (intrinsic_range hp hot).1 bn J.1 J.2.1 (sq_pos_of_pos hp) ep

theorem ratio {h μ b:ℝ} (hp:0<h) (hot:0<temperature h (μ*h) b) (bn:b≠0):
    let n:=μ*h;let a:=rn h μ b
    a.diffusion/Caloric.energyDiffusion h n b=(n^2+b^2)/(n^2+b^2*(intrinsic h μ b)^2):=by
  let n:=μ*h;let t:=temperature h n b;let s:=entropy h;let k:=Caloric.capacity h n b
  let a:=rn h μ b;let W:=enthalpy h μ b;let σ:=intrinsic h μ b
  have J:=susceptibilities hp hot;have sp:0<s:=by dsimp [s,entropy];positivity
  have K:0<k:=Caloric.stable hp hot
  have Wp:0<W:=positive_w hp hot
  have lp:0<σ:=(intrinsic_range hp hot).1
  have normp:0<n^2+b^2:=Membrane.positive_resistance bn n
  have den:0<n^2+b^2*σ^2:=add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero bn) (sq_pos_of_pos lp))
  have jk:a.jac=k*a.chi:=(div_eq_iff J.1.ne').mp J.2.2
  have sig:W^2*σ=(s*t)^2:=by unfold σ intrinsic;change W^2*(s*t/W)^2=_;field_simp [Wp.ne']
  have t0:t≠0:=hot.ne';have x0:a.chi≠0:=J.1.ne'
  change (W^2*σ*a.chi/(t*(n^2+b^2*σ^2)*a.jac))/(s^2*t/(n^2+b^2)/k)=(n^2+b^2)/(n^2+b^2*σ^2)
  rw [jk,sig];field_simp [t0,sp.ne',x0,K.ne',normp.ne',den.ne'] <;>ring

theorem separated {h μ b:ℝ} (hp:0<h) (hot:0<temperature h (μ*h) b) (bn:b≠0):
    let a:=rn h μ b;let d:=Caloric.energyDiffusion h (μ*h) b
    (a.diffusion=d ↔ μ=0) ∧ (μ≠0 → d<a.diffusion):=by
  let a:=rn h μ b;let d:=Caloric.energyDiffusion h (μ*h) b;let σ:=intrinsic h μ b
  have r:=ratio hp hot bn;have range:=intrinsic_range hp hot
  have k:=Caloric.stable hp hot;have sp:0<entropy h:=by unfold entropy;positivity
  have z:0<d:=div_pos (div_pos (mul_pos (sq_pos_of_pos sp) hot) (Membrane.positive_resistance bn _)) k
  have den:0<(μ*h)^2+b^2*σ^2:=add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero bn) (sq_pos_of_pos range.1))
  have lt (H:μ≠0):d<a.diffusion:=by
    have S:σ<1:=lt_of_le_of_ne range.2.1 (fun e=>H (range.2.2.mp e))
    have gap:0<b^2*(1-σ)*(1+σ):=mul_pos (mul_pos (sq_pos_of_ne_zero bn) (sub_pos.mpr S)) (by linarith [range.1])
    apply (one_lt_div z).mp;rw [r];apply (one_lt_div den).mpr;nlinarith only [gap]
  refine ⟨⟨fun e=>by by_contra hn;exact (lt hn).ne e.symm,?_⟩,lt⟩
  intro H;have S:=range.2.2.mpr H
  have nq:(μ*h)^2+b^2≠0:=(Membrane.positive_resistance bn (μ*h)).ne'
  have R:a.diffusion/d=1:=by rw [r,S];simp [nq]
  exact (div_eq_one_iff_eq z.ne').mp R

theorem neutral_quartic {h b:ℝ} (hp:0<h) (bn:b≠0):
    (rn h 0 b).subdiffusion=h/b^2:=by
  change h^2/(b^2*chi h 0 b)=_;simp [chi];field_simp [hp.ne',bn] <;>ring

end Magnetofluid
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
