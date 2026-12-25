import AdS4CFT3.HydroElectricRNFiniteKHotSoundAttenuationCore
/-!
# Exact acoustic Robin determinant at complex attenuation scale
With K=ε² and s=ε(ell+d ε), ell²=−1/2, the source
b C−(K/2+s²)U is quartic in ε. Dividing by ε⁴ leaves
C/(2 c₊)−(2ell d+d²ε)U/ε. The true polar numerator
times ε is c₊ U/ε plus vanishing corrections. This is
the affine sound pole determinant without a causal sign
restriction on d.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

lemma acoustic_robin_determinant_exact {ε p ell d U C:ℂ} (en:ε≠0) (pn:p≠0)
    (L:ell^2= -1/2):
    (ε^4/(2*p)*C-(ε^2/2+(ε*(ell+d*ε))^2)*U)/ε^4=
      C/(2*p)-(2*ell*d+d^2*ε)*(U/ε):=by
  have E:ε^2/2+(ε*(ell+d*ε))^2=ε^3*(2*ell*d+d^2*ε):=by
    linear_combination (norm:=ring) ε^2*L
  rw [E]
  field_simp [en,pn] <;>ring

lemma acoustic_robin_value_exact {ε p U C:ℂ} (en:ε≠0) (pn:p≠0):
    ε*((ε^4/(2*p)+p/ε^2)*U-C)=
      (ε^6/(2*p)+p)*(U/ε)-ε*C:=by
  field_simp [en,pn] <;>ring

theorem acoustic_robin_determinant_limit {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0≤a) {ell d0:ℂ} (L:ell^2= -1/2)
    {ε p U C d:ι→ℂ}
    (EL:Tendsto ε l (𝓝 0)) (PL:Tendsto p l (𝓝 (c0 a:ℂ)))
    (UL:Tendsto (fun i=>U i/ε i) l (𝓝 ell)) (CL:Tendsto C l (𝓝 1))
    (DL:Tendsto d l (𝓝 d0)):
    Tendsto (fun i=>C i/(2*p i)-(2*ell*d i+d i^2*ε i)*(U i/ε i)) l
      (𝓝 (d0+(soundAttenuation a:ℂ)))∧
    Tendsto (fun i=>(ε i^6/(2*p i)+p i)*(U i/ε i)-ε i*C i) l
      (𝓝 ((c0 a:ℂ)*ell)):=by
  have N:(2:ℂ)*(c0 a:ℂ)≠0:=mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (by unfold c0;linarith))
  have D:Tendsto (fun i=>2*ell*d i+d i^2*ε i) l (𝓝 (2*ell*d0)):=by
    simpa only [mul_zero,add_zero] using (DL.const_mul (2*ell)).add ((DL.pow 2).mul EL)
  have T: Tendsto (fun i=>C i/(2*p i)-(2*ell*d i+d i^2*ε i)*(U i/ε i)) l
      (𝓝 (1/(2*(c0 a:ℂ))-2*ell*d0*ell)):=by
    simpa only [Pi.div_apply,Pi.sub_apply] using (CL.div (PL.const_mul 2) N).sub (D.mul UL)
  have E:1/(2*(c0 a:ℂ))-2*ell*d0*ell=d0+(soundAttenuation a:ℂ):=by
    unfold soundAttenuation
    push_cast
    linear_combination (norm:=ring) -2*d0*L
  rw [E] at T
  refine ⟨T,?_⟩
  have P:Tendsto (fun i=>ε i^6/(2*p i)+p i) l (𝓝 (c0 a:ℂ)):=by
    simpa only [zero_pow (by norm_num:6≠0),zero_div,zero_add,Pi.div_apply] using
      (((EL.pow 6).div (PL.const_mul 2) N).add PL)
  simpa only [zero_mul,sub_zero,Pi.sub_apply] using (P.mul UL).sub (EL.mul CL)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
