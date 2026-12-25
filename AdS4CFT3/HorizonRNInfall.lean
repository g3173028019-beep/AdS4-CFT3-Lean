import AdS4CFT3.HorizonRNRadial
/-! # Unique charged retarded UV data in the horizon-regular EF class
The bounded field/first radial derivative condition is enough; no assumption
about the values at the AdS boundary or about any companion quasinormal
spectrum is used. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Radial
def regular(Y P:ℝ→ℂ):Prop:=∃C:ℝ,∀u∈Ico (0:ℝ) 1,‖Y u‖≤C ∧ ‖P u‖≤C
theorem unique_uv{a:ℝ}(ha:a<3){K c b s:ℂ}{Y P Z V Q L:ℝ→ℂ}(hs:0≤s.re)
 (m:Wave a K c b s Y P Z)(n:Wave a K c b s V Q L)(rm:regular Y P)(rn:regular V Q)
 (hd:∀u∈Icc (0:ℝ) 1,d K c u≠0):
 det Y P V Q 0=0:=by
 let F:=invariant a K c s Y P V Q
 have zero:∀u∈Ico (0:ℝ) 1,HasDerivAt F 0 u:=fun u hu=>invariantD ha m n hu (hd u ⟨hu.1,hu.2.le⟩)
 have ih(u:ℝ)(hu:u∈Ico (0:ℝ) 1):F 0*(d K c u)^2=RN.f a u*Kernel.ex s (DC.depth a u)*det Y P V Q u:=by
   rw[constant (convex_Ico 0 1) zero (by norm_num) hu];unfold F invariant;field_simp [hd u ⟨hu.1,hu.2.le⟩]
 obtain ⟨U,UU⟩:=rm;obtain ⟨T,TT⟩:=rn
 have up:0≤U:=(norm_nonneg _).trans (UU 0 (by norm_num)).1
 have tp:0≤T:=(norm_nonneg _).trans (TT 0 (by norm_num)).1
 have bd(u:ℝ)(hu:u∈Ico (0:ℝ) 1):‖det Y P V Q u‖≤2*U*T:=by
   unfold det;apply (norm_sub_le ..).trans;rw[norm_mul,norm_mul]
   have m:=UU u hu;have n:=TT u hu
   linarith [mul_le_mul m.1 n.2 (norm_nonneg _) up,mul_le_mul m.2 n.1 (norm_nonneg _) up]
 have lc:∀ᶠu:ℝ in 𝓝[<]1,u∈Ico (0:ℝ) 1:=SoundK.left_dom.mono fun _ h=>⟨h.1.le,h.2⟩
 have z:Tendsto (fun u:ℝ=>RN.f a u*Kernel.ex s (DC.depth a u)*det Y P V Q u) (𝓝[<]1) (𝓝 0):=by
   apply tendsto_zero_iff_norm_tendsto_zero.mpr
   have cc:Continuous (fun u:ℝ=>‖RN.f a u‖*(2*U*T)):=by unfold RN.f;fun_prop
   have f1:RN.f a (1:ℝ)=0:=by simp[RN.f] <;> ring
   have l:Tendsto (fun u:ℝ=>‖RN.f a u‖*(2*U*T)) (𝓝[<]1) (𝓝 0):=by simpa only [f1,norm_zero,zero_mul] using cc.continuousAt (x:=1) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
   apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ l;filter_upwards [lc] with u h
   have depth:0≤DC.depth a u:=by simpa [ComplexMode.ext,h] using Kernel.ext_non a u ha
   rw[norm_mul,norm_mul]
   have q:‖RN.f a u‖*‖Kernel.ex s (DC.depth a u)‖≤‖RN.f a u‖:=by simpa using mul_le_mul_of_nonneg_left (Kernel.ex_le hs depth) (norm_nonneg (RN.f a u))
   exact mul_le_mul q (bd u h) (norm_nonneg _) (norm_nonneg _)
 have dd:Continuous (fun u:ℝ=>F 0*(d K c u)^2):=by unfold d;fun_prop
 have l:=(dd.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
 have e:F 0*(d K c (1:ℝ))^2=0:=tendsto_nhds_unique l (z.congr' (lc.mono fun u h=>(ih u h).symm))
 have e0:F 0=0:=(mul_eq_zero.mp e).resolve_right (pow_ne_zero 2 (hd 1 (by norm_num)))
 have right:=ih 0 (by norm_num);rw[e0,zero_mul] at right
 simpa [RN.f,DC.depth,Kernel.ex] using right.symm
theorem uv_projective{a:ℝ}(ha:a<3){K c b s:ℂ}{Y P Z V Q L:ℝ→ℂ}(hs:0≤s.re)
 (m:Wave a K c b s Y P Z)(n:Wave a K c b s V Q L)(rm:regular Y P)(rn:regular V Q)
 (hd:∀u∈Icc (0:ℝ) 1,d K c u≠0):
 Y 0*(Q 0-s*V 0)=V 0*(P 0-s*Y 0):=by
 have e:=unique_uv ha hs m n rm rn hd;unfold det at e;linear_combination (norm:=ring) e
end AdS4CFT3.Planar.Hor.RN.Radial
