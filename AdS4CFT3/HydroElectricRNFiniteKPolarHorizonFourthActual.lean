import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonThirdActual
/-!
# Actual fourth EF master derivative by the second differentiated equation

A regular third light derivative W satisfies a first-order
differentiated equation with coefficient 3p'+2s. Its true
derivative is constructed and the shifted causal comparison
proves the fourth horizon limit. This reaches the order
required for two continuous radial derivatives of metric
components containing the second invariant derivative.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def lightLoadDDD (a K c:ℝ) (x:ℝ):ℂ:=deriv (lightLoadDD a K c) x

lemma light_load_DDD {a K c x:ℝ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (X:x∈Icc 0 1):
    HasDerivAt (lightLoadDD a K c) (lightLoadDDD a K c x) x:=
  (((((light_load_smooth ha hot K0 rt X).derivWithin (m:=2) (by norm_num)).derivWithin
    (m:=1) (by norm_num)).differentiableAt (by norm_num))).hasDerivAt

lemma lightPddd_D (a x:ℝ):HasDerivAt (lightPddd a) (24*(a:ℂ)) x:=by
  unfold lightPddd
  have H:=((hasDerivAt_const x (1:ℂ)).sub (clockD x)).const_mul (24*(a:ℂ))
  apply ((hasDerivAt_const x (6*(1+(a:ℂ)))).sub H).congr_deriv
  ring

lemma higherB_D (a:ℝ) (s:ℂ) (n:ℕ) (x:ℝ):
    HasDerivAt (higherB a s n) (((n:ℂ)+1)*lightPdd a x) x:=by
  apply ((lightB_deriv a s x).add ((lightB_deriv a 0 x).const_mul (n:ℂ))).congr_deriv
  ring

def lightFourthSource (a K c:ℝ) (Y Q Z:ℝ→ℂ) (x:ℝ):ℂ:=
  lightLoadDD a K c x*Y x+(2*lightLoadD a K c x-lightPddd a x)*Q x+
    (loadP a K c x-3*lightPdd a x)*Z x

def lightFourthRaw (a K c:ℝ) (s:ℂ) (Y Q Z W:ℝ→ℂ) (x:ℝ):ℂ:=
  (lightFourthSource a K c Y Q Z x-higherB a s 2 x*W x)/(p a x:ℂ)

lemma lightFourthRaw_D {a K c:ℝ} {s:ℂ} {Y Q Z W:ℝ→ℂ} {x:ℝ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (X:x∈Ioo 0 1)
    (YD:HasDerivAt Y (Q x) x) (QD:HasDerivAt Q (Z x) x) (ZD:HasDerivAt Z (W x) x)
    (E:W=ᶠ[𝓝 x] lightThirdRaw a K c s Y Q Z)
    (R:(p a x:ℂ)*W x+higherB a s 1 x*Z x=lightThirdSource a K c Y Q x):
    HasDerivAt W (lightFourthRaw a K c s Y Q Z W x) x:=by
  have n:=p_nonzero ha hot ⟨X.1,X.2.le⟩
  have P:HasDerivAt (fun y=>(p a y:ℂ)) (lightB a 0 x) x:=by
    apply (pD a x).ofReal_comp.congr_deriv
    unfold lightB
    push_cast
    ring
  have L:=light_load_D ha hot K0 rt ⟨X.1.le,X.2.le⟩
  have Ld:=light_load_DD ha hot K0 rt ⟨X.1.le,X.2.le⟩
  have Gd:=((Ld.mul YD).add ((L.sub (lightPdd_D a x)).mul QD))
  have B:=higherB_D a s 1 x
  have J:HasDerivAt (fun y=>(lightThirdSource a K c Y Q y-higherB a s 1 y*Z y)/(p a y:ℂ)) _ x:=
    (Gd.sub (B.mul ZD)).fun_div P n
  apply (J.congr_of_eventuallyEq E).congr_deriv
  unfold lightThirdSource lightFourthRaw lightFourthSource higherB at *
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp [n]
  linear_combination (norm:=ring) (lightB a 0 x)*R

def lightFourthValue (a K c:ℝ) (s:ℂ) (Y Q Z W:ℝ→ℂ):ℂ:=
  (lightLoadDDD a K c 0*Y 0+(3*lightLoadDD a K c 0-24*(a:ℂ))*Q 0+
    (3*lightLoadD a K c 0-4*lightPddd a 0)*Z 0+(loadP a K c 0-6*lightPdd a 0)*W 0)/
    (4*(tipK a:ℂ)+2*s)

theorem lightFourthLimit {a K c:ℝ} {s:ℂ} {Y Q Z W:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (C:0≤s.re)
    (YC:ContinuousOn Y (Ico 0 1)) (QC:ContinuousOn Q (Ico 0 1))
    (ZC:ContinuousOn Z (Ico 0 1)) (WC:ContinuousOn W (Ico 0 1))
    (YD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Y (Q x) x)
    (QD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Q (Z x) x)
    (ZD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Z (W x) x)
    (E:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*W x+higherB a s 1 x*Z x=lightThirdSource a K c Y Q x):
    Tendsto (fun x=>(W x-W 0)/(x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (lightFourthValue a K c s Y Q Z W)) ∧
    Tendsto (lightFourthRaw a K c s Y Q Z W) (𝓝[>](0:ℝ))
      (𝓝 (lightFourthValue a K c s Y Q Z W)):=by
  let T:=lightFourthRaw a K c s Y Q Z W
  let G:=lightFourthSource a K c Y Q Z
  have L:ContinuousOn (loadP a K c) (Ico 0 1):=
    (load_continuous ha hot K0 rt).mono Ico_subset_Icc_self
  have Ld:ContinuousOn (lightLoadD a K c) (Ico 0 1):=
    fun x X=>(light_load_DD ha hot K0 rt ⟨X.1,X.2.le⟩).continuousAt.continuousWithinAt
  have Ldd:ContinuousOn (lightLoadDD a K c) (Ico 0 1):=
    fun x X=>(light_load_DDD ha hot K0 rt ⟨X.1,X.2.le⟩).continuousAt.continuousWithinAt
  have Pd:ContinuousOn (lightPdd a) (Ico 0 1):=
    fun x X=>(lightPdd_D a x).continuousAt.continuousWithinAt
  have Pdd:ContinuousOn (lightPddd a) (Ico 0 1):=
    fun x X=>(lightPddd_D a x).continuousAt.continuousWithinAt
  have GC:ContinuousOn G (Ico 0 1):=
    ((Ldd.mul YC).add (((Ld.const_mul 2).sub Pdd).mul QC)).add ((L.sub (Pd.const_mul 3)).mul ZC)
  have Y0:=boundary_derivative YC QC YD
  have Q0:=boundary_derivative QC ZC QD
  have Z0:=boundary_derivative ZC WC ZD
  have G0:HasDerivWithinAt G
      (lightLoadDDD a K c 0*Y 0+(3*lightLoadDD a K c 0-24*(a:ℂ))*Q 0+
        (3*lightLoadD a K c 0-4*lightPddd a 0)*Z 0+(loadP a K c 0-3*lightPdd a 0)*W 0)
      (Ici 0) 0:=by
    have L0:HasDerivWithinAt (loadP a K c) (lightLoadD a K c 0) (Ici 0) 0:=
      (light_load_D ha hot K0 rt (by norm_num)).hasDerivWithinAt
    have LD0:HasDerivWithinAt (lightLoadD a K c) (lightLoadDD a K c 0) (Ici 0) 0:=
      (light_load_DD ha hot K0 rt (by norm_num)).hasDerivWithinAt
    have LDD0:HasDerivWithinAt (lightLoadDD a K c) (lightLoadDDD a K c 0) (Ici 0) 0:=
      (light_load_DDD ha hot K0 rt (by norm_num)).hasDerivWithinAt
    apply (((LDD0.mul Y0).add (((LD0.const_mul 2).sub (lightPddd_D a 0).hasDerivWithinAt).mul Q0)).add
      ((L0.sub ((lightPdd_D a 0).hasDerivWithinAt.const_mul 3)).mul Z0)).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have actualT:∀x∈Ioo (0:ℝ) 1,HasDerivAt W (T x) x:=by
    intro x X
    apply lightFourthRaw_D ha hot K0 rt X (YD x X) (QD x X) (ZD x X) ?_ (E x X)
    filter_upwards [Ioo_mem_nhds X.1 X.2] with y Y0
    unfold lightThirdRaw
    apply (eq_div_iff (p_nonzero ha hot ⟨Y0.1,Y0.2.le⟩)).2
    linear_combination (norm:=ring) E y Y0
  have TE:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*T x+higherB a s 2 x*W x=G x:=by
    intro x X
    unfold T lightFourthRaw G
    field_simp [p_nonzero ha hot ⟨X.1,X.2.le⟩] <;>ring
  obtain ⟨_,Qh,Wh⟩:=higher_horizon_comparison 2 ha hot C WC GC actualT TE G0
  unfold lightFourthValue
  have e:(lightLoadDDD a K c 0*Y 0+(3*lightLoadDD a K c 0-24*(a:ℂ))*Q 0+
      (3*lightLoadD a K c 0-4*lightPddd a 0)*Z 0+
      (loadP a K c 0-3*lightPdd a 0)*W 0-(((2:ℕ):ℂ)+1)*(fppRN a 1:ℂ)*W 0)/
      ((((2:ℕ):ℂ)+2)*(tipK a:ℂ)+2*s)=
      (lightLoadDDD a K c 0*Y 0+(3*lightLoadDD a K c 0-24*(a:ℂ))*Q 0+
      (3*lightLoadD a K c 0-4*lightPddd a 0)*Z 0+(loadP a K c 0-6*lightPdd a 0)*W 0)/
      (4*(tipK a:ℂ)+2*s):=by
    unfold lightPdd
    norm_num
    ring
  rw [e] at Qh Wh
  exact ⟨Qh,Wh⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
