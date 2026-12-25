import AdS4CFT3.HydroElectricRNDyonicTensorUVPowerBounds
/-!
# Uniform outer estimates for parameter-dependent renormalized shear

Pointwise O(rᵖ) for each frequency does not permit taking a holomorphic
limit of a UV-subtracted retarded coefficient. Keep both the radius and
the constant independent of the tested frequency throughout the two
integrations. The decaying-primitive estimate uses only a separate limit
zero on each ray; uniform convergence is an output, not a hypothesis.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV

def UniformPower (W:Set ℂ) (F:ℂ→ℝ→ℂ) (e:ℝ):Prop:=
  ∃C:ℝ,0<C ∧∀ᶠr:ℝ in atTop,∀z∈W,‖F z r‖≤C*r^e

lemma UniformPower.weaken {W:Set ℂ} {F:ℂ→ℝ→ℂ} {p q:ℝ} (A:UniformPower W F p) (pq:p≤q):UniformPower W F q:=by
  obtain ⟨C,c,B⟩:=A;refine ⟨C,c,?_⟩
  filter_upwards [B,eventually_ge_atTop (1:ℝ)] with r R hr
  exact fun z Z=>(R z Z).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr pq) c.le)

lemma UniformPower.add {W:Set ℂ} {F G:ℂ→ℝ→ℂ} {e:ℝ} (B:UniformPower W F e) (C:UniformPower W G e):
    UniformPower W (fun z r=>F z r+G z r) e:=by
  obtain ⟨M,m,A⟩:=B;obtain ⟨N,n,D⟩:=C;refine ⟨M+N,add_pos m n,?_⟩
  filter_upwards [A,D] with r U V
  intro z Z;simpa only [add_mul] using (norm_add_le (F z r) (G z r)).trans (add_le_add (U z Z) (V z Z))

lemma UniformPower.weighted {W:Set ℂ} {F G:ℂ→ℝ→ℂ} {e p C:ℝ} (B:UniformPower W F e) (c:0<C)
    (b:∀ᶠr:ℝ in atTop,∀z∈W,‖G z r‖≤C*r^p*‖F z r‖):UniformPower W G (p+e):=by
  obtain ⟨M,m,A⟩:=B;refine ⟨C*M,mul_pos c m,?_⟩
  filter_upwards [A,b,eventually_gt_atTop (0:ℝ)] with r A B pos
  intro z Z;calc
    ‖G z r‖ ≤ C*r^p*(M*r^e) := (B z Z).trans (mul_le_mul_of_nonneg_left (A z Z) (mul_nonneg c.le (Real.rpow_nonneg pos.le _)))
    _ = _ := by rw [Real.rpow_add pos];ring

theorem uniform_growth {W:Set ℂ} {F D:ℂ→ℝ→ℂ} {e:ℝ} (d:∀ᶠr:ℝ in atTop,∀z∈W,HasDerivAt (F z) (D z r) r)
    (fit:∀ᶠa:ℝ in atTop,∃B:ℝ,0≤B ∧∀z∈W,‖F z a‖≤B) (b:UniformPower W D e) (positive:0<e+1):
    UniformPower W F (e+1):=by
  obtain ⟨M,m,B⟩:=b
  obtain ⟨a,T⟩:=eventually_atTop.mp (((d.and B).and fit).and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨K,k,A⟩:=(T a le_rfl).1.2
  have a1:1≤a:=(T a le_rfl).2
  let C:=M/(e+1)
  have c:0<C:=div_pos m positive
  refine ⟨K+C,add_pos_of_nonneg_of_pos k c,?_⟩
  filter_upwards [eventually_ge_atTop a] with r ar;intro z Z
  have E:=integral_comparison (F:=F z) (d:=D z) (M:=M) (e:=e) (zero_lt_one.trans_le a1)
    ar positive.ne' (fun x X=>(T x X.1).1.1.1 z Z) (fun x X=>(T x X.1).1.1.2 z Z)
  have t:‖F z r‖≤‖F z r-F z a‖+‖F z a‖:=by simpa only [sub_add_cancel] using norm_add_le (F z r-F z a) (F z a)
  have p:=Real.one_le_rpow (a1.trans ar) positive.le
  have q:0≤a^(e+1):=Real.rpow_nonneg (zero_le_one.trans a1) _
  change ‖F z r‖≤(K+M/(e+1))*r^(e+1)
  nlinarith only [A z Z,E,t,mul_nonneg c.le q,mul_nonneg k (sub_nonneg.mpr p)]

theorem uniform_decay {W:Set ℂ} {F D:ℂ→ℝ→ℂ} {e:ℝ} (d:∀ᶠr:ℝ in atTop,∀z∈W,HasDerivAt (F z) (D z r) r)
    (B:UniformPower W D e) (neg:e+1<0) (limit:∀z∈W,Tendsto (F z) atTop (𝓝 0)):
    UniformPower W F (e+1):=by
  obtain ⟨M,m,b⟩:=B
  obtain ⟨a,T⟩:=eventually_atTop.mp ((d.and b).and (eventually_gt_atTop (0:ℝ)))
  refine ⟨-(M/(e+1)),neg_pos.mpr (div_neg_of_pos_of_neg m neg),?_⟩
  filter_upwards [eventually_ge_atTop a] with r ar;intro z Z
  have bound:∀ᶠs:ℝ in atTop,‖F z s-F z r‖≤M/(e+1)*(s^(e+1)-r^(e+1)):=by
    filter_upwards [eventually_ge_atTop r] with s rs
    exact integral_comparison (T r ar).2 rs neg.ne (fun u U=>(T u (ar.trans U.1)).1.1 z Z)
      (fun u U=>(T u (ar.trans U.1)).1.2 z Z)
  have L:Tendsto (fun s:ℝ=>s^(e+1)) atTop (𝓝 0):=by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr neg)
  have E:=le_of_tendsto_of_tendsto (((limit z Z).sub_const (F z r)).norm) ((L.sub_const (r^(e+1))).const_mul (M/(e+1))) bound
  simpa only [zero_sub,norm_neg,mul_neg,neg_mul] using E

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
