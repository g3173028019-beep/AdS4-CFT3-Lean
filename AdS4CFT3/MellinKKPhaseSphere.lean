import AdS4CFT3.MellinKKPhaseLimit
import AdS4CFT3.HarmonicNorm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! # Independent bulk check on the true eleven-dimensional scattering sphere

At fixed center-of-mass energy the massless outgoing direction lies on S⁹.
Split its Euclidean ten-dimensional spatial momentum into the seven
internal and three AdS spatial components. These are moments of the
actual Haar-induced spherical measure, not a postulated phase-space density.
The Gaussian radial probe cancels after normalization. -/
namespace AdS4CFT3.MellinKKPhaseSphere
open Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section
abbrev E (n:ℕ):=EuclideanSpace ℝ (Fin n)
abbrev E10:=WithLp 2 (E 7 × E 3)
abbrev S9:=Metric.sphere (0:E10) 1
abbrev Ω:Measure S9:=(volume:Measure E10).toSphere
def x (s:S9):ℝ:=‖s.val.fst‖
def ground (d:ℕ)(v:E10):ℝ:=‖v.fst‖^(2*d)*exp (-‖v‖^2)
def mass (d:ℕ):ℝ:=∫s:S9,x s^(2*d) ∂Ω
theorem rank:Module.finrank ℝ E10=10:=by
  rw [(WithLp.linearEquiv 2 ℝ (E 7 × E 3)).finrank_eq];simp [E,Module.finrank_prod]
theorem height (s:S9):x s∈Icc (0:ℝ) 1:=by
  refine ⟨norm_nonneg _,?_⟩
  have e:=WithLp.prod_norm_sq_eq_of_L2 s.val
  rw [mem_sphere_zero_iff_norm.mp s.property] at e
  unfold x;nlinarith [sq_nonneg ‖s.val.snd‖,norm_nonneg (s.val.fst)]
theorem radius (d j:ℕ):(∫r in Ioi (0:ℝ),r^(j+2*d)*exp (-(r^2)))=Gamma ((j+2*(d:ℝ)+1)/2)/2:=by
  have v:=integral_rpow_mul_exp_neg_rpow (p:=2) (q:=((j+2*d:ℕ):ℝ)) (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simp only [rpow_natCast,rpow_two] at v
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,one_div,div_eq_mul_inv,
    mul_comm,one_mul,mul_one] using v
theorem radial (d:ℕ):
    (∫r:Ioi (0:ℝ),r.val^(2*d)*exp (-r.val^2) ∂Measure.volumeIoiPow 9)=Gamma ((d:ℝ)+5)/2:=by
  rw [Measure.volumeIoiPow];simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,integral_subtype_comap measurableSet_Ioi
    (fun a:ℝ=>Real.toNNReal (a^9) • (a^(2*d)*exp (-a^2)))]
  rotate_left
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal
  rw [←show ((9:ℕ)+2*(d:ℝ)+1)/2=(d:ℝ)+5 by norm_num;ring,←radius d 9]
  apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
  dsimp only;rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul,←mul_assoc,←pow_add]
theorem polar (d:ℕ):(∫v:E10,ground d v)=mass d*(Gamma ((d:ℝ)+5)/2):=by
  let e:=homeomorphUnitSphereProd E10
  have e₀ (p:S9 × Ioi (0:ℝ)):ground d (e.symm p).val=
      x p.1^(2*d)*(p.2.val^(2*d)*exp (-(p.2.val^2))):=by
    change ground d ((homeomorphUnitSphereProd E10).symm p).val=_
    rw [homeomorphUnitSphereProd_symm_apply_coe];unfold ground x
    rw [WithLp.smul_fst,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.2.property.le,
      mem_sphere_zero_iff_norm.mp p.1.property,mul_one,mul_pow];ring
  calc
    _=∫v:({0}ᶜ:Set E10),ground d v.val ∂volume.comap Subtype.val:=by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun z=>ground d z),restrict_compl_singleton]
    _=∫p,ground d (e.symm p).val ∂Ω.prod (Measure.volumeIoiPow 9):=by
      have h:=(volume:Measure E10).measurePreserving_homeomorphUnitSphereProd.integral_comp
        e.measurableEmbedding (fun p=>ground d (e.symm p).val)
      simpa only [e,Homeomorph.symm_apply_apply,rank,show 10-1=9 from rfl,Ω] using h
    _=_:=by
      simp_rw [e₀];rw [integral_prod_mul (fun s:S9=>x s^(2*d)) (fun r:Ioi (0:ℝ)=>r.val^(2*d)*exp (-(r.val^2))),radial];rfl
def g (d:ℕ){n:ℕ}(p:E n):ℝ:=‖p‖^(2*d)*exp (-‖p‖^2)
def area (k:ℕ):ℝ:=(k:ℝ)*(volume:Measure (E k)).real (ball 0 1)
theorem ambient (d k:ℕ)(hk:0<k):(∫p:E k,g d p)=area k*(Gamma ((k+2*(d:ℝ))/2)/2):=by
  letI : NeZero k:=⟨by omega⟩
  let F:=fun r:ℝ=>r^(2*d)*exp (-r^2)
  have v:=integral_fun_norm_addHaar (volume:Measure (E k)) F
  simp only [show Module.finrank ℝ (E k)=k by simp [E],nsmul_eq_mul,smul_eq_mul,F] at v
  calc
    _=(k:ℝ)*(volume:Measure (E k)).real (ball 0 1)*
        ∫r in Ioi (0:ℝ),r^(k-1)*(r^(2*d)*exp (-r^2)):=by simpa only [g,mul_assoc] using v
    _=_:=by
      unfold area;congr 1
      simp only [←mul_assoc,←pow_add,radius,Nat.cast_sub (by omega:1≤k),Nat.cast_one]
      congr 2;ring
theorem product (d:ℕ):(∫v:E10,ground d v)=(∫p:E 7,g d p)*(∫p:E 3,g 0 p):=by
  have eq (u:E 7 × E 3):ground d (WithLp.toLp 2 u)=g d u.1*g 0 u.2:=by
    simp only [ground,g,WithLp.prod_norm_sq_eq_of_L2,show (WithLp.toLp 2 u).fst=u.1 by rfl,show (WithLp.toLp 2 u).snd=u.2 by rfl,neg_add_rev,Real.exp_add,
      mul_zero,pow_zero,one_mul];ring
  calc
    _=∫u:E 7 × E 3,ground d (WithLp.toLp 2 u):=by
      symm;exact (WithLp.volume_preserving_toLp (E 7) (E 3)).integral_comp
        (MeasurableEquiv.toLp 2 (E 7 × E 3)).measurableEmbedding _
    _=_:=by simp_rw [eq];exact integral_prod_mul (g d (n:=7)) (g 0 (n:=3))
theorem all_moments (d:ℕ):
    mass d*Gamma ((d:ℝ)+5)*Gamma (7/2)=mass 0*Gamma 5*Gamma ((d:ℝ)+7/2):=by
  have v:=polar d;have z:=polar 0
  rw [product,ambient d 7 (by decide),ambient 0 3 (by decide)] at v
  rw [product,ambient 0 7 (by decide),ambient 0 3 (by decide)] at z
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,mul_zero,add_zero,zero_add] at v z
  rw [show (7+2*(d:ℝ))/2=d+7/2 by ring] at v
  linear_combination -2*Gamma (7/2)*v+2*Gamma ((d:ℝ)+7/2)*z
#print axioms all_moments
end
end AdS4CFT3.MellinKKPhaseSphere
