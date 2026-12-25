import AdS4CFT3.M2TwoNodePhysicalChargeTensor
/-! # Full thermal strip of each original mass in the Fourier representation
The natural dimensionless physical masses are m_A,m_B. A dual one-particle
weight is sech(πq)/2, hence every compact substrip |Im m|≤δ<1 has an
integrable exponential envelope with room for all total-charge moments.
The width here is the physical unit width, not the sufficient smaller
strip from a single fixed moment bound. The endpoint fails already for
the N=1 bare Fourier kernel, without conclusions about singularities
of renormalized higher-rank continuations. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset M2AllRankOrdered
variable {n:ℕ}

def physicalThermalTail (δ:ℝ)(q:Vec n):ℝ:=‖dualSingle q‖*exp (π*δ*|total q|)
def insertedThermalTail (δ:ℝ)(j:ℕ)(q:Vec n):ℝ:=‖oneElectric q‖^j*physicalThermalTail δ q

theorem strict_thermal_decay {δ:ℝ}(lo:0≤δ)(hi:δ<1)(q:ℝ):
    exp (π*δ*|q|)*fourierWeight q≤2*boltz ((2*π*(1-δ))*q):=by
  have h:=microscopic_tail_scale (δ/2) ((2*π)*q) (by positivity) (by linarith)
  rw [abs_mul,abs_of_pos (by positivity:0<2*π)] at h
  unfold fourierWeight;convert h using 3 <;>ring

theorem physical_thermal_strip_integrable (n:ℕ){δ:ℝ}(lo:0≤δ)(hi:δ<1):Integrable (@physicalThermalTail n δ):=by
  let κ:=2*π*(1-δ)
  have kp:0<κ:=mul_pos (by positivity) (by linarith)
  have sing:Integrable (fun x:ℝ=>2*boltz (κ*x)):=
    ((integrable_comp_mul_left_iff boltz (R:=κ) kp.ne').2 boltz_integrable).const_mul 2
  have I:Integrable (fun x:Vec n=>∏i:Fin n,(2*boltz (κ*x i))):=
    Integrable.fintype_prod (f:=fun (_:Fin n) x=>2*boltz (κ*x)) (fun _=>sing)
  have cont:Continuous (@physicalThermalTail n δ):=by unfold physicalThermalTail dualSingle total;fun_prop
  apply I.mono' cont.aestronglyMeasurable;apply Filter.Eventually.of_forall;intro x
  have fw(z:ℝ):0<fourierWeight z:=by unfold fourierWeight boltz;positivity
  have sum:π*δ*|total x|≤∑i:Fin n,π*δ*|x i|:=by
    rw [←Finset.mul_sum];apply mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs x univ) (mul_nonneg pi_pos.le lo)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤physicalThermalTail δ x from mul_nonneg (norm_nonneg _) (exp_pos _).le)]
  calc
    _≤‖dualSingle x‖*exp (∑i:Fin n,π*δ*|x i|):=mul_le_mul_of_nonneg_left (exp_le_exp.mpr sum) (norm_nonneg _)
    _=∏i:Fin n,exp (π*δ*|x i|)*fourierWeight (x i):=by
      simp only [dualSingle,norm_prod,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (fw _),
        prod_mul_distrib,←Real.exp_sum];ring
    _≤_:=prod_le_prod₀ (fun i _=>mul_nonneg (exp_pos _).le (fw _).le)
      (fun i _=>strict_thermal_decay lo hi (x i))

theorem all_insertions_substrip (n j:ℕ){δ:ℝ}(lo:0≤δ)(hi:δ<1):Integrable (@insertedThermalTail n δ j):=by
  let u:ℝ:=(δ+1)/2
  let b:=π*(u-δ)
  have near:δ<u:=by dsimp [u];linarith
  have valid:u<1:=by dsimp [u];linarith
  have bp:0<b:=mul_pos pi_pos (sub_pos.mpr near)
  let A:ℝ:=(π/b)^j*(j.factorial:ℝ)
  have I:Integrable (fun q:Vec n=>A*physicalThermalTail u q):=(physical_thermal_strip_integrable n (lo.trans near.le) valid).const_mul A
  have c:Continuous (@insertedThermalTail n δ j):=by
    unfold insertedThermalTail physicalThermalTail dualSingle oneElectric total;fun_prop
  apply I.mono' c.aestronglyMeasurable;apply Filter.Eventually.of_forall;intro x
  let z:=|total x|
  have zz:0≤z:=abs_nonneg _
  have bound:(b*z)^j≤exp (b*z)*(j.factorial:ℝ):=
    (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (mul_nonneg bp.le zz) j)
  have m:‖oneElectric x‖^j≤A*exp (b*z):=by
    have E:=mul_le_mul_of_nonneg_left bound (pow_nonneg (div_nonneg pi_pos.le bp.le) j)
    have eq:π/b*(b*z)=π*z:=by field_simp [bp.ne']
    simp only [←mul_pow,eq] at E
    simp only [oneElectric,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos pi_pos]
    dsimp only [A];convert E using 1 <;>ring
  have add:b*z+π*δ*z=π*u*z:=by dsimp [b];ring
  have e:exp (b*z)*exp (π*δ*z)=exp (π*u*z):=by rw [←exp_add,add]
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ insertedThermalTail δ j x from
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (mul_nonneg (norm_nonneg _) (exp_pos _).le))]
  change ‖oneElectric x‖^j*(‖dualSingle x‖*exp (π*δ*z))≤A*(‖dualSingle x‖*exp (π*u*z))
  calc _≤(A*exp (b*z))*(‖dualSingle x‖*exp (π*δ*z)):=mul_le_mul_of_nonneg_right m (mul_nonneg (norm_nonneg _) (exp_pos _).le)
       _=_:=by rw [←e];ring

theorem at_endpoint_no_decay {x:ℝ}(hx:0≤x):
    1/2≤exp (π*x)*fourierWeight x:=by
  have ax:0≤π*x:=mul_nonneg pi_pos.le hx
  have e:exp (-(π*x))≤exp (π*x):=exp_le_exp.mpr (by linarith)
  unfold fourierWeight boltz
  rw [show (2*π*x)/2=π*x by ring,←div_eq_mul_inv]
  apply (le_div_iff₀ (mul_pos (by norm_num) (cosh_pos _))).mpr
  rw [cosh_eq];linarith

/-- Sharp for an actual individual rank-one Fourier copy; this is not
a claim that higher-rank meromorphic continuations cannot cross a wall. -/
theorem rank_one_positive_wall_not_absolutely_integrable:
    ¬Integrable (fun x:ℝ=>exp (π*x)*fourierWeight x):=by
  intro h
  have H:IntegrableOn (fun _:ℝ=>(1/2:ℝ)) (Set.Ici 0):=by
    apply h.integrableOn.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<1/2)]
    exact at_endpoint_no_decay hx
  have impossible:¬IntegrableOn (fun _:ℝ=>(1/2:ℝ)) (Set.Ici 0):=by
    rw [integrableOn_const_iff,Real.volume_Ici];norm_num
  exact impossible H

#print axioms physical_thermal_strip_integrable
#print axioms all_insertions_substrip
end AdS4CFT3.MassGas.TwoSource
