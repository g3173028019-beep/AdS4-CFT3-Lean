import AdS4CFT3.MellinKKPhaseDictionary
import Mathlib.MeasureTheory.Integral.Pi
/-! # Joint internal charge and external scattering angle on the physical S⁹

The incident beam lies along one of the three external spatial axes.
The norm of the internal seven components and this Cartesian projection
are not independent.  We obtain their *joint* Haar moments by
evaluating one Gaussian probe in polar and Cartesian coordinates.
This supplies an independent charge-resolved 11D observable for
the Einstein/contact interference cut. -/
namespace AdS4CFT3.MellinMixedKKJointSphere
open Real MeasureTheory Set Metric MellinKKPhaseSphere
open scoped Topology
noncomputable section
def v (s:S9):ℝ:=s.val.snd 0
def h (d j:ℕ)(s:S9):ℝ:=x s^(2*d)*v s^(2*j)
def M (d j:ℕ):ℝ:=∫s:S9,h d j s ∂Ω
def test (d j:ℕ)(z:E10):ℝ:=‖z.fst‖^(2*d)*(z.snd 0)^(2*j)*exp (-‖z‖^2)
def g1 (j:ℕ)(z:ℝ):ℝ:=z^(2*j)*exp (-z^2)
def g3 (j:ℕ)(z:E 3):ℝ:=(z 0)^(2*j)*exp (-‖z‖^2)
theorem polar2 (d j:ℕ):
    (∫z:E10,test d j z)=M d j*(Gamma ((d:ℝ)+j+5)/2):=by
  let e:=homeomorphUnitSphereProd E10
  have eq (p:S9 × Ioi (0:ℝ)):test d j (e.symm p).val=
      h d j p.1*(p.2.val^(2*(d+j))*exp (-(p.2.val^2))):=by
    change test d j ((homeomorphUnitSphereProd E10).symm p).val=_
    rw [homeomorphUnitSphereProd_symm_apply_coe];unfold test h x v
    rw [WithLp.smul_fst,WithLp.smul_snd,PiLp.smul_apply,smul_eq_mul,
      norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.2.property.le,
      mem_sphere_zero_iff_norm.mp p.1.property,mul_one,mul_pow,mul_pow,Nat.mul_add,pow_add];ring
  calc
    _=∫z:({0}ᶜ:Set E10),test d j z.val ∂volume.comap Subtype.val:=by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun z=>test d j z),restrict_compl_singleton]
    _=∫p,test d j (e.symm p).val ∂Ω.prod (Measure.volumeIoiPow 9):=by
      have t:=(volume:Measure E10).measurePreserving_homeomorphUnitSphereProd.integral_comp
        e.measurableEmbedding (fun p=>test d j (e.symm p).val)
      simpa only [e,Homeomorph.symm_apply_apply,rank,show 10-1=9 from rfl,Ω] using t
    _=_:=by
      simp_rw [eq]
      rw [integral_prod_mul (h d j) (fun r:Ioi (0:ℝ)=>r.val^(2*(d+j))*exp (-(r.val^2))),radial,Nat.cast_add];rfl
theorem oneline (j:ℕ):(∫z:ℝ,g1 j z)=Gamma ((j:ℝ)+1/2):=by
  have av (z:ℝ):g1 j z=g1 j |z|:=by unfold g1;rw [pow_mul,pow_mul, sq_abs]
  calc
    _=∫z:ℝ,g1 j |z|:=by simp_rw [←av]
    _=2*∫z in Ioi (0:ℝ),g1 j z:=integral_comp_abs
    _=_:=by
      unfold g1
      have t:=radius j 0
      simp only [Nat.zero_add,Nat.cast_zero,zero_add] at t
      rw [t,show (2*(j:ℝ)+1)/2=j+1/2 by ring];ring
theorem external (j:ℕ):(∫z:E 3,g3 j z)=Gamma ((j:ℝ)+1/2)*Gamma (1/2)^2:=by
  let k:Fin 3→ℕ:=fun i=>if i=0 then j else 0
  have sep (z:Fin 3→ℝ):g3 j (WithLp.toLp 2 z)=∏i,g1 (k i) (z i):=by
    unfold g3 g1
    rw [EuclideanSpace.real_norm_sq_eq,←Finset.sum_neg_distrib,Real.exp_sum,Finset.prod_mul_distrib]
    simp [k,Fin.prod_univ_three]
  calc
    _=∫z:Fin 3→ℝ,g3 j (WithLp.toLp 2 z):=by
      symm;exact (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).measurableEmbedding _
    _=∏i,Gamma ((k i:ℝ)+1/2):=by
      simp_rw [sep];rw [integral_fintype_prod_volume_eq_prod (fun (i:Fin 3)(z:ℝ)=>g1 (k i) z)]
      simp_rw [oneline]
    _=_:=by simp [k,Fin.prod_univ_three];ring
theorem product2 (d j:ℕ):(∫z:E10,test d j z)=(∫a:E 7,g d a)*(∫a:E 3,g3 j a):=by
  have eq (u:E 7 × E 3):test d j (WithLp.toLp 2 u)=g d u.1*g3 j u.2:=by
    simp only [test,g,g3,WithLp.prod_norm_sq_eq_of_L2,show (WithLp.toLp 2 u).fst=u.1 by rfl,show (WithLp.toLp 2 u).snd=u.2 by rfl,neg_add_rev,Real.exp_add];ring
  calc
    _=∫u:E 7 × E 3,test d j (WithLp.toLp 2 u):=by
      symm;exact (WithLp.volume_preserving_toLp (E 7) (E 3)).integral_comp
        (MeasurableEquiv.toLp 2 (E 7 × E 3)).measurableEmbedding _
    _=_:=by simp_rw [eq];exact integral_prod_mul (g d (n:=7)) (g3 j)
theorem joint (d j:ℕ):M d j*Gamma ((d:ℝ)+j+5)=
    area 7*Gamma ((d:ℝ)+7/2)*Gamma ((j:ℝ)+1/2)*Gamma (1/2)^2:=by
  have t:=polar2 d j
  rw [product2,ambient d 7 (by decide),external,show (((7:ℕ):ℝ)+2*(d:ℝ))/2=d+7/2 by norm_num;ring] at t
  linear_combination -2*t
theorem step (d j:ℕ):M d (j+1)*((j:ℝ)+d+5)=M d j*(j+1/2):=by
  have q:=joint d (j+1)
  have p:=joint d j
  push_cast at q
  rw [show (d:ℝ)+(j+1)+5=d+j+5+1 by ring,
      show (j:ℝ)+1+1/2=j+1/2+1 by ring,
      Gamma_add_one (by positivity),Gamma_add_one (by positivity)] at q
  apply (mul_right_cancel₀ (Gamma_pos_of_pos (by positivity:0<(d:ℝ)+j+5)).ne')
  linear_combination q-((j:ℝ)+1/2)*p
theorem base (d:ℕ):M d 0=mass d:=by simp [M,h,mass]
#print axioms joint
#print axioms step
end
end AdS4CFT3.MellinMixedKKJointSphere
