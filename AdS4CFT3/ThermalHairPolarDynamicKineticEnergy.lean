import AdS4CFT3.ThermalHairPolarDynamicPositiveKinetic

/-!
# Exact positive frequency-independent kinetic energy

The real physical kinetic part of the new coupled canonical system
has a direct completed-square expression:
 K11 |Π_X − (d λ p/L) Π_W|² + |Π_W|²/(2γ r² s).
It is strictly positive on every nonzero complex momentum pair
when r,d,s,γ,λ,L>0. This result applies at any complex z≠0.
The full Hamiltonian still includes its drift and deformed potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate
open scoped Topology

def ellR (r d s Z lam : ℝ):=r*Z-2*s+lam*d
def k11R (r d s Z lam : ℝ):=(ellR r d s Z lam)^2/(2*d^2*lam*s*(lam+2))
def k12R (r d s Z p lam : ℝ):=-p*ellR r d s Z lam/(2*d*s*(lam+2))
def k22R (r s p γ lam : ℝ):=(γ*lam*p^2*r^2+lam+2)/(2*γ*r^2*s*(lam+2))
def momentumShift (r d s Z p lam : ℝ):=d*lam*p/ellR r d s Z lam

theorem cast_kinetic (r d s Z p γ lam : ℝ):
    k11 r d s Z lam=(k11R r d s Z lam:ℂ) ∧
    k12 r d s Z p lam=(k12R r d s Z p lam:ℂ) ∧
    k22 r s p γ lam=(k22R r s p γ lam:ℂ):=by
  constructor
  · dsimp [k11,k11R,ell,ellR];push_cast;rfl
  · constructor <;> dsimp [k12,k12R,k22,k22R,ell,ellR] <;> push_cast <;> rfl

def kineticEnergy (r d s Z p γ lam : ℝ) (U V : ℂ):ℝ:=
  k11R r d s Z lam*normSq U+2*k12R r d s Z p lam*(conj U*V).re+
    k22R r s p γ lam*normSq V

theorem cross_completed (r d s Z p lam : ℝ) (dn : d≠0) (sn : s≠0) (ln : lam≠0)
    (l2 : lam+2≠0) (en : ellR r d s Z lam≠0):
    k12R r d s Z p lam= -k11R r d s Z lam*momentumShift r d s Z p lam:=by
  dsimp [k12R,k11R,momentumShift]
  field_simp [dn,sn,ln,l2,en] <;> ring

theorem scalar_square_remainder (r d s Z p γ lam : ℝ) (rn : r≠0) (dn : d≠0)
    (sn : s≠0) (gn : γ≠0) (ln : lam≠0) (l2 : lam+2≠0) (en : ellR r d s Z lam≠0):
    k22R r s p γ lam-k11R r d s Z lam*(momentumShift r d s Z p lam)^2=1/(2*γ*r^2*s):=by
  dsimp [k22R,k11R,momentumShift]
  field_simp [rn,dn,sn,gn,ln,l2,en] <;> ring

theorem exact_kinetic_completed_square {r d s Z p γ lam : ℝ} (rn : r≠0) (dn : d≠0)
    (sn : s≠0) (gn : γ≠0) (ln : lam≠0) (l2 : lam+2≠0) (en : ellR r d s Z lam≠0)
    (U V : ℂ):
    kineticEnergy r d s Z p γ lam U V=
      k11R r d s Z lam*normSq (U-(momentumShift r d s Z p lam:ℂ)*V)+
      1/(2*γ*r^2*s)*normSq V:=by
  have e:=cross_completed r d s Z p lam dn sn ln l2 en
  have j:=scalar_square_remainder r d s Z p γ lam rn dn sn gn ln l2 en
  have j':k22R r s p γ lam=k11R r d s Z lam*(momentumShift r d s Z p lam)^2+1/(2*γ*r^2*s):=by linarith
  unfold kineticEnergy;rw [e,j']
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  ring

theorem kinetic_positive_definite {r d s Z p γ lam : ℝ}
    (rp : 0<r) (dp : 0<d) (sp : 0<s) (gp : 0<γ) (lp : 0<lam) (ep : 0<ellR r d s Z lam)
    (U V : ℂ):
    0≤kineticEnergy r d s Z p γ lam U V ∧
      (kineticEnergy r d s Z p γ lam U V=0 ↔ U=0 ∧ V=0):=by
  have l2:0<lam+2:=by linarith
  have A:0<k11R r d s Z lam:=by unfold k11R;positivity
  have B:0<1/(2*γ*r^2*s):=by positivity
  rw [exact_kinetic_completed_square rp.ne' dp.ne' sp.ne' gp.ne' lp.ne' l2.ne' ep.ne']
  have A0:0≤k11R r d s Z lam*normSq (U-(momentumShift r d s Z p lam:ℂ)*V):=
    mul_nonneg A.le (normSq_nonneg _)
  have B0:0≤1/(2*γ*r^2*s)*normSq V:=mul_nonneg B.le (normSq_nonneg _)
  refine ⟨add_nonneg A0 B0,?_⟩
  constructor
  · intro h
    have v:V=0:=normSq_eq_zero.mp ((mul_eq_zero.mp (show 1/(2*γ*r^2*s)*normSq V=0 by linarith)).resolve_left B.ne')
    have u:U-(momentumShift r d s Z p lam:ℂ)*V=0:=normSq_eq_zero.mp
      ((mul_eq_zero.mp (show k11R r d s Z lam*normSq (U-(momentumShift r d s Z p lam:ℂ)*V)=0 by linarith)).resolve_left A.ne')
    rw [v,mul_zero,sub_zero] at u
    exact ⟨u,v⟩
  · rintro ⟨u,v⟩;simp [u,v]

#print axioms exact_kinetic_completed_square
#print axioms kinetic_positive_definite
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
