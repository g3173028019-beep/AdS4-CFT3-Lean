import AdS4CFT3.TwistedABJMStarRegularization
/-! # A Weyl collision without any incident matter collision cannot split
Even though the Weyl quotient ceases to be free when two eigenvalues
coincide, the labelled Bethe equations still have a strictly simple
individual root in a reciprocal, chiral-pole-free neighborhood.
Clear just one microscopic row and apply the scalar implicit
function theorem with the entire opposite node as external
parameters. Both same-node roots must equal this same local graph.
Hence a genuinely distinct regular family cannot approach a pure
Weyl collision at this surface. This argument does not require
the opposite-node roots to be mutually distinct. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
variable {J:Type*}[Fintype J][DecidableEq J]

abbrev OtherNode (J:Type*):=ℂ × (J→ℂ)
def rowNumerator (a b t x y:ℂ):ℂ:=(a*x-Complex.exp t*y)*(b*x-Complex.exp (-t)*y)
def rowDenominator (a b x y:ℂ):ℂ:=(a*x-y)*(b*x-y)

theorem genuine_row_ratio {a b x:ℂ}(na:a≠0)(nb:b≠0)(nx:x≠0)(t y:ℂ):
    matter (pairedMass a b t) (y/x)=rowNumerator a b t x y/rowDenominator a b x y:=by
  rw [microscopic_ratio_identity na nb,actualRatio]
  have E:(a-Complex.exp t*(y/x))*(b-Complex.exp (-t)*(y/x))=rowNumerator a b t x y/x^2:=by
    unfold rowNumerator;field_simp [nx]
  have D:(a-y/x)*(b-y/x)=rowDenominator a b x y/x^2:=by unfold rowDenominator;field_simp [nx]
  rw [E,D,div_div_div_cancel_right₀ (pow_ne_zero _ nx)]

theorem row_denominator_nonzero {a b t x y:ℂ}(nx:x≠0)(R:regular (pairedMass a b t) (y/x)):
    rowDenominator a b x y≠0:=by
  have H:(a-y/x)*(b-y/x)≠0:=R.2
  intro z;apply H
  have E:(a-y/x)*(b-y/x)=rowDenominator a b x y/x^2:=by unfold rowDenominator;field_simp [nx]
  rw [E,z,zero_div]

def lowerCleared (k:ℕ)(a b:ℂ)(p:OtherNode J × ℂ):ℂ:=
  p.2^k*(∏j:J,rowNumerator a b p.1.1 p.2 (p.1.2 j))-∏j:J,rowDenominator a b p.2 (p.1.2 j)
def upperCleared (k:ℕ)(τ a b:ℂ)(p:OtherNode J × ℂ):ℂ:=
  τ*p.2^k*(∏i:J,rowNumerator a b p.1.1 (p.1.2 i) p.2)-∏i:J,rowDenominator a b (p.1.2 i) p.2

theorem actual_lower_cleared {k:ℕ}{τ a b t:ℂ}(na:a≠0)(nb:b≠0)(x y:J→ℂ)
    (S:solutions k τ (pairedMass a b t) x y)(R:configurationRegular (pairedMass a b t) x y)(i:J):
    lowerCleared k a b ((t,y),x i)=0:=by
  have eq:=S.1 i
  unfold lowRow at eq
  simp_rw [genuine_row_ratio na nb (R.1 i)] at eq
  rw [Finset.prod_div_distrib,←mul_div_assoc] at eq
  have nz:(∏j:J,rowDenominator a b (x i) (y j))≠0:=prod_ne_zero_iff.mpr
    (fun j _=>row_denominator_nonzero (R.1 i) (R.2.2 i j))
  exact sub_eq_zero.mpr (by simpa only [one_mul] using (div_eq_iff nz).mp eq)

theorem actual_upper_cleared {k:ℕ}{τ a b t:ℂ}(na:a≠0)(nb:b≠0)(x y:J→ℂ)
    (S:solutions k τ (pairedMass a b t) x y)(R:configurationRegular (pairedMass a b t) x y)(j:J):
    upperCleared k τ a b ((t,x),y j)=0:=by
  have eq:=S.2 j
  unfold highRow at eq
  simp_rw [genuine_row_ratio na nb (R.1 _)] at eq
  rw [Finset.prod_div_distrib,←mul_div_assoc,←mul_div_assoc] at eq
  have nz:(∏i:J,rowDenominator a b (x i) (y j))≠0:=prod_ne_zero_iff.mpr
    (fun i _=>row_denominator_nonzero (R.1 i) (R.2.2 i j))
  exact sub_eq_zero.mpr (by simpa only [one_mul,←mul_assoc] using (div_eq_iff nz).mp eq)

theorem lower_cleared_analytic (k:ℕ)(a b:ℂ)(p:OtherNode J × ℂ):
    ContDiffAt ℂ ω (lowerCleared k a b) p:=by
  have n(j:J):ContDiffAt ℂ ω (fun q:OtherNode J × ℂ=>rowNumerator a b q.1.1 q.2 (q.1.2 j)) p:=by
    unfold rowNumerator;fun_prop
  have d(j:J):ContDiffAt ℂ ω (fun q:OtherNode J × ℂ=>rowDenominator a b q.2 (q.1.2 j)) p:=by
    unfold rowDenominator;fun_prop
  unfold lowerCleared
  exact ((contDiffAt_snd.pow k).mul (contDiffAt_prod (fun j _=>n j))).sub (contDiffAt_prod (fun j _=>d j))

theorem upper_cleared_analytic (k:ℕ)(τ a b:ℂ)(p:OtherNode J × ℂ):
    ContDiffAt ℂ ω (upperCleared k τ a b) p:=by
  have n(i:J):ContDiffAt ℂ ω (fun q:OtherNode J × ℂ=>rowNumerator a b q.1.1 (q.1.2 i) q.2) p:=by
    unfold rowNumerator;fun_prop
  have d(i:J):ContDiffAt ℂ ω (fun q:OtherNode J × ℂ=>rowDenominator a b (q.1.2 i) q.2) p:=by
    unfold rowDenominator;fun_prop
  unfold upperCleared
  exact ((contDiffAt_const.mul (contDiffAt_snd.pow k)).mul (contDiffAt_prod (fun i _=>n i))).sub (contDiffAt_prod (fun i _=>d i))

theorem lower_slice_identity (k:ℕ)(a b:ℂ)(y:J→ℂ)(x:ℂ):
    lowerCleared k a b ((0,y),x)=(x^k-1)*(∏j:J,rowDenominator a b x (y j)):=by
  simp only [lowerCleared,rowNumerator,rowDenominator,neg_zero,Complex.exp_zero,one_mul];ring
theorem upper_slice_identity (k:ℕ)(τ a b:ℂ)(x:J→ℂ)(y:ℂ):
    upperCleared k τ a b ((0,x),y)=(τ*y^k-1)*(∏i:J,rowDenominator a b (x i) y):=by
  simp only [upperCleared,rowNumerator,rowDenominator,neg_zero,Complex.exp_zero,one_mul];ring

theorem lower_slice_simple_root (k:ℕ)(hk:0<k){a b x₀:ℂ}(nx:x₀≠0)(X:x₀^k=1)(y:J→ℂ)
    (D:∀j,rowDenominator a b x₀ (y j)≠0):
    deriv (fun x=>lowerCleared k a b ((0,y),x)) x₀≠0:=by
  have E:(fun x=>lowerCleared k a b ((0,y),x))=
      (fun x=>(x^k-1)*(∏j:J,rowDenominator a b x (y j))):=funext (lower_slice_identity k a b y)
  let f(x:ℂ):ℂ:=∏j:J,rowDenominator a b x (y j)
  have P:DifferentiableAt ℂ f x₀:=by unfold f rowDenominator;fun_prop
  have d:=((hasDerivAt_pow k x₀).sub_const (1:ℂ)).mul P.hasDerivAt
  rw [E];change deriv ((fun x:ℂ=>x^k-1)*f) x₀≠0
  rw [d.deriv,X,sub_self,zero_mul,add_zero]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hk.ne') (pow_ne_zero _ nx))
    (prod_ne_zero_iff.mpr (fun j _=>D j))

theorem upper_slice_simple_root (k:ℕ)(hk:0<k){τ a b y₀:ℂ}(nt:τ≠0)(ny:y₀≠0)(Y:τ*y₀^k=1)(x:J→ℂ)
    (D:∀i,rowDenominator a b (x i) y₀≠0):
    deriv (fun y=>upperCleared k τ a b ((0,x),y)) y₀≠0:=by
  have E:(fun y=>upperCleared k τ a b ((0,x),y))=
      (fun y=>(τ*y^k-1)*(∏i:J,rowDenominator a b (x i) y)):=funext (upper_slice_identity k τ a b x)
  let f(y:ℂ):ℂ:=∏i:J,rowDenominator a b (x i) y
  have P:DifferentiableAt ℂ f y₀:=by unfold f rowDenominator;fun_prop
  have d:=(((hasDerivAt_pow k y₀).const_mul τ).sub_const (1:ℂ)).mul P.hasDerivAt
  rw [E];change deriv ((fun y:ℂ=>τ*y^k-1)*f) y₀≠0
  rw [d.deriv,Y,sub_self,zero_mul,add_zero]
  exact mul_ne_zero (mul_ne_zero nt (mul_ne_zero (by exact_mod_cast hk.ne') (pow_ne_zero _ ny)))
    (prod_ne_zero_iff.mpr (fun i _=>D i))

#print axioms actual_lower_cleared
#print axioms lower_slice_simple_root
#print axioms upper_slice_simple_root
end AdS4CFT3.Twisted.CyclicSector.Star

