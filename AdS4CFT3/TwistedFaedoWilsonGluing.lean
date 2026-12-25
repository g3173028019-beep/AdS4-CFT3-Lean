import AdS4CFT3.TwistedFaedoWilsonAlgebra
/-! # Sewing from microscopic Wilson correlators
The exact sphere correlator determines the dual Wilson basis; gluing
the two legs gives E=−8W. Its nonconstant orbit sign disappears only
after squaring, yielding the genus-three weight 192 at each of the
two regular vacua. This construction neither assumes positivity of a
twisted index nor drops the vacuum with the opposite sphere sign. -/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere.Wilson
open Complex

def unitLine : Line:=(1,0)
def fundamental : Line:=(0,1)
def dualUnit : Line:=(0,-4)
def dualFundamental : Line:=(-4,0)
def eulerLine : Line:=times unitLine dualUnit+times fundamental dualFundamental
theorem dual_basis :
    sphereTrace (times unitLine dualUnit)=1 ∧
    sphereTrace (times unitLine dualFundamental)=0 ∧
    sphereTrace (times fundamental dualUnit)=0 ∧
    sphereTrace (times fundamental dualFundamental)=1:=by
  norm_num [unitLine,dualUnit,fundamental,dualFundamental,paired_trace]

theorem euler_identification:eulerLine=(0,-8):=by
  norm_num [eulerLine,unitLine,dualUnit,fundamental,dualFundamental,times,Prod.ext_iff]

theorem original_euler_inverts_sphere {x X t T:ℂ}(S:Raw x X t T)(n:ℤ):
    value eulerLine (generator x X)*originalSphereTerm n x X t T=1:=by
  rw [euler_identification,original_sphere_functional S];unfold value;simp only
  linear_combination (1/3:ℂ)*(original_wilson_relation S).2.1

theorem euler_square:times eulerLine eulerLine=(192,0):=by
  rw [euler_identification];norm_num [times]

theorem gluing_meromorphy {x X t T:ℂ}(S:Raw x X t T)(n:ℤ):
    (originalSphereTerm n x X t T)⁻¹=value eulerLine (generator x X) ∧
    value eulerLine (generator x X)^2=192:=by
  constructor
  · exact (eq_inv_of_mul_eq_one_left (original_euler_inverts_sphere S n)).symm
  · rw [pow_two,←wilson_product S,euler_square];norm_num [value]

/-- The two primitive projectors are physical linear combinations of
the unit and the shifted fundamental loop, rather than postulated
basis vectors assigned directly to the two Bethe vacua. -/
def plusLine : Line:=interpolate (1,0)
def minusLine : Line:=interpolate (0,1)
theorem sampled_projectors:sampled plusLine=(1,0) ∧ sampled minusLine=(0,1):=
  ⟨interpolation_exact.2 _,interpolation_exact.2 _⟩

theorem product_in_spectrum (L M:Line):
    sampled (times L M)=sampled L*sampled M:=by
  have e (s:ℂ)(q:s^2=3):value (times L M) s=value L s*value M s:=by
    unfold value times;simp only;linear_combination -L.2*M.2*q
  exact Prod.ext (e radius radius_sq) (e (-radius) (by rw [neg_sq,radius_sq]))

theorem orthogonal_projectors:times plusLine plusLine=plusLine ∧ times minusLine minusLine=minusLine ∧
    times plusLine minusLine=(0,0) ∧ plusLine+minusLine=unitLine:=by
  obtain ⟨a,b⟩:=sampled_projectors
  have fi:=interpolation_exact.1.injective
  refine ⟨fi ?_,fi ?_,fi ?_,?_⟩
  · rw [product_in_spectrum,a];norm_num
  · rw [product_in_spectrum,b];norm_num
  · rw [product_in_spectrum,a,b];norm_num [sampled,value,Prod.ext_iff]
  · unfold plusLine minusLine interpolate unitLine;apply Prod.ext
    · norm_num
    · change (1-0)/(2*radius)+(0-1)/(2*radius)=0;ring

theorem vacuum_projector_residues:
    sphereTrace plusLine= -radius/24 ∧ sphereTrace minusLine=radius/24 := by
  obtain ⟨a,b⟩:=sampled_projectors
  have trace (L:Line):sphereTrace L=(-radius/24)*(sampled L).1+(radius/24)*(sampled L).2:=rfl
  rw [trace,trace,a,b];ring_nf;simp

/-- The closed genus obtained by sewing g handles in the reduced
two-state theory. The upper-level comparison to a microscopic index
is made separately; we do not assume an arbitrary-flux genus lift. -/
def glued (g:ℕ)(L:Line):ℂ:=
  (-radius/24)*value L radius*(value eulerLine radius)^g+
  (radius/24)*value L (-radius)*(value eulerLine (-radius))^g

theorem genus_recursion (g:ℕ)(L:Line):glued (g+2) L=192*glued g L:=by
  have plus:value eulerLine radius= -8*radius:=by simp [euler_identification,value]
  have minus:value eulerLine (-radius)=8*radius:=by simp [euler_identification,value]
  have a:(-8*radius)^2=192:=by linear_combination 64*radius_sq
  have b:(8*radius)^2=192:=by linear_combination 64*radius_sq
  simp only [glued,pow_add,plus,minus,a,b];ring

theorem torus_trace (L:Line):glued 1 L=2*L.1:=by
  simp only [glued,pow_one,euler_identification,value];ring_nf
  simp only [radius_sq];ring

theorem even_odd_sewing (m:ℕ)(L:Line):
    glued (2*m) L=192^m*sphereTrace L ∧ glued (2*m+1) L=192^m*(2*L.1):=by
  induction m with
  | zero=>constructor
          · simp [glued,sphereTrace]
          · simpa only [Nat.mul_zero,zero_add,pow_zero,one_mul] using torus_trace L
  | succ m ih=>
    rw [show 2*(m+1)=2*m+2 by omega,show 2*m+2+1=(2*m+1)+2 by omega,
      genus_recursion,genus_recursion,ih.1,ih.2,pow_succ];constructor <;>ring

#print axioms original_euler_inverts_sphere
#print axioms orthogonal_projectors
#print axioms even_odd_sewing
end AdS4CFT3.Twisted.FaedoSphere.Wilson
