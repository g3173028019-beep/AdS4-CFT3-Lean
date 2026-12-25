import AdS4CFT3.TwistedABJMRankTwoOneNodeCollision
/-! # The actual rank-two one-variable collision equations
The fixed product ζ=rs obeys τ²ζ^k=1 at either node
collision, hence fixes the other ratio as ζ/r. The
remaining two original row ratios are τ r^k M(r)/M(ζ/r)
for lower collision, and τ r^k M(ζ/r)/M(r) for upper.
Their logarithmic derivatives respectively contain k+t(r)+t(s)
and k−t(r)−t(s). At a physical repeated-root quotient zero
the derivative in this reduced one-ratio equation is exactly
2k/r, not zero. Thus the candidate is a simple reduced
row root with a distinguished slope, rather than a usual
multiple root of the reduced equation. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

def collisionLowerRatioRow(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ r:ℂ):ℂ:=
  τ*(r^k*(matter Y r/matter Y (ζ/r)))
def collisionUpperRatioRow(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ r:ℂ):ℂ:=
  τ*(r^k*(matter Y (ζ/r)/matter Y r))

theorem collision_matter_derivative (Y:Flavors)(r:ℂ)(nr:r≠0)(ny:∀a,Y a≠0)(R:regular Y r):
    HasDerivAt (matter Y) (matter Y r*tangentEdge Y r/r) r:=by
  have D:HasDerivAt (matter Y) (deriv (matter Y) r) r:=(matter_analytic Y r R).hasDerivAt
  apply D.congr_deriv
  unfold tangentEdge logDeriv
  simp only [Pi.div_apply]
  field_simp [nr,torus_matter_nz Y r R ny]

theorem inverse_ratio_matter_derivative (Y:Flavors)(ζ r:ℂ)(nr:r≠0)(nζ:ζ≠0)
    (ny:∀a,Y a≠0)(R:regular Y (ζ/r)):
    HasDerivAt (fun v=>matter Y (ζ/v)) (-(matter Y (ζ/r)*tangentEdge Y (ζ/r))/r) r:=by
  have Z:ζ/r≠0:=div_ne_zero nζ nr
  have S:HasDerivAt (fun v:ℂ=>ζ/v) (-ζ/r^2) r:=by
    simpa using (hasDerivAt_const r ζ).fun_div (hasDerivAt_id r) nr
  have D:=(collision_matter_derivative Y (ζ/r) Z ny R).comp r S
  apply D.congr_deriv
  field_simp [nr,nζ] <;>ring

theorem cs_power_normalized_derivative(k:ℕ)(r:ℂ)(nr:r≠0):
    HasDerivAt (fun v:ℂ=>v^k) (r^k*(k:ℂ)/r) r:=by
  have D:=(hasDerivAt_id r).pow k
  apply D.congr_deriv
  cases k with
  | zero=>simp
  | succ k=>simp only [Nat.add_one_sub_one,pow_succ,Nat.cast_succ,id_eq];field_simp [nr] <;> ring

theorem reduced_lower_ratio_row_derivative(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ r:ℂ)
    (nr:r≠0)(nζ:ζ≠0)(ny:∀a,Y a≠0)(R:regular Y r)(S:regular Y (ζ/r)):
    HasDerivAt (collisionLowerRatioRow k τ Y ζ)
      (collisionLowerRatioRow k τ Y ζ r*((k:ℂ)+tangentEdge Y r+tangentEdge Y (ζ/r))/r) r:=by
  have D:=collision_matter_derivative Y r nr ny R
  have E:=inverse_ratio_matter_derivative Y ζ r nr nζ ny S
  have F:=((cs_power_normalized_derivative k r nr).mul (D.div E (torus_matter_nz Y _ S ny))).const_mul τ
  apply F.congr_deriv
  unfold collisionLowerRatioRow
  simp only [Pi.div_apply]
  field_simp [nr,torus_matter_nz Y _ S ny] <;>ring

theorem reduced_upper_ratio_row_derivative(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ r:ℂ)
    (nr:r≠0)(nζ:ζ≠0)(ny:∀a,Y a≠0)(R:regular Y r)(S:regular Y (ζ/r)):
    HasDerivAt (collisionUpperRatioRow k τ Y ζ)
      (collisionUpperRatioRow k τ Y ζ r*((k:ℂ)-tangentEdge Y r-tangentEdge Y (ζ/r))/r) r:=by
  have D:=collision_matter_derivative Y r nr ny R
  have E:=inverse_ratio_matter_derivative Y ζ r nr nζ ny S
  have F:=((cs_power_normalized_derivative k r nr).mul (E.div D (torus_matter_nz Y _ R ny))).const_mul τ
  apply F.congr_deriv
  unfold collisionUpperRatioRow
  simp only [Pi.div_apply]
  field_simp [nr,torus_matter_nz Y _ R ny] <;>ring

theorem actual_lower_collision_reduced_row_simple
    {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint 2)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)(C:lowerTuple z 0=lowerTuple z 1):
    let r:=upperTuple z 0/lowerTuple z 0
    let s:=upperTuple z 1/lowerTuple z 0
    let ζ:=r*s
    collisionLowerRatioRow k τ Y ζ r=1∧
      HasDerivAt (collisionLowerRatioRow k τ Y ζ) (2*(k:ℂ)/r) r∧
      2*(k:ℂ)/r≠0:=by
  let r:=upperTuple z 0/lowerTuple z 0
  let s:=upperTuple z 1/lowerTuple z 0
  let ζ:=r*s
  have nr:r≠0:=div_ne_zero (R.2.1 0) (R.1 0)
  have ns:s≠0:=div_ne_zero (R.2.1 1) (R.1 0)
  have E:ζ/r=s:=by unfold ζ;field_simp [nr]
  obtain ⟨_,L,U,T,P⟩:=rank_two_lower_repeated_ratio_equations hk ny B z R Q C
  have L':τ*r^k*matter Y r=matter Y s:=L
  have T':tangentEdge Y r+tangentEdge Y s=(k:ℂ):=T
  have W:collisionLowerRatioRow k τ Y ζ r=1:=by
    unfold collisionLowerRatioRow
    rw [E,←mul_div_assoc,←mul_div_assoc,←mul_assoc,L']
    exact div_self (torus_matter_nz Y s (R.2.2 0 1) ny)
  have D:=reduced_lower_ratio_row_derivative k τ Y ζ r nr (mul_ne_zero nr ns) ny (R.2.2 0 0)
    (E.symm ▸ R.2.2 0 1)
  rw [W,one_mul,E] at D
  have K:(k:ℂ)+tangentEdge Y r+tangentEdge Y s=2*(k:ℂ):=by linear_combination T'
  rw [K] at D
  exact ⟨W,D,div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hk.ne')) nr⟩

theorem actual_upper_collision_reduced_row_simple
    {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint 2)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)(C:upperTuple z 0=upperTuple z 1):
    let r:=upperTuple z 0/lowerTuple z 0
    let s:=upperTuple z 0/lowerTuple z 1
    let ζ:=r*s
    collisionUpperRatioRow k τ Y ζ r=1∧
      HasDerivAt (collisionUpperRatioRow k τ Y ζ) (2*(k:ℂ)/r) r∧
      2*(k:ℂ)/r≠0:=by
  let r:=upperTuple z 0/lowerTuple z 0
  let s:=upperTuple z 0/lowerTuple z 1
  let ζ:=r*s
  have nr:r≠0:=div_ne_zero (R.2.1 0) (R.1 0)
  have ns:s≠0:=div_ne_zero (R.2.1 0) (R.1 1)
  have E:ζ/r=s:=by unfold ζ;field_simp [nr]
  obtain ⟨_,L,U,T,P⟩:=rank_two_upper_repeated_ratio_equations hk ny B z R Q C
  have L':τ*r^k*matter Y s=matter Y r:=L
  have T':tangentEdge Y r+tangentEdge Y s=-(k:ℂ):=T
  have W:collisionUpperRatioRow k τ Y ζ r=1:=by
    unfold collisionUpperRatioRow
    rw [E,←mul_div_assoc,←mul_div_assoc,←mul_assoc,L']
    exact div_self (torus_matter_nz Y r (R.2.2 0 0) ny)
  have D:=reduced_upper_ratio_row_derivative k τ Y ζ r nr (mul_ne_zero nr ns) ny (R.2.2 0 0)
    (E.symm ▸ R.2.2 1 0)
  rw [W,one_mul,E] at D
  have K:(k:ℂ)-tangentEdge Y r-tangentEdge Y s=2*(k:ℂ):=by linear_combination -T'
  rw [K] at D
  exact ⟨W,D,div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hk.ne')) nr⟩

#print axioms actual_lower_collision_reduced_row_simple
#print axioms actual_upper_collision_reduced_row_simple
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
