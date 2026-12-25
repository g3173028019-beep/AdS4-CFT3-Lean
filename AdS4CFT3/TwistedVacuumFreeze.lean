import AdS4CFT3.TwistedVacuumControl
/-! # Quantitative lattice freezing of a clamped linear angular comparison
The estimate sums all rows, including both physical edges. It applies
simultaneously to the Bethe force and the pair potential, with genuine
same-particle diagonals and a moving phase a_i+a_j inside every pair. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
def gridError (N:ℕ)(M V h:ℝ):ℝ:=3*h*M*N+2*M*(1+1/h)+2*M*V*h^2*(N+4*(N:ℝ)/h)
private theorem t_decay (x:ℝ):Real.exp (-x)*x≤2*Real.exp (-x/2):=by
  have v:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x/2)) (Real.exp_pos (-x)).le
  rw [←Real.exp_add,show -x+x/2= -x/2 by ring] at v;nlinarith [Real.exp_pos (-x)]
theorem grid_freezing {N:ℕ}{F:ℝ→ℝ→ℝ}{mass:ℝ→ℝ}{R M V h:ℝ}(K:KernelControl F mass R M)(vp:0≤V)(hp:0<h)(a:Fin N→ℝ)
    (inside:∀i,|a i|≤R/2)(drift:∀i j,|a j-a i|≤V*h*gridGap h i j):
    (∑i:Fin N,|h*(∑j:Fin N,F (gridGap h i j) (a i+a j))-2*mass (2*a i)|)≤gridError N M V h:=by
  have d0(i j:Fin N):0≤gridGap h i j:=mul_nonneg (abs_nonneg _) hp.le
  have a2(i):|2*a i|≤R:=by rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)];linarith [inside i]
  have ab(i j):|a i+a j|≤R:=by linarith [abs_add_le (a i) (a j),inside i,inside j]
  let ff:=fun i s=>F s (2*a i)
  choose g gd gb using fun i=>K.radial (a2 i)
  have frozen:=grid_total_error (f:=ff) K.nonneg hp gd (fun i s=>K.value (a2 i) s) gb
  have m(i): (∫s:ℝ in Set.Ioi 0,ff i s)=mass (2*a i):=K.integral (a2 i)
  simp_rw [m] at frozen
  have edge(i j:Fin N):|F (gridGap h i j) (a i+a j)-ff i (gridGap h i j)|≤(2*M*V*h)*Real.exp (-(gridGap h i j)/2):=by
    let d:=gridGap h i j;have z:=K.angular (ab i j) (a2 i) d;rw [show a i+a j-2*a i=a j-a i by ring] at z
    have l:=mul_le_mul_of_nonneg_left (drift i j) (mul_nonneg K.nonneg (Real.exp_pos (-d)).le)
    have e:=mul_le_mul_of_nonneg_left (t_decay d) (mul_nonneg (mul_nonneg K.nonneg vp) hp.le)
    change |F d (a i+a j)-F d (2*a i)|≤_
    change M*Real.exp (-d)*|a j-a i|≤M*Real.exp (-d)*(V*h*d) at l
    nlinarith [z,l,e]
  have grow(i):|h*(∑j,F (gridGap h i j) (a i+a j))-2*mass (2*a i)|≤
      |h*(∑j,ff i (gridGap h i j))-2*mass (2*a i)|+(2*M*V*h^2)*(∑j,Real.exp (-(gridGap h i j)/2)):=by
    let X:=fun j=>F (gridGap h i j) (a i+a j);let Y:=fun j=>ff i (gridGap h i j)
    have p:=sum_le_sum (s:=univ) (fun j _=>edge i j);rw [←mul_sum] at p
    have q:=abs_sum_le_sum_abs (fun j=>X j-Y j) univ;rw [sum_sub_distrib] at q
    have H:=mul_le_mul_of_nonneg_left (q.trans p) hp.le
    have eq:h*(∑j,X j)-2*mass (2*a i)=(h*(∑j,Y j)-2*mass (2*a i))+h*((∑j,X j)-(∑j,Y j)):=by ring
    change |h*(∑j,X j)-2*mass (2*a i)|≤_;rw [eq]
    apply (abs_add_le ..).trans;rw [abs_mul,abs_of_pos hp]
    change _≤|h*(∑j,Y j)-2*mass (2*a i)|+_;linarith
  have sums:=sum_le_sum (s:=univ) (fun i _=>grow i)
  simp only [sum_add_distrib,←mul_sum] at sums
  have E:=exp_grid_bound N (show 0<h/2 by positivity)
  have eq(i j:Fin N): -(gridGap h i j)/2= -(|(j:ℝ)-(i:ℝ)| * (h/2)):=by unfold gridGap;ring
  simp_rw [eq] at sums
  have u:=mul_le_mul_of_nonneg_left E (show 0≤2*M*V*h^2 by positivity [K.nonneg])
  unfold gridError;rw [show 2*(N:ℝ)/(h/2)=4*N/h by ring] at u;linarith
#print axioms grid_freezing
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

