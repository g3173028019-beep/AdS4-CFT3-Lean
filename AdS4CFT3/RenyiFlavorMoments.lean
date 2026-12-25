import AdS4CFT3.RenyiFlavorDensity
/-! # Exact normalization and virial energy from the actual unequal-flavor saddle
The two hats contribute with different signs to the phase-weighted moment;
the answer is not copied from an equal-charge saddle or a spherical formula. -/
noncomputable section
namespace AdS4CFT3.Renyi.FlavorMatrix
open Real Set MeasureTheory Filter
variable (p:Trial)
def product:=p.a*p.b*p.c*p.d
def mass:=1/(2*product p)
def cost(x y v:ℝ):=2*x*y*v+y^2*D p v
def J(x:ℝ):=x*(density p x*phase p x)
lemma Ppos:0<product p:=mul_pos (mul_pos (mul_pos (p.pb.trans p.ab) p.pb) (p.pd.trans p.cd)) p.pd
lemma mass_pos:0<mass p:=by unfold mass;exact one_div_pos.mpr (mul_pos (by norm_num) (Ppos p))
lemma vsum:(n p-l p)*H₁ p=1/(p.a*p.b*p.c*(p.b+p.d)) ∧
    (r p-m p)*H₂ p=1/(p.a*p.c*p.d*(p.b+p.d)):=by
  have a:=p.pb.trans p.ab;have b:=p.pb;have c:=p.pd.trans p.cd;have d:=p.pd
  constructor <;> simp only [l,m,n,r,H₁,H₂] <;> field_simp [a.ne',b.ne',c.ne',d.ne',(add_pos b c).ne',(add_pos a d).ne',(add_pos b d).ne'] <;> ring
lemma int_density:Integrable (density p):=by
  apply (((hat_int (l p) (m p) (n p)).const_mul (H₁ p)).add ((hat_int (m p) (n p) (r p)).const_mul (H₂ p))).congr
  exact Eventually.of_forall (fun x=>(vertices p x).1.symm)
theorem normalization:(∫x,density p x)=mass p:=by
  obtain ⟨o₁,o₂,o₃⟩:=ordered p
  rw [show density p=(fun x=>H₁ p*basis₁ p x+H₂ p*basis₂ p x) from funext (fun x=>(vertices p x).1)]
  simp only [basis₁,basis₂]
  rw [integral_add ((hat_int ..).const_mul _) ((hat_int ..).const_mul _),integral_const_mul,integral_const_mul,hat_mass o₁ o₂,hat_mass o₂ o₃]
  calc _=((n p-l p)*H₁ p+(r p-m p)*H₂ p)/2:=by ring
       _=_:=by rw [(vsum p).1,(vsum p).2];unfold mass product
               have a:=p.pb.trans p.ab;have b:=p.pb;have c:=p.pd.trans p.cd;have d:=p.pd
               field_simp [a.ne',b.ne',c.ne',d.ne',(add_pos b d).ne'] <;> ring
lemma J_eq:J p=(fun x=>(-p.b*H₁ p)*(x*basis₁ p x)+(p.d*H₂ p)*(x*basis₂ p x)):=by
  funext x;rw [J,(vertices p x).2];ring
lemma int_J:Integrable (J p):=by
  rw [J_eq];exact ((hat_moment_int ..).const_mul _).add ((hat_moment_int ..).const_mul _)
theorem weighted_moment:(∫x,J p x)=mass p/3:=by
  obtain ⟨o₁,o₂,o₃⟩:=ordered p
  rw [J_eq];simp only [basis₁,basis₂]
  rw [integral_add ((hat_moment_int ..).const_mul _) ((hat_moment_int ..).const_mul _),integral_const_mul,integral_const_mul,hat_moment o₁ o₂,hat_moment o₂ o₃]
  calc _=(-p.b*((n p-l p)*H₁ p)*(l p+m p+n p)+p.d*((r p-m p)*H₂ p)*(m p+n p+r p))/6:=by ring
       _=_:=by rw [(vsum p).1,(vsum p).2];unfold mass product l m n r
               have a:=p.pb.trans p.ab;have b:=p.pb;have c:=p.pd.trans p.cd;have d:=p.pd
               field_simp [a.ne',b.ne',c.ne',d.ne',(add_pos b d).ne'] <;> ring
lemma on_shell(x:ℝ):cost p x (density p x) (phase p x)=density p x+J p x:=by
  have hc:=(global_cert p x).complementary;unfold cost J;linear_combination hc
theorem saddle_value:(∫x,cost p x (density p x) (phase p x))=4*mass p/3:=by
  simp_rw [on_shell];rw [integral_add (int_density p) (int_J p),normalization,weighted_moment];ring
lemma int_cost:Integrable (fun x=>cost p x (density p x) (phase p x)):=by
  simp_rw [on_shell];exact (int_density p).add (int_J p)
theorem global {y v:ℝ→ℝ}(hy:∀x,0≤y x)(hv:∀x,v x∈Icc (-p.b) p.d)(hi:Integrable y)(hm:(∫x,y x)=mass p)
    (iv:Integrable (fun x=>cost p x (density p x) (v x)))(iy:Integrable (fun x=>cost p x (y x) (phase p x))):
    (∫x,cost p x (density p x) (v x))≤4*mass p/3 ∧ 4*mass p/3≤∫x,cost p x (y x) (phase p x):=by
  have H(x:ℝ):=pointwise_minmax p x (y x) (v x) (hy x) (hv x)
  have L:=integral_mono iv (int_cost p) (fun x=>by have h:=(H x).1;unfold cost obj at *;linarith only [h])
  have R:=integral_mono ((int_cost p).sub ((int_density p).const_mul 2)) (iy.sub (hi.const_mul 2)) (fun x=>(H x).2)
  change (∫x,cost p x (density p x) (phase p x)-2*density p x)≤∫x,cost p x (y x) (phase p x)-2*y x at R
  rw [integral_sub (int_cost p) ((int_density p).const_mul 2),integral_sub iy (hi.const_mul 2),integral_const_mul,integral_const_mul,hm,normalization,saddle_value] at R
  rw [saddle_value] at L;exact ⟨L,by linarith only [R]⟩
end AdS4CFT3.Renyi.FlavorMatrix
