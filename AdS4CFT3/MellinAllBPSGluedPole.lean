import AdS4CFT3.MellinAllBPSCanonicalCubic
import AdS4CFT3.MellinAllBPSPairedResidue
/-!
# Absolute conversion from CFT BPS cubic products to Mellin exchange residues

Take two independently canonically normalized O_a O_a O_{2h} and
O_b O_b O_{2h} couplings, then glue their spherical harmonics with
the physical (h!)²/(2h)! contraction. Comparing with the *original*
tree-level Mellin pole fixes the remaining conversion at any strictly
subextremal level. The M2 charge cancels from this conversion. Its
alternating sign is in the energy/polarization normalization, not
a negative squared coupling or a freedom to flip a single OPE product.
-/
namespace AdS4CFT3.MellinAllBPSGluedPole
open Real
open MellinAllBPSExchangeResidue (scale total ends radial)
open MellinAllBPSPairedResidue (common)
open MellinAllBPSCanonicalCubic (form unit three glued)
noncomputable section

def external (a h:ℕ):ℝ:=(2:ℝ)^(-(a:ℝ))*form a h
def face (a h:ℕ):ℝ:=Gamma (((a:ℝ)-h)/2)
def norm (N:ℝ):ℝ:=sqrt π*(2:ℝ)^(-(11/2:ℝ))/N^(3/2:ℝ)
def rawUnit (N:ℝ) (h:ℕ):ℝ:=
  norm N*(1+2*(h:ℝ))*(-1:ℝ)^h/Gamma ((h:ℝ)+3/2)

/-- Only the universal Mellin/Fourier convention and the known radial
leg factors remain after the independently normalized cubic couplings
are removed. The two external charged Gamma gates are not set to one. -/
def primaryTransfer (h:ℕ):ℝ:=
  (-1:ℝ)^h*(2:ℝ)^(2*(h:ℝ)-5)*Gamma (((h:ℝ)+1)/2)^4/
    (π*sqrt π*(h.factorial:ℝ)^2*Gamma ((h:ℝ)+3/2))

def transfer (a b h:ℕ):ℝ:=primaryTransfer h/(face a h*face b h)

theorem root_factorial (a:ℕ):
    sqrt ((a+1).factorial:ℝ)^2=Gamma ((a:ℝ)+2):=by
  rw [sq_sqrt (by positivity),show (a:ℝ)+2=((a+1:ℕ):ℝ)+1 by push_cast;ring,Gamma_nat_eq_factorial]

theorem scales (N:ℝ) (a b:ℕ):scale N (MellinAllBPSPairedResidue.paired a b)=
    norm N*(2:ℝ)^(-(a:ℝ))*(2:ℝ)^(-(b:ℝ))*Gamma ((a:ℝ)+2)*Gamma ((b:ℝ)+2):=by
  unfold scale total MellinAllBPSPairedResidue.paired norm
  push_cast
  rw [show -((11+((a:ℝ)+a+b+b))/2)= -(11/2:ℝ)+(-(a:ℝ))+(-(b:ℝ)) by ring,
    rpow_add (by norm_num:0<(2:ℝ)),rpow_add (by norm_num:0<(2:ℝ)),←root_factorial,←root_factorial]
  ring

theorem source (N:ℝ) (a b h:ℕ):
    common N a b h 0=rawUnit N h*external a h*external b h/(face a h*face b h):=by
  unfold common
  rw [scales]
  unfold rawUnit external face form radial MellinAllBPSExchangeSupport.gate
    MellinAllBPSExchangeSupport.gap ends MellinAllBPSPairedResidue.paired
  norm_num only [Nat.factorial_zero,Nat.cast_one,Nat.cast_zero,one_mul,sub_zero,add_zero]
  push_cast
  have A (x:ℝ):(x+x-2*(h:ℝ)+2)/4=(x-h+1)/2:=by ring
  have B (x:ℝ):(x+x+2*(h:ℝ)+4)/4=(x+h)/2+1:=by ring
  have C (x:ℝ):(x+x-2*(h:ℝ))/4=(x-h)/2:=by ring
  rw [A,A,B,B,C,C,show (2*(h:ℝ)+3)/2=h+3/2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul];ring

theorem glued_source (N:ℝ) {a b:ℕ} (ha:0<a) (hb:0<b) (h:ℕ):
    glued N a b h=(h.factorial:ℝ)^2/(2*h).factorial*(unit N h)^2*external a h*external b h:=by
  unfold glued external
  rw [MellinAllBPSCanonicalCubic.paired (by exact_mod_cast ha:0<(a:ℝ)),
    MellinAllBPSCanonicalCubic.paired (by exact_mod_cast hb:0<(b:ℝ))]
  ring

theorem gamma_spin (h:ℕ):Gamma (2*(h:ℝ)+2)=(1+2*(h:ℝ))*((2*h).factorial:ℝ):=by
  rw [show 2*(h:ℝ)+2=((2*h+1:ℕ):ℝ)+1 by push_cast;ring,Gamma_nat_eq_factorial,Nat.factorial_succ]
  push_cast;ring

theorem square_powers {N:ℝ} (hN:0<N) (h:ℕ):
    (N^(3/4:ℝ))^2=N^(3/2:ℝ) ∧
    ((2:ℝ)^(-(h:ℝ)-1/4))^2*(2:ℝ)^(2*(h:ℝ)-5)=(2:ℝ)^(-(11/2:ℝ)):=by
  constructor
  · rw [pow_two,←rpow_add hN];norm_num
  · rw [pow_two,←rpow_add (by norm_num:0<(2:ℝ)),←rpow_add (by norm_num:0<(2:ℝ))]
    congr 1;ring

theorem conversion {N:ℝ} (hN:0<N) (h:ℕ):
    (h.factorial:ℝ)^2/(2*h).factorial*(unit N h)^2*primaryTransfer h=rawUnit N h:=by
  have F:(h.factorial:ℝ)≠0:=by exact_mod_cast h.factorial_ne_zero
  have B:((2*h).factorial:ℝ)≠0:=by exact_mod_cast (2*h).factorial_ne_zero
  have D:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
  have G:Gamma (((h:ℝ)+1)/2)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  have E:Gamma ((h:ℝ)+3/2)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  have M:N^(3/4:ℝ)≠0:=(rpow_pos_of_pos hN _).ne'
  have R:sqrt (Gamma (2*(h:ℝ)+2))^2=Gamma (2*(h:ℝ)+2):=sq_sqrt (Gamma_pos_of_pos (by positivity)).le
  calc _=(π/sqrt π)*(((2:ℝ)^(-(h:ℝ)-1/4))^2*(2:ℝ)^(2*(h:ℝ)-5))*
       (sqrt (Gamma (2*(h:ℝ)+2))^2/((2*h).factorial:ℝ))*
       ((-1:ℝ)^h/((N^(3/4:ℝ))^2*Gamma ((h:ℝ)+3/2))):=by
         unfold unit primaryTransfer
         field_simp [F,B,D,G,E,M,pi_ne_zero] <;> ring
       _=rawUnit N h:=by
         rw [(square_powers hN h).1,(square_powers hN h).2,R,gamma_spin,mul_div_cancel_right₀ _ B]
         have Z:π/sqrt π=sqrt π:=by apply (div_eq_iff D).mpr;simpa [sq] using (sq_sqrt pi_pos.le).symm
         rw [Z];unfold rawUnit norm;ring

/-- Actual common coefficient of *every polarization* of the true
source at the first exchange pole, in absolute units. -/
theorem absolute {N:ℝ} (hN:0<N) {a b h:ℕ} (ha:h<a) (hb:h<b):
    common N a b h 0=glued N a b h*transfer a b h:=by
  rw [source,glued_source N (by omega) (by omega)]
  unfold transfer
  rw [←conversion hN h];ring

/-- At the first two exchanged multiplets the even/odd sign and
the π factors differ, even before the charged ends are evaluated. -/
theorem first_levels : primaryTransfer 1= -1/(6*π^2) ∧ primaryTransfer 2=1/240:=by
  have A:Gamma (3/2)=(1/2)*sqrt π:=by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  have B:Gamma (5/2)=(3/4)*sqrt π:=by
    rw [show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),A];ring
  have C:Gamma (7/2)=(15/8)*sqrt π:=by
    rw [show (7/2:ℝ)=5/2+1 by norm_num,Gamma_add_one (by norm_num),B];ring
  have z:=sq_sqrt pi_pos.le
  unfold primaryTransfer
  norm_num [Gamma_one,A,B,C,show (1:ℝ)+3/2=5/2 by ring,show (2:ℝ)+3/2=7/2 by ring]
  rw [←z];constructor <;> field_simp [(sqrt_pos.mpr pi_pos).ne'] <;> ring

#print axioms source
#print axioms absolute
#print axioms first_levels
end
end AdS4CFT3.MellinAllBPSGluedPole
