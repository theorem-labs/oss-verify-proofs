(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S48_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x88c)).
Definition S48_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x89c)).     
Definition S48_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x8a8)).       
Definition S48_RET_U32 : Z := (addr! (AddrUS.f_dsl_step + 0x8b4)).      
Definition S48_RET_CSTR : Z := (addr! (AddrUS.f_dsl_step + 0x8c4)).     
Definition S48_RET_U16 : Z := (addr! (AddrUS.f_dsl_step + 0x8d0)).      
Definition S48_RET_MEMSET : Z := (addr! (AddrUS.f_dsl_step + 0x91c)).   
Definition S48_DISP : Z := (addr! (AddrUS.f_dsl_step + 0x934)).         
Definition S48_RET_GZP1 : Z := (addr! (AddrUS.f_dsl_step + 0x2fc0)).    
Definition S48_RET_GZP2 : Z := (addr! (AddrUS.f_dsl_step + 0x2fe4)).    
Definition S48_RET_GZP3 : Z := (addr! (AddrUS.f_dsl_step + 0x301c)).    
Definition S48_RET_GZERR : Z := (addr! (AddrUS.f_dsl_step + 0x3030)).   
Definition S48_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x3050)).    
Definition S48_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).        
Definition S48_NOTE_FMT : Z := AddrUS.a_dsl_step_92.   

 
Definition S48_FMT (k : Z) : Z :=
  if k =? 0 then AddrUS.a_dsl_step_19        
  else if k =? 1 then AddrUS.a_dsl_step_88   
  else if k =? 2 then AddrUS.a_dsl_step_85   
  else if k =? 3 then AddrUS.a_dsl_step_86   
  else if k =? 4 then AddrUS.a_dsl_step_84   
  else if k =? 5 then AddrUS.a_dsl_step_89   
  else if k =? 6 then AddrUS.a_dsl_step_90   
  else if k =? 7 then AddrUS.a_dsl_step_87   
  else AddrUS.a_dsl_step_91.                 

 
Definition s32 (x : Z) : Z := if x <? 2 ^ 31 then x else x - 2 ^ 32.

 
Lemma lxor63_lo : forall a, 0 <= a < 2^63 -> Z.lxor a 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a A.
  assert (E : Z.land a (Z.ones 63) = a) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  assert (L : Z.land a 9223372036854775808 = 0).
  { rewrite <- E, <- Z.land_assoc. replace (Z.land (Z.ones 63) 9223372036854775808) with 0 by reflexivity.
    apply Z.land_0_r. }
  rewrite (Z.add_nocarry_lxor a 9223372036854775808 L). reflexivity.
Qed.

Lemma lxor63_hi : forall a, 2^63 <= a < 2^64 -> Z.lxor a 9223372036854775808 = a - 9223372036854775808.
Proof.
  intros a A.
  assert (E : a = (a - 9223372036854775808) + 9223372036854775808) by lia.
  rewrite E at 1. rewrite <- (lxor63_lo (a - 9223372036854775808)) by lia.
  rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
Qed.

 
Lemma slti1_int : forall r, -2^31 <= r < 2^31 ->
  Z.b2z (Z.lxor (r mod 18446744073709551616) 9223372036854775808 <? 9223372036854775809) = if r <? 1 then 1 else 0.
Proof.
  intros r R. destruct (Z.ltb_spec r 0) as [N|N].
  - rewrite <- (Z.mod_unique r 18446744073709551616 (-1) (r + 18446744073709551616)) by lia.
    rewrite lxor63_hi by lia.
    replace (r + 18446744073709551616 - 9223372036854775808 <? 9223372036854775809) with true
      by (symmetry; apply Z.ltb_lt; lia).
    replace (r <? 1) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - rewrite Z.mod_small by lia. rewrite lxor63_lo by lia.
    destruct (Z.ltb_spec r 1) as [N1|N1].
    + replace (r + 9223372036854775808 <? 9223372036854775809) with true by (symmetry; apply Z.ltb_lt; lia).
      reflexivity.
    + replace (r + 9223372036854775808 <? 9223372036854775809) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
Qed.

 
Lemma swrap32_s32 : forall x, 0 <= x < 2 ^ 32 -> bv_swrap 32 (x + 0) = s32 x.
Proof.
  intros x X. rewrite Z.add_0_r. unfold s32, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 `div` 2) with 2147483648.
  destruct (Z.ltb_spec x (2 ^ 31)) as [L|L].
  - rewrite Z.mod_small by lia. lia.
  - rewrite <- (Z.mod_unique (x + 2147483648) 4294967296 1 (x + 2147483648 - 4294967296)) by lia. lia.
Qed.

Lemma land255_mod : forall x, 0 <= x -> Z.land x 255 = x mod 256.
Proof. intros x X. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma shr16_div : forall x, 0 <= x -> Z.shiftr x 16 = x / 65536.
Proof. intros x X. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma byte1_of_u32 : forall x, 0 <= x < 2 ^ 32 ->
  Z.shiftr (Z.shiftl x 48 mod 18446744073709551616) 56 = (x / 256) mod 256.
Proof.
  intros x X.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  change 18446744073709551616 with (65536 * 2 ^ 48).
  rewrite Z.mul_mod_distr_r by lia.
  change (2 ^ 56) with (2 ^ 48 * 256). rewrite <- Z.div_div by lia.
  rewrite Z.div_mul by lia.
  Z.div_mod_to_equations. lia.
Qed.

Local Ltac fix_args xv XV :=
  repeat first [ rewrite (swrap32_s32 xv XV)
               | rewrite (land255_mod xv ltac:(lia))
               | rewrite (byte1_of_u32 xv XV)
               | rewrite (shr16_div xv ltac:(lia)) ].

 
Local Ltac steps_to T :=
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv 64 T) _ _ _ _) => fail
          | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
              let c' := eval vm_compute in c in
              lazymatch c' with
              | true => replace c with true by (vm_compute; reflexivity)
              | false => replace c with false by (vm_compute; reflexivity)
              end; cbv iota
          | _ => zstep
          end).

 
Lemma ss48_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S48_ENTRY, S48_RET_HGET in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss48_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14
                    x15 x16 x17 pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S48_RET_HGET, S48_RET_U8 in *.
  do 3 zstep. exact K.
Qed.

 
Lemma ss48_s2 : forall (Q : machine_state -> Prop) (SP : Z) (uw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_U32) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14
                    x15 x16 x17 x18 x19 x20 x21 uw x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u32) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 uw x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S48_RET_U8, S48_RET_U32 in *.
  do 3 zstep. exact K.
Qed.

 
Lemma ss48_s3 : forall (Q : machine_state -> Prop) (SP : Z) (xw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_CSTR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 255) x12 x13 x14
                    x15 x16 x17 x18 x19 xw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_cstr) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 xw x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_U32) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S48_RET_U32, S48_RET_CSTR in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss48_s4 : forall (Q : machine_state -> Prop) (SP : Z) (sw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_U16) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14
                    x15 x16 x17 x18 x19 x20 sw x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u16) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 sw x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_CSTR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S48_RET_CSTR, S48_RET_U16 in *.
  do 3 zstep. exact K.
Qed.



Lemma ss48_s5 : forall (Q : machine_state -> Prop) (SP pv sv wv : Z) (b0 : byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sv < 2^64 -> 0 <= wv < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m AddrUS.d_sc_astr [C1 b0] ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 wv) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 (Z_to_bv 64 sv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S48_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> sv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 wv) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 (Z_to_bv 64 sv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S48_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> sv <> 0 -> bv_unsigned b0 = 65 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 AddrUS.d_sc_astr) (Z_to_bv 64 65)
                       (Z_to_bv 64 65) x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 (if wv <? 40000 then wv else 40000)) x20 (Z_to_bv 64 sv)
                       x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S48_DISP) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> sv <> 0 -> bv_unsigned b0 <> 65 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_MEMSET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 AddrUS.d_sc_astr)
                       (Z_to_bv 64 AddrUS.d_sc_astr) (Z_to_bv 64 65) (Z_to_bv 64 40000) x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 (if wv <? 40000 then wv else 40000)) x20 (Z_to_bv 64 sv)
                       x22 (Z_to_bv 64 40960) x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_memset) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 wv) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 (Z_to_bv 64 sv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_U16) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV SV WV MI CB K0 K1 KC KD.
  unfold S48_RET_U16, S48_EXIT, S48_DISP, S48_RET_MEMSET in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f Br. zstep. exact (K0 eq_refl).
  - br_t_by Br ltac:(Z.div_mod_to_equations; lia).
    zstep.
    destruct (Z.eq_dec sv 0) as [SZ|SNZ].
    + subst sv. br_f Bs. zstep. exact (K1 PNZ eq_refl).
    + br_t_by Bs ltac:(Z.div_mod_to_equations; lia).
      zstep. zstep. zstep. zstep.
      destruct (Z_lt_le_dec wv 40000) as [WL|WL].
      * replace (if wv <? 40000 then wv else 40000) with wv in KC, KD by (symmetry; apply Z.ltb_lt in WL; rewrite WL; reflexivity).
        br_t_by Bm ltac:(Z.div_mod_to_equations; lia).
        zstep. zstep. zstep. zstep. zstep.
        destruct (Z.eq_dec (bv_unsigned b0) 65) as [BE|BN].
        -- rewrite BE. br_t KB. exact (KC PNZ SNZ BE).
        -- br_f_by KB ltac:(pose proof (bv_unsigned_in_range _ b0) as BR; unfold bv_modulus in BR;
                            Z.div_mod_to_equations; lia).
           do 5 zstep. exact (KD PNZ SNZ BN).
      * replace (if wv <? 40000 then wv else 40000) with 40000 in KC, KD
          by (symmetry; replace (wv <? 40000) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
        br_f_by Bm ltac:(Z.div_mod_to_equations; lia).
        zstep.
        zstep. zstep. zstep. zstep. zstep.
        destruct (Z.eq_dec (bv_unsigned b0) 65) as [BE|BN].
        -- rewrite BE. br_t KB. exact (KC PNZ SNZ BE).
        -- br_f_by KB ltac:(pose proof (bv_unsigned_in_range _ b0) as BR; unfold bv_modulus in BR;
                            Z.div_mod_to_equations; lia).
           do 5 zstep. exact (KD PNZ SNZ BN).
Qed.



Lemma ss48_s6 : forall (Q : machine_state -> Prop) (SP : Z) (w : byte) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (AddrUS.d_sc_astr + 40000) [C1 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (AddrUS.d_sc_astr + 40000) [C1 (Z_to_bv 8 0)] ->
     munch [(AddrUS.d_sc_astr + 40000, AddrUS.d_sc_astr + 40001)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (AddrUS.d_sc_astr + 40960))
                       (Z_to_bv 64 (-40000)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 40960)
                       x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S48_DISP) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 AddrUS.d_sc_astr) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 40960) x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_MEMSET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold S48_RET_MEMSET, S48_DISP in *.
  replace (AddrUS.d_sc_astr + 40000) with (addr! (AddrUS.d_sc_astr + 40000)) in CW by reflexivity.
  pose proof (munch_refl [(addr! (AddrUS.d_sc_astr + 40000), addr! (AddrUS.d_sc_astr + 40001))] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep.
  br_t KT.
  zstep. zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.



Lemma ss48_s7 : forall (Q : machine_state -> Prop) (SP u xv : Z) (pv sv wv : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= u < 256 -> 0 <= xv < 2 ^ 32 -> mem_inv psegsUS m ->
  (u mod 9 = 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_GZP1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) pv
                       (Z_to_bv 64 (S48_FMT 0)) (Z_to_bv 64 (s32 xv)) x13 x14 x15 x16 x17
                       pv wv (Z_to_bv 64 xv) sv (Z_to_bv 64 u) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzprintf) fc None m (seg_rom psegsUS))) ->
  (u mod 9 = 1 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_GZP1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) pv
                       (Z_to_bv 64 (S48_FMT 1)) (Z_to_bv 64 (s32 xv)) x13 x14 x15 x16 x17
                       pv wv (Z_to_bv 64 xv) sv (Z_to_bv 64 u) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzprintf) fc None m (seg_rom psegsUS))) ->
  (u mod 9 = 2 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_GZP1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) pv
                       (Z_to_bv 64 (S48_FMT 2)) (Z_to_bv 64 (s32 xv)) x13 x14 x15 x16 x17
                       pv wv (Z_to_bv 64 xv) sv (Z_to_bv 64 u) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzprintf) fc None m (seg_rom psegsUS))) ->
  (u mod 9 = 3 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_GZP1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 3) pv
                       (Z_to_bv 64 (S48_FMT 3)) sv x13 x14 x15 x16 x17
                       pv wv (Z_to_bv 64 xv) sv (Z_to_bv 64 u) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzprintf) fc None m (seg_rom psegsUS))) ->
  (u mod 9 = 4 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_GZP1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 4) pv
                       (Z_to_bv 64 (S48_FMT 4)) (Z_to_bv 64 (xv mod 256)) x13 x14 x15 x16 x17
                       pv wv (Z_to_bv 64 xv) sv (Z_to_bv 64 u) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzprintf) fc None m (seg_rom psegsUS))) ->
  (u mod 9 = 5 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_GZP2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 5) pv
                       (Z_to_bv 64 (S48_FMT 5)) (Z_to_bv 64 (s32 xv)) (Z_to_bv 64 ((xv / 256) mod 256))
                       (Z_to_bv 64 (xv / 65536)) x15 x16 x17
                       pv wv (Z_to_bv 64 xv) sv (Z_to_bv 64 u) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzprintf) fc None m (seg_rom psegsUS))) ->
  (u mod 9 = 6 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_GZP3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 6) pv
                       (Z_to_bv 64 (S48_FMT 6)) wv (Z_to_bv 64 AddrUS.d_sc_astr) x14 x15 x16 x17
                       pv wv (Z_to_bv 64 xv) sv (Z_to_bv 64 u) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzprintf) fc None m (seg_rom psegsUS))) ->
  (u mod 9 = 7 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_GZP3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 7) pv
                       (Z_to_bv 64 (S48_FMT 7)) sv sv x14 x15 x16 x17
                       pv wv (Z_to_bv 64 xv) sv (Z_to_bv 64 u) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzprintf) fc None m (seg_rom psegsUS))) ->
  (u mod 9 = 8 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_GZP3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 8) pv
                       (Z_to_bv 64 (S48_FMT 8)) (Z_to_bv 64 (s32 xv)) (Z_to_bv 64 (s32 xv)) x14 x15 x16 x17
                       pv wv (Z_to_bv 64 xv) sv (Z_to_bv 64 u) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzprintf) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    pv wv (Z_to_bv 64 xv) sv (Z_to_bv 64 u) x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_DISP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros U XV MI K0 K1 K2 K3 K4 K5 K6 K7 K8.
  unfold S48_DISP in *.
  do 8 zstep.
   
  lazymatch goal with
  | |- context [Z.land (?Y mod 18446744073709551616) 255] =>
    let X := constr:(Z.land (Y mod 18446744073709551616) 255) in
    let g := eval pattern u in X in
    lazymatch g with
    | ?f u =>
      let HX := fresh "HX" in
      assert (HX : forallb (fun x => Z.eqb (f (Z.of_nat x)) (Z.of_nat x mod 9)) (seq 0 256) = true)
        by (vm_compute; reflexivity);
      rewrite forallb_forall in HX;
      specialize (HX (Z.to_nat u) ltac:(apply in_seq; lia));
      rewrite Z2Nat.id in HX by lia;
      apply Z.eqb_eq in HX; cbv beta in HX;
      rewrite HX; clear HX
    end
  end.
  pose proof (Z.mod_pos_bound u 9 ltac:(lia)) as MB.
  assert (CK : u mod 9 = 0 \/ u mod 9 = 1 \/ u mod 9 = 2 \/ u mod 9 = 3 \/ u mod 9 = 4 \/ u mod 9 = 5 \/
               u mod 9 = 6 \/ u mod 9 = 7 \/ u mod 9 = 8) by lia.
  destruct CK as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]; rewrite E.
  - steps_to constr:(AddrUS.f_gzprintf). fix_args xv XV. exact (K0 E).
  - steps_to constr:(AddrUS.f_gzprintf). fix_args xv XV. exact (K1 E).
  - steps_to constr:(AddrUS.f_gzprintf). fix_args xv XV. exact (K2 E).
  - steps_to constr:(AddrUS.f_gzprintf). fix_args xv XV. exact (K3 E).
  - steps_to constr:(AddrUS.f_gzprintf). fix_args xv XV. exact (K4 E).
  - steps_to constr:(AddrUS.f_gzprintf). fix_args xv XV. exact (K5 E).
  - steps_to constr:(AddrUS.f_gzprintf). fix_args xv XV. exact (K6 E).
  - steps_to constr:(AddrUS.f_gzprintf). fix_args xv XV. exact (K7 E).
  - steps_to constr:(AddrUS.f_gzprintf). fix_args xv XV. exact (K8 E).
Qed.

 
Lemma ss48_s8a : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_GZP3) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_GZP1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S48_RET_GZP1, S48_RET_GZP3 in *.
  zstep. exact K.
Qed.

Lemma ss48_s8b : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_GZP3) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_GZP2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S48_RET_GZP2, S48_RET_GZP3 in *.
  zstep. exact K.
Qed.



Lemma ss48_s8 : forall (Q : machine_state -> Prop) (SP : Z) (rc pv w : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv (Z_to_bv 64 (SP + 128))
                       x12 x13 x14 x15 x16 x17 pv x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                    pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_GZP3) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold S48_RET_GZP3, S48_RET_GZERR in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 5 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.



Lemma ss48_s9 : forall (Q : machine_state -> Prop) (SP e : Z) (kw ww rc : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S48_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 kw x8 (Z_to_bv 64 S48_NOTE_FMT) kw
                    ww rc (Z_to_bv 64 e) x16 x17 x18 ww rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 kw x10 x11 x12 x13 x14 x15 x16 x17
                    x18 ww rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_GZERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros ER MI CE K. unfold S48_RET_GZERR, S48_RET_NOTE, S48_NOTE_FMT in *.
  zstep. rewrite (sx32_small e ER).
  do 7 zstep. exact K.
Qed.

 
Lemma ss48_s10 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz <? 1 then 1 else 0)) x10 x11 x12 x13 x14
                    x15 x16 x17 x18 x19 (Z_to_bv 64 rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S48_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold S48_RET_NOTE, S48_EXIT in *.
  do 2 zstep.
  rewrite (slti1_int rcz RC).
  exact K.
Qed.
