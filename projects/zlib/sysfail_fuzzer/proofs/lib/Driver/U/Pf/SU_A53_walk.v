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

Definition S53U_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x334)).
Definition S53U_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x344)).    
Definition S53U_RET_OFF : Z := (addr! (AddrUS.f_dsl_step + 0x354)).     
Definition S53U_RET_ERR : Z := (addr! (AddrUS.f_dsl_step + 0x368)).     
Definition S53U_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x380)).    
Definition S53U_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).       
Definition S53U_FMT : Z := AddrUS.a_dsl_step_10.                        

 
Lemma sx32_s32U : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v H. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma srl63_signU : forall v, -2^63 <= v < 2^63 -> Z.shiftr (v mod 2^64) 63 = (if v <? 0 then 1 else 0).
Proof.
  intros v R. rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.ltb_spec v 0).
  - rewrite <- (Z.mod_add v 1 (2^64)) by lia. rewrite Z.mod_small by lia.
    replace (v + 1 * 2^64) with (1 * 2^63 + (v + 2^63)) by lia.
    rewrite Z.div_add_l by lia. rewrite (Z.div_small (v + 2^63)) by lia. reflexivity.
  - rewrite Z.mod_small by lia. apply Z.div_small. lia.
Qed.

 
Lemma su53_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S53U_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S53U_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S53U_ENTRY, S53U_RET_HGET in *.
  do 4 zstep. exact K.
Qed.

 
Lemma su53_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S53U_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S53U_RET_OFF) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15
                       x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzoffset) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S53U_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR KS KC. unfold S53U_RET_HGET, S53U_RET_OFF, S53U_EXIT in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. zstep. exact (KS eq_refl).
  - br_t B0. try clear B0. zstep. zstep. exact (KC PNZ).
Qed.

 
Lemma su53_s2 : forall (Q : machine_state -> Prop) (r : word) (SP : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsUS m (SP + 128) [C4 w] -> mem_inv psegsUS m ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S53U_RET_ERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 r x18 (Z_to_bv 64 (SP + 128))
                       x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S53U_RET_OFF) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros CQ MI K. unfold S53U_RET_OFF, S53U_RET_ERR in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su53_s3 : forall (Q : machine_state -> Prop) (r q : word) (SP e : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S53U_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 r x8 (Z_to_bv 64 S53U_FMT) r
                    (Z_to_bv 64 e) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 r q x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S53U_RET_ERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros IE CQ K. unfold S53U_RET_ERR, S53U_RET_NOTE, S53U_FMT in *.
  zstep. rewrite (sx32_s32U e IE).
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su53_s4 : forall (Q : machine_state -> Prop) (v : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= v < 2^63 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if v <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S53U_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 v) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S53U_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros VR K. unfold S53U_EXIT, S53U_RET_NOTE in *.
  zstep. zstep.
  first [ rewrite (srl63_signU v VR)
        | match goal with |- context [Z.shiftr ?t 63] =>
            replace (Z.shiftr t 63) with (if v <? 0 then 1 else 0)
              by (rewrite <- (srl63_signU v VR); f_equal;
                  first [ reflexivity
                        | change 18446744073709551616 with (2^64); reflexivity
                        | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity ])
          end ].
  zstep. exact K.
Qed.
