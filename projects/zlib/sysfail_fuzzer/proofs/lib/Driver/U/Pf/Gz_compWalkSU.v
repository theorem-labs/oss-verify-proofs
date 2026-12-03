(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition CP_44 : Z := (addr! (AddrUS.f_gz_comp + 0x44)).
Definition CP_50 : Z := (addr! (AddrUS.f_gz_comp + 0x50)).     
Definition CP_58 : Z := (addr! (AddrUS.f_gz_comp + 0x58)).
Definition CP_70 : Z := (addr! (AddrUS.f_gz_comp + 0x70)).     
Definition CP_8c : Z := (addr! (AddrUS.f_gz_comp + 0x8c)).     
Definition CP_ec : Z := (addr! (AddrUS.f_gz_comp + 0xec)).     
Definition CP_25c : Z := (addr! (AddrUS.f_gz_comp + 0x25c)).   
Definition CP_2d4 : Z := (addr! (AddrUS.f_gz_comp + 0x2d4)).   

 
Lemma land7_aligned_c : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof.
  intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8.
Qed.
Lemma land3_aligned_c : forall e, 0 <= e -> e mod 4 = 0 -> Z.land e 3 = 0.
Proof.
  intros e H0 H4. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact H4.
Qed.

Section CpHead.

   
  Lemma cp_pro : forall (Q : machine_state -> Prop) (SP lo p size : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 96 ->
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= size < 2^31 -> (p + 248 <= lo \/ SP <= p) ->
    rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -96, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -96) ->
       rw_cells psegsUS m' (SP + -96)
         [CB 8 j; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz p) x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x11 x19 x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_44) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO P0 PB P8 SR SEP CS K. unfold CP_44 in *.
    pose proof (munch_refl [(SP + -96, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 96%nat ST.
    do 13 zstep.
    zstep. rewrite (land7_aligned_c p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. rewrite (sx32_small size SR).
    eapply K; eassumption.
  Qed.

   
  Lemma cp_sz0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz CP_50) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_init) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_44) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_44, CP_50 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

  Lemma cp_sznz : forall (Q : machine_state -> Prop) (size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= size < 2^31 -> size <> 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_58) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_44) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros SR SN K. unfold CP_44, CP_58 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma cp_iok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 (wz (-1)) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_58) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_50) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold CP_50, CP_58 in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  Lemma cp_ierr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 (wz (-1)) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_2d4) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_50) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_50, CP_2d4 in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  

  Lemma cp_d0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 64) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_ec) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_58) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CD K. unfold CP_58, CP_ec in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. try rewrite (Z.mod_small (p + 136)) by lia.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_dav0 : forall (Q : machine_state -> Prop) (p direct : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= direct < 2^31 -> direct <> 0 ->
    rw_cells psegsUS m (p + 64) [C4 (wz direct)] -> rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_25c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_58) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB DR DN CD CA K. unfold CP_58, CP_25c in *.
    zstep. rewrite (sx32_small direct DR).
    zstep. try rewrite (Z.mod_small (p + 136)) by lia.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_dav1 : forall (Q : machine_state -> Prop) (p direct avail : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= direct < 2^31 -> direct <> 0 -> -2^31 <= avail < 2^31 -> avail <> 0 ->
    rw_cells psegsUS m (p + 64) [C4 (wz direct)] -> rw_cells psegsUS m (p + 144) [C4 (wz avail)] ->
    evt psegsUS Q (MS (mkR (wz CP_70) x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz avail) x11 x12 x13 x14 x15 x16 x17 x18 x19
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f___errno_location) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_58) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB DR DN AR AN CD CA K. unfold CP_58, CP_70 in *.
    zstep. rewrite (sx32_small direct DR).
    zstep. try rewrite (Z.mod_small (p + 136)) by lia.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small avail AR).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.

  

  Lemma cp_eloc : forall (Q : machine_state -> Prop) (p e nexti : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < e < 2^64 -> e mod 4 = 0 ->
    rw_cells psegsUS m (p + 136) [C8 (wz nexti)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz 0) (wz nexti) x12 x13 x14 x15 x16 x17 (wz e)
                          (wz (2^31 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_8c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz e) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_70) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER E4 CN K. unfold CP_70, CP_8c in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. rewrite (land3_aligned_c e ltac:(lia) E4).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    change 2147483647 with (2^31 - 1).
    exact K.
  Qed.

   
  Lemma cp_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz 0) x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_2d4) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_25c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_25c, CP_2d4 in *.
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma cp_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte)
      (r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -96) -> lo <= SP + -96 ->
    rw_cells psegsUS m (SP + -96) [CB 8 j; C8 r25; C8 r24; C8 r23; C8 r22; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x19 x11 x12 x13 x14 x15 x16 x17 r18 r19 r20 r21 r22 r23 r24 r25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_2d4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold CP_2d4 in *.
    do 14 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End CpHead.



Definition CP_ac : Z := (addr! (AddrUS.f_gz_comp + 0xac)).     
Definition CP_e4 : Z := (addr! (AddrUS.f_gz_comp + 0xe4)).
Definition CP_264 : Z := (addr! (AddrUS.f_gz_comp + 0x264)).   

 
Lemma sextw_small_c : forall r, -2^31 <= r < 2^31 -> wz (bv_swrap 32 (r mod 18446744073709551616 + 0)) = wz r.
Proof.
  intros r R. f_equal. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Lemma sextw0_c : forall r, -2^31 <= r < 2^31 -> wz (bv_swrap 32 (r + 0)) = wz r.
Proof.
  intros r R. f_equal. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
 
Lemma land_intmax_c : forall r, 0 <= r < 2^31 -> Z.land r (2^31 - 1) = r.
Proof. intros r R. change (2^31 - 1) with (Z.ones 31). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

 
Lemma bv_lts_signed_c : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (wz a) (wz b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !Z_to_bv_signed.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
  change (2 ^ 63) with 9223372036854775808 in Ha, Hb.
  rewrite (Z.mod_small (a + 9223372036854775808)) by lia. rewrite (Z.mod_small (b + 9223372036854775808)) by lia.
  f_equal; lia.
Qed.

Section CpDirect.

   
  Lemma cp_wl : forall (Q : machine_state -> Prop) (p e avail fd nexti : Z) (w0 w76 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < e -> e + 4 <= 2^64 -> (e + 4 <= p \/ p + 248 <= e) ->
    0 <= avail < 2^31 -> -2^31 <= fd < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m e [C4 w0] -> rw_cells psegsUS m (p + 76) [C4 w76] ->
    rw_cells psegsUS m (p + 144) [C4 (wz avail)] -> rw_cells psegsUS m (p + 28) [C4 (wz fd)] ->
    (forall (m' : word -> option byte),
       munch [(e, e + 4); (p + 76, p + 80)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' e [C4 (wz 0)] -> rw_cells psegsUS m' (p + 76) [C4 (wz 0)] ->
       rw_cells psegsUS m' (p + 144) [C4 (wz avail)] ->
       evt psegsUS Q (MS (mkR (wz CP_ac) x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz fd) (wz nexti) (wz (Z.min avail (2^30)))
                             x13 x14 x15 x16 x17 (wz e) (wz (2^31 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_tramp_sys_write) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) x10 (wz nexti) x12 x13 x14 x15 x16 x17 (wz e)
                          (wz (2^31 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_8c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB E0 EB SEP AR FR MI CE CG CA CF K. unfold CP_8c, CP_ac in *.
    pose proof (munch_refl [(e, e + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. rewrite (sx32_small avail ltac:(lia)).
    zstep. zstep.
    destruct (Z.lt_ge_cases avail (2^30)) as [LT|GE].
    - replace (Z.min avail (2^30)) with avail in K by lia.
      zstep. first [br_t G; try clear G | if_true].
      zstep. rewrite (sx32_small fd FR).
      zstep.
      eapply K; eassumption.
    - replace (Z.min avail (2^30)) with (2^30) in K by lia.
      zstep. first [br_f G; try clear G | if_false].
      zstep. zstep. rewrite (sx32_small fd FR).
      zstep.
      change 1073741824 with (2^30).
      eapply K; eassumption.
  Qed.

   
  Lemma cp_wneg : forall (Q : machine_state -> Prop) (got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= got < 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz got) x11 (wz got) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_264) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz got) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_ac) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros GR K. unfold CP_ac, CP_264 in *.
    zstep. rewrite (sextw_small_c got ltac:(lia)).
    zstep. change z64 with (wz 0). rewrite (bv_lts_signed_c got 0 ltac:(lia) ltac:(lia)).
    replace (got <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
    exact K.
  Qed.

   
  Lemma cp_wupd : forall (Q : machine_state -> Prop) (p got avail nexti : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= got <= avail -> avail < 2^31 -> 0 < nexti -> nexti + got < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 144) [C4 (wz avail)] -> rw_cells psegsUS m (p + 136) [C8 (wz nexti)] ->
    (forall (m' : word -> option byte) (y10 y14 : word),
       munch [(p + 144, p + 148); (p + 136, p + 144)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 144) [C4 (wz (avail - got))] -> rw_cells psegsUS m' (p + 136) [C8 (wz (nexti + got))] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) y10 (wz (nexti + got)) (wz got) (wz avail) y14 x15
                             x16 x17 x18 (wz (2^31 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_e4) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz got) x11 x12 x13 x14 x15 x16 x17 x18
                          (wz (2^31 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_ac) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB GR AR NX NW MI CA CN K. unfold CP_ac, CP_e4 in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. first [rewrite (sextw_small_c got ltac:(lia)) | rewrite (sextw0_c got ltac:(lia))].
    zstep. change z64 with (wz 0). rewrite (bv_lts_signed_c got 0 ltac:(lia) ltac:(lia)).
    replace (got <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    zstep. rewrite (sx32_small avail ltac:(lia)).
    zstep. zstep. zstep. zstep.
    change 2147483647 with (2^31 - 1).
    rewrite (land_intmax_c got ltac:(lia)), (Z.add_comm got nexti).
    rewrite (swrap32_id (avail - got) ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    replace (0 <? nexti) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (nexti + got <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma cp_wmore : forall (Q : machine_state -> Prop) (got avail : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= got < 2^64 -> 0 <= avail < 2^64 -> got <> avail ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz got) (wz avail) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_8c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz got) (wz avail) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_e4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros GR AR NE K. unfold CP_e4, CP_8c in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_wdone : forall (Q : machine_state -> Prop) (got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= got < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz got) (wz got) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_25c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz got) (wz got) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_e4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros GR K. unfold CP_e4, CP_25c in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.
End CpDirect.



Definition CP_108 : Z := (addr! (AddrUS.f_gz_comp + 0x108)).
Definition CP_118 : Z := (addr! (AddrUS.f_gz_comp + 0x118)).   
Definition CP_124 : Z := (addr! (AddrUS.f_gz_comp + 0x124)).
Definition CP_140 : Z := (addr! (AddrUS.f_gz_comp + 0x140)).   
Definition CP_144 : Z := (addr! (AddrUS.f_gz_comp + 0x144)).   
Definition CP_2bc : Z := (addr! (AddrUS.f_gz_comp + 0x2bc)).
Definition CP_2c0 : Z := (addr! (AddrUS.f_gz_comp + 0x2c0)).   
Definition CP_30c : Z := (addr! (AddrUS.f_gz_comp + 0x30c)).   
Definition CP_320 : Z := (addr! (AddrUS.f_gz_comp + 0x320)).   

Section CpFinReset.

   
  Lemma cp_fin0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 108) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_124) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_ec) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CF K. unfold CP_ec, CP_124 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma cp_finskip : forall (Q : machine_state -> Prop) (p fin : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= fin < 2^31 -> fin <> 0 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 108) [C4 (wz fin)] -> rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    (forall (m' : word -> option byte),
       munch [(p + 108, p + 112)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 108) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 4) x11 x12 x13 x14 x15 x16 x17 (wz 4) x19 (wz 0) x21 x22 x23
                             x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_124) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz 4) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_ec) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB FR FN MI CF CA K. unfold CP_ec, CP_124 in *.
    pose proof (munch_refl [(p + 108, p + 112)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small fin FR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    eapply K; eassumption.
  Qed.

  

  Lemma cp_finrec : forall (Q : machine_state -> Prop) (p fin flush avail : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= fin < 2^31 -> fin <> 0 -> 0 <= flush <= 5 -> 0 <= avail < 2^31 ->
    (flush <> 4 \/ avail <> 0) -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 108) [C4 (wz fin)] -> rw_cells psegsUS m (p + 144) [C4 (wz avail)] ->
    (forall (m' : word -> option byte),
       munch [(p + 108, p + 112); (p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 108) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR (wz CP_118) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz 4) x12 x13 x14 x15 x16 x17 (wz flush) x19
                             (wz avail) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_gz_comp) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz flush) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_ec) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB FR FN FL AR OR MI CF CA K. unfold CP_ec, CP_118 in *.
    pose proof (munch_refl [(p + 108, p + 112); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small fin FR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small avail ltac:(lia)).
    zstep. zstep.
    destruct (Z.eq_dec flush 4) as [F4|F4].
    - subst flush. assert (AN : avail <> 0) by lia.
      zstep. first [br_f G; try clear G | if_false].
      zstep. first [br_f G; try clear G | if_false].
      do 4 zstep.
      eapply K; eassumption.
    - zstep. first [br_t G; try clear G | if_true].
      do 4 zstep.
      eapply K; eassumption.
  Qed.

   
  Lemma cp_rok : forall (Q : machine_state -> Prop) (p r avail : Z) (w144 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> 0 <= avail < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 144) [C4 w144] ->
    (forall (m' : word -> option byte),
       munch [(p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 144) [C4 (wz avail)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 (wz (-1)) (wz avail) x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_124) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz avail) x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_118) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR MI CA K. unfold CP_118, CP_124 in *.
    pose proof (munch_refl [(p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    eapply K; eassumption.
  Qed.

  Lemma cp_rerr : forall (Q : machine_state -> Prop) (p avail : Z) (w144 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= avail < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 144) [C4 w144] ->
    (forall (m' : word -> option byte),
       munch [(p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 144) [C4 (wz avail)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 (wz (-1)) (wz avail)
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_2d4) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz avail) x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_118) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR MI CA K. unfold CP_118, CP_2d4 in *.
    pose proof (munch_refl [(p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    eapply K; eassumption.
  Qed.

  

  Lemma cp_rs0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 104) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_144) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_124) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CR K. unfold CP_124, CP_144 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_rsn : forall (Q : machine_state -> Prop) (p rst : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= rst < 2^31 -> rst <> 0 ->
    rw_cells psegsUS m (p + 104) [C4 (wz rst)] -> rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_25c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_124) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN CR CA K. unfold CP_124, CP_25c in *.
    zstep. rewrite (sx32_small rst RR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. cbn [Z.lor].
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_rsc : forall (Q : machine_state -> Prop) (p rst avail flush : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= rst < 2^31 -> rst <> 0 -> 0 <= avail < 2^31 -> 0 <= flush <= 5 ->
    0 < Z.lor avail flush < 2^64 ->
    rw_cells psegsUS m (p + 104) [C4 (wz rst)] -> rw_cells psegsUS m (p + 144) [C4 (wz avail)] ->
    evt psegsUS Q (MS (mkR (wz CP_140) x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) (wz (p + 136)) x11 x12 x13 x14 x15 x16 x17
                          (wz flush) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_deflateReset) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 x12 x13 x14 x15 x16 x17 (wz flush) x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_124) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR FL LO CR CA K. unfold CP_124, CP_140 in *.
    zstep. rewrite (sx32_small rst RR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small avail ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma cp_rsd : forall (Q : machine_state -> Prop) (p : Z) (w104 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (p + 104) [C4 w104] ->
    (forall (m' : word -> option byte),
       munch [(p + 104, p + 108)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 104) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                             x26 x27 x28 x29 x30 x31)
              F (wz CP_144) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_140) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB MI CR K. unfold CP_140, CP_144 in *.
    pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma cp_we_n : forall (Q : machine_state -> Prop) (e err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < e -> e + 4 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 11 ->
    rw_cells psegsUS m e [C4 (wz err)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz err) (wz 11) x12 x13 x14 x15 x16 x17 (wz e) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_2bc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz e) x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_264) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros E0 EB ER EN CE K. unfold CP_264, CP_2bc in *.
    zstep. rewrite (sx32_small err ER).
    zstep. zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_we_a : forall (Q : machine_state -> Prop) (p e : Z) (w76 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < e -> e + 4 <= 2^64 -> (e + 4 <= p \/ p + 248 <= e) -> mem_inv psegsUS m ->
    rw_cells psegsUS m e [C4 (wz 11)] -> rw_cells psegsUS m (p + 76) [C4 w76] ->
    (forall (m' : word -> option byte),
       munch [(p + 76, p + 80)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 76) [C4 (wz 1)] -> rw_cells psegsUS m' e [C4 (wz 11)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 11) (wz 11) x12 x13 x14 x15 x16 x17 (wz e) x19 x20 x21 x22 x23
                             x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_2bc) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz e) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_264) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB E0 EB SEP MI CE CG K. unfold CP_264, CP_2bc in *.
    pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small 11 ltac:(lia)).
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep. rewrite (sx32_small 11 ltac:(lia)).
    zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma cp_se : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz CP_2c0) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_strerror) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_2bc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_2bc, CP_2c0 in *.
    zstep.
    exact K.
  Qed.

   
  Lemma cp_ge : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz CP_2d4) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-1)) x10 x13 x14 x15 x16 x17 x18 (wz (-1)) x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_2c0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_2c0, CP_2d4 in *.
    do 5 zstep.
    exact K.
  Qed.

   
  Lemma cp_cor : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz CP_320) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-2)) (wz AddrUS.a_gz_comp_1) x13 x14 x15 x16
                          x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_30c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_30c, CP_320 in *.
    do 5 zstep.
    exact K.
  Qed.

  Lemma cp_cor2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz (-1)) x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_2d4) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_320) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_320, CP_2d4 in *.
    zstep. zstep.
    exact K.
  Qed.
End CpFinReset.



Definition CP_164 : Z := (addr! (AddrUS.f_gz_comp + 0x164)).   
Definition CP_17c : Z := (addr! (AddrUS.f_gz_comp + 0x17c)).   
Definition CP_228 : Z := (addr! (AddrUS.f_gz_comp + 0x228)).   

 
Lemma seqz_ne_c : forall r, -2^31 <= r < 2^31 -> r <> 1 -> ((r + -1) mod 18446744073709551616 <? 1) = false.
Proof. intros r R N. apply Z.ltb_ge. Z.div_mod_to_equations. lia. Qed.

 
Lemma snez_f4 : forall f, 0 <= f <= 5 -> Z.b2z (0 <? (f + -4) mod 18446744073709551616) = (if f =? 4 then 0 else 1).
Proof.
  intros f H. assert (C : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5) by lia.
  destruct C as [->|[->|[->|[->|[->| ->]]]]]; reflexivity.
Qed.

Section CpDloop.

   
  Lemma cp_dsu : forall (Q : machine_state -> Prop) (p flush aout : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= flush <= 5 -> 0 <= aout < 2^31 ->
    rw_cells psegsUS m (p + 168) [C4 (wz aout)] ->
    (forall y12 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz aout) y12 x13 x14 x15 x16 x17 (wz flush) x19 (wz (-2))
                             (wz (2^31 - 1)) (wz (2^31)) (wz (if flush =? 4 then 0 else 1)) x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_164) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz flush) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_144) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB FL AR CO K. unfold CP_144, CP_164 in *.
    zstep. zstep. zstep. rewrite (sx32_small aout ltac:(lia)).
    do 5 zstep.
    rewrite (snez_f4 flush FL).
    change 2147483647 with (2^31 - 1). change 2147483648 with (2^31).
    eapply K.
  Qed.

   
  Lemma cp_dlw0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_17c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_164) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_164, CP_17c in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma cp_dls0 : forall (Q : machine_state -> Prop) (aout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < aout < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz aout) x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_228) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz aout) x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_164) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros AR K. unfold CP_164, CP_228 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma cp_dlw1 : forall (Q : machine_state -> Prop) (aout flush r : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < aout < 2^64 -> 0 < flush <= 5 -> -2^31 <= r < 2^31 -> (flush <> 4 \/ r = 1) ->
    (forall y12 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz aout) y12 x13 x14 x15 x16 x17 (wz flush) x19 x20 x21 x22
                             (wz (if flush =? 4 then 0 else 1)) x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_17c) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz aout) x12 x13 x14 x15 x16 x17 (wz flush) x19 x20 x21 x22
                          (wz (if flush =? 4 then 0 else 1)) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_164) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros AR FL RR OR K. unfold CP_164, CP_17c in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    destruct (Z.eq_dec r 1) as [->|RN].
    - cbn [Z.add Z.modulo Z.ltb Z.b2z]. zstep.
      destruct (Z.eqb_spec flush 4); cbn [Z.lor];
        (zstep; first [br_f G; try clear G | if_false]; eapply K).
    - rewrite (seqz_ne_c r RR RN). cbn [Z.b2z].
      destruct (Z.eqb_spec flush 4) as [F4|F4]; [exfalso; lia|]. cbn [Z.lor].
      zstep. zstep. first [br_f G; try clear G | if_false]. eapply K.
  Qed.

  Lemma cp_dls1 : forall (Q : machine_state -> Prop) (aout r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < aout < 2^64 -> -2^31 <= r < 2^31 -> r <> 1 ->
    (forall y12 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz aout) y12 x13 x14 x15 x16 x17 (wz 4) x19 x20 x21 x22 (wz 0)
                             x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_228) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz aout) x12 x13 x14 x15 x16 x17 (wz 4) x19 x20 x21 x22 (wz 0)
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_164) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros AR RR RN K. unfold CP_164, CP_228 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (seqz_ne_c r RR RN). cbn [Z.b2z].
    zstep. cbn [Z.lor].
    zstep. first [br_t G; try clear G | if_true].
    eapply K.
  Qed.
End CpDloop.



Definition CP_194 : Z := (addr! (AddrUS.f_gz_comp + 0x194)).   
Definition CP_1a8 : Z := (addr! (AddrUS.f_gz_comp + 0x1a8)).   
Definition CP_1d0 : Z := (addr! (AddrUS.f_gz_comp + 0x1d0)).   
Definition CP_200 : Z := (addr! (AddrUS.f_gz_comp + 0x200)).
Definition CP_208 : Z := (addr! (AddrUS.f_gz_comp + 0x208)).
Definition CP_280 : Z := (addr! (AddrUS.f_gz_comp + 0x280)).   

 
Lemma land_2p31_small_c : forall g, 0 <= g < 2^31 -> Z.land g 2147483648 = 0.
Proof.
  intros g Hg. change 2147483648 with (2 ^ 31).
  rewrite <- (Z.mod_small g (2 ^ 31) Hg). rewrite <- Z.land_ones by lia.
  rewrite <- Z.land_assoc. change (Z.land (Z.ones 31) (2 ^ 31)) with 0. apply Z.land_0_r.
Qed.

Section CpWriteOut.

   
  Lemma cp_dnw : forall (Q : machine_state -> Prop) (p nout xn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= nout < 2^64 -> 0 <= xn < 2^64 -> nout <= xn ->
    rw_cells psegsUS m (p + 160) [C8 (wz nout)] -> rw_cells psegsUS m (p + 8) [C8 (wz xn)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 (wz xn) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          (wz nout) x26 x27 x28 x29 x30 x31)
           F (wz CP_208) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_17c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB NR XR LE CN CX K. unfold CP_17c, CP_208 in *.
    zstep. zstep. zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma cp_dw : forall (Q : machine_state -> Prop) (p nout xn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= nout < 2^64 -> 0 <= xn < 2^64 -> xn < nout ->
    rw_cells psegsUS m (p + 160) [C8 (wz nout)] -> rw_cells psegsUS m (p + 8) [C8 (wz xn)] ->
    evt psegsUS Q (MS (mkR (wz CP_194) x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 (wz xn) x13 x14 x15 x16 x17 x18 (wz xn) x20 x21 x22
                          x23 x10 (wz nout) x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f___errno_location) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_17c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB NR XR LT CN CX K. unfold CP_17c, CP_194 in *.
    zstep. zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma cp_dwe : forall (Q : machine_state -> Prop) (e xn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < e < 2^64 -> e mod 4 = 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) (wz xn) x12 x13 x14 x15 x16 x17 x18 (wz e) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_1a8) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz e) x11 x12 x13 x14 x15 x16 x17 x18 (wz xn) x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_194) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros ER E4 K. unfold CP_194, CP_1a8 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep. rewrite (land3_aligned_c e ltac:(lia) E4).
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma cp_dwl : forall (Q : machine_state -> Prop) (p e fd xn nout : Z) (w0 w76 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < e -> e + 4 <= 2^64 -> (e + 4 <= p \/ p + 248 <= e) ->
    0 <= xn < nout -> nout < 2^63 -> -2^31 <= fd < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m e [C4 w0] -> rw_cells psegsUS m (p + 76) [C4 w76] -> rw_cells psegsUS m (p + 28) [C4 (wz fd)] ->
    (forall (m' : word -> option byte),
       munch [(e, e + 4); (p + 76, p + 80)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' e [C4 (wz 0)] -> rw_cells psegsUS m' (p + 76) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR (wz CP_1d0) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz fd) (wz xn) (wz (Z.min (nout - xn) (2^30))) x13 x14
                             x15 x16 x17 x18 (wz e) x20 x21 x22 x23 x24 (wz nout) x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_tramp_sys_write) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz xn) x12 x13 x14 x15 x16 x17 x18 (wz e) x20 x21 x22 x23 x24
                          (wz nout) x26 x27 x28 x29 x30 x31)
           F (wz CP_1a8) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB E0 EB SEP XR NR FR MI CE CG CF K. unfold CP_1a8, CP_1d0 in *.
    pose proof (munch_refl [(e, e + 4); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. try rewrite (Z.mod_small (nout - xn)) by lia.
    zstep. zstep.
    zstep. rewrite (bv_lts_signed_c (nout - xn) 1073741824 ltac:(lia) ltac:(lia)).
    destruct (Z.lt_ge_cases (nout - xn) (2^30)) as [LT|GE].
    - replace (Z.min (nout - xn) (2^30)) with (nout - xn) in K by lia.
      replace (nout - xn <? 1073741824) with true by (symmetry; apply Z.ltb_lt; lia).
      zstep. rewrite (sx32_small fd FR).
      zstep. zstep. rewrite (Z.mod_small (nout - xn) 4294967296) by lia.
      zstep.
      eapply K; eassumption.
    - replace (Z.min (nout - xn) (2^30)) with (2^30) in K by lia.
      replace (nout - xn <? 1073741824) with false by (symmetry; apply Z.ltb_ge; lia).
      zstep. zstep. rewrite (sx32_small fd FR).
      zstep. zstep. try change (1073741824 mod 4294967296) with 1073741824.
      zstep. change 1073741824 with (2^30).
      eapply K; eassumption.
  Qed.

   
  Lemma cp_dwneg : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (forall y11 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (2^31)) x23
                             x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_280) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (2^31)) x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_1d0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_1d0, CP_280 in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    eapply K.
  Qed.

   
  Lemma cp_dwupd : forall (Q : machine_state -> Prop) (p got xn nout : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= got < 2^31 -> 0 < xn -> xn + got < 2^64 -> 0 <= nout < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 8) [C8 (wz xn)] -> rw_cells psegsUS m (p + 160) [C8 (wz nout)] ->
    (forall (m' : word -> option byte) (y10 y12 y14 : word),
       munch [(p + 8, p + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 8) [C8 (wz (xn + got))] -> rw_cells psegsUS m' (p + 160) [C8 (wz nout)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 y10 (wz (xn + got)) y12 x13 y14 x15 x16 x17 x18 x19 x20
                             (wz (2^31 - 1)) (wz (2^31)) x23 x24 (wz nout) x26 x27 x28 x29 x30 x31)
              F (wz CP_200) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz got) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (2^31 - 1))
                          (wz (2^31)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_1d0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB GR XN XW NR MI CX CN K. unfold CP_1d0, CP_200 in *.
    pose proof (munch_refl [(p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. first [rewrite (land_2p31_small_c got GR)
                 | (change (2^31) with 2147483648; rewrite (land_2p31_small_c got GR))].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    first [rewrite (land_intmax_c got GR) | (change 2147483647 with (2^31 - 1); rewrite (land_intmax_c got GR))].
    zstep. try rewrite (Z.add_comm got xn).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    replace (0 <? xn) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (xn + got <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    change 2147483647 with (2^31 - 1). change 2147483648 with (2^31).
    eapply K; eassumption.
  Qed.

   
  Lemma cp_dwmore : forall (Q : machine_state -> Prop) (xn nout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= xn < nout -> nout < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz xn) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          (wz nout) x26 x27 x28 x29 x30 x31)
           F (wz CP_1a8) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz xn) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          (wz nout) x26 x27 x28 x29 x30 x31)
           F (wz CP_200) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros XR NR K. unfold CP_200, CP_1a8 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_dwdone : forall (Q : machine_state -> Prop) (p xn nout aout : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= nout <= xn -> xn < 2^64 -> -2^31 <= aout < 2^31 ->
    rw_cells psegsUS m (p + 168) [C4 (wz aout)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          (wz nout) x26 x27 x28 x29 x30 x31)
           F (wz CP_208) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz xn) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          (wz nout) x26 x27 x28 x29 x30 x31)
           F (wz CP_200) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB NX XR AR CA K. unfold CP_200, CP_208 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small aout AR).
    exact K.
  Qed.
End CpWriteOut.



Definition CP_22c : Z := (addr! (AddrUS.f_gz_comp + 0x22c)).
Definition CP_238 : Z := (addr! (AddrUS.f_gz_comp + 0x238)).   
Definition CP_294 : Z := (addr! (AddrUS.f_gz_comp + 0x294)).
Definition CP_2b8 : Z := (addr! (AddrUS.f_gz_comp + 0x2b8)).

Section CpDeflate.

   
  Lemma cp_dbk : forall (Q : machine_state -> Prop) (aout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < aout < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 (wz aout) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_22c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_208) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros AR K. unfold CP_208, CP_22c in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_dbr : forall (Q : machine_state -> Prop) (p outb size : Z) (w160 w168 w8 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= outb < 2^64 -> 0 <= size < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 56) [C8 (wz outb)] -> rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    rw_cells psegsUS m (p + 160) [C8 w160] -> rw_cells psegsUS m (p + 168) [C4 w168] -> rw_cells psegsUS m (p + 8) [C8 w8] ->
    (forall (m' : word -> option byte),
       munch [(p + 160, p + 168); (p + 168, p + 172); (p + 8, p + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 160) [C8 (wz outb)] -> rw_cells psegsUS m' (p + 168) [C4 (wz size)] ->
       rw_cells psegsUS m' (p + 8) [C8 (wz outb)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz outb) (wz 0) x12 x13 x14 x15 x16 x17 x18 (wz size) x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_22c) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_208) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB OR SR MI CO CS CN CA CX K. unfold CP_208, CP_22c in *.
    pose proof (munch_refl [(p + 160, p + 168); (p + 168, p + 172); (p + 8, p + 16)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (sx32_small size ltac:(lia)).
    do 4 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma cp_dsk : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x11 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz CP_22c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz CP_228) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_228, CP_22c in *.
    zstep.
    exact K.
  Qed.

   
  Lemma cp_dfl : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz CP_238) x2 x3 x4 x5 x6 x7 x8 x9 x9 x18 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_deflate) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz CP_22c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_22c, CP_238 in *.
    zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma cp_dcor : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-2)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-2)) x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_30c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-2)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-2)) x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_238) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold CP_238, CP_30c in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_dloop : forall (Q : machine_state -> Prop) (p r a0v a1v : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -2 -> 0 <= a0v < 2^64 -> -2^31 <= a1v < 2^31 -> a0v <> a1v ->
    0 <= a1v ->
    rw_cells psegsUS m (p + 168) [C4 (wz a1v)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) (wz a1v) x12 x13 x14 x15 x16 x17 x18 (wz a0v) (wz (-2)) x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_164) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 (wz a0v) (wz (-2)) x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_238) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN A0 A1 NE A1P CA K. unfold CP_238, CP_164 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small a1v A1).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_dend : forall (Q : machine_state -> Prop) (p r aout flush : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -2 -> 0 <= aout < 2^31 -> 0 <= flush <= 5 -> flush <> 4 ->
    rw_cells psegsUS m (p + 168) [C4 (wz aout)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 4) (wz aout) x12 x13 x14 x15 x16 x17 (wz flush) (wz 0) (wz (-2))
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_2d4) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz flush) (wz aout) (wz (-2))
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_238) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR FL F4 CA K. unfold CP_238, CP_2d4 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small aout ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_dfin : forall (Q : machine_state -> Prop) (p r aout : Z) (w104 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -2 -> 0 <= aout < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 168) [C4 (wz aout)] -> rw_cells psegsUS m (p + 104) [C4 w104] ->
    (forall (m' : word -> option byte),
       munch [(p + 104, p + 108)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 104) [C4 (wz 1)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 1) (wz aout) x12 x13 x14 x15 x16 x17 (wz 4) (wz 0) (wz (-2))
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_2d4) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz 4) (wz aout) (wz (-2)) x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_238) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR MI CA CR K. unfold CP_238, CP_2d4 in *.
    pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small aout ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma cp_de_n : forall (Q : machine_state -> Prop) (e err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < e -> e + 4 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 11 ->
    rw_cells psegsUS m e [C4 (wz err)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz err) (wz 11) x12 x13 x14 x15 x16 x17 x18 (wz e) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_294) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz e) x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_280) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros E0 EB ER EN CE K. unfold CP_280, CP_294 in *.
    zstep. rewrite (sx32_small err ER).
    zstep. zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_de_a : forall (Q : machine_state -> Prop) (p e : Z) (w76 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < e -> e + 4 <= 2^64 -> (e + 4 <= p \/ p + 248 <= e) -> mem_inv psegsUS m ->
    rw_cells psegsUS m e [C4 (wz 11)] -> rw_cells psegsUS m (p + 76) [C4 w76] ->
    (forall (m' : word -> option byte),
       munch [(p + 76, p + 80)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 76) [C4 (wz 1)] -> rw_cells psegsUS m' e [C4 (wz 11)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 1) (wz 11) x12 x13 x14 x15 x16 x17 x18 (wz e) x20 x21 x22 x23
                             x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_294) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz e) x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_280) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB E0 EB SEP MI CE CG K. unfold CP_280, CP_294 in *.
    pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small 11 ltac:(lia)).
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma cp_df_o : forall (Q : machine_state -> Prop) (flush : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= flush <= 5 -> flush <> 4 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17 (wz flush) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_2b8) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz flush) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_294) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros FL F4 K. unfold CP_294, CP_2b8 in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma cp_df_r : forall (Q : machine_state -> Prop) (p : Z) (w104 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (p + 104) [C4 w104] ->
    (forall (m' : word -> option byte),
       munch [(p + 104, p + 108)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 104) [C4 (wz 1)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 4) (wz 1) x12 x13 x14 x15 x16 x17 (wz 4) x19 x20 x21 x22 x23
                             (wz 1) x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_2b8) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz 4) x19 x20 x21 x22 x23 (wz 1)
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_294) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB MI CR K. unfold CP_294, CP_2b8 in *.
    pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    eapply K; eassumption.
  Qed.

  Lemma cp_df_f : forall (Q : machine_state -> Prop) (p r8v : Z) (w108 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r8v < 2^31 -> r8v <> 1 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 108) [C4 w108] ->
    (forall (m' : word -> option byte),
       munch [(p + 108, p + 112)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 108) [C4 (wz 1)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 1) (wz 1) x12 x13 x14 x15 x16 x17 (wz 4) x19 x20 x21 x22 x23
                             (wz r8v) x25 x26 x27 x28 x29 x30 x31)
              F (wz CP_2b8) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz 4) x19 x20 x21 x22 x23 (wz r8v)
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz CP_294) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN MI CF K. unfold CP_294, CP_2b8 in *.
    pose proof (munch_refl [(p + 108, p + 112)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. first [br_t G; try clear G | if_true].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma cp_dlerr : forall (Q : machine_state -> Prop) (e err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < e -> e + 4 <= 2^64 -> -2^31 <= err < 2^31 -> rw_cells psegsUS m e [C4 (wz err)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz err) x11 x12 x13 x14 x15 x16 x17 x18 (wz e) x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz CP_2bc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz e) x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz CP_2b8) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros E0 EB ER CE K. unfold CP_2b8, CP_2bc in *.
    zstep. rewrite (sx32_small err ER).
    exact K.
  Qed.
End CpDeflate.
