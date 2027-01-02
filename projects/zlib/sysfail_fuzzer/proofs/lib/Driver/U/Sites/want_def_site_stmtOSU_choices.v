(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import want_def_site_stmtOSU_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
 
 
 
Definition wbZ (base wrap : Z) : Z := if wrap =? 0 then base else if wrap =? 1 then - base else base + 16.

Section ChoicesU.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp vA : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis SPH : 96 <= sp /\ sp + 8 <= 2^64.

   
  Lemma wdu_c1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    (forall z11 z12 z20 : word, z20 = Z_to_bv 64 (b mod 11) ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_U8_2) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) z11 z12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 z20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_U8_1) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RB K. unfold zu64 in HvA. unfold U_WDU_RET_U8_1, U_WDU_RET_U8_2, U_DSL_U8 in *.
     
    do 5 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. zstep. zstep.
    eapply K. byte_eq b RB.
  Qed.

   
  Lemma wdu_c2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    (forall z19 : word, z19 = Z_to_bv 64 (b mod 8) ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_U8_3) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) z19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_U8_2) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RB K. unfold zu64 in HvA. unfold U_WDU_RET_U8_2, U_WDU_RET_U8_3, U_DSL_U8 in *.
    zstep. zstep. zstep.
    eapply K. byte_eq b RB.
  Qed.

   
  Local Ltac brc K := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
                        destruct c eqn:K; vm_compute in K; try discriminate K; clear K end.

  

  Lemma wdu_c3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b bs lv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 -> 0 <= bs < 8 -> 0 <= lv < 11 -> mem_inv psegsUS m ->
    (forall z11 z12 z19 z20 : word,
       z19 = Z_to_bv 64 (wbZ (if ((bs =? 0) && negb (b mod 3 =? 0))%bool then 9 else 8 + bs) (b mod 3)) ->
       z20 = Z_to_bv 64 (lv - 1) ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_U8_4) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) z11 z12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) z19 z20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 bs) (Z_to_bv 64 lv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_U8_3) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RB BSR LVR MI K. unfold zu64 in HvA. unfold U_WDU_RET_U8_3, U_WDU_RET_U8_4, U_DSL_U8 in *. unfold wbZ in K.
     
    assert (RC : ro_cells psegsUS m AddrUS.a_want_def_1 [C8 (Z_to_bv 64 6148914691236517206)]).
    { pose proof (ro_cells_image psegsUS m AddrUS.a_want_def_1 (cells_bytes [C8 (Z_to_bv 64 6148914691236517206)]) MI
               ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(cbn; lia)) as [RW RB8].
      split; [cbn; repeat split; try reflexivity; try exact I|].
      cbn [cells_bytes cbytes] in RB8. rewrite app_nil_r in RB8. exact RB8. }
     
    do 7 zstep.
     
    match goal with |- context [Z_to_bv 64 ((Z.land b 255 - ?e1) mod 18446744073709551616 - ?e2)] =>
      assert (EW : Z_to_bv 64 ((Z.land b 255 - e1) mod 18446744073709551616 - e2) = Z_to_bv 64 (b mod 3)) by (byte_eq b RB);
      rewrite EW; clear EW
    end.
    assert (WC : b mod 3 = 0 \/ b mod 3 = 1 \/ b mod 3 = 2) by (pose proof (Z.mod_pos_bound b 3 ltac:(lia)); lia).
    

     
    Local Ltac w19 := apply bv_eq; vm_compute; reflexivity.
    Local Ltac w20 := apply bv_eq; rewrite ?unsigned_lit_wrap; Z.div_mod_to_equations; lia.
     
    Local Ltac zsb := zstep; try (let Bz := fresh "Bz" in brc Bz).
    assert (BC : bs = 0 \/ bs = 1 \/ bs = 2 \/ bs = 3 \/ bs = 4 \/ bs = 5 \/ bs = 6 \/ bs = 7) by lia.
    destruct WC as [W | [W | W]]; rewrite W in *.
     
    - destruct BC as [-> | [-> | [-> | [-> | BC]]]].
      1-4: do 10 zsb; eapply K; [w19 | w20].
      destruct BC as [-> | [-> | [-> | ->]]]; (do 10 zsb; eapply K; [w19 | w20]).
    - destruct BC as [-> | BC].
      + do 13 zsb. eapply K; [w19 | w20].
      + destruct BC as [-> | [-> | [-> | BC]]].
        1-3: do 14 zsb; eapply K; [w19 | w20].
        destruct BC as [-> | [-> | [-> | ->]]]; (do 14 zsb; eapply K; [w19 | w20]).
    - destruct BC as [-> | BC].
      + do 12 zsb. eapply K; [w19 | w20].
      + destruct BC as [-> | [-> | [-> | BC]]].
        1-3: do 13 zsb; eapply K; [w19 | w20].
        destruct BC as [-> | [-> | [-> | ->]]]; (do 13 zsb; eapply K; [w19 | w20]).
  Qed.

   
  Lemma wdu_c4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    (forall z11 z12 z21 : word, z21 = Z_to_bv 64 (b mod 9 + 1) ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_U8_5) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) z11 z12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 x20 z21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_U8_4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RB K. unfold zu64 in HvA. unfold U_WDU_RET_U8_4, U_WDU_RET_U8_5, U_DSL_U8 in *.
    do 8 zstep. zstep. zstep.
    eapply K. byte_eq b RB.
  Qed.

  

  Lemma wdu_c5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b q wb level ml : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 -> 1 <= ml <= 9 ->
    (forall z22 : word, z22 = Z_to_bv 64 (b mod 5) ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_INIT) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q)
                  (Z_to_bv 64 q) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) z22
                  (Z_to_bv 64 U_ZLIB_VERSION') (Z_to_bv 64 112)
                  (Z_to_bv 64 vA) (Z_to_bv 64 wb) (Z_to_bv 64 level) (Z_to_bv 64 ml) z22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_DEFLATEINIT2') fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 wb) (Z_to_bv 64 level) (Z_to_bv 64 ml) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_WDU_RET_U8_5) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RB MLR K. unfold zu64 in HvA.
    unfold U_WDU_RET_U8_5, U_WDU_RET_INIT, U_DEFLATEINIT2', U_ZLIB_VERSION' in *.
     
    do 9 zstep.
     
    do 10 zstep.
    replace (Z_to_bv 64 (Z.land ml 255)) with (Z_to_bv 64 ml) by (f_equal; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    eapply K. byte_eq b RB.
  Qed.
End ChoicesU.
