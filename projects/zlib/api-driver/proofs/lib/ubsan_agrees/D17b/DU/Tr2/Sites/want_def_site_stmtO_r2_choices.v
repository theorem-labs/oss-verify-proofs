(*                       the five program choices of the r2 UBSan want_def, between its dsl_u8 calls (for the proof of
   du/want_def_site_stmtO_r2;        owns the site). r2          UBSAN pin                     , lps           Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_def_site_stmtO_r2_choices; the segments and the constants are in
   ...Sites.want_def_site_stmtO_r2_walk (split at              's request so the tail proof can import the segments early).
   Structure of the 11-15 plain-tactic text w2 D17b/DP/Sp/H_wantdefP.v wdp_chA / wdp_wb / wdp_chB, with the UBSan calls; the
   five magic-number remainders are checked over all 256 byte values (byte_eq). Offsets: read 1 returns at want_def+0x78,
   read 2 +0xb4, read 3 +0xc0 (the reciprocal of 3 from rodata AddrU.a_want_def_1), read 4 +0x11c, read 5 +0x144; the
   arguments of deflateInit2_ +0x168 .. +0x188; [jal deflateInit2_] +0x18c. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_def_site_stmtO_r2_walk.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ===================================================================== *)
(** ** the five program choices between the dsl_u8 calls                 *)
(* ===================================================================== *)
(** gs's ZArmsGen.wb_of on Z (H_wantdefP.wbZ) *)
Definition wbZ (base wrap : Z) : Z := if wrap =? 0 then base else if wrap =? 1 then - base else base + 16.

Section ChoicesU.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp vA : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis SPH : 96 <= sp /\ sp + 8 <= 2^64.

  (** [wdu_c1]: after read 1 (a0 = b): level byte s4 := b mod 11 (+0x78 .. +0xa8); then dsl_u8(V) (ra +0xb4) *)
  Lemma wdu_c1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    (forall z11 z12 z20 : word, z20 = Z_to_bv 64 (b mod 11) ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_U8_2) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) z11 z12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 z20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_U8_1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RB K. unfold zu64 in HvA. unfold U_WDU_RET_U8_1, U_WDU_RET_U8_2, U_DSL_U8 in *.
    (*       /       the 13 arithmetic steps in five sentences *)
    do 5 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. zstep. zstep.
    eapply K. byte_eq b RB.
  Qed.

  (** [wdu_c2]: after read 2 (a0 = b): s3 := b & 7 (+0xb4); then dsl_u8(V) (ra +0xc0) *)
  Lemma wdu_c2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    (forall z19 : word, z19 = Z_to_bv 64 (b mod 8) ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_U8_3) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) z19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_U8_2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RB K. unfold zu64 in HvA. unfold U_WDU_RET_U8_2, U_WDU_RET_U8_3, U_DSL_U8 in *.
    zstep. zstep. zstep.
    eapply K. byte_eq b RB.
  Qed.

  (** a branch on a CLOSED condition: compute it (H_wantdefP.wdp_wb's brc) *)
  Local Ltac brc K := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
                        destruct c eqn:K; vm_compute in K; try discriminate K; clear K end.

  (** [wdu_c3]: after read 3 (a0 = b): wrap := b mod 3 (+0xc0 .. +0xd8, the reciprocal from rodata); the promotion to base 9;
      level := lv - 1 (+0xf8); windowBits into s3 by wrap (+0xfc .. +0x110); then dsl_u8(V) (ra +0x11c) *)
  Lemma wdu_c3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b bs lv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 -> 0 <= bs < 8 -> 0 <= lv < 11 -> mem_inv psegs m ->
    (forall z11 z12 z19 z20 : word,
       z19 = Z_to_bv 64 (wbZ (if ((bs =? 0) && negb (b mod 3 =? 0))%bool then 9 else 8 + bs) (b mod 3)) ->
       z20 = Z_to_bv 64 (lv - 1) ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_U8_4) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) z11 z12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) z19 z20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 bs) (Z_to_bv 64 lv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_U8_3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RB BSR LVR MI K. unfold zu64 in HvA. unfold U_WDU_RET_U8_3, U_WDU_RET_U8_4, U_DSL_U8 in *. unfold wbZ in K.
    (* the reciprocal of 3 the [ld] reads: AddrU.a_want_def_1, the 8 image bytes 56 55 55 55 55 55 55 55 *)
    assert (RC : ro_cells psegs m AddrU.a_want_def_1 [C8 (Z_to_bv 64 6148914691236517206)]).
    { pose proof (ro_cells_image psegs m AddrU.a_want_def_1 (cells_bytes [C8 (Z_to_bv 64 6148914691236517206)]) MI
               ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(cbn; lia)) as [RW RB8].
      split; [cbn; repeat split; try reflexivity; try exact I|].
      cbn [cells_bytes cbytes] in RB8. rewrite app_nil_r in RB8. exact RB8. }
    (* auipc ; ld (the reciprocal) ; zext.b ; mulhu ; sll ; sub ; sub *)
    do 7 zstep.
    (* a0 = b - q - 2q with q = (b * the reciprocal) >> 64: = b mod 3, checked over the 256 bytes *)
    match goal with |- context [Z_to_bv 64 ((Z.land b 255 - ?e1) mod 18446744073709551616 - ?e2)] =>
      assert (EW : Z_to_bv 64 ((Z.land b 255 - e1) mod 18446744073709551616 - e2) = Z_to_bv 64 (b mod 3)) by (byte_eq b RB);
      rewrite EW; clear EW
    end.
    assert (WC : b mod 3 = 0 \/ b mod 3 = 1 \/ b mod 3 = 2) by (pose proof (Z.mod_pos_bound b 3 ltac:(lia)); lia).
    (* every branch condition is CLOSED once bs and wrap are literals, and zstep resolves it; the step counts per path
       (seqz ; snez ; and ; bnez, then): bs = 0: wrap 0 -> 6, wrap 1 -> 9, wrap 2 -> 8; bs <> 0: wrap 0 -> 6, 1 -> 10, 2 -> 9 *)
    (* the two register equations of K: s3 = wb is CLOSED (computed); s4 = lv - 1 holds the variable lv (lia, never vm_compute) *)
    Local Ltac w19 := apply bv_eq; vm_compute; reflexivity.
    Local Ltac w20 := apply bv_eq; rewrite ?unsigned_lit_wrap; Z.div_mod_to_equations; lia.
    (* one instruction; a branch left as [if c] with c closed is computed (brc) *)
    Local Ltac zsb := zstep; try (let Bz := fresh "Bz" in brc Bz).
    assert (BC : bs = 0 \/ bs = 1 \/ bs = 2 \/ bs = 3 \/ bs = 4 \/ bs = 5 \/ bs = 6 \/ bs = 7) by lia.
    destruct WC as [W | [W | W]]; rewrite W in *.
    (*       each group of byte values in two sentences *)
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

  (** [wdu_c4]: after read 4 (a0 = b): s5 := b mod 9 + 1 (+0x11c .. +0x138); then dsl_u8(V) (ra +0x144) *)
  Lemma wdu_c4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b : Z)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 ->
    (forall z11 z12 z21 : word, z21 = Z_to_bv 64 (b mod 9 + 1) ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_U8_5) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) z11 z12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 x20 z21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_WDU_RET_U8_4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RB K. unfold zu64 in HvA. unfold U_WDU_RET_U8_4, U_WDU_RET_U8_5, U_DSL_U8 in *.
    do 8 zstep. zstep. zstep.
    eapply K. byte_eq b RB.
  Qed.

  (** [wdu_c5]: after read 5 (a0 = b): st := b mod 5, ml re-truncated (+0x144 .. +0x164); deflateInit2_'s eight arguments
      (+0x168 .. +0x188); [jal deflateInit2_] (ra +0x190): the tail's entry *)
  Lemma wdu_c5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (b q wb level ml : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= b < 256 -> 1 <= ml <= 9 ->
    (forall z22 : word, z22 = Z_to_bv 64 (b mod 5) ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_WDU_RET_INIT) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q)
                  (Z_to_bv 64 q) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) z22
                  (Z_to_bv 64 U_ZLIB_VERSION') (Z_to_bv 64 112)
                  (Z_to_bv 64 vA) (Z_to_bv 64 wb) (Z_to_bv 64 level) (Z_to_bv 64 ml) z22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_DEFLATEINIT2') fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 wb) (Z_to_bv 64 level) (Z_to_bv 64 ml) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_WDU_RET_U8_5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RB MLR K. unfold zu64 in HvA.
    unfold U_WDU_RET_U8_5, U_WDU_RET_INIT, U_DEFLATEINIT2', U_ZLIB_VERSION' in *.
    (* zext.b ; li 205 ; mul ; srl ; sll ; subw ; subw ; zext.b s5 ; zext.b s6 *)
    do 9 zstep.
    (* auipc ; li a2,8 ; add a6 ; li a7,112 ; mv a0,s1 ; mv a1,s4 ; mv a3,s3 ; mv a4,s5 ; mv a5,s6 ; jal deflateInit2_ *)
    do 10 zstep.
    replace (Z_to_bv 64 (Z.land ml 255)) with (Z_to_bv 64 ml) by (f_equal; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    eapply K. byte_eq b RB.
  Qed.
End ChoicesU.
