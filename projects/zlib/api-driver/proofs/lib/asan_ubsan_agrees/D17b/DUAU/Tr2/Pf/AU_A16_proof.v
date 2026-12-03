(*                      (row AU_A16,              ): THE AU_A16 ROW PROOF, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof. Top theorem AU_A16_proof :
   D17b.DUAU.Tr2.Seg.AU_A16.AU_A16_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA (RA-1 edition 2,
   at LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA and LibRepA.hpA), in Section Arm16AI, lifted by
   ArmBudA.arm_stmtAxB_of0 from setdict_A_r2 (arm_stmtA 16 at the free srep_* and hp, Section Arm16A), as          's AU_A21_proof.
   ARM 16 (OP_INF_SETDICT) of the r2 ASan+UBSan target_run; symbol plus offset only.
   One self-contained file, as my DU twin                             
   (1) the walk au16F_s0 .. au16F_s5 in the footprint form, FIRST and under its own import list and settings (its comment below);
   (2) image-free helpers,     copies, each with its 11-15 source in its comment (11-15       Both DUA/Sp/A_setdictA.v l.71-148,
       P_setdictO.v l.146-182, P_infO_lib.v l.101);
   (3) the arm top, under the top's own import list: the AU sites want_inf_siteA_r2 (hn = 0), stage_siteAo_r2 (i = 2, K_RAW),
       inflateSetDictionary_siteA_r2 (my site; its proof is                                                       ), note_siteA_r2,
       A_notemsgS.note_msg_siteAo_stmt and acct_post_r2.acct_post_generic_r2A_stmt (the accounting tail at target_run+0x35f0);
       the route of 11-15 A_setdictA.v l.468-840.
   Section hypotheses of Arm16AI, all at the instance: Z16 (the op's model equation), LR_FRAMEc, LR_VM, GS_FRAME, ACI_FILE,
   ACI_BUF (acct_post_r2's laws), the six sites, MSGB_A (11-15 l.228-232), MSGS (MsgsTopA.msgs_lawA;                ), BK16 and
   BKK16 (   ).                        *)
(*                      (row AU_A16,              ;            's form              ): the machine segments of ARM 16 (OP_INF_SETDICT)
   of the r2 ASan+UBSan target_run, in the FOOTPRINT FORM (LibA/ExecF.evtF over RNG, DAUImg.psegs; DUA/Sp/FpKitA imported LAST, as
   D17b/DUAU/Tr2/Sp/ASpKitX does), so that the arm top can feed ArmStmtA.arm_stmtA (implMDA RNG). This restates my plain-evt
   src/au/AU_A16_walk.v (round au3); the shared accounting tail target_run+0x35f0 .. the join is NOT walked here: it is the AU site
   sites/au/acct_tailK_r2 (tail_generic_r2_stmt, evtF; proved), entered with rc in s4 and op in s6.
   r2 AU listing (          dis/target_run_au.dis), symbol + offset only; the arm's own code has no sanitizer site (AU_A16.v: ub 0,
   asan 0), so its only loads are the slot S1 + 416 (the auipc base of the sc_dict cell) and the sc_dict cell in the image:
     target_run+0x9c8 mv a0,s10 ; li a1,0 ; jal want_inf                                                          (au16F_s0)
     target_run+0x9d4 li s4,2 ; bnez a0 ; [j +0x35f0] ; mv s2,a0 ; ld a0,416(s1) ; ld a1,1240(a0) ; bnez a1 ;
                      [j +0x35f0] ; lui a2,0x8 ; li a3,1 ; mv a0,s10 ; jal stage_bytes                            (au16F_s1)
     target_run+0xa04 ld a1,416(s1) ; ld a1,1240(a1) ; mv s3,a0 ; sext.w a2,a0 ; mv a0,s2 ; jal inflateSetDictionary (au16F_s2)
     target_run+0xa1c mv s4,a0 ; auipc+add a1 = fmt ; mv a0,s10 ; mv a2,s3 ; mv a3,s4 ; jal dsl_note               (au16F_s3)
     target_run+0xa38 mv a0,s10 ; mv a1,s2 ; jal note_msg                                                         (au16F_s4)
     target_run+0xa44 snez s4,s4 ; j +0x35f0                                                                      (au16F_s5)
   Footprint (rng) facts, one per access: rng RNG (S1 + 416) 8 (the slot, in fpA's stack range) and rng RNG AddrAU.img_lo
   (AddrAU.img_hi - img_lo) (the sc_dict cell, image data), as          's ASan A_A16_walk sdA_s2 / sdA_s3. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition AU16_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x9c8)).       (** = op-table word 16 = ArmStmtA.A_ARM_ENTRY 16 *)
Definition AU16_RET_WI : Z := (addr! (AddrAU.f_target_run + 0x9d4)).      (** ra of the jal want_inf *)
Definition AU16_RET_STAGE : Z := (addr! (AddrAU.f_target_run + 0xa04)).   (** ra of the jal stage_bytes *)
Definition AU16_RET_ISD : Z := (addr! (AddrAU.f_target_run + 0xa1c)).     (** ra of the jal inflateSetDictionary *)
Definition AU16_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0xa38)).    (** ra of the jal dsl_note *)
Definition AU16_RET_MSG : Z := (addr! (AddrAU.f_target_run + 0xa44)).     (** ra of the jal note_msg *)
Definition AU_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35f0)).         (** the tail = acct_tailK_r2.A_TAIL_GENERIC *)
Definition AU16_FMT : Z := (addr! (AddrAU.p_target_run__a20 + 388)).      (** .rodata "inf_setdict n=%lu rc=%d\n" (auipc at +0xa20) *)

(** (my UBSan walk's snez_rcU, image free) a nonzero int rc read as a u64 is nonzero *)
Lemma snez_rcAU : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = (if rcz =? 0 then 0 else 1).
Proof.
  intros rcz RC. destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
  change 18446744073709551616 with (2 ^ 64).
  assert (0 < rcz mod 2 ^ 64).
  { destruct (Z.lt_ge_cases rcz 0).
    - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia].
Qed.

Section Seg16AU.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** target_run+0x9c8: want_inf(V, NULL) *)
  Lemma au16F_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz AU16_RET_WI) x2 x3 x4 x5 x6 x7 x8 x9 x26 (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_want_inf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU16_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU16_ENTRY, AU16_RET_WI in *.
    (* mv a0,s10 ; li a1,0 ; jal want_inf *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** target_run+0x9d4: back from want_inf (a0 = the stream word): s4 := 2 ; the two NULL tests (s, sc_dict) ;
      stage_bytes(V, sc_dict, 32768, K_RAW) *)
  Lemma au16F_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 B pv sdict : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 424 <= 2^64 -> AddrAU.img_lo <= B + 1240 -> B + 1248 <= AddrAU.img_hi -> 0 <= B ->
    0 <= pv < 2^64 -> 0 <= sdict < 2^64 ->
    rw_cells psegs m (S1 + 416) [C8 (wz B)] -> rw_cells psegs m (B + 1240) [C8 (wz sdict)] ->
    rng RNG (S1 + 416) 8 -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (* s = NULL: the accounting tail with rc 2 *)
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AU_ACCT) fc None m (seg_rom psegs))) ->
    (* sc_dict = NULL: the accounting tail with rc 2 *)
    (pv <> 0 -> sdict = 0 ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz B) (wz sdict) x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AU_ACCT) fc None m (seg_rom psegs))) ->
    (* both live: at stage_bytes's entry *)
    (pv <> 0 -> sdict <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz AU16_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 (wz S1) x26 (wz sdict)
                                 (wz 32768) (wz 1) x14 x15 x16 x17 (wz pv) x19 (wz 2) x21 x22 x23 x24 x25 x26
                                 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_stage_bytes) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU16_RET_WI) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S1R S1B BL BH B0 PVR SDR SB SD RS RI KS0 KS1 KC.
    unfold AU16_RET_WI, AU16_RET_STAGE, AU_ACCT in *.
    (* li s4,2 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B1. try clear B1. (* j +0x35f0 *) zstep. exact (KS0 eq_refl).
    - brF_t B1. try clear B1.
      (* mv s2,a0 ; ld a0,416(s1) ; ld a1,1240(a0) ; bnez a1 *)
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec sdict 0) as [DZ|DNZ].
      + subst sdict. brF_f B2. try clear B2. (* j +0x35f0 *) zstep. exact (KS1 PNZ eq_refl).
      + brF_t B2. try clear B2.
        (* lui a2,0x8 ; li a3,1 ; mv a0,s10 ; jal stage_bytes *)
        zstep. zstep. zstep. zstep. exact (KC PNZ DNZ).
  Qed.

  (** target_run+0xa04: back from stage_bytes (n in a0): a1 := sc_dict ; s3 := n ; a2 := (uInt) n ; a0 := s ;
      jal inflateSetDictionary *)
  Lemma au16F_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 B sdict n : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 424 <= 2^64 -> AddrAU.img_lo <= B + 1240 -> B + 1248 <= AddrAU.img_hi -> 0 <= B ->
    0 <= sdict < 2^64 -> 0 <= n <= 32768 ->
    rw_cells psegs m (S1 + 416) [C8 (wz B)] -> rw_cells psegs m (B + 1240) [C8 (wz sdict)] ->
    rng RNG (S1 + 416) 8 -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz AU16_RET_ISD) x2 x3 x4 x5 x6 x7 x8 (wz S1) x18 (wz sdict)
                              (wz n) x13 x14 x15 x16 x17 x18 (wz n) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_inflateSetDictionary) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz n) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU16_RET_STAGE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S1R S1B BL BH B0 SDR NR SB SD RS RI K.
    unfold AU16_RET_STAGE, AU16_RET_ISD in *.
    (* ld a1,416(s1) ; ld a1,1240(a1) ; mv s3,a0 ; sext.w a2,a0 ; mv a0,s2 ; jal inflateSetDictionary *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    replace (n + 0) with n by lia. rewrite (swrap32_id n) by lia. exact K.
  Qed.

  (** target_run+0xa1c: back from inflateSetDictionary (rc in a0): s4 := rc ; dsl_note(V, fmt, n, rc) *)
  Lemma au16F_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (n rcw : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz AU16_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x26 (wz AU16_FMT) n rcw x14 x15 x16 x17
                              x18 n rcw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 rcw x11 x12 x13 x14 x15 x16 x17
                              x18 n x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU16_RET_ISD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU16_RET_ISD, AU16_RET_NOTE, AU16_FMT in *.
    (* mv s4,a0 ; auipc a0 ; add a1 = fmt ; mv a0,s10 ; mv a2,s3 ; mv a3,s4 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** target_run+0xa38: back from the note: note_msg(V, s) *)
  Lemma au16F_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz AU16_RET_MSG) x2 x3 x4 x5 x6 x7 x8 x9 x26 x18 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_note_msg) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU16_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU16_RET_NOTE, AU16_RET_MSG in *.
    (* mv a0,s10 ; mv a1,s2 ; jal note_msg *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** target_run+0xa44: back from note_msg: snez s4,s4 ; j +0x35f0 (acct_tailK_r2's generic entry, rc != 0 in s4) *)
  Lemma au16F_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz (if rcz =? 0 then 0 else 1)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_ACCT) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU16_RET_MSG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC K. unfold AU16_RET_MSG, AU_ACCT in *.
    (* snez s4,s4 *)
    zstep.
    rewrite (snez_rcAU rcz RC).
    (* j +0x35f0 *)
    zstep. exact K.
  Qed.
End Seg16AU.

(* ====== the arm top, under its own import list (the walk above keeps the walk list) ====== *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateCarDef InflateCarReq ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_notemsgS A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A16.   (* the row statement, RA-1 ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA MsgsTopA LibRepAP.
From Stdlib Require Znumtheory.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_inf_siteA_r2 stage_siteAo_r2 inflateSetDictionary_siteA_r2
  note_siteA_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A ArmKitM1A ArmKitM2A A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Ltac zlenS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** the note's line and note_msg's (11-15 Both A_setdictA.v l.71-126;    ) *)
(* ===================================================================== *)
Lemma udigits_aux_lengthSD : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthSD : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthSD 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthSD : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthSD (- v)). pose proof (udecZ_lengthSD v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_lengthSD : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_lengthSD : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_lengthSD. reflexivity. Qed.

(** dsl.c "inf_setdict n=%lu rc=%d\n" *)
Lemma setdict_line_lenSD : forall n r,
  1 <= zlength (DslBytes.s "inf_setdict n="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl) <= 239.
Proof.
  intros n r. unfold zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_lengthSD n) as L1. pose proof (sdecZ_lengthSD r) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (udecZ n). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma setdict_line_bytesSD : forall n r,
  Forall (fun ch => 0 <= ch < 256) (DslBytes.s "inf_setdict n="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl).
Proof.
  intros n r. unfold DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.
Module SDLineA.
  Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zconvs.
  Lemma zline_inf_setdictSD : forall n rc, 0 <= n < 2^64 -> -2^31 <= rc < 2^31 ->
    renders ZF_inf_setdict_n [PA_lu n; PA_i rc]
      (DslBytes.s "inf_setdict n="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ rc ++ [10]).
  Proof. intros. pp_zline. Qed.
End SDLineA.

(** dsl_report's line is short; note_msg's line is one such line or "  msg none" *)
Lemma report_line_lenSD : forall what rc p, (length what <= 64)%nat -> 1 <= zlength (report_line what rc p) <= 239.
Proof.
  intros what rc p H. unfold report_line, zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii].
  pose proof (sdecZ_lengthSD rc). pose proof (udecZ_lengthSD (Z.of_N (lengthN p))). unfold udecN. rewrite hex16_lengthSD. lia.
Qed.
Lemma nm_line_lenSD : forall z, zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.nm_lineA z) <= 239.
Proof.
  intros z. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.nm_lineA. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - exact (proj2 (report_line_lenSD (DslBytes.s "  msg"%string) 0 (ZApiMisc.zmsg (zs_msg z))
                    ltac:(apply Nat.leb_le; vm_compute; reflexivity))).
Qed.

(** the meter across inflateSetDictionary: the table grown, one tick at most (11-15 l.129) *)
Lemma mf_isdA : forall (d : DS) bl n, d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + 1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 1 d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros d bl n Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** s->msg's shadow byte: the z_stream's shadow is zero over its 112 bytes (11-15 l.134) *)
Lemma shz0_at48A : forall (m : word -> option byte) pv, pv mod 8 = 0 -> 0 <= pv ->
  shz0 psegs m pv 112 -> u8ro psegs m (shadow_of (pv + 48)) [Z_to_bv 8 0].
Proof.
  intros m pv P8 P0 Z. unfold shz0 in Z.
  assert (N14 : nshz pv 112 = 14%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((pv + 112 - 1) / 8 - pv / 8 + 1) with 14 by (clear - P8 P0; Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N14 in Z. change (repeat (Z_to_bv 8 0) 14) with (repeat (Z_to_bv 8 0) 6 ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 7)
    in Z.
  pose proof (proj2 (proj1 (Mem.bytes_at_app _ _ _ _ _) Z)) as ZR.
  pose proof (proj1 (proj1 (Mem.bytes_at_app _ _ _ _ _) ZR)) as ZM.
  rewrite repeat_length in ZM. cbn [Z.of_nat Pos.of_succ_nat] in ZM.
  replace (shadow_of (pv + 48)) with (shadow_of pv + 6); [exact ZM|].
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. clear - P8 P0. Z.div_mod_to_equations. lia.
Qed.

(** the entry: op-table word 16 *)
Lemma AU16_ENTRY_arm : AU16_ENTRY = A_ARM_ENTRY 16.
Proof. vm_compute. reflexivity. Qed.

(** a site's stack room from the arm's (MemInvAo's ARM_STACK_A window): zero and writable shadow below sp *)
Lemma stk_room_subA {rc : runConstT} : forall (m : word -> option byte) sp STK STK', 0 < STK' <= STK -> STK <= sp -> sp <= 2^60 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK'
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK'.
Proof.
  intros m sp STK STK' H1 H2 H3 Z0 W0.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in *.
  split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact Z0]
         | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub psegs); [| | | | | exact W0]]; lia.
Qed.

(** the slot s1 + 416 (slot run 4's seventh word): the scratch statics' sc_dict base (slots_ctxA's ta_scd) *)
Lemma scd_slotA {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 416)
    [C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE)].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_scd s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  cbn [map] in R4.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_; _; _; _; _; _] _) R4) as [_ R4b].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4b) as [R416 _].
  rewrite E in R416. cbn [cells_size csize Nat.add] in R416.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R416.
  replace (ac_s1 F + 368 + Z.of_nat 48) with (ac_s1 F + 416) in R416 by lia. exact R416.
Qed.

(** V lies in the arm's fake frame, below ATOP (the stack lies above ATOP + 4096) *)
Lemma Vtop_A {rc : runConstT} : forall F, actx_okA F -> V_A F + A_V_SIZE <= ATOP.
Proof.
  intros F AOK. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
  pose proof (FKA _ INF) as BK.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
  pose proof (@ATOP_lo rc) as AL. unfold V_A in *. lia.
Qed.

(** the sites' meter (A_ksiteS.mfA) is ArmKit25A's mf, field by field *)
Lemma mf_of_mfA : forall k (d d' : DS),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d d'.
Proof. intros k d d' []. constructor; assumption. Qed.

(** (11-15 P_infO_lib.v:101; my DU U_A16 proof's mod64_mod32_gdO) *)
Lemma mod64_mod32SD : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** the grant's D-state facts across inflateSetDictionary's hook (11-15 P_setdictO.v l.146-182; my DU U_A16 proof l.399-424,
    here over the ASan D-state) *)
Lemma nodup_app_intro_sA : forall {A} (l1 l2 : list A), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
  List.NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|x l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|]. inversion N1 as [|x' l' NI N1']; subst. constructor.
  - intros H. apply in_app_or in H. destruct H as [H|H]; [exact (NI H)| exact (D x (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros y Hy; apply D; right; exact Hy].
Qed.
Lemma ids_ok_grant_sA : forall (nb bl : list (N * (aptrA * Z))) n0 n,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok bl n0 -> n0 <= n ->
  (forall b, In b (map fst nb) -> n0 <= Z.of_N b < n) -> List.NoDup (map fst nb) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (nb ++ bl) n.
Proof.
  intros nb bl n0 n [FA ND] Hn HB NDb. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (HB (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FA]. cbn. intros x Hx. lia.
  - rewrite map_app. apply nodup_app_intro_sA; [exact NDb| exact ND|].
    intros x Hx Hy. pose proof (HB x Hx) as B1. apply in_map_iff in Hy. destruct Hy as (y & <- & Hy).
    rewrite Forall_forall in FA. pose proof (FA y Hy). lia.
Qed.
Lemma dinv_hook_sA : forall (d : DS) bl n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok bl n -> d_alloc_n d <= n < 2^31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
Lemma mf_hookA : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** ZArmsD's return code of a library call, as target_run+0xa44's snez computes it *)
Lemma rc_okZ_casesSD : forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ r = if r =? 0 then 0 else 1.
Proof. intros r. reflexivity. Qed.

(* ===================================================================== *)
(** ** ARM 16, the fragment (                    srep_* / hp free, LIB := librepA over them, as the 11-15 arm)  *)
(* ===================================================================== *)
Section Arm16A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable srep_defA : mem -> (N -> option (aptrA * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option (aptrA * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list (aptrA * Z * Z) -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list (aptrA * Z * Z) -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA).
  (** the arm family's equation (11-15 l.170) *)
  Hypothesis Z16 : zstepD 16%N = ZArmsGen.op_inf_setdict (amallocD RESV) afreeD psa_so set_so_psa.
  (** the laws the accounting tail takes (acct_post_r2) *)
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIB.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIB.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  (** the sites (AU, at LIB / hp) *)
  Hypothesis want_inf_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt RESV LIB hp AI glob_shzA.
  Hypothesis stage_siteAo_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIB hp AI glob_shzA.
  Hypothesis inflateSetDictionary_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateSetDictionary_siteA_r2.inflateSetDictionary_siteA_r2_stmt RESV LIB hp AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis NMSG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.note_msg_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis ACCT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt LIB hp AI glob_shzA.
  (** the instance's inflate streams (11-15 l.217) and the msg texts (11-15 l.228-232) *)
  Hypothesis SREP_IA : forall m L HA pv z st,
    srep_infA m L HA pv z st <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m L HA pv z st.
  Hypothesis MSGB_A : forall m msg p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m -> 10 <= msg <= 27 ->
    In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg) ->
    0 < p /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m p (ZApiMisc.zmsg msg)).
  Hypothesis MSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.MsgsTopA.msgs_lawA glob_shzA.
  (** the B form's two model laws at 16 (   , as the DU twin's BK16 / BKK16) *)
  Hypothesis BK16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 16%N.
  Hypothesis BKK16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 16%N.

  (** an exit through the accounting tail target_run+0x35f0 (s4 = rcv, s6 = 16): the arm's post, by ACCT *)
  Lemma acct_exitA16 : forall F RNG RNG4 (d d4 : DS) m m4 s4 c4 rcv
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) FR fc,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA LIB hp AI glob_shzA F RNG4 16%N d d4 m m4 s4 c4 rcv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG4
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 16) rcv d4) s4
                    (fun r s' RNG' ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                       /\ arm_postA LIB hp AI glob_shzA F 16%N d m (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms'') ms')
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcv) (wz (Z.of_N 16)) s9 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC) fc None m4 (seg_rom psegs)).
  Proof.
    intros until fc. intros FPK PRE.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono;
      [exact (ACCT LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG4 16%N d d4 m m4 s4 c4 rcv
                ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc PRE)|].
    intros ms' G. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_goalA in G.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run RNG4 _
             (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 16) rcv d0)));
      [intros s0'; reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. split; [exact FPK| exact G].
  Qed.

  Theorem setdict_A_r2 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 16%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 S1T FP [c MC] PSL PSC DI ROOM ARS NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF3x & U2 & U1 & VR & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    unfold ARM_STACK_A in LOS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ROOM as (ROOM0 & PRG).
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 16%N d)
      with (zstepD 16%N d).
    rewrite Z16. unfold ZArmsGen.op_inf_setdict.
    change (ZArmsGen.want_inf (amallocD RESV) afreeD psa_so set_so_psa)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_infA RESV).
    unfold arm_regsA. rewrite <- AU16_ENTRY_arm.
    (* ==== target_run+0x9c8: want_inf(V, NULL) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (au16F_s0 FR fc _ RNG m). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    destruct (stk_room_subA m (ac_sp F) ARM_STACK_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A
                ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A in *; lia)
                ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) SZS0 SW0) as (SZWI & SWWI).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (want_inf_siteA_r2 F RNG d s m c LA LBL errv 0);
        first [ exact AOKs | exact FP | exact MO | exact DI | exact SMF0 | exact SMF3x | exact PRG | exact ROOM0 | exact ARS
              | exact ES1 | exact SZWI | exact SWWI | (left; reflexivity) | exact FRM
              | (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity])
              | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
    cbv beta. intros [w d2] st2 RNG2 ms2 (FPLE2 & PO2).
    cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2
                     & PR2 & DI2 & MF2 & WVW & HNC & WRES).
    rewrite (MState.ret_pc_even AU16_RET_WI)
      by (unfold AU16_RET_WI; first [lia | reflexivity]).
    (* ==== t <- tget ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 _ (fun d0 => (d_t d0, d0)));
      [intros s0'; reflexivity|].
    cbn [fst snd].
    (* ---- re-open at m2; the frame facts from want_inf's presFA ---- *)
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d2 st2 m2 c2) MC2)
      as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2 & MI2
                       & STK2 & AUX2 & RT2 & SZS2 & SW2 & SZV2 & GS2 & VH2 & PEN2).
    pose proof (Vtop_A F AOK) as VT.
    assert (S1T47 : ac_s1 F + 536 <= 2^47) by lia.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha HV; unfold winVA in HV; unfold ARM_STACK_A in LOS; lia).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha HV; unfold winVA, V_A, A_V_OFF in HV; lia).
    assert (PR02 : presFA AI F (winVA F) m m2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR2].
      intros x [X|[X _]]; [exact X| exfalso; exact (X eq_refl)]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m m2 ES1 S1T47 NWs PR02 PSL)
      as PSL2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m m2 AOK ES1 S1T47 NWs NWf
                  PR02 PSC) as PSC2.
    assert (PRA2 : presFA AI F (winArmA F) m m2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR02].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
    assert (FP2 : fpA F RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG2 RNG _ _ m AOKs HP FPLE2 FP).
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FFK2 & FV2 & FVS2 & FFR2 & FFRS2).
    assert (AF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact (mf_of_mfA _ _ _ MF2)|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
    (* ---- the statics: sc_dict's base slot and cell ---- *)
    pose proof (scd_slotA F m2 PSL2) as SD416.
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                        & C1 & C2 & C3 & C4 & B1 & B2 & B3).
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA2 LBL2 m2 _ HP2 IN3L) as (Z1 & Z2 & Z3).
    unfold ab3_addr, ab3_size in Z1, Z2, Z3. cbn [fst snd] in Z1, Z2, Z3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Z1.
    assert (Z1' : AddrAU.img_hi <= A3) by lia. clear Z1.
    assert (C3' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE + 1240) [C8 (wz (A3 + 16))]).
    { replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE + 1240) with AddrAU.d_sc_dict
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; reflexivity). exact C3. }
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    (* ==== target_run+0x9d4: s4 := 2 ; the NULL tests ; stage_bytes(V, sc_dict, 32768, K_RAW) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (au16F_s1 FR2 fc2 _ RNG2 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE
              pv (A3 + 16) m2);
      [ lia | lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia
      | exact PVR | lia | exact SD416 | exact C3'
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]
      | exact FIMG2 | | | ].
    - (* ===== want_inf gave NULL: the accounting tail with rc 2 ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd]. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      change DSL_SKIP with 2.
      change (wz AU_ACCT) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC).
      eapply (acct_exitA16 F RNG RNG2 d d2 m m2 st2 c2 2); [exact FPLE2|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      refine (conj AOK (conj ES1 (conj S1T (conj FP2 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC2 (conj PSL2 (conj PSC2
                (conj PRA2 (conj DI2 (conj AF2 FRM2))))))))))))))); lia.
    - (* sc_dict = NULL: impossible (it points into the arena) *)
      intros _ SZ. exfalso. lia.
    - (* ===== the stream at pv: stage, inflateSetDictionary, the note, note_msg ===== *)
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite T3. cbn [negb].
      pose proof ROOM0 as (RM1 & RM2 & RM3).
      (* ==== d <- stage SC_DICT K_RAW (sp = ac_sp F) ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (stage_siteAo_r2 F RNG2 d2 st2 m2 c2 LA2 LBL2 errv2 2%nat (A3 + 16) K_RAW (ac_sp F));
          [ exact AOKs | exact FP2 | exact MO2 | exact DI2
          | rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_prog _ _ _ MF2); exact PRG
          | lia | exact C3 | lia | left; reflexivity
          | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A; lia | lia
          | clear - A32; Z.div_mod_to_equations; lia
          | vm_compute; reflexivity | exact FRM2 ]. }
      cbv beta. intros [inb d3] st3 RNG3 ms3 (FPLE3 & ES3 & PO3). subst st3.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_postAo in PO3. cbv beta iota in PO3.
      destruct PO3 as (y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & FR3 & fc3 & m3 & c3 & -> & FRM3 & MO3
                       & EH3 & EA3 & DK3 & MF23 & DI3 & ILEN & IBY & DICTB3 & PR23 & MU3 & WM3).
      cbn [fst snd].
      rewrite (MState.ret_pc_even AU16_RET_STAGE)
        by (unfold AU16_RET_STAGE; first [lia | reflexivity]).
      pose proof DK3 as (KP3 & KC3 & KF3 & KH3 & KT3 & KA3 & KB3 & KS3 & KN3 & KO3 & KW3 & KD3 & KTe3 & KL3 & KB3').
      change (Z.of_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.scr_capA 2)) with 32768 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      assert (NR : 0 <= zlength inb <= 32768) by (pose proof (ZIface.zlength_nonneg inb); zlenS; lia).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ FPLE3) as FPK23.
      assert (FP3 : fpA F RNG3)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG2 RNG3 RNG2 _ _ m2 AOKs HP2 FPK23 FP2).
      pose proof FP3 as (FSTK3 & FSTKS3 & FIMG3 & FIMGS3 & FFK3 & FV3 & FVS3 & FFR3 & FFRS3).
      pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & SPC3 & MI3
                         & STK3 & AUX3 & RT3 & SZS3 & SW3 & SZV3 & GS3 & VH3 & PEN3).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m2 m3 ES1 S1T47 NWs PR23 PSL2)
        as PSL3.
      pose proof (scd_slotA F m3 PSL3) as SD416'.
      assert (C3m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 AddrAU.d_sc_dict [C8 (wz (A3 + 16))]).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact C3| exact MU3| exact WM3|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A.
        cbn [cells_size csize Nat.add OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from]. unfold V_A, A_V_OFF in *. lia. }
      (* ==== target_run+0xa04: a1 := sc_dict ; inflateSetDictionary(s, sc_dict, (uInt) n) ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (au16F_s2 FR3 fc3 _ RNG3 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE
                (A3 + 16) (zlength inb) m3);
        [ lia | lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia
        | lia | exact NR | exact SD416'
        | replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE + 1240) with AddrAU.d_sc_dict
            by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; reflexivity); exact C3m
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]
        | exact FIMG3 | ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* ==== inflateSetDictionary: my AU site ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      assert (PWS3' : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWS2).
      rewrite <- PWS3'.
      assert (IN3B3 : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p3) A3 32784)
                         (map to_ablock (ac_lb F ++ LA2 ++ LBL2) ++ ac_fk F)).
      { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p3) A3 32784) with (to_ablock (p3, A3, 32784)).
        apply in_or_app; left; apply in_map; exact IN3L. }
      destruct (stk_room_subA m3 (ac_sp F) ARM_STACK_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ISDW_STACK_A
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ISDW_STACK_A,
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK; lia)
                  ltac:(unfold ARM_STACK_A; lia) ltac:(lia) SZS3 SW3) as (SZISD & SWISD).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (inflateSetDictionary_siteA_r2 F RNG3 d3 st2 m3 c3 LA2 LBL2 errv2 slot hnv z ist (A3 + 16) inb);
          [ exact AOKs | exact FP3 | exact MO3 | exact DI3 | exact SLT | rewrite KH3; exact NTH2 | exact C3m | exact DICTB3 | exact IBY
          | exact ILEN
          | intros P' n' H1 H2 H3; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ p3 A3 32784 P' n'
                                            HP3 IN3B3); lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateSetDictionary_siteA_r2.ZI2_TICKS_A_r2;
            pose proof (vw_alloc_n _ WF3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_alloc_n _ _ _ MF2);
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in RM2; lia
          | exact ARS
          | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
          | exact U1 | exact ES1 | exact SZISD | exact SWISD
          | vm_compute; reflexivity | exact FRM3 ]. }
      cbv beta. intros [[ist' zr] d4] st4 RNG4 ms4 (FPLE4 & PO4).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateSetDictionary_siteA_r2.isdA_postA in PO4. cbv beta iota in PO4.
      destruct PO4 as (u0 & u1 & u2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & nb & -> & FRM4 & RCR
                       & ED4 & AN4 & NBF & NBND & MC4 & PR34).
      cbn [fst snd].
      rewrite (MState.ret_pc_even AU16_RET_ISD)
        by (unfold AU16_RET_ISD; first [lia | reflexivity]).
      (* ==== hstore slot K_INF (zr_strm zr, st') hn: my site's MemInvAc is at the re-filed state ==== *)
      unfold ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_modify_bind. cbv beta.
      set (d5 := sd_h d4 _) in *.
      (* ---- the D-states: the hook's grant (d4), the slot re-filed (d5); the meter ---- *)
      assert (MF02 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d d3).
      { replace 1 with (1 + 0) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
          [exact (mf_of_mfA _ _ _ MF2)| exact (mf_of_mfA _ _ _ MF23)| lia| lia]. }
      assert (PC3 : d_pc d3 <= d_fe d3) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF02).
      assert (ZT3 : d_alloc_n d3 + 2 < 2^31).
      { pose proof (vw_alloc_n _ WF3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_alloc_n _ _ _ MF2);
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_alloc_n _ _ _ MF23);
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in RM2; lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateSetDictionary_siteA_r2.ZI2_TICKS_A_r2 in AN4.
      assert (DI4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d4).
      { rewrite ED4. apply dinv_hook_sA; [exact DI3| | lia].
        eapply ids_ok_grant_sA; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_ids _ DI3)| lia| exact NBF| exact NBND]. }
      assert (MF34 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 2 d3 d4).
      { rewrite ED4. apply mf_hookA; [lia| exact PC3| lia]. }
      assert (DI5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d5).
      { subst d5. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv;
          [exact DI4| reflexivity| unfold K_INF; lia| exact HNR]. }
      assert (MF05 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 3 d d5).
      { replace 3 with (1 + 2 + 0) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
          [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MF02| exact MF34| lia| lia]
          | subst d5; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_mf0; exact MF34| lia| lia]. }
      assert (PC5 : d_pc d5 <= d_fe d5) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF05).
      assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF05).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
        lia. }
      assert (FP4 : fpA F RNG4)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG3 RNG4 RNG4 _ st4 m4 _
                    AOKs MC4 FPLE4 FP3).
      (* ==== target_run+0xa18: dsl_note("inf_setdict n=%lu rc=%d\n", n, rc) (         's AU note site) ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (au16F_s3 FR4 fc4 _ RNG4 (wz (zlength inb)) (wz (zr_rc zr)) m4).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (note_siteA_r2 F RNG4 d5 st4 m4 c3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_setdict_n _
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (zlength inb);
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                  AU16_FMT (ac_sp F) []);
          [ exact AOKs | exact FP4 | exact MC4
          | first [exact SMF0 | exact SMF3x | exact SMF32] | first [exact SMF3x | exact SMF0 | exact SMF32]
          | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
          | clear - A32; Z.div_mod_to_equations; lia
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA app];
            rewrite !Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32SD;
            split; [split; [zlenS; lia| apply Z.mod_small; try change (bv_modulus 64) with (2^64); zlenS; lia]|];
            split; [split; [exact RCR| reflexivity]| exact I]
          | unfold DslZlib.nl; apply SDLineA.zline_inf_setdictSD; [zlenS; lia| exact RCR]
          | vm_compute; reflexivity
          | apply setdict_line_lenSD | apply setdict_line_bytesSD | lia | exact FRM4 ]. }
      cbv beta. intros [[] d5n] st5 RNG5 ms5 (FPLE5 & PO5).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO5.
      destruct PO5 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & FR5 & fc5 & m5 & -> & FRM5
                       & Ed5 & MC5 & PR45 & MU5 & WM5 & KP5).
      cbn [snd] in Ed5. subst d5n. cbn [fst snd]. cbv beta.
      match type of MC5 with context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l _] =>
        set (l1 := l) in * end.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l1 d5)
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5) in *.
      match type of MC5 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc _ _ _ _ _ _ _ _ _ ?c =>
        set (c5 := c) in * end.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.vnote_d_pcfe true l1 d5) as (P5 & F5e & O5).
      assert (LL1 : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l1 <= 239) by (subst l1; apply setdict_line_lenSD).
      assert (DI5n : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5))
        by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv; [lia| lia| exact DI5]).
      assert (MF05n : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 4 d
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5)).
      { replace 4 with (3 + 1) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
          [exact MF05| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [lia| exact PC5]| lia| lia]. }
      assert (OB6 : d_out_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5) + 239 < 2^63)
        by (rewrite O5; lia).
      assert (FP5 : fpA F RNG5)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG4 RNG5 RNG5 _ st5 m5 _
                    AOKs MC5 FPLE5 FP4).
      (* ---- the stream's msg cell at m5: the slot's representation in the reopened invariant (11-15 l.714-764) ---- *)
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG5 _ st5 m5 _) MC5)
        as (LA5 & LBL5 & errv5 & MO5).
      pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & LR5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI5 & _ & _ & _ & _ & _ & _
                         & GLOB5 & _ & _).
      destruct LR5 as (HA5 & LX5).
      pose proof LX5 as (_ & (_ & SLR5) & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.vnote_d_same true l1 d5) as (_ & EH5 & _).
      assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
      { subst d5. cbn [d_h sd_h]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.nthN_set_nthN_sameA.
        rewrite (vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI4)). lia. }
      assert (PWS5 : pws c5 = pws c3) by (subst c5; reflexivity).
      pose proof (SLR5 (N.to_nat slot) ltac:(lia)) as SL5.
      rewrite <- !nthN_nth, PWS5, PWS3', EH5, NTH5 in SL5.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SL5. cbn [h_kind h_p h_n] in SL5.
      destruct SL5 as (_ & _ & ILA5 & SREP5).
      destruct ILA5 as ([[ps5 As5] ns5] & INsblk5 & EPV5 & SBSZ5).
      unfold ab3_addr, ab3_size in EPV5, SBSZ5. cbn [fst snd] in EPV5, SBSZ5.
      assert (INs5 : In (ps5, As5, ns5) (ac_lb F ++ LA5 ++ LBL5)).
      { apply in_or_app; right; apply in_or_app; left.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_lib_arenaA.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub. exact INsblk5. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA5 LBL5 m5 _ HP5 INs5) as (_ & _ & SB53).
      unfold ab3_addr, ab3_size in SB53. cbn [fst snd] in SB53.
      assert (IN5B : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap ps5) As5 ns5)
                        (map to_ablock (ac_lb F ++ LA5 ++ LBL5) ++ ac_fk F)).
      { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap ps5) As5 ns5) with (to_ablock (ps5, As5, ns5)).
        apply in_or_app; left; apply in_map; exact INs5. }
      apply SREP_IA in SREP5.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_hz,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_x_hz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz
        in SREP5.
      destruct SREP5 as (st5' & _ & S5 & W5 & h5 & ZS5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHZ5 & _ & _)).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA in ZS5.
      destruct ZS5 as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & ZM & MSG5) & _ & _ & _ & _ & _ & PV0 & PV8 & _).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ ps5 As5 ns5 (pv + 48) 8 HP5 IN5B
                  ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RQ48 & RQS48).
      assert (RS48 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG5 (shadow_of (pv + 48)) 1).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RQS48.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQS48| |];
          unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV0 PV8;
          Z.div_mod_to_equations; lia. }
      assert (MSGN : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0).
      { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.zmsg_infA in ZM. rewrite E in ZM.
        destruct ZM as [[_ ->]|[R _]]; [reflexivity| unfold MSG_NULL in R; lia]. }
      assert (MSGT : zs_msg (zr_strm zr) <> MSG_NULL ->
                     0 < ma /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m5 ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))).
      { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.zmsg_infA in ZM.
        destruct ZM as [[X _]|[R IN]]; [contradiction|].
        destruct (MSGB_A m5 _ ma MI5 R IN) as (P0 & K).
        destruct (MSGS m5 MI5 GLOB5 _ ma R IN) as (SZ & AW).
        split; [exact P0| exact (K SZ AW)]. }
      (* ==== target_run+0xa38: note_msg(V, s) (my A_notemsgS site) ==== *)
      rewrite (MState.ret_pc_even AU16_RET_NOTE)
        by (unfold AU16_RET_NOTE; first [lia | reflexivity]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (au16F_s4 FR5 fc5 _ RNG5 m5).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      rewrite PWS3'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NMSG F RNG5 _ st5 m5 c5 LA5 LBL5 errv5 (zr_strm zr) pv ma (ac_sp F));
          [ exact AOKs | exact FP5 | exact MO5
          | first [exact SMF0 | exact SMF3x | exact SMF32] | first [exact SMF3x | exact SMF0 | exact SMF32]
          | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; lia
          | lia
          | clear - A32; Z.div_mod_to_equations; lia
          | exact MSG5 | clear - PV8; Z.div_mod_to_equations; lia | lia
          | left; lia | lia
          | exact (shz0_at48A m5 pv PV8 ltac:(lia) SHZ5)
          | exact RQ48 | exact RS48
          | exact MSGN | exact MSGT
          | exact OB6 | exact FRM5 ]. }
      cbv beta. intros [[] d6n] st6 RNG6 ms6 (FPLE6 & PO6).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_nsiteSo.note_postAo in PO6.
      destruct PO6 as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & FR6 & fc6 & m6 & -> & FRM6
                       & Ed6 & MO6 & PR56 & MU6 & WM6 & KP6).
      cbn [snd] in Ed6. subst d6n. cbn [fst snd]. cbv beta.
      set (l2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.nm_lineA (zr_strm zr)) in *.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l2
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5))
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l2
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5)) in *.
      set (d6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l2
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5)) in *.
      assert (LL2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l2 <= 239) by (subst l2; apply nm_line_lenSD).
      assert (PC5n : d_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5)
                     <= d_fe (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5))
        by (rewrite P5, F5e; exact PC5).
      assert (DI6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d6)
        by (subst d6; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv; [exact LL2| exact OB6| exact DI5n]).
      assert (MF06 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 5 d d6).
      { subst d6. replace 5 with (4 + 1) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
          [exact MF05n| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [exact LL2| exact PC5n]| lia| lia]. }
      assert (AF6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d6).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact MF06|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
      pose proof (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG6 _ st6 m6 _)
                    (ex_intro _ LA5 (ex_intro _ LBL5 (ex_intro _ errv5 MO6)))) as MC6.
      assert (FP6 : fpA F RNG6)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG5 RNG6 RNG6 _ st6 m6 _
                    AOKs MC6 FPLE6 FP5).
      assert (FPK6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG6).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE2|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK23|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE4|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE5| exact FPLE6]. }
      (* ---- the window: V alone, from m to m6; the slots and the scratch statics kept ---- *)
      assert (PR06 : presFA AI F (winVA F) m m6).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR02|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR23|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR34|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR45| exact PR56]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m m6 ES1 S1T47 NWs PR06 PSL)
        as PSL6.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m m6 AOK ES1 S1T47 NWs NWf
                    PR06 PSC) as PSC6.
      assert (PRA6 : presFA AI F (winArmA F) m m6).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR06].
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
      assert (RCB : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ (zr_rc zr) <= 2)
        by (rewrite rc_okZ_casesSD; destruct (zr_rc zr =? 0); lia).
      (* ==== ret (rc_okZ rc); target_run+0xa44: snez s4,s4 ; j +0x35f0, the accounting tail (acct_post_r2) ==== *)
      rewrite (MState.ret_pc_even AU16_RET_MSG)
        by (unfold AU16_RET_MSG; first [lia | reflexivity]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      eapply (au16F_s5 FR6 fc6 _ RNG6 (zr_rc zr) m6); [exact RCR|].
      replace (if zr_rc zr =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ (zr_rc zr))
        by (symmetry; apply rc_okZ_casesSD).
      change (wz AU_ACCT) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC).
      eapply (acct_exitA16 F RNG RNG6 d d6 m m6 st6 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ (zr_rc zr)));
        [exact FPK6|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      refine (conj AOK (conj ES1 (conj S1T (conj FP6 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC6 (conj PSL6 (conj PSC6
                (conj PRA6 (conj DI6 (conj AF6 FRM6))))))))))))))); first [exact RCB| lia].
  Qed.
End Arm16A.

(* ===================================================================== *)
(** ** THE ROW (RA-1 edition 2): AU_A16_stmt at the instance LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA
       ZtRepA.tfpA / LibRepA.hpA. setdict_A_r2 above stays at the free srep_* / hp; here every Section hypothesis is the same
       text at the instance (SREP_IA is iff_refl there), and the B form comes by ArmBudA.arm_stmtAxB_of0 (as          's
       AU_A21_proof c5668190) *)
(* ===================================================================== *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section Arm16AI.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  Hypothesis Z16 : zstepD 16%N = ZArmsGen.op_inf_setdict (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis want_inf_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt RESV LIBA HPA AI glob_shzA.
  Hypothesis stage_siteAo_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis inflateSetDictionary_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateSetDictionary_siteA_r2.inflateSetDictionary_siteA_r2_stmt RESV LIBA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NMSG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.note_msg_siteAo_stmt LIBA HPA AI glob_shzA.
  Hypothesis ACCT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis MSGB_A : forall m msg p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m -> 10 <= msg <= 27 ->
    In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg) ->
    0 < p /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m p (ZApiMisc.zmsg msg)).
  Hypothesis MSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.MsgsTopA.msgs_lawA glob_shzA.
  Hypothesis BK16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 16%N.
  Hypothesis BKK16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 16%N.

  Theorem AU_A16_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A16.AU_A16_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A16.AU_A16_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK16| exact BKK16|].
    eapply setdict_A_r2; first [eassumption | exact (fun _ _ _ _ _ _ => iff_refl _)].
  Qed.
End Arm16AI.
