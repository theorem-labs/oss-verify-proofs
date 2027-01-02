(*                      (                              ; AU_A01 row holder          ;                          , no global
   wmono; ED.2              ,           YES       ): THE TAIL of AU arm 1 (OP_COMPRESS), module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A01_tail, lemma tail01, in the shape of          's Pf/AU_A26_tail.tail26
   and          's Sp/A2_tailAU.a2_tailAU. ENTRY =          's Sp/A1_callA END (au01_r2 / au01_r1's premise state at f_dsl_note,
   ra = AU1_RET_N, the note "compress lvl=%d in=%lu\n"); EXIT = the accounting continuation at k = 1.
   ED.2 (                          ): Section hypothesis HEAPFK (word for word Sp/A2_tailAU.v l.95-97) and, after arm_room d,
   0 < zlength (d_prog d) and aresv_ok (ac_L F) RESV (keep's premises; the top has both from arm_stmtAxB).
   PROVED over                    alone (the walk                          placed there): note 1 (Sites.note_siteA_r2), au01_k,
   then dsl_report "  out" (Sites.report_siteGP_r2), au01_kp, keep (Sp.A_ksiteS) or the note "  rc=%d dlen=%lu\n"; end01:
   au01_x and the clamp (Sites.acct_post_r2.acct_post_clamp_r2A). Print Assumptions: the 13 primitives (Pf/Chk_AU_A01_tail).
   Symbol + offset only. *)
(* ---- the two note lines of arm 1's model are 1 .. 239 bytes long and bytes (BEFORE the image imports, as          's
        Sp/A2_tailAUe: A26_linesA's tactics see the names they were written over) ---- *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
Import -(notations) ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import A26_linesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A1_modelA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma a1_line1_okAU : forall lvl n, 1 <= zlength (A1_modelA.a1A_line1 lvl n) <= 239
  /\ Forall (fun ch => 0 <= ch < 256) (A1_modelA.a1A_line1 lvl n).
Proof. intros. unfold A1_modelA.a1A_line1. split; [line_len26| line_bytes26]. Qed.
Lemma a1_line2_okAU : forall rc dl, 1 <= zlength (A1_modelA.a1A_line2 rc dl) <= 239
  /\ Forall (fun ch => 0 <= ch < 256) (A1_modelA.a1A_line2 rc dl).
Proof. intros. unfold A1_modelA.a1A_line2. split; [line_len26| line_bytes26]. Qed.

(* ---- the tail ---- *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL A1_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA ShadowWrA StdioFilesA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA DslMonad DslRunD DslZlibD DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts Printf_zlines12 Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_hsiteA A_zallocA A_ksiteS A_ksiteA A_rsiteA A_sitesA
  AFpZoneA ArmTopKitA ASpKitW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmBandA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 report_siteGP_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A01_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A21_lib AU_A02_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A2_tailAUe A2_tailAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation CB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB.
#[local] Abbreviation C8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8.
#[local] Abbreviation C1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1.
#[local] Abbreviation cells_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module L21 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.
Module PR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.
Module T1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A2_tailAUe.
Module T2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A2_tailAU.
Module BA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.
Module HS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.
Module AZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.
Module KS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.
Module MA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module RA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_rsiteA.
Module FZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.
Module TK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.
Module KW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.
Module W1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Module TKr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.
Module SF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.
Module SH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.
Module SIO := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AFK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
Module FPZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.
Module ABy := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module EF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.
Module ASA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.
Module ZAD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.
Module MSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.
Module LM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.
Module FPm := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.
Module PM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module PZF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.
Module PZL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zlines12.
Ltac zl1t := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.
Local Ltac retpc01 X := rewrite (MSt.ret_pc_even X) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).

(** the poisoned byte li a0,-8 stores is 0xf8 (         's bv8_m8_f8,    ) *)
Lemma bv8_m8_f8_01 : Z_to_bv 8 (-8) = Z_to_bv 8 248.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(** the locals band's shadow starts with destLen's byte 0xf8 *)
Lemma fkband_head01 : SF.fkband_cells = C1 (Z_to_bv 8 248) :: skipn 1 SF.fkband_cells.
Proof. reflexivity. Qed.

(** destLen's word [B + 32, + 40) and the rest of the band [B + 40, B + 480): their shadow bytes *)
Lemma sh_band01 : forall B, 0 <= B -> B mod 32 = 0 ->
  SH.shadow_of (B + 32) = SH.shadow_of B + 4 /\ SH.shadow_of (B + 40) = SH.shadow_of B + 5
  /\ Z.of_nat (SH.nshz (B + 32) 8) = 1 /\ Z.of_nat (SH.nshz (B + 40) 440) = 55.
Proof.
  intros B B0 B32. rewrite !MA.shadow_of_div. rewrite !MA.nshz_val by lia.
  clear - B0 B32. repeat split; Z.div_mod_to_equations; lia.
Qed.

(** slot s1 + 80 is &destLen = F + 32 (the slot record's ta_dlen: run 1's word 10) *)
Lemma slot80_01 : forall F (m : mem), pslotsA F m -> rw_cells psegs m (ac_s1 F + 80) [C8 (wz (ac_fr F + 32))].
Proof.
  intros F m (s & SC & R1 & _).
  assert (E : SF.ta_dlen s = ac_fr F + 32)
    by (clear - SC; unfold slots_ctxA in SC; cbv zeta in SC; repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
  unfold SF.A_SLOT_RUN1, SF.slotsA_run1, SF.wcells in R1. cbn [map] in R1.
  pose proof (proj1 (ABy.rw_cells_app psegs m _ [_; _; _; _; _; _; _; _; _; _] _) R1) as [_ R1b].
  cbn [cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in R1b.
  apply PR.rw_cells_consA in R1b as [R80 _].
  rewrite E in R80. replace (ac_s1 F + 0 + Z.of_nat 80) with (ac_s1 F + 80) in R80 by lia. exact R80.
Qed.

Section TailAU01.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis report_siteGP_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt librep hp AI glob_shzA.
  Hypothesis KEEP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.keep_siteA_stmt RESV librep hp AI glob_shzA.
  Hypothesis acct_post_clamp_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt librep hp AI glob_shzA.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA librep.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA librep.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  (** ED.2: the allocator law of          's ASan A_A02_tail (      's A1_tailA): a live heap block lies apart from the fake
      region (the concrete allocator: ARepExt.AHEAP_P_hb_fake); word for word          's Sp/A2_tailAU.v l.95-97 *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m -> In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.

  (* ===================================================================== *)
  (** the walk pieces' context, the frame bundle and its carries *)
  (* ===================================================================== *)
  (** AU_A01_walk's context at the arm's footprint: slot base sp, the two statics bases, destLen's cell F + 32, its shadow
      byte shadow_of F + 4 *)
  Lemma ctx01 : forall F R D DO, actx_okA F -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F R -> 0 < D < 2^64 -> 0 < DO < 2^64 ->
    W1.au01_ctx R (ac_sp F) SF.A_SCI_BASE SF.A_SCO_BASE D DO (ac_fr F + 32) (SH.shadow_of (ac_fr F)).
  Proof.
    intros F R D DO AOK S1 S1TOP FP DR DOR.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [AB.ab_addr AB.ab_size] in BK. unfold AB.ablk, AB.AIMG_HI, AB.KLS in BK. unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    destruct SF.sc_bases as (EI & EO & _).
    assert (SF0 : SH.shadow_of (ac_fr F) = ac_fr F / 8 + SH.SHB) by apply MA.shadow_of_div.
    assert (IMG0 : 0 <= AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (SFB : SH.SHB <= SH.shadow_of (ac_fr F) /\ SH.shadow_of (ac_fr F) + 64 <= ac_lo F)
      by (rewrite SF0; unfold SH.SHB; clear - BK AL ALO IMG0 VSZ; Z.div_mod_to_equations; lia).
    unfold SH.SHB in SFB.
    clear FSTKS FIMGS FAKR FV FVS INB FKR FKA INF.
    unfold W1.au01_ctx.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [lia|].
    split; [eapply EF.rng_sub; [exact FSTK| lia| lia]|].
    split; [eapply EF.rng_sub; [exact FIMG| lia| lia]|].
    split; [eapply EF.rng_sub; [exact FIMG| lia| lia]|].
    split; [eapply EF.rng_sub; [exact FFR| lia| lia]|].
    eapply EF.rng_sub; [exact FFRS| lia| lia].
  Qed.

  (** target_run's fake frame: its block in ac_fk, its size, alignment; the frame below sp *)
  Lemma fr_facts01 : forall F, actx_okA F ->
    exists cf, In (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AFK.fk_fsize cf)) (ac_fk F)
      /\ 1128 <= AFK.fk_fsize cf /\ 0 <= ac_fr F /\ ac_fr F mod 32 = 0 /\ ac_fr F + 1128 <= ac_sp F.
  Proof.
    intros F AOK.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (BA.frA_facts F AOKs) as (cf & INF & FSZ & FBK & F8).
    pose proof AOK as (_ & _ & _ & _ & _ & FR32 & _).
    pose proof (TK.v_below_spA F AOK) as [VB _].
    exists cf. unfold AB.ablk, AB.AIMG_HI, AB.KLS in FBK.
    assert (IMG0 : 0 <= AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    unfold V_A, A_V_OFF, A_V_SIZE in VB.
    refine (conj INF (conj FSZ (conj _ (conj FR32 _)))); lia.
  Qed.

  (** destLen's word and its shadow byte through a presFA whose window misses the word *)
  Lemma word_presF01 : forall F (W : Z -> Prop) (m m' : mem) dl, actx_okA F ->
    (forall a, ac_fr F + 32 <= a < ac_fr F + 40 -> ~ W a) -> presFA AI F W m m' ->
    rw_cells psegs m (ac_fr F + 32) [C8 (wz dl)] -> rw_cells psegs m (SH.shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
    rw_cells psegs m' (ac_fr F + 32) [C8 (wz dl)] /\ rw_cells psegs m' (SH.shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)].
  Proof.
    intros F W m m' dl AOK NW P B S.
    destruct (fr_facts01 F AOK) as (cf & INF & FSZ & F0 & F32 & FSP).
    destruct (sh_band01 (ac_fr F) F0 F32) as (E32 & _ & N32 & _).
    split.
    - eapply (LF.rw_cells_presFA AI); [exact P| |exact B]. intros a Ha. change (Z.of_nat _) with 8 in Ha.
      right; right; left. eexists. split; [exact INF|]. cbn [AB.ab_addr AB.ab_size]. split; [lia| apply NW; lia].
    - eapply (LF.rw_cells_presFA AI); [exact P| |exact S]. intros a Ha. change (Z.of_nat _) with 1 in Ha.
      apply (LF.aclient_shadow_fk AI F W _ (ac_fr F + 32) 8 a INF); cbn [AB.ab_addr AB.ab_size].
      + lia.
      + lia.
      + clear - F32. Z.div_mod_to_equations. lia.
      + lia.
      + lia.
      + intros x Hx. apply NW. lia.
      + rewrite E32, N32. lia.
  Qed.

  (** the rest of the band [F + 40, F + 480) and its shadow through a presFA whose window misses it *)
  Lemma rest_presF01 : forall F (W : Z -> Prop) (m m' : mem) j, actx_okA F ->
    (forall a, ac_fr F + 40 <= a < ac_fr F + 480 -> ~ W a) -> presFA AI F W m m' ->
    rw_cells psegs m (ac_fr F + 40) [CB 440 j] -> rw_cells psegs m (SH.shadow_of (ac_fr F) + 5) (skipn 1 SF.fkband_cells) ->
    rw_cells psegs m' (ac_fr F + 40) [CB 440 j] /\ rw_cells psegs m' (SH.shadow_of (ac_fr F) + 5) (skipn 1 SF.fkband_cells).
  Proof.
    intros F W m m' j AOK NW P B S.
    destruct (fr_facts01 F AOK) as (cf & INF & FSZ & F0 & F32 & FSP).
    destruct (sh_band01 (ac_fr F) F0 F32) as (_ & E40 & _ & N40).
    split.
    - eapply (LF.rw_cells_presFA AI); [exact P| |exact B]. intros a Ha. change (Z.of_nat _) with 440 in Ha.
      right; right; left. eexists. split; [exact INF|]. cbn [AB.ab_addr AB.ab_size]. split; [lia| apply NW; lia].
    - eapply (LF.rw_cells_presFA AI); [exact P| |exact S]. intros a Ha. change (Z.of_nat _) with 55 in Ha.
      apply (LF.aclient_shadow_fk AI F W _ (ac_fr F + 40) 440 a INF); cbn [AB.ab_addr AB.ab_size].
      + lia.
      + lia.
      + clear - F32. Z.div_mod_to_equations. lia.
      + lia.
      + lia.
      + intros x Hx. apply NW. lia.
      + rewrite E40, N40. lia.
  Qed.

  (** the tail's frame bundle: the slots, the scratch runs, destLen's word = dl, the rest of the band, destLen's shadow byte
      unpoisoned, the rest of the shadow band *)
  Definition tb01 (F : actxA) (m : mem) (dl : Z) : Prop :=
    pslotsA F m /\ PR.scrkA F m
    /\ rw_cells psegs m (ac_fr F + 32) [C8 (wz dl)] /\ (exists j, rw_cells psegs m (ac_fr F + 40) [CB 440 j])
    /\ rw_cells psegs m (SH.shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)]
    /\ rw_cells psegs m (SH.shadow_of (ac_fr F) + 5) (skipn 1 SF.fkband_cells).

  Lemma tb01_presF : forall F (W : Z -> Prop) (m m' : mem) dl, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ W a) -> (forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ W a) ->
    presFA AI F W m m' -> tb01 F m dl -> tb01 F m' dl.
  Proof.
    intros F W m m' dl AOK S1 TOP NWs NWb P (PS & SK & DL & (j & B) & S4 & S5).
    destruct (word_presF01 F W m m' dl AOK ltac:(intros a Ha; apply NWb; lia) P DL S4) as (DL' & S4').
    destruct (rest_presF01 F W m m' j AOK ltac:(intros a Ha; apply NWb; lia) P B S5) as (B' & S5').
    exact (conj (LF.pslotsA_presFA AI F W m m' S1 TOP NWs P PS)
             (conj (T1.scrkA_presFA AI F W m m' AOK S1 TOP NWs P SK) (conj DL' (conj (ex_intro _ j B') (conj S4' S5'))))).
  Qed.

  (** the bundle through a site whose post keeps the client addresses outside V *)
  Lemma tb01_VA : forall F (m m' : mem) dl, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' -> tb01 F m dl -> tb01 F m' dl.
  Proof.
    intros F m m' dl AOK S1 TOP P T.
    pose proof (TK.v_below_spA F AOK) as [VB _].
    eapply tb01_presF; [exact AOK| exact S1| exact TOP| | | exact P| exact T];
      intros a Ha Hw; unfold winVA, V_A, A_V_OFF, A_V_SIZE in *; lia.
  Qed.

  (** the bundle at the call's END, from the call memory's frame facts and the two written cells *)
  Lemma tb01_init : forall F (m m1 : mem) dl j, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    pslotsA F m -> PR.scrkA F m -> rw_cells psegs m (ac_fr F + 40) [CB 440 j] ->
    rw_cells psegs m (SH.shadow_of (ac_fr F) + 5) (skipn 1 SF.fkband_cells) ->
    presFA AI F (fun a => winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 40) m m1 ->
    rw_cells psegs m1 (ac_fr F + 32) [C8 (wz dl)] -> rw_cells psegs m1 (SH.shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
    tb01 F m1 dl.
  Proof.
    intros F m m1 dl j AOK S1 TOP PS SK B S5 P DL S4.
    pose proof (TK.v_below_spA F AOK) as [VB _].
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ (winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 40))
      by (intros a Ha [Hw|Hw]; unfold winVA, V_A, A_V_OFF, A_V_SIZE in *; lia).
    assert (NWr : forall a, ac_fr F + 40 <= a < ac_fr F + 480 -> ~ (winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 40))
      by (intros a Ha [Hw|Hw]; unfold winVA, V_A, A_V_OFF, A_V_SIZE in *; lia).
    destruct (rest_presF01 F (fun a => winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 40) m m1 j AOK NWr P B S5) as (B' & S5').
    exact (conj (LF.pslotsA_presFA AI F _ m m1 S1 TOP NWs P PS)
             (conj (T1.scrkA_presFA AI F _ m m1 AOK S1 TOP NWs P SK) (conj DL (conj (ex_intro _ j B') (conj S4 S5'))))).
  Qed.

  (** after a note-shaped site (note, report): the opened invariant again, sc_out's block found again in the new list by its
      cell, the cell and the output kept (outside the note's write set: HEAPFK);          's Sp/A2_tailAU.after_noteA at any
      librep, without its frame bundle (   ) *)
  Lemma after_note01 : forall F RNG RNG' (d d' : DS) s s' (m m' : mem) c c' LA LBL errv p2 A2 (out : list Z),
    actx_okA F -> ac_s1 F = ac_sp F ->
    MA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> In (p2, A2, 16400) LA ->
    rw_cells psegs m AddrAU.d_sc_out [C8 (wz (A2 + 16))] ->
    LM.bytes_at psegs m (A2 + 16) (to_bytes out) -> zlength out <= 16384 ->
    MemInvAc librep hp AI glob_shzA F RNG' d' s' m' c' ->
    munch (NS.noteWA F (ac_sp F)) m m' -> wmono psegs m m' ->
    exists LA' LBL' errv' p2', MA.MemInvAo librep hp AI glob_shzA F RNG' d' s' m' c' LA' LBL' errv' /\ In (p2', A2, 16400) LA'
      /\ rw_cells psegs m' AddrAU.d_sc_out [C8 (wz (A2 + 16))] /\ LM.bytes_at psegs m' (A2 + 16) (to_bytes out).
  Proof.
    intros F RNG RNG' d d' s s' m m' c c' LA LBL errv p2 A2 out AOK ESP MO IN2 SCO OUTB OUTL MC' MU WM.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof MO as (V & REL & WF & CH & SCR & HP & _).
    fold (MA.LBa F LA LBL) in HP.
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (MA.In_LBa_l F LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    pose proof (AM.AI_block AI _ _ _ _ _ _ _ _ HP IN2B) as (_ & (B2K & _ & B2T & _) & _).
    unfold AB.ablk, AB.KLS, AB.AIMG_HI in B2K.
    pose proof (HEAPFK _ _ _ _ _ _ _ _ HP IN2B) as FK2.
    assert (INFB : In (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AFK.fk_fsize cf)) (MA.LBa F LA LBL))
      by (apply MA.In_LBa_fk; exact INF).
    pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INFB ltac:(discriminate)) as D2F.
    cbn [AB.ab_addr AB.ab_size] in D2F.
    pose proof (AM.AI_layout AI _ _ _ _ _ HP) as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    unfold AB.AIMG_HI in FKL1.
    assert (IMG0 : 0 <= AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (OLe : Z.of_nat (length out) <= 16384) by (zl1t; lia).
    pose proof (FKA _ INF) as BKF. cbn [AB.ab_addr AB.ab_size] in BKF.
    unfold AB.ablk, AB.KLS, AB.AIMG_HI in BKF.
    assert (SCI : AddrAU.d_sc_out + 8 <= AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (RSI : SIO.RSTDOUT + 232 <= AddrAU.img_hi /\ SIO.RSTDOUT_BUF + 1024 <= AddrAU.img_hi)
      by (split; unfold Z.le; vm_compute; discriminate).
    (* the cell and the output outside the note's write set *)
    assert (SCO' : rw_cells psegs m' AddrAU.d_sc_out [C8 (wz (A2 + 16))]).
    { eapply rw_cells_transport; [exact SCO| exact MU| exact WM|].
      unfold NS.noteWA, AFK.FAKESZ. cbn [disjoint_from cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize].
      rewrite !MA.shadow_of_div. unfold SH.SHB, V_A, A_V_OFF in *.
      clear - FKL1 IMG0 AL ALO ALS ESP BKF SCI VSZ. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (OUT' : LM.bytes_at psegs m' (A2 + 16) (to_bytes out)).
    { eapply bytes_at_transport; [exact OUTB| exact MU|]. unfold to_bytes; rewrite length_map.
      unfold NS.noteWA, AFK.FAKESZ in *. cbn [disjoint_from].
      rewrite !MA.shadow_of_div. unfold SH.SHB, V_A, A_V_OFF in *.
      clear - FK2 B2K B2T OLe D2F FKL1 FKL2 IMG0 AL AH ALO ALS AAB AB47 ESP VSZ BKF RSI.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    (* the new opened invariant and sc_out's block in its list *)
    destruct (proj1 (MA.MemInvAc_iff librep hp AI glob_shzA F RNG' d' s' m' c') MC') as (LA' & LBL' & errv' & MO').
    pose proof MO' as (_ & _ & _ & _ & SCR' & HP' & _).
    destruct SCR' as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA' & _ & COUT' & _).
    fold (MA.LBa F LA' LBL') in HP'.
    assert (IN2' : In (q2, B2, 16400) LA') by (rewrite ELA'; apply in_or_app; right; cbn; tauto).
    assert (IN2L' : In (q2, B2, 16400) (ac_lb F ++ LA' ++ LBL')) by (apply in_or_app; right; apply in_or_app; left; exact IN2').
    pose proof (MA.In_LBa_l F LA' LBL' _ IN2L') as IN2B'. unfold to_ablock in IN2B'. cbn [fst snd] in IN2B'.
    pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP' IN2B') as (B20 & _ & B2T').
    cbn [AB.ab_addr AB.ab_size] in B20, B2T'. unfold AB.AIMG_HI in B20.
    pose proof (HS.rw_cells_C8_eqHA m' _ _ _ SCO' COUT') as EW.
    apply (f_equal bv_unsigned) in EW.
    rewrite !MSt.unsigned_lit in EW by lia.
    assert (EB : B2 = A2) by lia. subst B2.
    exists LA', LBL', errv', q2.
    split; [exact MO'|]. split; [exact IN2'|]. split; [exact SCO'| exact OUT'].
  Qed.

  (** [end01]: +0x2c98 (keep's return) or +0x2cb4 (the failure note's return): AU_A01_walk.au01_x (s4 := (rc != 0), destLen's
      shadow byte poisoned again: the band's shadow back at fkband_cells; the invariant by ArmBandA.minvc_bandA), j +0x35e4,
      the clamp (acct_post_clamp_r2A), to the arm's post (         's Sp/A2_tailAUe.a2_endA's shape) *)
  Lemma end01 : forall (F : actxA) (RNG0 RNG : EF.footprint) (m00 m : mem) (d00 d4 : DS)
      (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc)
      (dl rcv K pc : Z) (s0 : word) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x25 x28 x29 x30 x31 : word),
    pc = W1.AU1_RET_KP \/ pc = W1.AU1_RET_FAIL ->
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) ->
    fpA F RNG0 -> FPZ.fpk (ac_L F) RNG0 RNG ->
    MemInvAc librep hp AI glob_shzA F RNG d4 s m c ->
    tb01 F m dl -> presFA AI F (winArmA F) m00 m ->
    DSt.d_n_ok d00 < DSt.d_budget d00 -> DSt.d_n_liberr d00 < DSt.d_budget d00 -> DSt.d_n_skip d00 < DSt.d_budget d00 ->
    ASA.dinv d4 -> KS.mfA K d00 d4 -> 0 <= K <= 64 -> -2^31 <= rcv < 2^31 -> FPm.frm0 fc ->
    EF.evtF psegs RNG
      (fun ms' => FPZ.fpk (ac_L F) RNG0 RNG
         /\ arm_postA librep hp AI glob_shzA F 1 d00 m00 (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
              (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 1) (ZAD.rc_okZ rcv) d4) s RNG ms')
      (MSt.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
            x5 x6 x7 s0 (wz (ac_sp F)) x10 x11 x12 x13 x14 x15 x16 x17
            x18 (wz rcv) x20 (wz (ac_fr F + 160)) (wz (Z.of_N 1)) (wz (SH.shadow_of (ac_fr F))) (wz 1) x25 (wz (V_A F)) (wz (V_A F + 576))
            x28 x29 x30 x31)
         FR (wz pc) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m d00 d4 s c dl rcv K pc s0 FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x25
           x28 x29 x30 x31 PC AOK ESP ETOP FP0 FPK MC (PS & SK & DLw & (j & B40) & SH4 & SH5) PR0 NOK NLE NSK DI MF K0 RC FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (FZ.fpA_fpk_minvc AI librep hp glob_shzA F RNG0 RNG RNG d4 s m c AOKs MC FPK FP0) as FP.
    destruct (proj1 (MA.MemInvAc_iff librep hp AI glob_shzA F RNG d4 s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    fold (MA.LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [AB.ab_addr AB.ab_size] in BK. unfold AB.ablk, AB.AIMG_HI, AB.KLS in BK. unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    assert (SF0 : SH.shadow_of (ac_fr F) = ac_fr F / 8 + SH.SHB) by apply MA.shadow_of_div.
    assert (IMG0 : 0 <= AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (SFB : SH.SHB <= SH.shadow_of (ac_fr F) /\ SH.shadow_of (ac_fr F) + 64 <= ac_lo F)
      by (rewrite SF0; unfold SH.SHB; clear - BK AL ALO IMG0 VSZ; Z.div_mod_to_equations; lia).
    unfold SH.SHB in SFB.
    (* ==== au01_x: snez s4,s3 ; li a0,-8 ; sb a0,4(s7) ; j +0x35e4 ==== *)
    eapply (W1.au01_x FR fc (ac_sp F) (V_A F) (ac_fr F) SF.A_SCI_BASE SF.A_SCO_BASE 1 1 (ac_fr F + 32) _ RNG m pc rcv
              (Z_to_bv 8 0));
      [ exact PC | exact (ctx01 F RNG 1 1 AOK ESP ETOP FP ltac:(lia) ltac:(lia)) | exact RC | exact MI | exact SH4 | ].
    intros m' MU WM MI' P4.
    rewrite bv8_m8_f8_01 in P4.
    set (Wb := [(SH.shadow_of (ac_fr F) + 4, SH.shadow_of (ac_fr F) + 5)]) in *.
    assert (BW : BA.bandA F Wb)
      by (unfold BA.bandA, Wb; apply Forall_cons; [cbn [fst snd]; right; lia| apply Forall_nil]).
    pose proof (BA.minvc_bandA librep hp AI glob_shzA LRF GSF F RNG d4 s m m' c Wb MC AOKs MU WM BW MI') as MC'.
    pose proof (BA.presFA_band_closeA AI F m m' AOKs (BA.presFA_bandA AI F RNG s LA LBL m m m' Wb HP AOKs MU WM BW)) as PRb.
    assert (DJs : disjoint_from Wb (ac_s1 F) 536) by (unfold Wb; cbn [disjoint_from]; lia).
    assert (DJh : disjoint_from Wb (SH.shadow_of (ac_s1 F)) 68).
    { unfold Wb; cbn [disjoint_from]. rewrite !MA.shadow_of_div in *. unfold SH.SHB in *.
      clear - SF0 ALO ALS ESP BK AL IMG0 VSZ. Z.div_mod_to_equations. lia. }
    assert (PS' : pslotsA F m') by exact (PR.pslotsA_munchA F m m' Wb PS MU WM DJs).
    assert (SK' : PR.scrkA F m')
      by (eapply PR.scrkA_munchA; [exact SK| exact MU| exact WM| lia| rewrite ESP; clear - A32; Z.div_mod_to_equations; lia
                                  | exact DJs| exact DJh]).
    assert (DLw' : rw_cells psegs m' (ac_fr F + 32) [C8 (wz dl)]).
    { eapply rw_cells_transport; [exact DLw| exact MU| exact WM|]. change (Z.of_nat _) with 8.
      unfold Wb; cbn [disjoint_from]. rewrite SF0. unfold SH.SHB. clear - BK AL AH IMG0 VSZ. Z.div_mod_to_equations. lia. }
    assert (B40' : rw_cells psegs m' (ac_fr F + 40) [CB 440 j]).
    { eapply rw_cells_transport; [exact B40| exact MU| exact WM|]. change (Z.of_nat _) with 440.
      unfold Wb; cbn [disjoint_from]. rewrite SF0. unfold SH.SHB. clear - BK AL AH IMG0 VSZ. Z.div_mod_to_equations. lia. }
    assert (SH5' : rw_cells psegs m' (SH.shadow_of (ac_fr F) + 5) (skipn 1 SF.fkband_cells)).
    { eapply rw_cells_transport; [exact SH5| exact MU| exact WM|]. change (Z.of_nat _) with 55.
      unfold Wb; cbn [disjoint_from]. lia. }
    assert (SHF' : rw_cells psegs m' (SH.shadow_of (ac_fr F) + 4) SF.fkband_cells).
    { rewrite fkband_head01. apply PR.rw_cells_joinA; [exact P4|]. eapply PR.rw_cells_eqaddrA; [exact SH5'| cbn; lia]. }
    assert (B448 : rw_cells psegs m' (ac_fr F + 32)
                     [CB 448 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes [C8 (wz dl); CB 440 j])]).
    { apply KW.rw_cells_as_CB; [| reflexivity]. apply PR.rw_cells_joinA; [exact DLw'|].
      eapply PR.rw_cells_eqaddrA; [exact B40'| cbn; lia]. }
    assert (PSC' : pscratchA F m').
    { destruct SK' as (R1 & R2 & R3 & R4 & Z1 & Wr1 & Z2 & Wr2 & Z3 & Wr3 & Z4 & Wr4).
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      split; [eexists; unfold SF.A_TR_LOCALS; exact B448|].
      split; [exact SHF'|]. split; [exact Z1|]. split; [exact Wr1|]. split; [exact Z2|]. split; [exact Wr2|].
      split; [exact Z3|]. split; [exact Wr3|]. split; [exact Z4| exact Wr4]. }
    (* ==== the clamp: +0x35e4 = acct_tailK_r2.A_TAIL_CLAMP ==== *)
    set (rcz := if rcv =? 0 then 0 else 1).
    assert (RZ : Z.min rcz 2 = ZAD.rc_okZ rcv)
      by (subst rcz; unfold ZAD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
    assert (EA : W1.AU1_TAIL = TKr.A_TAIL_CLAMP) by (unfold W1.AU1_TAIL, TKr.A_TAIL_CLAMP; reflexivity).
    rewrite EA, <- RZ.
    eapply EF.evtF_mono; [| intros ms'' H''; split; [exact FPK| exact H'']].
    pose proof (acct_post_clamp_r2A LRF LRV GSF ACIF ACIB F RNG 1%N d00 d4 m00 m' s c rcz x1 x5 x6 x7 s0 (wz (-8)) x11 x12 x13 x14
                  x15 x16 x17 x18 (wz rcv) x25 x28 x29 x30 x31 FR fc) as KA.
    unfold AP.acct_goalA, arm_regsA in KA. rewrite ESP in KA.
    apply KA; [subst rcz; destruct (rcv =? 0); lia|].
    unfold AP.acct_preA.
    split; [exact AOK|]. split; [exact ESP|]. split; [exact ETOP|]. split; [exact FP|].
    split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
    split; [subst rcz; destruct (rcv =? 0); lia|]. split; [cbn; lia|].
    split; [exact MC'|]. split; [exact PS'|]. split; [exact PSC'|].
    split; [eapply HS.presFA_transA; [exact PR0| exact PRb]|].
    split; [exact DI|]. split; [exact (T1.arm_frame_of_mfA d00 d4 K MF K0)| exact FRM].
  Qed.

  (** THE TAIL: from the note-1 call (the call piece's END) to the arm's post through the accounting tail +0x35e4.
      m00 / d: the arm's entry memory / D-state; m: the CALL memory (where the call's W01 window starts); m1 / d1: here.
      The frame facts the tail needs at the call memory m (the head delivers them): the slots, the scratch runs (A02.scrkA),
      and target_run's locals band and its shadow band without destLen's word [F + 32, + 40) and its shadow byte SB + 4,
      which the head / the call write (their values at m1 are premises). lvl / n / dl as the registers hold them; the top
      ties lvl := -1 + Z.of_N lv (compress2) or Z_DEFAULT_COMPRESSION (compress), n := zlength inb, dl := zlength out. *)
  Lemma tail01 : forall (F : actxA) (RNG RNG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d1 : DS)
      (s1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m00 m m1 : mem) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc)
      (LA LBL : list ablk3) (errv : word) (K lvl n rcv dl DO : Z) (out : list Z) (j40 : list byte)
      (s0 z5 z6 z7 z14 z15 z16 z17 x25 z28 z29 z30 z31 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_room d ->
    (* ED.2: keep's premises at the arm's entry state (arm_roomA's second conjunct; arm_stmtAxB's aresv_ok) *)
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    (* the invariant here, the model's state and its meter from the arm's entry *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG1 d1 s1 m1 c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA K d d1 -> 0 <= K <= 58 ->
    (* the frame at the CALL memory m, and across the call *)
    pslotsA F m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.scrkA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_fr F + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 440 j40] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 5) (skipn 1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) ->
    presFA AI F (fun a => winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 40) m m1 ->
    presFA AI F (winArmA F) m00 m1 ->
    (* destLen's word and its shadow byte (unpoisoned), the output bytes at sc_out's data (the statics cell holds DO) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 (ac_fr F + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dl)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 4) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 0)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz DO)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m1 DO (to_bytes out) -> Forall (fun b => 0 <= b < 256) out ->
    zlength out <= 16384 -> dl = zlength out ->
    -2^31 <= rcv < 2^31 -> -2^31 <= lvl < 2^31 -> 0 <= n < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG1
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A1_modelA.a1A_tailM RESV lvl n rcv out dl d1) s1
      (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
         (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
            /\ arm_postA librep hp AI glob_shzA F 1 d m00 (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                 (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 1) (fst p) (snd p)) s' RNG' ms'') ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_RET_N)
            (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) z5 z6 z7 s0 (wz (ac_sp F))
            (wz (V_A F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01_walk.AU1_FMT_C) (wz lvl) (wz n) z14 z15 z16 z17
            (wz n) (wz rcv) (wz lvl) (wz (ac_fr F + 32)) (wz (Z.of_N 1))
            (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F))) (wz 1) x25 (wz (V_A F)) (wz (V_A F + 576))
            z28 z29 z30 z31)
         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_note) fc None m1
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG RNG1 d d1 s1 m00 m m1 c LA LBL errv K lvl n rcv dl DO out j40 s0 z5 z6 z7 z14 z15 z16 z17 x25 z28 z29 z30 z31 FR fc
           AOK S1SP S1TOP FP FPK1 NOK NLE NSK ROOM PLP ARS MO1 DI1 MF1 KR PSL SCK B40 SH5 PRW PR01 DL1 SH41 SCO1 OUTB OUTR OUTL EDL
           RCR LVR NR FRM.
    subst dl.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF23 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof ROOM as (RM1 & RM2 & RM3).
    unfold ASA.ARM_OUT_MAX, ASA.ARM_NOTES_MAX, ASA.ARM_TICKS_MAX in RM2, RM3.
    pose proof (KS.mfa_out_bytes _ _ _ MF1) as MOB1. pose proof (KS.mfa_pc _ _ _ MF1) as MPC1.
    pose proof (KS.mfa_fe _ _ _ MF1) as MFE1. pose proof (KS.mfa_prog _ _ _ MF1) as MPG1.
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG1 d1 s1 m1 c)
      by (apply (proj2 (MA.MemInvAc_iff librep hp AI glob_shzA F RNG1 d1 s1 m1 c)); exists LA, LBL, errv; exact MO1).
    pose proof MO1 as (V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & _).
    fold (MA.LBa F LA LBL) in HP1.
    pose proof (AM.AI_layout AI _ _ _ _ _ HP1) as (_ & _ & TOP47 & _).
    assert (TOPS : ac_s1 F + 536 <= 2^47) by lia.
    pose proof (FZ.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG1 RNG1 d1 s1 m1 c AOKs MC1 FPK1 FP) as FP1.
    (* ---- sc_out's block from the invariant's scratch facts; DO is its data ---- *)
    destruct SCR1 as (_ & _ & _ & _ & LA0 & q1 & p2 & q3 & q4 & A1b & A2 & A3b & A4b & j1 & j2 & j3 & ELA & _ & COUT1 & _).
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (MA.In_LBa_l F LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP1 IN2B) as (B20 & _ & B2T).
    cbn [AB.ab_addr AB.ab_size] in B20, B2T. unfold AB.AIMG_HI in B20.
    assert (IMG0 : 0 <= AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (EDO : DO = A2 + 16).
    { pose proof (HS.rw_cells_C8_eqHA m1 _ _ _ SCO1 COUT1) as EW. apply (f_equal bv_unsigned) in EW.
      rewrite !Z_to_bv_unsigned in EW. unfold bv_wrap in EW. change (bv_modulus 64) with (2^64) in EW.
      pose proof (LM.bytes_at_bound psegs _ _ _ OUTB) as (DO0 & DOB).
      clear - EW DO0 DOB B20 B2T IMG0 AH. Z.div_mod_to_equations. lia. }
    subst DO. clear SCO1.
    assert (OL0 : 0 <= zlength out) by (zl1t; lia).
    (* ---- the frame bundle at the call's END ---- *)
    pose proof (tb01_init F m m1 (zlength out) j40 AOK S1SP TOPS PSL SCK B40 SH5 PRW DL1 SH41) as TB1.
    clear PSL SCK B40 SH5 PRW DL1 SH41.
    (* ==== note 1: "compress lvl=%d in=%lu\n" ==== *)
    unfold A1_modelA.a1A_tailM.
    set (l1 := A1_modelA.a1A_line1 lvl n).
    destruct (a1_line1_okAU lvl n) as (LL1 & LB1). fold l1 in LL1, LB1.
    assert (OB1 : DSt.d_out_bytes d1 + 239 < 2^63) by lia.
    apply HS.implMDA_bindD_cps.
    eapply IK.implMDA_mono.
    { eapply (note_siteA_r2 F RNG1 d1 s1 m1 c PZF.ZF_compress_lvl l1 [PM.PA_i lvl; PM.PA_lu n] W1.AU1_FMT_C (ac_sp F) []).
      - exact AOKs.
      - exact FP1.
      - exact MC1.
      - exact SMF0.
      - exact SMF3.
      - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply LM.bytes_at_nil. lia.
      - vm_compute. reflexivity.
      - cbn [NS.args_staticA NS.arg_staticA app].
        split; [split; [exact LVR| apply T2.rc_mod32A]|].
        split; [split; [lia| rewrite MSt.unsigned_lit by lia; reflexivity]| exact I].
      - unfold l1, A1_modelA.a1A_line1, nl. apply PZL.zline_compress; lia.
      - vm_compute. reflexivity.
      - exact LL1.
      - exact LB1.
      - exact OB1.
      - exact FRM. }
    cbv beta. intros [[] d6] s6 RNG6 ms6 [FPK6 NP6].
    unfold NS.note_postA in NP6.
    destruct NP6 as (n0 & n1 & n2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & ED6
                     & MC6 & PR16 & MU16 & WM16 & KP16).
    cbn [snd] in ED6, MC6 |- *. subst d6.
    retpc01 W1.AU1_RET_N.
    set (d6 := NS.vnote_dA true l1 d1) in *.
    assert (MF16 : KS.mfA 1 d1 d6) by (apply L21.vnote_dA_mf; [lia| lia]).
    assert (DI6 : ASA.dinv d6) by (apply L21.vnote_dA_dinv; [lia| exact OB1| exact DI1]).
    pose proof (KS.mfa_out_bytes _ _ _ MF16) as MOB6. pose proof (KS.mfa_pc _ _ _ MF16) as MPC6.
    pose proof (KS.mfa_fe _ _ _ MF16) as MFE6. pose proof (KS.mfa_prog _ _ _ MF16) as MPG6.
    assert (PC6 : DSt.d_pc d6 <= DSt.d_fe d6) by lia.
    assert (OB6 : DSt.d_out_bytes d6 + 239 < 2^63) by lia.
    assert (MF06 : KS.mfA (K + 1) d d6) by exact (T1.mfA_trans K 1 d d1 d6 MF1 MF16 ltac:(lia) ltac:(lia)).
    assert (FPK06 : FPZ.fpk (ac_L F) RNG RNG6) by (eapply FPZ.fpk_trans; [exact FPK1| exact FPK6]).
    destruct (after_note01 F RNG1 RNG6 d1 d6 s1 s6 m1 m6 c _ LA LBL errv p2 A2 out AOK S1SP MO1 IN2 COUT1 OUTB OUTL MC6 MU16 WM16)
      as (LA6 & LBL6 & errv6 & p26 & MO6 & IN26 & SCO6 & OUT6).
    pose proof (tb01_VA F m1 m6 _ AOK S1SP TOPS PR16 TB1) as TB6.
    assert (PR06 : presFA AI F (winArmA F) m00 m6)
      by (eapply HS.presFA_transA; [exact PR01| exact (LF.presFA_widen AI F _ _ m1 m6 (LF.winVA_arm F) PR16)]).
    pose proof (FZ.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG6 RNG6 _ s6 m6 _ AOKs MC6 FPK06 FP) as FP6.
    pose proof MO6 as (_ & _ & _ & _ & _ & HP6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _).
    fold (MA.LBa F LA6 LBL6) in HP6.
    pose proof TB6 as (PS6 & _ & DL6 & _).
    destruct (PR.arm2_slotsA F m6 PS6) as (_ & S424 & _ & _ & S368).
    pose proof (slot80_01 F m6 PS6) as S80.
    rewrite S1SP in S80, S424, S368.
    assert (SOUT6 : rw_cells psegs m6 (SF.A_SCO_BASE + 1216) [C8 (wz (A2 + 16))])
      by (destruct SF.sc_bases as (_ & EO & _); rewrite EO; exact SCO6).
    clear MO1 MC1 TB1 KP16 MU16 WM16.
    (* ==== +0x2c4c: rc = 0 and destLen <= 0x4000 -> report | else the failure note ==== *)
    apply AZ.implMDA_prefix.
    eapply (W1.au01_k FR6 fc6 (ac_sp F) (V_A F) (ac_fr F) SF.A_SCI_BASE SF.A_SCO_BASE 1 (A2 + 16) (ac_fr F + 32) _ RNG6 m6
              rcv (zlength out) (ac_fr F + 160));
      [ exact (ctx01 F RNG6 1 (A2 + 16) AOK S1SP S1TOP FP6 ltac:(lia) ltac:(lia)) | exact RCR | lia | exact MI6
      | exact S80 | exact S368 | exact DL6 | exact S424 | exact SOUT6 | | ].
    - (* ======== rc = Z_OK, destLen <= SC_OUT: dsl_report "  out", keep(V, K_ZBUF, sc_out, destLen), the end ======== *)
      intros R0 DLE. subst rcv. apply EF.evtF_done.
      assert (CT : ((0 =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool = true).
      { unfold Z_OK. change (Z.of_N SC_OUT) with 16384. apply andb_true_intro. split; [reflexivity| apply Z.leb_le; lia]. }
      rewrite CT. cbv beta iota.
      (* the output's slice as dsl_report takes it *)
      assert (IN26L : In (p26, A2, 16400) (ac_lb F ++ LA6 ++ LBL6))
        by (apply in_or_app; right; apply in_or_app; left; exact IN26).
      pose proof (MA.In_LBa_l F LA6 LBL6 _ IN26L) as IN26B. unfold to_ablock in IN26B. cbn [fst snd] in IN26B.
      destruct (T2.out_sliceA AI _ _ _ _ m6 p26 A2 (zlength out) HP6 IN26B ltac:(lia)) as (SZo & Ro & Ros).
      (* ==== dsl_report(V, "  out", 0, sc_out, destLen) ==== *)
      apply HS.implMDA_bindD_cps. apply HS.implMDA_bindD_cps.
      eapply IK.implMDA_mono.
      { eapply (report_siteGP_r2 F RNG6 d6 s6 m6 _ (DslBytes.s "  out"%string) out W1.AU1_W_out (A2 + 16) 0 (ac_sp F) (wz 0)).
        - exact AOKs.
        - exact FP6.
        - exact MC6.
        - exact SMF0.
        - exact SMF3.
        - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
        - lia.
        - clear - A32. Z.div_mod_to_equations. lia.
        - vm_compute. reflexivity.
        - vm_compute. discriminate.
        - lia.
        - rewrite MSt.unsigned_lit by lia. reflexivity.
        - exact OUTR.
        - exact OUT6.
        - exact SZo.
        - lia.
        - lia.
        - left. lia.
        - exact Ro.
        - exact Ros.
        - exact OB6.
        - exact FRM6. }
      cbv beta. intros [[] d7] s7 RNG7 ms7 [FPK7 NP7].
      unfold NS.note_postA in NP7.
      destruct NP7 as (r0 & r1 & r2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & r3 & r4 & r5 & r6 & FR7 & fc7 & m7
                       & -> & FRM7 & ED7 & MC7 & PR7 & MU7 & WM7 & KP7).
      cbn [snd] in ED7, MC7 |- *. subst d7.
      retpc01 W1.AU1_RET_REP.
      set (l2 := report_line (DslBytes.s "  out"%string) 0 out) in *.
      pose proof (RA.rpt_line_length (DslBytes.s "  out"%string) 0 out ltac:(vm_compute; discriminate)) as LL2.
      fold l2 in LL2.
      set (d7 := NS.vnote_dA true l2 d6) in *.
      assert (MF7 : KS.mfA 1 d6 d7) by (apply L21.vnote_dA_mf; [exact (proj2 LL2)| exact PC6]).
      assert (DI7 : ASA.dinv d7) by (apply L21.vnote_dA_dinv; [exact (proj2 LL2)| exact OB6| exact DI6]).
      pose proof (KS.mfa_pc _ _ _ MF7) as MPC7. pose proof (KS.mfa_fe _ _ _ MF7) as MFE7.
      pose proof (KS.mfa_prog _ _ _ MF7) as MPG7.
      assert (PC7 : DSt.d_pc d7 <= DSt.d_fe d7) by lia.
      assert (MF07 : KS.mfA (K + 1 + 1) d d7) by exact (T1.mfA_trans (K + 1) 1 d d6 d7 MF06 MF7 ltac:(lia) ltac:(lia)).
      assert (FPK07 : FPZ.fpk (ac_L F) RNG RNG7) by (eapply FPZ.fpk_trans; [exact FPK06| exact FPK7]).
      destruct (after_note01 F RNG6 RNG7 d6 d7 s6 s7 m6 m7 _ _ LA6 LBL6 errv6 p26 A2 out AOK S1SP MO6 IN26 SCO6 OUT6 OUTL
                  MC7 MU7 WM7) as (LA7 & LBL7 & errv7 & p27 & MO7 & IN27 & SCO7 & OUT7).
      pose proof (tb01_VA F m6 m7 _ AOK S1SP TOPS PR7 TB6) as TB7.
      assert (PR07 : presFA AI F (winArmA F) m00 m7)
        by (eapply HS.presFA_transA; [exact PR06| exact (LF.presFA_widen AI F _ _ m6 m7 (LF.winVA_arm F) PR7)]).
      pose proof (FZ.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG7 RNG7 _ s7 m7 _ AOKs MC7 FPK07 FP) as FP7.
      pose proof MO7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _).
      pose proof TB7 as (_ & _ & DL7 & _).
      assert (SOUT7 : rw_cells psegs m7 (SF.A_SCO_BASE + 1216) [C8 (wz (A2 + 16))])
        by (destruct SF.sc_bases as (_ & EO & _); rewrite EO; exact SCO7).
      clear MO6 MC6 KP7 MU7 WM7.
      (* ==== +0x2c84: keep's arguments ==== *)
      apply AZ.implMDA_prefix.
      eapply (W1.au01_kp FR7 fc7 (ac_sp F) (V_A F) (ac_fr F) SF.A_SCI_BASE SF.A_SCO_BASE 1 (A2 + 16) (ac_fr F + 32) _ RNG7 m7
                (zlength out));
        [ exact (ctx01 F RNG7 1 (A2 + 16) AOK S1SP S1TOP FP7 ltac:(lia) ltac:(lia)) | exact MI7 | exact SOUT7 | exact DL7 | ].
      apply EF.evtF_done.
      (* ==== keep(V, K_ZBUF, sc_out, destLen) ==== *)
      eapply IK.implMDA_mono.
      { eapply (KEEP F RNG7 d7 s7 m7 _ LA7 LBL7 errv7 K_ZBUF out (A2 + 16) (p27, A2, 16400) (ac_sp F) []).
        - exact AOKs.
        - exact FP7.
        - exact MO7.
        - exact DI7.
        - rewrite MPG7, MPG6, MPG1. exact PLP.
        - exact PC7.
        - exact ARS.
        - apply PR.rw_cells_nilA. lia.
        - cbn [cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Z.of_nat]. lia.
        - clear - A32. Z.div_mod_to_equations. lia.
        - unfold KILL_STACK_A, ARM_STACK_A. lia.
        - right. reflexivity.
        - exact OUTR.
        - zl1t. lia.
        - exact OUT7.
        - apply in_or_app; right; apply in_or_app; left; exact IN27.
        - unfold ab3_addr. cbn [fst snd]. lia.
        - unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
        - unfold W1.AU1_RET_KP. vm_compute. reflexivity.
        - exact FRM7. }
      cbv beta. intros [[] d8] s8 RNG8 ms8 [FPK8 KP8]. cbv beta iota delta [KS.keepA_postA] in KP8.
      destruct KP8 as (ra8 & t08 & t18 & t28 & a08 & a18 & a28 & a38 & a48 & a58 & a68 & a78 & t38 & t48 & t58 & t68 & FR8 & fc8
                       & m8 & c8 & -> & FRM8 & MC8 & FRC8 & PR78 & DI8 & MF78 & WR8).
      cbn [snd] in MC8, DI8, MF78 |- *.
      retpc01 W1.AU1_RET_KP.
      (* ==== ret (rc_okZ 0): +0x2c98, the end ==== *)
      apply HS.implMDA_retD'. cbv beta. cbn [fst snd].
      apply EF.evtF_done.
      eapply (end01 F RNG RNG8 m00 m8 d d8 s8 c8 (zlength out) 0 (K + 1 + 1 + 0) W1.AU1_RET_KP s0);
        [ left; reflexivity | exact AOK | exact S1SP | exact S1TOP | exact FP | eapply FPZ.fpk_trans; [exact FPK07| exact FPK8]
        | exact MC8 | exact (tb01_VA F m7 m8 _ AOK S1SP TOPS PR78 TB7)
        | eapply HS.presFA_transA; [exact PR07| exact (LF.presFA_widen AI F _ _ m7 m8 (LF.winVA_arm F) PR78)]
        | exact NOK | exact NLE | exact NSK | exact DI8
        | exact (T1.mfA_trans (K + 1 + 1) 0 d d7 d8 MF07 MF78 ltac:(lia) ltac:(lia)) | lia | lia | exact FRM8 ].
    - (* ======== rc not Z_OK (destLen <= SC_OUT always): the note "  rc=%d dlen=%lu\n", the end ======== *)
      intros NC y14. apply EF.evtF_done.
      assert (CF : ((rcv =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool = false).
      { unfold Z_OK. change (Z.of_N SC_OUT) with 16384.
        destruct (Z.eqb_spec rcv 0) as [R0|R0]; destruct (Z.leb_spec (zlength out) 16384) as [L0|L0]; try reflexivity.
        exfalso. exact (NC (conj R0 L0)). }
      rewrite CF. cbv beta iota.
      set (l2 := A1_modelA.a1A_line2 rcv (zlength out)).
      destruct (a1_line2_okAU rcv (zlength out)) as (LL2 & LB2). fold l2 in LL2, LB2.
      apply HS.implMDA_bindD_cps.
      eapply IK.implMDA_mono.
      { eapply (note_siteA_r2 F RNG6 d6 s6 m6 _ PZF.ZF_rc l2 [PM.PA_i rcv; PM.PA_lu (zlength out)] W1.AU1_FMT_RC (ac_sp F) []).
        - exact AOKs.
        - exact FP6.
        - exact MC6.
        - exact SMF0.
        - exact SMF3.
        - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
        - clear - A32. Z.div_mod_to_equations. lia.
        - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply LM.bytes_at_nil. lia.
        - vm_compute. reflexivity.
        - cbn [NS.args_staticA NS.arg_staticA app].
          split; [split; [exact RCR| apply T2.rc_mod32A]|].
          split; [split; [lia| rewrite MSt.unsigned_lit by lia; reflexivity]| exact I].
        - unfold l2, A1_modelA.a1A_line2, nl. apply PZL.zline_rc_dlen; lia.
        - vm_compute. reflexivity.
        - exact LL2.
        - exact LB2.
        - exact OB6.
        - exact FRM6. }
      cbv beta. intros [[] d7] s7 RNG7 ms7 [FPK7 NP7].
      unfold NS.note_postA in NP7.
      destruct NP7 as (r0 & r1 & r2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & r3 & r4 & r5 & r6 & FR7 & fc7 & m7
                       & -> & FRM7 & ED7 & MC7 & PR7 & MU7 & WM7 & KP7).
      cbn [snd] in ED7, MC7 |- *. subst d7.
      retpc01 W1.AU1_RET_FAIL.
      set (d7 := NS.vnote_dA true l2 d6) in *.
      assert (MF7 : KS.mfA 1 d6 d7) by (apply L21.vnote_dA_mf; [lia| exact PC6]).
      assert (DI7 : ASA.dinv d7) by (apply L21.vnote_dA_dinv; [lia| exact OB6| exact DI6]).
      (* ==== ret (rc_okZ rc): +0x2cb4, the end ==== *)
      apply HS.implMDA_retD'. cbv beta. cbn [fst snd].
      apply EF.evtF_done.
      eapply (end01 F RNG RNG7 m00 m7 d d7 s7 _ (zlength out) rcv (K + 1 + 1) W1.AU1_RET_FAIL s0);
        [ right; reflexivity | exact AOK | exact S1SP | exact S1TOP | exact FP | eapply FPZ.fpk_trans; [exact FPK06| exact FPK7]
        | exact MC7 | exact (tb01_VA F m6 m7 _ AOK S1SP TOPS PR7 TB6)
        | eapply HS.presFA_transA; [exact PR06| exact (LF.presFA_widen AI F _ _ m6 m7 (LF.winVA_arm F) PR7)]
        | exact NOK | exact NLE | exact NSK | exact DI7
        | exact (T1.mfA_trans (K + 1) 1 d d6 d7 MF06 MF7 ltac:(lia) ltac:(lia)) | lia | exact RCR | exact FRM7 ].
  Qed.
End TailAU01.
About tail01.
