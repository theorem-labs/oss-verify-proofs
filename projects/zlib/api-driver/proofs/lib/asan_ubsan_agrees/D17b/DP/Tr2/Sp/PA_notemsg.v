(*                        for        (claim                                     ;     path D17b/DP/Tr2/Sp/PA_notemsg.v): dsl.c's
   note_msg site on the r2 PLAIN pin (        ,         ), retargeted from the 11-15 w2 D17b/DP/Sp/PA_notemsg.v (md5         ).
   Same lemma names: zmsgP_cases, nm_lineP, noteG_post_preO, rw_cells_nilO, note_msg_siteO. Changes, and only these:
   - imports -> the r2 vocabulary: Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/Sp/{P_aflag, P_vnote, PA_fr_lib, PA_lib, PA_minv, PA_model,
     PA_note, P_mut_lib, PA_report, P_notemsg, P_zmsgstr, A_noteGO, A_reportGO}; the message table from the site
     D17b/DP/Tr2/Sites/note_msg_siteO_r2 (zmsgP_r2 = ZdStmtDP.zmsgP word for word, zlit_addrP_r2 = ZRepP.zlit_addrP);
     ZdStmtDP, ZRepP and P_zmisc are not built for r2, so they are not imported;
   - ZdStmtDP.zmsgP -> zmsgP_r2, ZRepP.zlit_addrP -> zlit_addrP_r2, zmsgPd_null / zmsgPd_str -> P_zmsgstr.zmsgPr2_null /
     zmsgPr2_str, zmsg_slackP -> zmsg_slackP_r2;
   - zmsgP_cases: P_zmisc.zerr_ptr e is written out as its body (the same list of AddrP names, so the two are convertible);
   -       's Tr2 pconsts_transport takes two disjointness facts (   ): band A (P_BAND_OFF, 184 bytes) and the prime
     (P_PRIME_OFF, 8 bytes);
   -            C1: pactx_ok has 7 conjuncts; the destruct names the 7th PKC.
   The site statement note_msg_siteO_r2_stmt (                                 ) is note_msg_siteO after its Section closes;
   sites/note_msg_siteO_r2_proof.v proves it from this file. *)
(*                    (G2 ORIG_S, ORIGINAL PLAIN edition r0, bound helper; from the union twin         ): dsl_step is
   inlined in target_run in the original plain image, so note_msg is called from the arm at sp = SPF with no frame below.
   [note_msg_siteO] is note_msg_siteP with sp = SPF - 304 -> SPF, the 304-byte dsl_step frame gone, V at SPF + P_V_OFF, s0
   left free (as A_noteGO's generic site has it), and its two tails through A_noteGO.note_siteG / A_reportGO.report_siteGP
   at sp = SPF with frame = [] (PA_note / PA_report keep only their frame-free lemmas). [noteG_post_preO] replaces
   noteA_post_preP. zmsgP_cases and nm_lineP are unchanged. The text below is the twin's header. *)
(*            (Part D,           ): note_msg_siteP, dsl.c's note_msg(V, s) called from inside dsl_step (sp = SPF - 304, any
   return address) on the graded {02,13,14} PLAIN build under the packaged relation, generic in the representation (U twin:
   DU/Sp/A_notemsg.note_msg_siteA): the model's [ZArmsGen.note_msg z] = the "  msg none" note (PA_note.note_siteP) or the
   "  msg" report of z_errmsg[..] (PA_report.report_siteP), over the machine walk P_notemsg.p_nm_seg. What the site needs of
   the stream is ONE cell, strm->msg = the table address ZdStmtDP.zmsgP of the model's message id (deflateInit2_'s failure
   branch pins it). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model PA_note P_mut_lib PA_report
     P_notemsg P_zmsgstr A_noteGO A_reportGO.   (* r2: the generic note and report sites *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_msg_siteO_r2.   (* r2: zmsgP_r2, zlit_addrP_r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the message ids zmsgP_r2 names: NULL, z_errmsg's entry for one of eight zlib codes, or one of inflate's literals
    (ids 10..27, FP1) (A_notemsg.zmsgU_cases on P); the site below reads the string through P_zmsgstr.zmsgPr2_str.
    r2: the z_errmsg address is P_zmisc.zerr_ptr e written out (P_zmisc is not built for r2) *)
Lemma zmsgP_cases : forall msg ma, zmsgP_r2 msg = Some ma ->
  (msg = MSG_NULL /\ ma = 0)
  \/ (exists e, -6 <= e <= 2 /\ msg = MSG_ERR e
        /\ ma = nth (Z.to_nat (MSG_ERR e)) [AddrP.d_lit_zerr_need_dictionary; AddrP.d_lit_zerr_stream_end; AddrP.a___init_libc_2;
                  AddrP.d_lit_zerr_file_error; AddrP.d_lit_zerr_stream_error; AddrP.d_lit_zerr_data_error;
                  AddrP.d_lit_zerr_insufficient_memory; AddrP.d_lit_zerr_buffer_error; AddrP.d_lit_zerr_incompatible_version;
                  AddrP.a___init_libc_2] 0
        /\ msg <> MSG_NULL /\ 0 < ma)
  \/ (10 <= msg <= 27 /\ ma = zlit_addrP_r2 msg /\ 0 < ma).
Proof.
  intros msg ma H. unfold zmsgP_r2 in H.
  destruct (Z.eqb_spec msg MSG_NULL) as [E0|N0]; [injection H as <-; left; split; [exact E0| reflexivity]|]. right.
  Local Ltac zcP k E N0 :=
    left; injection E as <-; exists k; split; [unfold Z_NEED_DICT, Z_STREAM_END, Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR; lia|];
    split; [assumption|]; split; [vm_compute; reflexivity|]; split; [exact N0| lia].
  destruct (Z.eqb_spec msg (MSG_ERR Z_NEED_DICT)) as [E|N1]; [zcP Z_NEED_DICT H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_STREAM_END)) as [E|N2]; [zcP Z_STREAM_END H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_ERRNO)) as [E|N3]; [zcP Z_ERRNO H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_STREAM_ERROR)) as [E|N4]; [zcP Z_STREAM_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_DATA_ERROR)) as [E|N5]; [zcP Z_DATA_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_MEM_ERROR)) as [E|N6]; [zcP Z_MEM_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_BUF_ERROR)) as [E|N7]; [zcP Z_BUF_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR (-6))) as [E|N8]; [zcP (-6) H N0|].
  right.
  destruct ((10 <=? msg) && (msg <=? 27)) eqn:R; [injection H as <-| discriminate H].
  apply andb_prop in R as [R R']. apply Z.leb_le in R. apply Z.leb_le in R'.
  split; [lia|]. split; [reflexivity|].
  assert (C : msg = 10 \/ msg = 11 \/ msg = 12 \/ msg = 13 \/ msg = 14 \/ msg = 15 \/ msg = 16 \/ msg = 17
              \/ msg = 18 \/ msg = 19 \/ msg = 20 \/ msg = 21 \/ msg = 22 \/ msg = 23 \/ msg = 24 \/ msg = 25
              \/ msg = 26 \/ msg = 27) by lia.
  clear R R'. repeat (destruct C as [->|C]); try subst msg; cbv; reflexivity.
Qed.

Section NoteMsgSiteP.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the line note_msg emits (A_notemsg.nm_line) *)
  Definition nm_lineP (z : zstrm) : list Z :=
    if zs_msg z =? MSG_NULL then s"  msg none" ++ nl else firstn 239 (report_line (s"  msg") 0 (zmsg (zs_msg z))).

  (** a note post at sp = SPF relative to a memory reached by a write below SPF (Orig/: noteA_post_preP at the inlined
      call sp, over A_noteGO's generic post) *)
  Lemma noteG_post_preO : forall F d c l m m1 frame (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) r s' ms',
    noteG_post librep hp F (ac_sp F) d c l m1 frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' ms' ->
    munch [(ac_lo F, ac_sp F)] m m1 -> wmono psegs m m1 -> presP F (winVP F) m m1 ->
    noteG_post librep hp F (ac_sp F) d c l m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' ms'.
  Proof.
    intros F d c l m m1 frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' ms' PO MU WM PR.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & E & FRM & ES & MC & FRC & PR' & MU' & WM').
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [exact E|]. split; [exact FRM|]. split; [exact ES|]. split; [exact MC|]. split; [exact FRC|].
    split; [eapply presP_trans; [exact PR| exact PR']|].
    split; [| eapply wmono_trans; [exact WM| exact WM']].
    eapply munch_trans; [eapply munch_weaken; [| exact MU]| exact MU']. unfold sub_fp, noteW_G; cbn [outside]; intros; lia.
  Qed.

  (** an empty frame's cells (the inlined arm has no frame between its call sp and SPF) *)
  Lemma rw_cells_nilO : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
  Proof.
    intros m A HA. split.
    - split; [exact I| apply bytes_at_nil; lia].
    - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
  Qed.

  (** Orig/: note_msg(V, s) called from an inlined arm at sp = SPF (twin's note_msg_siteP with the dsl_step frame gone) *)
  Lemma note_msg_siteO : forall F (d : DS) st m c (z : zstrm) (pv ma : Z)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MINVC F d st m c ->
    zmsgP_r2 (zs_msg z) = Some ma -> rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (wz ma)] ->
    pv mod 8 = 0 -> 0 <= pv -> pv + 112 <= ac_lo F ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (ZArmsGen.note_msg ps_so set_so_ps z d) st
      (noteG_post librep hp F (ac_sp F) d c (nm_lineP z) m [] x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_NOTE_MSG) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK MI ZM MC PV8 PV0 PVLO OBR FRM0.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
    unfold wz in *.
    change AddrP.o_z_stream__msg with 48 in MC.
    (* the relation after note_msg's three prologue stores below SPF *)
    assert (PACK : forall m1, munch [(ac_sp F - 32, ac_sp F)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
                   stk psegs m1 (ac_lo F) (ac_sp F) ->
                   MINVC F d st m1 c /\ presP F (winVP F) m m1 /\ munch [(ac_lo F, ac_sp F)] m m1).
    { intros m1 MU1 WM1 MI1 ST1.
      assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
      assert (BAND1 : PCONSTS_any F m1).
      { eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF in *;
          repeat split; try exact I; lia. }
      split. { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
                 try first [exact BAND1| exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                           | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
               all: try (eapply arena_chain_blocks_of; exact CH).
               all: try (unfold wbelow; repeat constructor; cbn; clear -ALO ELO EVO; lia).
               all: unfold zlength in *; lia. }
      split. { eapply (presP_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
               apply wpres_cons_stk; [lia| lia|]. apply wpres_nil. }
      eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia. }
    destruct (Z.eq_dec ma 0) as [EM|NM].
    - (* ===== msg == NULL: "  msg none" ===== *)
      pose proof (proj1 (zmsgPr2_null _ _ ZM) EM) as EN.
      subst ma. unfold ZArmsGen.note_msg, nm_lineP. rewrite EN, Z.eqb_refl.
      apply implM_prefix'.
      eapply (p_nm_seg FR fc (ac_sp F) (ac_lo F) (ac_sp F + P_V_OFF) pv 0 [] []);
        [lia| lia| exact PV8| lia| lia| exact ST| exact MEMI| exact MC| intros X; exfalso; apply X; reflexivity| | intros X; exfalso; apply X; reflexivity].
      intros _ m1 z12 MU1 WM1 MI1 ST1. apply evt_done.
      destruct (PACK m1 MU1 WM1 MI1 ST1) as (MC1 & PR1 & MUL1).
      eapply implM_mono.
      { eapply (note_siteG librep hp LR_FRAME LR_VM TW F (ac_sp F) d st m1 c ZF_msg_none (s"  msg none" ++ nl) [] A_FMT_msg_noneP [] []);
          [ exact AOK | exact MC1 | apply rw_cells_nilO; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH; lia
          | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
          | vm_compute; reflexivity
          | cbn; exact I
          | unfold nl; apply U_zlinesD.zline_msg_none
          | vm_compute; reflexivity
          | unfold nl, zlength; cbn; lia
          | unfold nl; repeat first [apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]]
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OBR
          | exact FRM0 ]. }
      intros r s' ms' PO. eapply noteG_post_preO; [exact PO| exact MUL1| exact WM1| exact PR1].
    - (* ===== a string the table names (z_errmsg's or inflate's literal): strlen, the "  msg" report ===== *)
      assert (EN : (zs_msg z =? MSG_NULL) = false) by (apply Z.eqb_neq; intros X; exact (NM (proj2 (zmsgPr2_null _ _ ZM) X))).
      unfold ZArmsGen.note_msg, nm_lineP. rewrite EN.
      pose proof (zmsgPr2_str m (zs_msg z) ma MEMI ZM NM) as (ESTR & ENONUL & ESL & ELEN & EPR & EFB).
      apply implM_prefix'.
      eapply (p_nm_seg FR fc (ac_sp F) (ac_lo F) (ac_sp F + P_V_OFF) pv ma (to_bytes (zmsg (zs_msg z))) (to_bytes (zmsg_slackP_r2 (zs_msg z))));
        [lia| lia| exact PV8| lia| lia| exact ST| exact MEMI| exact MC| | intros X; exfalso; lia| ].
      { intros _. split; [exact ESTR|]. split; [exact ENONUL|]. rewrite ESL.
        split; [pose proof (Z.mod_pos_bound (- (ma + Z.of_nat (length (to_bytes (zmsg (zs_msg z)))) + 1)) 8 ltac:(lia)); cbn; lia|].
        split; [lia|]. clear - ELEN EPR AL CE ALO. cbn [Z.of_nat Pos.of_succ_nat]. lia. }
      intros _ m1 t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 MU1 WM1 MI1 ST1 BY1. apply evt_done.
      destruct (PACK m1 MU1 WM1 MI1 ST1) as (MC1 & PR1 & MUL1).
      rewrite to_bytes_length.
      eapply implM_mono.
      { eapply (report_siteGP librep hp LR_FRAME LR_VM TW F (ac_sp F) d st m1 c (s"  msg") (zmsg (zs_msg z)) A_STR_msgP ma 0 []);
          [ exact AOK | exact MC1 | apply rw_cells_nilO; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH; lia
          | vm_compute; reflexivity
          | cbn; lia
          | lia
          | exact EFB
          | apply (proj1 (proj1 (bytes_at_app _ _ _ _ _) BY1))
          | lia
          | clear -EPR ELEN; rewrite to_bytes_length in ELEN; unfold zlength; lia
          | exact OBR
          | exact FRM0 ]. }
      intros r s' ms' PO. eapply noteG_post_preO; [exact PO| exact MUL1| exact WM1| exact PR1].
  Qed.
End NoteMsgSiteP.
