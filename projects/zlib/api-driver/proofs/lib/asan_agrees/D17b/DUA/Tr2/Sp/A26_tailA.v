(*                      (          , row A_A26,             ; api r2         , ASan pin         , lps         ): the r2 TWIN of
             's e12 base D17b/DUA/Tr2/Sp/A26_tailA.v (the 11-15         text relabelled; replay count 0), same names
   (vnote_dA_keep26, last4_inj26, scr_cells26, p26o_tailA), RE-FITTED to my r2 walk: A26_callsA ed. 2 (          the
   twenty calls over the site record CKA : sites/asan/CkCallA_r2.ck_callA_r2, the staged bytes a list byte), A26_segA
   (86b8c210: a26A_n2 / a26A_n3), A26_seg2A (NEW: a26A_e2, + 0x29f8 -> + 0x2adc) and A26_agreeA (d4f2e51a).
   ARM 26 (dsl.c OP_CHECKSUM), THE TAIL: from adler32(0, NULL, 0)'s entry (a26A_s2b's end: the cut in s3, n in s5) to
   the shared rc-0 accounting piece target_run + 0x2adc (A14_accA.A_ACC0) with s4 = the op index (reloaded from 424) and
   the result DSL_OK. r2 moves against e12:
   - the op index is the scratch word 424 (ax_424 X = 26; 11-15: 496);
   - the calls write the scratch words 112 .. 176 and 248 (11-15: 112 .. 160, 224, 240): the frame at the new record by
     AFrameWA.aframe_setsA;
   - the post is A_tr_closeA.arm_selfQ8A (s8 FREE: the calls leave the second crc value there; the counter piece
     reloads s8 from 520(s1)); 11-15 / e12: arm_selfQA;
   - V is s10 (fixed by arm_regs8A), s7 / s9 / s11 as arm_regs8A fixes them; s4 and s6 are reloaded by a26A_e2.
   THE PATH: A26_callsA.calls26A ; the invariant re-closed over the calls' writes (A26_axA.ax8A_stkW) ; the three notes
   (the note site NSITE, A_nsiteSo, a Section hypothesis; the lines by Printf_zconvs.zline_checksum and
   Printf_zlines26.zline_adler_z / zline_crc_z; the values by A26_agreeA) with a26A_n2 / a26A_n3 between them ;
   a26A_e2 ; the post by A_tr_closeA.arm_selfQ8_introA over A_copyTA.endR_of_mfA.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs Printf_zlines26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteSo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_libfullA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyTA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A26_segA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A26_seg2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A26_callsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A26_axA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A26_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A26_agreeA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A26_linesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_tailA A_tr_closeA AFrameWA ASpKit ASpKitS ASpPres A14_accA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require CkCallA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require CkModel CkMultmodp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Ltac zl := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.
(* the size of a cell list that stands in the goal as [_ + Z.of_nat (cells_size l)], as the number [k] (e12's) *)
Local Tactic Notation "szk" constr(k) :=
  match goal with
  | |- rw_cells _ _ (_ + Z.of_nat (cells_size ?l)) _ => change (Z.of_nat (cells_size l)) with k
  end.

(** the D-state after a note: what it keeps (e12's lemma, kept) *)
Lemma vnote_dA_keep26 : forall l (d : DS), let d' := A_nsiteS.vnote_dA true l d in
  d_h d' = d_h d /\ d_t d' = d_t d /\ d_prog d' = d_prog d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d
  /\ d_out_bytes d' = d_out_bytes d + zlength l.
Proof.
  intros l d. unfold A_nsiteS.vnote_dA. cbv zeta.
  destruct (d_terse d); [repeat split; reflexivity|]. destruct (262144 <? _); repeat split; reflexivity.
Qed.

(** the scratch's last four blocks are fixed by the arena (e12's lemma, kept) *)
Lemma last4_inj26 : forall {X} (l1 l2 : list X) a b c e a' b' c' e',
  l1 ++ [a; b; c; e] = l2 ++ [a'; b'; c'; e'] -> e = e' /\ c = c' /\ b = b' /\ a = a'.
Proof.
  intros X l1 l2 a b c e a' b' c' e' E.
  replace (l1 ++ [a; b; c; e]) with ((((l1 ++ [a]) ++ [b]) ++ [c]) ++ [e]) in E by (rewrite <- !app_assoc; reflexivity).
  replace (l2 ++ [a'; b'; c'; e']) with ((((l2 ++ [a']) ++ [b']) ++ [c']) ++ [e']) in E
    by (rewrite <- !app_assoc; reflexivity).
  apply app_inj_tail in E as [E Ee]. apply app_inj_tail in E as [E Ec]. apply app_inj_tail in E as [E Eb].
  apply app_inj_tail in E as [_ Ea]. auto.
Qed.

(** the staged bytes' values are the model's list (A_serRawA.map_unsigned_to_bytesA, statement and proof word for word,
    under this text's name: that text is not on this one's import path) *)
Lemma map_unsigned_to_bytes26 : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  unfold to_bytes. induction l as [|b l IH]; intros H; [reflexivity|].
  inversion H as [|? ? Hb Hl]; subst. cbn [map]. rewrite IH by exact Hl. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_small. lia.
Qed.

Section P26T.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation AX8 := (ax8A LIB LibRepA.hpA AI glob_shzA).
  (** the laws (AsanLawsA_r2's al_gs_frame / al_aci_file / al_aci_buf, word for word) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the note site (      's opened form) *)
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  (** the crc tables' shadow is zero (the arms' GS_CK) *)
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  (** the twelve checksum calls (                      rev 3,             ) *)
  Hypothesis CKA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.CkCallA_r2.ck_callA_r2.

  (** what the calls read of the scratch (scratch_okA): sc_in, its payload block (e12's lemma, kept) *)
  Lemma scr_cells26 : forall F RNG (d : DS) s m c LA LBL errv,
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    zt_in_ok (d_t d) = true
    /\ exists (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
         LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
         /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] /\ 0 < A1 /\ A1 + 8208 <= ATOP.
  Proof.
    intros F RNG d s m c LA LBL errv MO.
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _). fold (LBa F LA LBL) in HP.
    destruct SCR as (ZIN & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & _ & _ & _ & ELA & CIN & _).
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN1) as (B1 & _ & T1).
    unfold ab3_addr, ab3_size in B1, T1. cbn [fst snd] in B1, T1.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk_lin in B1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1.
    split; [exact ZIN|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4. split; [exact ELA|]. split; [exact CIN|]. lia.
  Qed.

  (** target_run's frame after the calls' ten stores (the r2 scratch words 112 .. 176 and 248) and their writes below
      s1: the scratch record with those ten words set, 424 kept (e12's lemma re-fitted to the r2 slots) *)
  Lemma aframe_calls26A : forall F T X hv sn st h2 fsv (m m' : mem) lo w1 w2 w3 w4 w5 w6 w7 w8 w9 w10,
    aframeA F T X hv sn st h2 fsv m ->
    munch [(lo, ac_s1 F); (ac_s1 F + 112, ac_s1 F + 184); (ac_s1 F + 248, ac_s1 F + 256)] m m' ->
    wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 112)
      [C8 (wz w1); C8 (wz w2); C8 (wz w3); C8 (wz w4); C8 (wz w5); C8 (wz w6); C8 (wz w7); C8 (wz w8); C8 (wz w9)] ->
    rw_cells psegs m' (ac_s1 F + 248) [C8 (wz w10)] ->
    aframeA F T (ASCRA w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 (ax_424 X)) hv sn st h2 fsv m'.
  Proof.
    intros F T X hv sn st h2 fsv m m' lo w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 AF MU WM N112 N248.
    unfold aframeA, aframe_cells in *.
    set (S1 := ac_s1 F) in *.
    set (fl := aflo_cells (ac_fr F) T X) in *.
    set (tl := C8 hv :: afhi_cells sn st h2 fsv) in *.
    pose proof (proj1 (Startup_kit.rw_cells_app psegs m S1 fl tl) AF) as [FLO TL].
    change (Z.of_nat (cells_size fl)) with 568 in TL.
    assert (P0 : rw_cells psegs m S1 (firstn 14 fl)) by exact (A_tr_closeA.rw_cells_takeA _ _ _ 14 FLO).
    assert (P1 : rw_cells psegs m (S1 + 184) (firstn 8 (skipn 23 fl)))
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 8 (A_tr_closeA.rw_cells_skipA _ _ _ 23 FLO)).
    assert (P3 : rw_cells psegs m (S1 + 256) (skipn 32 fl)) by exact (A_tr_closeA.rw_cells_skipA _ _ _ 32 FLO).
    assert (DJ : forall A k, S1 <= A -> (A + k <= S1 + 112 \/ S1 + 184 <= A) -> (A + k <= S1 + 248 \/ S1 + 256 <= A) ->
                   disjoint_from [(lo, S1); (S1 + 112, S1 + 184); (S1 + 248, S1 + 256)] A k).
    { intros A k H0 H1 H2. cbn [disjoint_from]. repeat split; try exact I; lia. }
    assert (P0' : rw_cells psegs m' S1 (firstn 14 fl)).
    { eapply rw_cells_transport; [exact P0| exact MU| exact WM|].
      change (Z.of_nat (cells_size (firstn 14 fl))) with 112. apply DJ; lia. }
    assert (P1' : rw_cells psegs m' (S1 + 184) (firstn 8 (skipn 23 fl))).
    { eapply rw_cells_transport; [exact P1| exact MU| exact WM|].
      change (Z.of_nat (cells_size (firstn 8 (skipn 23 fl)))) with 64. apply DJ; lia. }
    assert (P3' : rw_cells psegs m' (S1 + 256) (skipn 32 fl)).
    { eapply rw_cells_transport; [exact P3| exact MU| exact WM|]. apply DJ; lia. }
    assert (TL' : rw_cells psegs m' (S1 + 568) tl).
    { eapply rw_cells_transport; [exact TL| exact MU| exact WM|]. apply DJ; lia. }
    change (rw_cells psegs m' S1
              ((firstn 14 fl ++ [C8 (wz w1); C8 (wz w2); C8 (wz w3); C8 (wz w4); C8 (wz w5); C8 (wz w6); C8 (wz w7);
                                 C8 (wz w8); C8 (wz w9)]
                ++ firstn 8 (skipn 23 fl) ++ [C8 (wz w10)] ++ skipn 32 fl) ++ tl)).
    apply (proj2 (Startup_kit.rw_cells_app psegs m' S1 _ tl)). split.
    2: { szk 568. exact TL'. }
    apply (proj2 (Startup_kit.rw_cells_app psegs m' S1 (firstn 14 fl) _)). split; [exact P0'|].
    szk 112.
    apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 112)
                    [C8 (wz w1); C8 (wz w2); C8 (wz w3); C8 (wz w4); C8 (wz w5); C8 (wz w6); C8 (wz w7); C8 (wz w8);
                     C8 (wz w9)] _)).
    split; [exact N112|].
    szk 72. replace (S1 + 112 + 72) with (S1 + 184) by lia.
    apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 184) (firstn 8 (skipn 23 fl)) _)). split; [exact P1'|].
    szk 64. replace (S1 + 184 + 64) with (S1 + 248) by lia.
    apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 248) [C8 (wz w10)] _)). split; [exact N248|].
    szk 8. replace (S1 + 248 + 8) with (S1 + 256) by lia.
    exact P3'.
  Qed.

  (** THE TAIL, from adler32(0, NULL, 0)'s entry to the shared rc-0 accounting piece (s8 free) *)
  Lemma p26o_tailA : forall (F : actxA) (RNG0 RNG : footprint) (m00 m0 m : mem) (d00 d : DS) s c errv
      (LA LBL : list ablk3) (ps : list Z) (inb : list Z) (ct : N)
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z)
      (T : atrsA) (X : ascrA) (hv sn stw h2 : word) (fsv : list cell) (s0 : word)
      (x5 x6 x7 x13 x14 x15 x16 x17 x18 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 -> fpk (ac_L F) RNG0 RNG ->
    cells_size fsv = 104%nat ->
    AX8 F RNG m0 d00 d00 LA LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn stw h2 fsv) 0 d s m c [] errv ->
    presFA AI F (winVA F) m00 m0 -> afkA F m0 ->
    arm_room d00 ->
    ax_424 X = Z.of_N 26 ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    bytes_at psegs m (A1 + 16) (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    Z.of_N ct <= zlength inb ->
    frm0 fc ->
    implMDA RNG (A26_modelA.s26A_tailM inb ct d) s
      (A_tr_closeA.arm_selfQ8A LIB LibRepA.hpA AI glob_shzA F RNG0 26%N d00 m00 T sn stw fsv (wz (ac_gp F)) (wz RATP_A)
         s0 A14_accA.A_ACC0 DSL_OK)
      (MS (mkR (wz A26_segA.A26_RET_C1) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F))
               (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 (wz (Z.of_N ct)) x20 (wz (zlength inb))
               x22 (wz (shadow_of (ac_fr F))) x24 (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31)
          FR (wz AddrA.f_adler32) fc None m (seg_rom psegs)).
  Proof using GS_FRAME ACI_FILE ACI_BUF NSITE GS_CK CKA.
    intros F RNG0 RNG m00 m0 m d00 d s c errv LA LBL ps inb ct LA0 p1 p2 p3 p4 A1 A2 A3 A4 T X hv sn stw h2 fsv s0
           x5 x6 x7 x13 x14 x15 x16 x17 x18 x20 x22 x24 x28 x29 x30 x31 FR fc
           AOK ESP FP FPLE FSV AX PR00 AFK0 ROOM E424 ELA BY FB INL CTL FC.
    pose proof (actx_okA_site F AOK) as AOK2.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI0 & PWS & LR2 & ABO2).
    assert (FP2 : fpA F RNG) by (fpAk FPLE; exact FP).
    cbn [app] in MO.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FAKR2 & FV2 & FVS2 & FFR2 & FFRS2).
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    unfold ARM_STACK_A in *.
    set (sp := ac_s1 F) in *.
    assert (S1R : sp + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 2^32 <= sp /\ sp + 704 = ac_sp F)
      by (subst sp; clear - ALO ALS AAB AB47 ESPn AL; lia).
    (* ---- the scratch: sc_in's payload at A1 + 16, the staged bytes there ---- *)
    destruct (scr_cells26 F RNG d s m c LA LBL errv MO)
      as (ZIN & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & ELA' & CIN & A10 & A1T).
    rewrite ELA in ELA'. destruct (last4_inj26 _ _ _ _ _ _ _ _ _ _ ELA') as (E1 & _).
    injection E1 as Ep EA1. subst p1' A1'.
    set (n := zlength inb) in *.
    assert (LENn : Z.of_nat (length inb) = n) by (subst n; zl; reflexivity).
    set (staged := to_bytes inb) in *.
    assert (LENs : Z.of_nat (length staged) = n) by (subst staged; unfold to_bytes; rewrite length_map; exact LENn).
    pose proof (map_unsigned_to_bytes26 inb FB) as EINB. fold staged in EINB.
    (* ---- the payload block: its footprint, its shadow (zero over all 8192 bytes: the block is 16-aligned and its
            size 8208 a multiple of 8), client memory ---- *)
    assert (HsL : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    pose proof (In_LBa_l _ _ _ _ HsL) as INB1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP INB1)
      as (_ & (BK & _ & _ & BM) & _ & BSH & ABS & _).
    cbn [fst snd] in BK, BM, BSH, ABS.
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p1 A1 8208 (A1 + 16) 8192 HP INB1 ltac:(lia) ltac:(lia) ltac:(lia))
      as (_ & _ & RPAY & _).
    assert (A8 : A1 mod 8 = 0).
    { pose proof (Z.div_mod A1 16 ltac:(lia)) as E. rewrite BM, Z.add_0_r in E. rewrite E.
      replace (16 * (A1 / 16)) with ((2 * (A1 / 16)) * 8) by lia. apply Z.mod_mul. lia. }
    assert (SH0 : shz0 psegs m (A1 + 16) 8192).
    { apply (ASpKit.shz0_of_ablock_full psegs m A1 8208 (A1 + 16) 8192 ABS);
        [lia| lia| exact A8| reflexivity| lia| lia| lia]. }
    assert (RBSH : rngF RNG (shadow_of (A1 + 16)) (Z.of_nat (nshz (A1 + 16) 8192))).
    { eapply rng_sub; [exact BSH| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, nshz, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8.
      - clear - A8 A10. Z.div_mod_to_equations. lia.
      - rewrite Z2Nat.id by (clear - A8 A10; Z.div_mod_to_equations; lia). clear - A8 A10. Z.div_mod_to_equations. lia. }
    assert (ADI : amem_rng (A1 + 16) 8192).
    { clear - BK AH A10. unfold amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, SHB in *. lia. }
    (* ---- the runtime cells, the crc tables' shadow, the free stack, the frame's words the calls read ---- *)
    pose proof RTC as (SHB0 & _).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SHB0.
    pose proof (GS_CK m GLOB) as TB.
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    destruct (stk_split psegs m (ac_lo F) (ac_lo F + 4096) sp STL ltac:(lia)) as [STLL STLH].
    pose proof FRM as FRMc. unfold aframe_cells in FRMc.
    pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegs m sp (aflo_cells (ac_fr F) T X)
                                (C8 hv :: afhi_cells sn stw h2 fsv)) FRMc)) as FLO.
    assert (C488 : rw_cells psegs m (sp + 488) [C8 (wz A26_segA.A26_P514)])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 61 FLO)).
    assert (C112 : rw_cells psegs m (sp + 112)
                     [C8 (wz (ax_112 X)); C8 (wz (ax_120 X)); C8 (wz (ax_128 X)); C8 (wz (ax_136 X));
                      C8 (wz (ax_144 X)); C8 (wz (ax_152 X)); C8 (wz (ax_160 X)); C8 (wz (ax_168 X));
                      C8 (wz (ax_176 X))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 9 (A_tr_closeA.rw_cells_skipA _ _ _ 14 FLO)).
    assert (C248 : rw_cells psegs m (sp + 248) [C8 (wz (ax_248 X))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 31 FLO)).
    assert (CUTR : 0 <= Z.of_N ct <= n) by lia.
    (* ==== the twenty calls (A26_callsA.calls26A ed. 2): its Section premises one by one ==== *)
    apply A_zallocA.implMDA_prefix.
    pose proof (A26_callsA.calls26A FR fc CKA RNG (ac_lo F + 4096) sp (A1 + 16) (V_A F) n (Z.of_N ct) staged LENs)
      as KC.
    (* LO, LOH, LOSP, SPHI, DI1, DIL, NB, CUT *)
    specialize (KC ltac:(lia)). specialize (KC ltac:(unfold HIGHMEM_LO in *; lia)).
    specialize (KC ltac:(lia)). specialize (KC ltac:(lia)). specialize (KC ltac:(lia)). specialize (KC ltac:(lia)).
    specialize (KC ltac:(lia)). specialize (KC CUTR).
    (* CR, RFR, RSC, RBUF, RBSH, ADI *)
    specialize (KC ltac:(split; [exact FIMG2| split; [exact FIMGS2| eapply rng_sub; [exact FSTK2| lia| lia]]])).
    specialize (KC ltac:(eapply rng_sub; [exact FSTK2| lia| lia])).
    specialize (KC ltac:(eapply rng_sub; [exact FIMG2| lia| lia])).
    specialize (KC RPAY). specialize (KC RBSH). specialize (KC ADI).
    eapply KC;
      [ exact MI | exact STLH | exact SHB0 | exact TB | exact SH0 | exact BY | exact CIN | exact C488 | exact C112
      | exact C248 | ].
    clear KC.
    intros m' y5 y6 y7 y17 y28 y29 y30 y31 vcc vgen vcg Ecc Egen Ecg MI' ST' MU' WM' FR112 FR248.
    apply evt_done. cbv beta.
    (* ---- the call values are the model's (A26_agreeA, at the staged bytes' values = inb) ---- *)
    pose proof (A26_agreeA.vals26_agreeA (A1 + 16) n (Z.of_N ct) staged vcc vgen vcg LENs CUTR Ecc Egen Ecg)
      as (EQa & EQc & EQa1 & EQa2 & EQc1 & EQc2 & EQac & EQcc & EQgen & EQcg).
    pose proof (A26_agreeA.ranges26A (A1 + 16) n (Z.of_N ct) staged LENs CUTR) as (Ra & Rc & Ra1 & Ra2 & Rc1 & Rc2 & Rac).
    assert (Rcc : 0 <= vcc < 2^32) by (rewrite Ecc; apply A26_callsA.crc32_combine_range26).
    assert (Rgen : 0 <= vgen < 2^32)
      by (rewrite Egen; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks.CkModel.crc32_combine_gen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks.CkModel.crc32_combine_gen64;
          destruct (n - Z.of_N ct <? 0); [lia| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks.CkMultmodp.x2nmodp_range_any]).
    assert (Rcg : 0 <= vcg < 2^32) by (rewrite Ecg; apply A26_callsA.crc32_combine_op_range26).
    rewrite EINB in EQa, EQc, EQa1, EQa2, EQc1, EQc2, EQac, EQcc, EQgen, EQcg.
    clear Ecc Egen Ecg. subst vcc vgen vcg.
    rewrite EQa, EQc, EQa1, EQa2, EQc1, EQc2, EQac in *.
    assert (EAG : A26_modelA.ck26_agree inb (Z.of_N ct)
                  = ((A26_modelA.ck26_a inb =? A26_modelA.ck26_ac inb (Z.of_N ct))
                     && (A26_modelA.ck26_c inb =? A26_modelA.ck26_cc inb (Z.of_N ct))
                     && (A26_modelA.ck26_c inb =? A26_modelA.ck26_cg inb (Z.of_N ct)))%bool)
      by (unfold A26_modelA.ck26_agree; rewrite !Z.eqb_refl; reflexivity).
    rewrite <- EAG.
    assert (LN : Z.of_N (lengthN inb) = n)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslLemmas.lengthN_length, nat_N_Z; exact LENn).
    (* ---- the frame at m': the scratch record with the calls' ten words ; the invariant re-closed over the calls'
            writes (A26_axA.ax8A_stkW) ---- *)
    set (X2 := ASCRA (A26_modelA.ck26_c1 inb (Z.of_N ct)) (A26_modelA.ck26_gen inb (Z.of_N ct)) (Z.of_N ct)
                     (A26_modelA.ck26_a2 inb (Z.of_N ct)) n (A26_modelA.ck26_c inb) (A26_modelA.ck26_c inb)
                     (A26_modelA.ck26_a inb) (A26_modelA.ck26_a inb) (A26_modelA.ck26_a1 inb (Z.of_N ct)) (ax_424 X)).
    assert (AF' : aframeA F T X2 hv sn stw h2 fsv m')
      by exact (aframe_calls26A F T X hv sn stw h2 fsv m m' (ac_lo F + 4096) _ _ _ _ _ _ _ _ _ _ FRM MU' WM' FR112 FR248).
    assert (STLL' : stk psegs m' (ac_lo F) (ac_lo F + 4096)).
    { eapply stk_transport_disjoint; [exact STLL| exact MU'| exact WM'|]. cbn [disjoint_from].
      repeat split; try exact I; lia. }
    assert (STF : stk psegs m' (ac_lo F) sp) by (eapply stk_merge; [exact STLL'| exact ST'| lia]).
    assert (MUW : munch [(ac_lo F + 4096, ac_sp F)] m m').
    { eapply munch_weaken; [| exact MU']. unfold sub_fp. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _].
      repeat split; try exact I; lia. }
    assert (L4 : (4 <= length LA)%nat) by (rewrite ELA, length_app; cbn [length]; lia).
    assert (ESZ : cells_size (aframe_cells (ac_fr F) T X2 hv sn stw h2 fsv)
                  = cells_size (aframe_cells (ac_fr F) T X hv sn stw h2 fsv)) by reflexivity.
    pose proof (A26_axA.ax8A_stkW LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full
                  A_libfullA.lr_arena_full GS_FRAME ACI_FILE ACI_BUF F RNG m0 d00 d00 LA LBL ps sp _ _ 0 d s m m' c [] errv
                  (ac_lo F + 4096) AX AOK2 L4 ltac:(lia) ltac:(lia) MUW WM' MI' STF AF' ESZ) as AX'.
    pose proof AX' as (MO' & _ & _ & _ & PR0' & _ & _ & _ & _ & _ & _ & _ & _ & _). cbn [app] in MO'.
    (* ==== the first note: "checksum n=%lu cut=%lu adler=%08lx crc=%08lx agree=%d\n" ==== *)
    unfold A26_modelA.s26A_tailM.
    set (l1 := A26_modelA.s26A_line1 inb (Z.of_N ct)).
    pose proof (A26_linesA.line26_1_ok inb (Z.of_N ct)) as (LL1 & LB1). fold l1 in LL1, LB1.
    assert (OB0 : d_out_bytes d + 239 < 2^63).
    { pose proof (mfa_out_bytes _ _ _ MF) as XX. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG d s m' c LA LBL errv ZF_checksum_n l1
                [PA_lu n; PA_lu (Z.of_N ct); PA_lu (A26_modelA.ck26_a inb); PA_lu (A26_modelA.ck26_c inb);
                 PA_i (if A26_modelA.ck26_agree inb (Z.of_N ct) then 1 else 0)]
                A26_segA.A_FMT73 sp []).
      (* 1 *) - exact AOK2.
      (* 2 *) - exact FP2.
      (* 3 *) - exact MO'.
      (* 4 *) - exact SMF0.
      (* 5 *) - exact SMF3.
      (* 6 *) - subst sp. clear - ALS ESPn. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      (* 7 *) - zl. cbn [length Z.of_nat]. subst sp. lia.
      (* 8 *) - subst sp. clear - A32 ESPn. Z.div_mod_to_equations. lia.
      (* 9 *) - cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil. lia.
      (* 10 *) - vm_compute. reflexivity.
      (* 11 *) - cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [destruct (A26_modelA.ck26_agree inb (Z.of_N ct)); (split; [lia| vm_compute; reflexivity])| exact I].
      (* 12 *) - unfold l1, A26_modelA.s26A_line1, nl. rewrite LN.
        apply zline_checksum; [lia| lia| lia| lia| destruct (A26_modelA.ck26_agree inb (Z.of_N ct)); lia].
      (* 13 *) - vm_compute. reflexivity.
      (* 14 *) - exact LL1.
      (* 15 *) - exact LB1.
      (* 16 *) - exact OB0.
      (* 17 *) - exact FC. }
    cbv beta. intros [r5 d5] sN1 RNG5 ms5 (FPLE5 & PO5).
    destruct PO5 as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FR5 & fc5 & m5 & ->
                     & FC5 & ED5 & MO5 & PR15 & MU15 & WM15 & KP15).
    cbn [snd] in ED5. subst d5. cbn [fst snd]. cbn [fst snd] in MO5.
    set (d5 := A_nsiteS.vnote_dA true l1 d) in *.
    match type of MO5 with MemInvAo _ _ _ _ _ _ _ _ _ ?cc _ _ _ => set (c5 := cc) in * end.
    pose proof (vnote_dA_keep26 l1 d) as (K1h & K1t & K1p & K1c & K1f & K1o).
    fold d5 in K1h, K1t, K1p, K1c, K1f, K1o.
    assert (FP5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG5) by (fpAk FPLE5; exact FP2).
    pose proof FP5 as (FSTK5 & _).
    assert (AF5 : aframeA F T X2 hv sn stw h2 fsv m5).
    { unfold aframeA in *. eapply LibRepAP.rw_cells_keepA; [exact AF'|]. intros x Rx Hx. apply KP15. subst sp. lia. }
    (* ==== a26A_n2: the second note's arguments ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (A26_segA.a26A_n2 FR5 fc5 sp (V_A F) _ RNG5 m5 (wz (A26_modelA.ck26_a1 inb (Z.of_N ct)))
              (wz (A26_modelA.ck26_a2 inb (Z.of_N ct))));
      [ exact (AFrameWA.aframe_wordA F T X2 hv sn stw h2 fsv m5 31 ltac:(lia) AF5)
      | eapply rng_sub; [exact FSTK5| |]; subst sp; lia
      | exact (AFrameWA.aframe_wordA F T X2 hv sn stw h2 fsv m5 17 ltac:(lia) AF5)
      | eapply rng_sub; [exact FSTK5| |]; subst sp; lia | ].
    apply evt_done.
    (* ==== the second note: "  adler_z=%08lx a1=%08lx a2=%08lx comb=%08lx\n" ==== *)
    set (l2 := A26_modelA.s26A_line2 inb (Z.of_N ct)).
    pose proof (A26_linesA.line26_2_ok inb (Z.of_N ct)) as (LL2 & LB2). fold l2 in LL2, LB2.
    assert (OB5 : d_out_bytes d5 + 239 < 2^63).
    { rewrite K1o. pose proof (mfa_out_bytes _ _ _ MF) as XX. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. zl. lia. }
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG5 d5 sN1 m5 c5 LA LBL errv ZF_adler_z l2
                [PA_lu (A26_modelA.ck26_a inb); PA_lu (A26_modelA.ck26_a1 inb (Z.of_N ct));
                 PA_lu (A26_modelA.ck26_a2 inb (Z.of_N ct)); PA_lu (A26_modelA.ck26_ac inb (Z.of_N ct))]
                A26_segA.A_FMT74 sp []).
      (* 1 *) - exact AOK2.
      (* 2 *) - exact FP5.
      (* 3 *) - exact MO5.
      (* 4 *) - exact SMF0.
      (* 5 *) - exact SMF3.
      (* 6 *) - subst sp. clear - ALS ESPn. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      (* 7 *) - zl. cbn [length Z.of_nat]. subst sp. lia.
      (* 8 *) - subst sp. clear - A32 ESPn. Z.div_mod_to_equations. lia.
      (* 9 *) - cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil. lia.
      (* 10 *) - vm_compute. reflexivity.
      (* 11 *) - cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]| exact I].
      (* 12 *) - unfold l2, A26_modelA.s26A_line2, nl. apply zline_adler_z; lia.
      (* 13 *) - vm_compute. reflexivity.
      (* 14 *) - exact LL2.
      (* 15 *) - exact LB2.
      (* 16 *) - exact OB5.
      (* 17 *) - exact FC5. }
    cbv beta. intros [r6 d6] sN2 RNG6 ms6 (FPLE6 & PO6).
    destruct PO6 as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & FR6 & fc6 & m6 & ->
                     & FC6 & ED6 & MO6 & PR56 & MU56 & WM56 & KP56).
    cbn [snd] in ED6. subst d6. cbn [fst snd]. cbn [fst snd] in MO6.
    set (d6 := A_nsiteS.vnote_dA true l2 d5) in *.
    match type of MO6 with MemInvAo _ _ _ _ _ _ _ _ _ ?cc _ _ _ => set (c6 := cc) in * end.
    pose proof (vnote_dA_keep26 l2 d5) as (K2h & K2t & K2p & K2c & K2f & K2o).
    fold d6 in K2h, K2t, K2p, K2c, K2f, K2o.
    assert (FP6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG6) by (fpAk FPLE6; exact FP5).
    pose proof FP6 as (FSTK6 & _).
    assert (AF6 : aframeA F T X2 hv sn stw h2 fsv m6).
    { unfold aframeA in *. eapply LibRepAP.rw_cells_keepA; [exact AF5|]. intros x Rx Hx. apply KP56. subst sp. lia. }
    (* ==== a26A_n3: the third note's arguments ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (A26_segA.a26A_n3 FR6 fc6 sp (V_A F) _ RNG6 m6 (wz (A26_modelA.ck26_c1 inb (Z.of_N ct)))
              (wz (A26_modelA.ck26_gen inb (Z.of_N ct))));
      [ exact (AFrameWA.aframe_wordA F T X2 hv sn stw h2 fsv m6 14 ltac:(lia) AF6)
      | eapply rng_sub; [exact FSTK6| |]; subst sp; lia
      | exact (AFrameWA.aframe_wordA F T X2 hv sn stw h2 fsv m6 15 ltac:(lia) AF6)
      | eapply rng_sub; [exact FSTK6| |]; subst sp; lia | ].
    apply evt_done.
    (* ==== the third note: "  crc_z=%08lx c1=%08lx c2=%08lx comb=%08lx gen=%08lx op=%08lx\n" ==== *)
    set (l3 := A26_modelA.s26A_line3 inb (Z.of_N ct)).
    pose proof (A26_linesA.line26_3_ok inb (Z.of_N ct)) as (LL3 & LB3). fold l3 in LL3, LB3.
    assert (OB6 : d_out_bytes d6 + 239 < 2^63).
    { rewrite K2o, K1o. pose proof (mfa_out_bytes _ _ _ MF) as XX. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. zl. lia. }
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG6 d6 sN2 m6 c6 LA LBL errv ZF_crc_z l3
                [PA_lu (A26_modelA.ck26_c inb); PA_lu (A26_modelA.ck26_c1 inb (Z.of_N ct));
                 PA_lu (A26_modelA.ck26_c2 inb (Z.of_N ct)); PA_lu (A26_modelA.ck26_cc inb (Z.of_N ct));
                 PA_lu (A26_modelA.ck26_gen inb (Z.of_N ct)); PA_lu (A26_modelA.ck26_cg inb (Z.of_N ct))]
                A26_segA.A_FMT75 sp []).
      (* 1 *) - exact AOK2.
      (* 2 *) - exact FP6.
      (* 3 *) - exact MO6.
      (* 4 *) - exact SMF0.
      (* 5 *) - exact SMF3.
      (* 6 *) - subst sp. clear - ALS ESPn. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      (* 7 *) - zl. cbn [length Z.of_nat]. subst sp. lia.
      (* 8 *) - subst sp. clear - A32 ESPn. Z.div_mod_to_equations. lia.
      (* 9 *) - cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil. lia.
      (* 10 *) - vm_compute. reflexivity.
      (* 11 *) - cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite MState.unsigned_lit by lia; reflexivity]| exact I].
      (* 12 *) - unfold l3, A26_modelA.s26A_line3, nl. apply zline_crc_z; lia.
      (* 13 *) - vm_compute. reflexivity.
      (* 14 *) - exact LL3.
      (* 15 *) - exact LB3.
      (* 16 *) - exact OB6.
      (* 17 *) - exact FC6. }
    cbv beta. intros [r7 d7] sN3 RNG7 ms7 (FPLE7 & PO7).
    destruct PO7 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & FR7 & fc7 & m7 & ->
                     & FC7 & ED7 & MO7 & PR67 & MU67 & WM67 & KP67).
    cbn [snd] in ED7. subst d7. cbn [fst snd]. cbn [fst snd] in MO7.
    set (d7 := A_nsiteS.vnote_dA true l3 d6) in *.
    match type of MO7 with MemInvAo _ _ _ _ _ _ _ _ _ ?cc _ _ _ => set (c7 := cc) in * end.
    pose proof (proj2 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG7 d7 sN3 m7 c7)
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO7)))) as MC7.
    assert (FP7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG7) by (fpAk FPLE7; exact FP6).
    pose proof FP7 as (FSTK7 & _).
    (* ---- the frame, the locals and the preservation at m7 ---- *)
    assert (AF7 : aframeA F T X2 hv sn stw h2 fsv m7).
    { unfold aframeA in *. eapply LibRepAP.rw_cells_keepA; [exact AF6|]. intros x Rx Hx. apply KP67. subst sp. lia. }
    assert (PR0_7 : presFA AI F (winVA F) m0 m7).
    { eapply (A_hsiteA.presFA_transA AI F); [exact PR0'|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR15|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR56| exact PR67]. }
    assert (AK7 : afkA F m7) by exact (ASpKitS.afk_keepVA AI F m0 m7 AOK PR0_7 AFK0).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (PR00_7 : presFA AI F (winArmA F) m00 m7).
    { eapply (ASpPres.presFA_weaken AI F (winVA F)); [| exact WVA].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR00| exact PR0_7]. }
    (* ---- the model frame: the three notes ---- *)
    assert (PC0 : d_pc d <= d_fe d) by (pose proof (mfa_pc _ _ _ MF); pose proof (mfa_fe _ _ _ MF); lia).
    assert (MT : mfA (0 + 1 + 1 + 1) d00 d7).
    { assert (M1 : mfA 1 d d5)
        by (apply A_libfullA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true l1 d ltac:(zl; lia) PC0)).
      assert (M2 : mfA 1 d5 d6)
        by (unfold d6; apply A_libfullA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true l2 _ ltac:(zl; lia));
            rewrite K1c, K1f; exact PC0).
      assert (M3 : mfA 1 d6 d7)
        by (unfold d7; apply A_libfullA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true l3 _ ltac:(zl; lia));
            rewrite K2c, K2f, K1c, K1f; exact PC0).
      eapply mfA_trans; [| exact M3| lia| lia].
      eapply mfA_trans; [| exact M2| lia| lia].
      eapply mfA_trans; [exact MF| exact M1| lia| lia]. }
    assert (DI7 : dinv d7).
    { unfold d7. apply (ArmKit25A.vnote_d_dinv true l3 _ ltac:(zl; lia)); [exact OB6|].
      unfold d6. apply (ArmKit25A.vnote_d_dinv true l2 _ ltac:(zl; lia)); [exact OB5|].
      unfold d5. apply (ArmKit25A.vnote_d_dinv true l1 _ ltac:(zl; lia)); [exact OB0| exact DI0]. }
    (* ==== the result ; a26A_e2 (s6, s4 back ; j + 0x2adc) ; the post at the rc-0 accounting piece, s8 free ==== *)
    apply A_zallocA.implMDA_retD.
    eapply (A26_seg2A.a26A_e2 FR7 fc7 sp (V_A F) _ RNG7 m7 (Z.of_N 26));
      [ rewrite <- E424; exact (AFrameWA.aframe_wordA F T X2 hv sn stw h2 fsv m7 53 ltac:(lia) AF7)
      | eapply rng_sub; [exact FSTK7| |]; subst sp; lia
      | exact (AFrameWA.aframe_wordA F T X2 hv sn stw h2 fsv m7 57 ltac:(lia) AF7)
      | eapply rng_sub; [exact FSTK7| |]; subst sp; lia | ].
    apply evt_done.
    change (wz A26_seg2A.A26_ACC0) with (wz A14_accA.A_ACC0).
    eapply (A_tr_closeA.arm_selfQ8_introA LIB LibRepA.hpA AI glob_shzA F RNG0 RNG7 26%N A14_accA.A_ACC0 DSL_OK d00 d7 sN3
              T X2 hv sn stw h2 fsv m00 m7).
    eapply (A_copyTA.endR_of_mfA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA
              F RNG0 RNG7 d00 d7 sN3 m00 m7 c7 T X2 hv sn stw h2 fsv (0 + 1 + 1 + 1));
      [ fptr; [exact FPLE|]; fptr; [exact FPLE5|]; fptr; [exact FPLE6| exact FPLE7]
      | exact FP7 | exact ESP | exact AOK | exact MC7 | exact AF7 | exact AK7 | exact PR00_7 | exact DI7
      | destruct MT; constructor; assumption
      | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FC7 ].
  Qed.
End P26T.
