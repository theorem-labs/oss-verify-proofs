(*                      (          , row A_A22,             ; api r2         , ASan pin          =                            ,
   lps         ): D17b/DUA/Tr2/Pf/A_A22_proof.v = THE ROW A_A22 (arm 22, dsl.c OP_INF_SYNC, inlined in target_run on the
   r2 ASan pin):                 EDITION 2 (RA-1; =       Seg/A_A22.v) A_A22_stmt := ArmBudAS.arm_stmtAxTSB .. at the
   instance (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA .. 22, for the model
   ZArmsGen.op_inf_sync_r2 (r2: no inflateSyncPoint, no syncpt field in the note). Symbol plus offset only.
   NEW TEXT:         has the arm's walk only (D17b/DUA/Sp/A22_segA, replay-free), no top. THE FORM is my
   Pf/A_A16_proof (arm 16, the same model shape: want_inf; zget; stage; one inflate call; hstore; note; note_msg), with
   arm 20's cursor handling (           relabel e11 A20_topCA: A_ipushLA.cur_closeA after the arm's own cursor stores),
   and the core stated at ArmStmtAS.arm_stmtAxTS (as          's A_A23_proof b21962f6) for trrec_okA (the free's chain):
   - the walk: Pf/A_A22_walk (        ; a22A_s1 .. a22A_s6), the SKIP: Pf/A_A16_walk.sdA_skip through          's
     Sp/A_tr_skipA (arm_skipQA), the tail + 0x566c: A_tr_closeA.arm_tailQA;
   - sc_in = [[S1 + 488] + 4] (the frame word 488 by aframe_slot488A below; scratch_okA's first buffer, 8192 bytes);
   - stage_bytes(V, sc_in, 8192, K_ZBUF) at A_stageSo's statement [STAGE], i = 0;
   - a22A_s3 parks the op index in the frame word 424 (AFrameWA.aframe_setsA, X := ascr_set424 X 22) and stores next_in /
     avail_in: A_ipushLA.cur_closeA re-files the slot in place at the stack bound s1 + 432;
   - inflateSync at Zi/A_isyncStmt's statement [ISYNC]; the free's unwinder chain from trrec_okA (ArmStmtA's ARM22 rows of
     ATRACES_A); the slot re-filed at A_refileIS (F) [REFILE_F] (the window may be freed); CARw after the call by
     InflateCarrier14.carw_sync14 at the call's leaf (A_zleafA);
   - the note "inf_sync in=%lu rc=%d left=%lu tin=%lu\n" (AddrA.d___str__65; its format list ZF_inf_sync_r2 below:      's
     Printf_zfmts has the 11-15 format with syncpt only) [NOTE]; note_msg [NMSG] (MSGB_A / MSGS);
   - a22A_s6 clears next_in / avail_in (cur_closeA again) and reads the op index back from the word 424;
   - THE LIFT: isync_AxTS -> ArmBudAS.arm_stmtAxTSB_of0 with BK22 / BKK22 -> Seg.A_A22.A_A22_stmt.
   SECTION HYPOTHESES: Z22, GS_ACI, ACI_FILE .. ACI_RSEG (A_ipushLA's laws), HCI, WSITE, STAGE, NOTE, NMSG, ISYNC,
   REFILE_F, MSGB_A, MSGS, BK22, BKK22. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateCarDef ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateSync InflateCarReq InflateCarrier14.   (* the sync model, CARw after it *)
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA A_nsiteS A_nsiteSo A_notemsgS A_copyTA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wisiteS A_ksiteA ArmKitM1A ArmKitM2A A_stageSo A_refileIS MsgsTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ipushLA A_hclearA.   (* the arm's own cursor stores: cur_closeA *)
(* zlib 1.4 (LibRepA revision 8): the call's leaf, and the CARq / CARw steps *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zleafA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_irwStmt A_isyncStmt ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
(*       's,       's,       's,       's kits and the segments *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA A_tr_tailA A_tr_closeA AFrameWA ASpPres AFpZoneA ATopKitA ASpKitS A4_ubA A38_kitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A22_walk.   (* the arm's walk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A16_walk.   (* A16_SKIP: the SKIP tail's entry *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_skipA.   (* the SKIP close *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (* the footprint tactics *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS.   (* the lift (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A22.   (* the row's statement, edition 2 (RA-1) *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac zlenS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F'
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).

(* ===================================================================== *)
(** ** the note's line and note_msg's (U_setdict's / A_infoA's image-free facts, restated: no arm file is Required) *)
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

(** dsl.c (r2, l.1404-1419) "inf_sync in=%lu rc=%d left=%lu tin=%lu\n" (no syncpt field) *)
Lemma sync_line_lenSY : forall n r l t,
  1 <= zlength (DslBytes.s "inf_sync in="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ r
                ++ DslBytes.s " left="%string ++ udecZ l ++ DslBytes.s " tin="%string ++ udecZ t ++ DslZlib.nl) <= 239.
Proof.
  intros n r l t. unfold zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_lengthSD n) as L1. pose proof (sdecZ_lengthSD r) as L2.
  pose proof (udecZ_lengthSD l) as L3. pose proof (udecZ_lengthSD t) as L4. cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ n). generalize dependent (sdecZ r). generalize dependent (udecZ l).
  generalize dependent (udecZ t). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma sync_line_bytesSY : forall n r l t,
  Forall (fun ch => 0 <= ch < 256)
    (DslBytes.s "inf_sync in="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ r
     ++ DslBytes.s " left="%string ++ udecZ l ++ DslBytes.s " tin="%string ++ udecZ t ++ DslZlib.nl).
Proof.
  intros n r l t. unfold DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.
Module SYLineA.
  Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zconvs.
  (** the r2 format's bytes (AddrA.d___str__65): Printf_zfmts.ZF_inf_sync_in without " syncpt=%d" *)
  Definition ZF_inf_sync_r2 : list Z := str "inf_sync in=%lu rc=%d left=%lu tin=%lu" ++ [10] ++ [0].
  Lemma zline_inf_syncSY : forall n rc l t, 0 <= n < 2^64 -> -2^31 <= rc < 2^31 -> 0 <= l < 2^64 -> 0 <= t < 2^64 ->
    renders ZF_inf_sync_r2 [PA_lu n; PA_i rc; PA_lu l; PA_lu t]
      (DslBytes.s "inf_sync in="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ rc
       ++ DslBytes.s " left="%string ++ udecZ l ++ DslBytes.s " tin="%string ++ udecZ t ++ [10]).
  Proof. intros. unfold ZF_inf_sync_r2. pp_zline. Qed.
End SYLineA.

(**      (the     ,       ): ZF_inf_sync_r2 CHECKED BY CONTENT against the r2 ASan image, not                  's
    Printf_zfmts: the bytes read off the image at AddrA.d___str__65 (the string a22A_s4 passes to dsl_note), NUL
    included, are its values, and each of them is read-only *)
Definition fmt65_okbSY : bool :=
  match OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.rdn psegs (fun _ => None) (Mem.wa AddrA.d___str__65)
          (length SYLineA.ZF_inf_sync_r2) with
  | Some l => (if list_eq_dec Z.eq_dec (map bv_unsigned l) SYLineA.ZF_inf_sync_r2 then true else false)
              && forallb (fun i => Mem.ro_addr psegs (Mem.wa (AddrA.d___str__65 + Z.of_nat i)))
                   (seq 0 (length SYLineA.ZF_inf_sync_r2))
  | None => false
  end.
Lemma fmt65_okbSY_true : fmt65_okbSY = true.
Proof. vm_compute. reflexivity. Qed.

(** dsl_report's line is short (A_infoA.report_line_lenA); note_msg's line is one such line or "  msg none" *)
Lemma report_line_lenSD : forall what rc p, (length what <= 64)%nat -> 1 <= zlength (report_line what rc p) <= 239.
Proof.
  intros what rc p H. unfold report_line, zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii].
  pose proof (sdecZ_lengthSD rc). pose proof (udecZ_lengthSD (Z.of_N (lengthN p))). unfold udecN. rewrite hex16_lengthSD. lia.
Qed.
Lemma nm_line_lenSD : forall z, zlength (A_notemsgS.nm_lineA z) <= 239.
Proof.
  intros z. unfold A_notemsgS.nm_lineA. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - exact (proj2 (report_line_lenSD (DslBytes.s "  msg"%string) 0 (ZApiMisc.zmsg (zs_msg z))
                    ltac:(apply Nat.leb_le; vm_compute; reflexivity))).
Qed.

(** the meter across inflateSync: the table may lose the window's id, no tick (as U_reset2.mf_hookR) *)
Lemma mf_isyA : forall (d : DS) bl, d_pc d <= d_fe d -> mf 1 d (sd_blocks d bl).
Proof. intros d bl Hpc. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** a shadow byte of the z_stream at an 8-aligned offset: its shadow is zero over its 112 bytes (ZiRepA's isk_shA) *)
Lemma shz0_atA : forall (m : word -> option byte) pv k, pv mod 8 = 0 -> 0 <= pv -> 0 <= k < 112 -> k mod 8 = 0 ->
  shz0 psegs m pv 112 -> u8ro psegs m (shadow_of (pv + k)) [Z_to_bv 8 0].
Proof.
  intros m pv k P8 P0 K1 K8 Z. unfold shz0 in Z.
  assert (N14 : nshz pv 112 = 14%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((pv + 112 - 1) / 8 - pv / 8 + 1) with 14 by (clear - P8 P0; Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N14 in Z.
  set (j := Z.to_nat (k / 8)).
  assert (J : (j < 14)%nat) by (unfold j; clear - K1 K8; Z.div_mod_to_equations; lia).
  replace (repeat (Z_to_bv 8 0) 14) with (repeat (Z_to_bv 8 0) j ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) (13 - j)) in Z
    by (change [Z_to_bv 8 0] with (repeat (Z_to_bv 8 0) 1); rewrite <- !repeat_app; f_equal; lia).
  pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) Z)) as ZR.
  pose proof (proj1 (proj1 (bytes_at_app _ _ _ _ _) ZR)) as ZM.
  rewrite repeat_length in ZM.
  replace (shadow_of (pv + k)) with (shadow_of pv + Z.of_nat j); [exact ZM|].
  unfold j. rewrite Z2Nat.id by (clear - K1; Z.div_mod_to_equations; lia).
  rewrite !shadow_of_div. clear - P8 P0 K1 K8. Z.div_mod_to_equations. lia.
Qed.

(** r2: the frame word 488 (ArmStmtA.aflo_cells word 61; ASpKitW.slots_scA's 488) holds AddrA.p_target_run__514, the
    base A_A22_walk's a22A_s2 / a22A_s3 read sc_in through *)
Lemma aframe_slot488A : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
  rw_cells psegs m (ac_s1 F + 488) [C8 (wz A_A22_walk.A22_P514)].
Proof.
  intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
  pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegs m (ac_s1 F)
                              (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv)) H)) as H0.
  exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 61 H0)).
Qed.

(** the frame word 424 (aflo_cells word 53): the scratch word ax_424, where a22A_s3 parks the op index *)
Lemma aframe_slot424A : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
  rw_cells psegs m (ac_s1 F + 424) [C8 (wz (ax_424 X))].
Proof.
  intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
  pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegs m (ac_s1 F)
                              (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv)) H)) as H0.
  exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 53 H0)).
Qed.

(** two adjacent cells as one list (next_in, avail_in) *)
Lemma rw_cells_pairA : forall (m : word -> option byte) A (c1 c2 : cell),
  rw_cells psegs m A [c1] -> rw_cells psegs m (A + Z.of_nat (cells_size [c1])) [c2] -> rw_cells psegs m A [c1; c2].
Proof.
  intros m A c1 c2 H1 H2. change [c1; c2] with ([c1] ++ [c2]).
  apply (proj2 (Startup_kit.rw_cells_app psegs m A [c1] [c2])). split; [exact H1| exact H2].
Qed.

(** a fake frame is not a heap block: a free slot over the fake list is one over the heap blocks with it *)
Lemma sm_free_heapA : forall L (H : list ablk3) FK c,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L FK c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock H ++ FK) c.
Proof.
  intros L H FK c (pos & P & NI). exists pos. split; [exact P|].
  intros IN. apply in_app_or in IN. destruct IN as [IN|IN]; [| exact (NI IN)].
  apply in_map_iff in IN. destruct IN as ([[p A] n] & E & _). unfold to_ablock in E. discriminate E.
Qed.

(** the frame's cells above the out slot (s1 + 576 ..): the words the free's unwinder reads below ac_sp F *)
Lemma aframe_hiA : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
  rw_cells psegs m (ac_s1 F + 576) (afhi_cells sn st h2 fsv).
Proof.
  intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
  pose proof (proj2 (proj1 (Startup_kit.rw_cells_app psegs m (ac_s1 F)
                              (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv)) H)) as H1.
  rewrite aflo_cells_size in H1.
  change (C8 hv :: afhi_cells sn st h2 fsv) with ([C8 hv] ++ afhi_cells sn st h2 fsv) in H1.
  pose proof (proj2 (proj1 (Startup_kit.rw_cells_app psegs m _ [C8 hv] (afhi_cells sn st h2 fsv)) H1)) as H2.
  replace (ac_s1 F + 576) with (ac_s1 F + Z.of_nat 568 + Z.of_nat (cells_size [C8 hv])) by (cbn; lia). exact H2.
Qed.

(** the same cells at the same address in two memories read the same bytes (         's row proof's
    rw_cells_same_mrdA, restated: a row proof is not a library text,    ) *)
Lemma rw_cells_same_mrdSY : forall (m m' : mem) (A : Z) (cs : list cell),
  rw_cells psegs m A cs -> rw_cells psegs m' A cs ->
  forall a, A <= a < A + Z.of_nat (cells_size cs) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd psegs m' (Mem.wa a) = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd psegs m (Mem.wa a).
Proof.
  intros m m' A cs H H' a Ha.
  pose proof H as [[Hwf _] _].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.cells_bytes_length cs Hwf) as CL.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at in H'.
  destruct H as (_ & _ & B). destruct H' as (_ & _ & B').
  assert (I : (Z.to_nat (a - A) < length (cells_bytes cs))%nat) by lia.
  pose proof (B _ I) as E. pose proof (B' _ I) as E'.
  replace (A + Z.of_nat (Z.to_nat (a - A))) with a in E, E' by lia. congruence.
Qed.

Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).

Section Sync22A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  (* the concrete representation's frame / VM laws (proved for LibRepFullA:       's A_libfullA), as arm 6's top *)
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.

  (** the arm family has op_inf_sync_r2 at index 22 (r2: no inflateSyncPoint) *)
  Hypothesis Z22 : zstepD 22%N = ZArmsGen.op_inf_sync_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the closes read (A_ipushLA's laws: the cursor close re-files the slot) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the allocator hooks' image ranges (inflateSync's reset frees through fa_zfree_hook) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the sites: want_inf, the stage (stage_bytes), the note, note_msg *)
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis NMSG : A_notemsgS.note_msg_siteAo_stmt LIB hp AI glob_shzA.
  (** inflateSync's whole call (through the hooks); the slot re-filed after it (F: the window may be freed) *)
  Hypothesis ISYNC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncStmt.inflateSync_stmtA AI RESV.
  Hypothesis REFILE_F : A_refileIS.refile_infFA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  (** strm->msg of an inflate stream is NULL or one of inflate's texts; what note_msg needs of such a text (the patched
      top's two hypotheses, word for word at the Orig module paths) *)
  Hypothesis MSGB_A : forall m msg p, mem_inv psegs m -> 10 <= msg <= 27 -> In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.MsgA.msgA_addrs msg) ->
    0 < p /\ (shz psegs m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              A_notemsgS.msg_strA m p (ZApiMisc.zmsg msg)).
  Hypothesis MSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.MsgsTopA.msgs_lawA glob_shzA.

  (** THE CORE:       's ArmStmtAS.arm_stmtAxTS at k = 22 (the contract's arm_stmtAxT 22 plus `ac_sp F <= bv_unsigned s0`;
      its trrec_okA gives the free's unwinder chain inflateSync's statement asks) *)
  (** the core's tail from the slot's re-file after inflateSync (      the Qed split at a call site; the statement is
      the proof state there, printed by a       build, its proof the original tactics) *)
  Theorem isync_tailSY :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (T : atrsA),
    forall (X : ascrA),
    forall (hv sn stw h2 : word),
    forall (fsv : list cell),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    let m1 : mem := m in
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m1 c),
    forall (FSV : cells_size fsv = 104%nat),
    let XK : ascrA := X in
    forall (AF : aframeA F T XK hv sn stw h2 fsv m1),
    forall (AK : afkA F m1),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (BOK : d_n_ok d < d_budget d),
    forall (BLE : d_n_liberr d < d_budget d),
    forall (BSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (FRM : frm0 fc),
    forall (XKT : exit_kitA m1),
    forall (SMF2 : FrameOccA.sm_free (ac_L F) (ac_fk F) 2),
    forall (TRR : trrec_okA (ac_L F) m1 (ac_s1 F) (bv_unsigned s0)),
    forall (S0B : ac_sp F <= bv_unsigned s0),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m1 (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m1 (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m1 d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m1),
    forall (LR : LIB m1 d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d),
    forall (SO : stdout_file m1 (psa_so s)),
    forall (PAY : bytes_at psegs m1 (ac_pay F) (to_bytes (d_prog d))),
    forall (CFG : bytes_at psegs m1 (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR : rw_cells psegs m1 RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m1),
    forall (MI : mem_inv psegs m1),
    forall (STK : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m1 (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m1),
    forall (SZ0 : stk_shz0 psegs m1 (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m1 (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m1 (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m1),
    forall (VHU : vhull_okA RNG m1 (V_A F)),
    forall (PEN : PenvA.penvA RNG m1),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m1 c LA LBL errv),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (cf : Z),
    forall (INF : In (FKBa cf (ac_fr F)) (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cf),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 0x68] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (RV : amem_rng (V_A F) A_V_SIZE),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (TOPW : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (FSTK : rngF RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : rngF RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : rngF RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (FIMGS : rngF RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : rngF RNG (V_A F) A_V_SIZE),
    forall (FVS : rngF RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : rngF RNG (ac_fr F) 2048),
    forall (FFRS : rngF RNG (shadow_of (ac_fr F)) 256),
    forall (AOKs : actx_siteA F),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (ESPn : ac_sp F = ac_s1 F + 704),
    forall (WVA : ∀ a : Z, winVA F a → winArmA F a),
    forall (FS : 1128 <= AFake_iface.fk_fsize cf),
    forall (FBL : AddrA.img_hi <= ac_fr F ∧ ac_fr F + 1128 <= ATOP),
    forall (S1R : ac_lo F + (131072 - 704) <= ac_s1 F ∧ ac_s1 F + 704 <= 2 ^ 47 ∧ ATOP + 4096 <= ac_lo F ∧ 0 <= ac_s1 F),
    forall (VLO : V_A F + 568 <= ac_lo F),
    forall (RSo0 : ∀ o : Z, 0 <= o → o + 8 <= 672 → rngF RNG (ac_s1 F + o) 8),
    forall (RIMG0 : rngF RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d s m1 c),
    forall (AF1 : aframeA F T XK hv sn stw h2 fsv m1),
    forall (AK1 : afkA F m1),
    forall (P01 : presFA AI F (winVA F) m1 m1),
    forall (LA1 LBL1 : list ablk3),
    forall (errv1 : word),
    forall (MO1 : MemInvAo LIB hp AI glob_shzA F RNG d s m1 c LA1 LBL1 errv1),
    let flo : list cell := aflo_cells (ac_fr F) T XK in
    let fhi : list cell := afhi_cells sn stw h2 fsv in
    forall (AF1c : rw_cells psegs m1 (ac_s1 F) (flo ++ C8 hv :: fhi)),
    forall (FSZw : ∀ w : word, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704),
    forall (FLO : Z.of_nat (cells_size flo) = 568),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (st : inflate_state),
    forall (d1 : DS),
    forall (s1' : PStateA),
    forall (RNG1 : footprint),
    forall (FPLE1 : fpk (ac_L F) RNG RNG1),
    forall (u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 : word),
    forall (FR1 : bvmap 5 word),
    forall (fc1 : bv 32),
    forall (m3 : mem),
    forall (c1 : vmc),
    forall (pv : Z),
    forall (FRM1 : frm0 fc1),
    forall (MC3 : MemInvAc LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1),
    forall (FRC3 : rw_cells psegs m3 (ac_s1 F) (flo ++ C8 hv :: fhi)),
    forall (PR13 : presFA AI F (winVA F) m1 m3),
    forall (DI1 : dinv d1),
    forall (MF1 : mfA 1 d d1),
    forall (WV13 : ∀ a : Z, 0 <= a < 2 ^ 64 → in_ablk3 (ac_lb F ++ LA1) a → wview psegs m1 (wa a) ≠ None → wview psegs m3 (wa a) ≠ None),
    forall (PVR : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH1 : nthN slot (d_h d1) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hnv |}),
    forall (PWS1 : nthN slot (pws c1) 0 = pv),
    forall (MF1' : mf 1 d d1),
    forall (FP1 : fpA F RNG1),
    forall (RSo1 : ∀ o : Z, 0 <= o → o + 8 <= 672 → rngF RNG1 (ac_s1 F + o) 8),
    forall (RIMG1 : rngF RNG1 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (AF3 : aframeA F T XK hv sn stw h2 fsv m3),
    forall (AK3 : afkA F m3),
    forall (PR03 : presFA AI F (winVA F) m m3),
    forall (C488_3 : rw_cells psegs m3 (ac_s1 F + 488) [C8 (wz A_A22_walk.A22_P514)]),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3),
    forall (V3 : VAT psegs m3 (V_A F) c1),
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1),
    forall (WF3 : vm_wf d1),
    forall (CH3 : arena_chain psegs m3 (mv_arena c1) (d_arena d1) LA3),
    forall (SCR3 : scratch_okA m3 d1 LA3),
    forall (HP3 : AHEAPa (ac_L F) RNG1 (psa_m s1') (LBa F LA3 LBL3) m3),
    forall (LR3 : LIB m3 d1 (pws c1) LA3 LBL3),
    forall (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d1),
    forall (SO3 : stdout_file m3 (psa_so s1')),
    forall (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d1))),
    forall (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d1))),
    forall (IB13 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB23 : ac_cfg F + zlength (d_cfg d1) <= ac_pay F),
    forall (IB33 : ac_pay F + zlength (d_prog d1) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR3 : rw_cells psegs m3 RERRNO_A [C4 errv3]),
    forall (SPC3 : astdout_ptr_cells m3),
    forall (MI3 : mem_inv psegs m3),
    forall (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (AUX3 : rauxv_okA m3 (ac_ab F)),
    forall (RT3 : RtCellsA.rt_cellsA m3),
    forall (SZS3 : stk_shz0 psegs m3 (ac_sp F) ARM_STACK_A),
    forall (SW3 : stk_shw psegs m3 (ac_sp F) ARM_STACK_A),
    forall (SZV3 : shz0 psegs m3 (V_A F) A_V_SIZE),
    forall (GLOB3 : glob_shzA m3),
    forall (VH3 : vhull_okA RNG1 m3 (V_A F)),
    forall (PEN3 : PenvA.penvA RNG1 m3),
    forall (T13 : zt_in_ok (d_t d1) = true),
    forall (T23 : zt_out_ok (d_t d1) = true),
    forall (T33 : zt_dict_ok (d_t d1) = true),
    forall (T43 : zt_win_ok (d_t d1) = true),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (j1 j2 j3 : list byte),
    forall (ELA3 : LA3 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (C13 : rw_cells psegs m3 AddrA.d_sc_in [C8 (wz (A1 + 16))]),
    forall (C23 : rw_cells psegs m3 AddrA.d_sc_out [C8 (wz (A2 + 16))]),
    forall (C33 : rw_cells psegs m3 AddrA.d_sc_dict [C8 (wz (A3 + 16))]),
    forall (C43 : rw_cells psegs m3 AddrA.d_sc_win [C8 (wz (A4 + 16))]),
    forall (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1]),
    forall (J23 : rw_cells psegs m3 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2]),
    forall (J33 : rw_cells psegs m3 (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3]),
    forall (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA3 ++ LBL3)),
    forall (B1K : AddrA.img_hi <= A1 ∧ A1 + 8208 <= 2147446784 ∨ HIGHMEM_LO <= A1 ∧ A1 + 8208 <= ATOP),
    forall (B1L : AddrA.img_hi <= A1 ∧ A1 + 8208 <= ATOP),
    forall (PLP1 : 0 < zlength (d_prog d1)),
    forall (inb : list Z),
    forall (d2 : DS),
    forall (RNG2 : footprint),
    forall (FPLE2 : ITreeAU2.fp_le RNG1 RNG2),
    forall (v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 : word),
    forall (FR2 : bvmap 5 word),
    forall (fc2 : bv 32),
    forall (m4 : mem),
    forall (c2 : vmc),
    forall (FRM2 : frm0 fc2),
    forall (MO4 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s1' m4 c2 LA3 LBL3 errv3),
    forall (EH4 : mv_h c2 = mv_h c1),
    forall (EA4 : mv_arena c2 = mv_arena c1),
    forall (DK4 : A_hsiteA.dkeepA d1 d2),
    forall (MF24 : mfA 0 d1 d2),
    forall (DI2 : dinv d2),
    forall (ILEN : zlength inb <= 8192),
    forall (IBY : Forall (λ b : Z, 0 <= b < 256) inb),
    forall (INB4 : bytes_at psegs m4 (A1 + 16) (to_bytes inb)),
    forall (PR34 : presFA AI F (winVA F) m3 m4),
    let W4 : list (Z * Z) := [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (A1 + 16, A1 + 16 + 8192); (ac_s1 F - (48 + 4096), ac_s1 F)] in
    forall (MU4 : munch W4 m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (KP4 : d_prog d2 = d_prog d1),
    forall (KC4 : d_cfg d2 = d_cfg d1),
    forall (KF4 : d_fe d2 = d_fe d1),
    forall (KH4 : d_h d2 = d_h d1),
    forall (KT4 : d_t d2 = d_t d1),
    forall (KA4 : d_arena d2 = d_arena d1),
    forall (KB4 : d_blocks d2 = d_blocks d1),
    forall (KS4 : d_sched32 d2 = d_sched32 d1),
    forall (KN4 : d_alloc_n d2 = d_alloc_n d1),
    forall (FPK12 : fpk (ac_L F) RNG1 RNG2),
    forall (FPLE02 : fpk (ac_L F) RNG RNG2),
    forall (FP2 : fpA F RNG2),
    forall (RSo2 : ∀ o : Z, 0 <= o → o + 8 <= 672 → rngF RNG2 (ac_s1 F + o) 8),
    forall (RIMG2 : rngF RNG2 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (DW4 : ∀ A0 n0 : Z, A0 + n0 <= V_A F + 16 ∨ V_A F + 176 <= A0 → A0 + n0 <= A1 + 16 ∨ A1 + 16 + 8192 <= A0 → A0 + n0 <= ac_s1 F - 4144 ∨ ac_s1 F <= A0 → disjoint_from W4 A0 n0),
    forall (C14 : rw_cells psegs m4 AddrA.d_sc_in [C8 (wz (A1 + 16))]),
    forall (AF4 : aframeA F T XK hv sn stw h2 fsv m4),
    forall (AK4 : afkA F m4),
    forall (C488_4 : rw_cells psegs m4 (ac_s1 F + 488) [C8 (wz A_A22_walk.A22_P514)]),
    forall (C424_4 : rw_cells psegs m4 (ac_s1 F + 424) [C8 (wz (ax_424 XK))]),
    forall (C456_4 : rw_cells psegs m4 (ac_s1 F + 456) [C8 (wz SHB)]),
    forall (V4 : VAT psegs m4 (V_A F) c2),
    forall (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF4 : vm_wf d2),
    forall (CH4 : arena_chain psegs m4 (mv_arena c2) (d_arena d2) LA3),
    forall (SCR4 : scratch_okA m4 d2 LA3),
    forall (HP4 : AHEAPa (ac_L F) RNG2 (psa_m s1') (LBa F LA3 LBL3) m4),
    forall (HA : Z → option Z),
    forall (LX4 : librepAx srep_defA srep_infA trepA tfpA m4 d2 (pws c2) LA3 LBL3 HA),
    forall (AEF4 : aef_cells psegs PAEF_BLOCK PAEF_EXT m4 d2),
    forall (SO4 : stdout_file m4 (psa_so s1')),
    forall (PAY4 : bytes_at psegs m4 (ac_pay F) (to_bytes (d_prog d2))),
    forall (CFG4 : bytes_at psegs m4 (ac_cfg F) (to_bytes (d_cfg d2))),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR4 : rw_cells psegs m4 RERRNO_A [C4 errv3]),
    forall (SPC4 : astdout_ptr_cells m4),
    forall (MI4 : mem_inv psegs m4),
    forall (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (AUX4 : rauxv_okA m4 (ac_ab F)),
    forall (RT4 : RtCellsA.rt_cellsA m4),
    forall (SZS4 : stk_shz0 psegs m4 (ac_sp F) ARM_STACK_A),
    forall (SW4 : stk_shw psegs m4 (ac_sp F) ARM_STACK_A),
    forall (SZV4 : shz0 psegs m4 (V_A F) A_V_SIZE),
    forall (GLOB4 : glob_shzA m4),
    forall (VH4 : vhull_okA RNG2 m4 (V_A F)),
    forall (PEN4 : PenvA.penvA RNG2 m4),
    forall (SLR4 : ∀ i : nat, (i < 16)%nat → slot_repA srep_defA srep_infA m4 (bmapA (d_blocks d2) LBL3) HA LA3 (nth i (pws c2) 0) (nth i (d_h d2) h_empty)),
    forall (LRL4 : lbl_relA (d_blocks d2) LBL3),
    forall (SLT' : (N.to_nat slot < 16)%nat),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (ps : aptrA),
    forall (As ns : Z),
    forall (INsblk : In (ps, As, ns) (A_hsiteS.pay_arenaA LA3)),
    forall (EPV : pv = As + 16),
    forall (SBSZ : 16 + 112 <= ns),
    forall (SREP4 : srep_infA m4 (bmapA (d_blocks d2) LBL3) HA pv z st),
    forall (INsL : In (ps, As, ns) (ac_lb F ++ LA3 ++ LBL3)),
    forall (SBK : AddrA.img_hi <= As ∧ As + ns <= 2147446784 ∨ HIGHMEM_LO <= As ∧ As + ns <= ATOP),
    forall (SB3 : As + ns <= ATOP),
    forall (INsB : In (HBa ps As ns) (LBa F LA3 LBL3)),
    forall (STL4 : stk psegs m4 (ac_lo F) (ac_s1 F)),
    forall (STH4 : stk psegs m4 (ac_s1 F) (ac_sp F)),
    forall (st4 : inflate_state),
    forall (S4 W4' h4 : Z),
    forall (ni4 ai4 no4 ao4 rs4 : word),
    forall (CNI4 : rw_cells psegs m4 (pv + 0) [C8 ni4]),
    forall (CAI4 : rw_cells psegs m4 (pv + 8) [C4 ai4]),
    forall (CNO4 : rw_cells psegs m4 (pv + 24) [C8 no4]),
    forall (CAO4 : rw_cells psegs m4 (pv + 32) [C4 ao4]),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (SHZ4 : shz0 psegs m4 pv 112),
    forall (C0_4 : rw_cells psegs m4 pv [C8 ni4; C4 ai4]),
    forall (SH0_4 : u8ro psegs m4 (shadow_of pv) [Z_to_bv 8 0]),
    forall (SH8_4 : u8ro psegs m4 (shadow_of (pv + 8)) [Z_to_bv 8 0]),
    forall (RQ4 : rngF RNG2 pv 112),
    forall (RQS4 : CalleeF6a.win_shad_rng RNG2 pv 112),
    forall (RS0_4 : rngF RNG2 (pv ≫ 3 + SHB) 14),
    forall (ZB4 : ASegKitA.zsblkS (ac_s1 F) pv),
    forall (m5 : mem),
    let W5 : list (Z * Z) := [(pv, pv + 12); (ac_s1 F + 424, ac_s1 F + 432)] in
    forall (MU5 : munch W5 m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (MI5 : mem_inv psegs m5),
    forall (CC5 : rw_cells psegs m5 pv [C8 (wz (A1 + 16)); C4 (wz (zlength inb))]),
    forall (C424_5 : rw_cells psegs m5 (ac_s1 F + 424) [C8 (wz (Z.of_N 22))]),
    forall (y11 : word),
    forall (PFS4 : pv + 112 <= ac_s1 F ∨ ac_s1 F + 704 <= pv),
    let X5 : ascrA := AFrameWA.ascr_set424 XK (Z.of_N 22) in
    forall (AF5 : aframeA F T X5 hv sn stw h2 fsv m5),
    forall (ZP5 : ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (LBa F LA3 LBL3) (ac_s1 F + 432) a → ¬ cur_ivlA pv a → m5 (wa a) = m4 (wa a) ∧ (wview psegs m4 (wa a) ≠ None → wview psegs m5 (wa a) ≠ None)),
    forall (FW5 : Forall (λ iv : Z * Z, AMalloc_iface.aclient_range CI (LBa F LA3 LBL3) (ATOP + 4096) iv.1 (iv.2 - iv.1)) W5),
    forall (HP5 : AHEAPa (ac_L F) RNG2 (psa_m s1') (LBa F LA3 LBL3) m5),
    forall (AEF5 : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d2),
    forall (RT5 : RtCellsA.rt_cellsA m5),
    forall (ST5 : stk psegs m5 (ac_lo F) (ac_s1 F + 432)),
    forall (CUR5 : ∃ ni ai no ao : word, zs_curwA m5 pv ni ai no ao),
    forall (MO5 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s1' m5 c2 LA3 LBL3 errv3),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (LX5 : librepAx srep_defA srep_infA trepA tfpA m5 d2 (pws c2) LA3 LBL3 HA),
    forall (AK5 : afkA F m5),
    forall (V5 : VAT psegs m5 (V_A F) c2),
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF5 : vm_wf d2),
    forall (CH5 : arena_chain psegs m5 (mv_arena c2) (d_arena d2) LA3),
    forall (SCR5 : scratch_okA m5 d2 LA3),
    forall (HP5o : AHEAPa (ac_L F) RNG2 (psa_m s1') (LBa F LA3 LBL3) m5),
    forall (LR5 : LIB m5 d2 (pws c2) LA3 LBL3),
    forall (AEF5o : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d2),
    forall (SO5 : stdout_file m5 (psa_so s1')),
    forall (PAY5 : bytes_at psegs m5 (ac_pay F) (to_bytes (d_prog d2))),
    forall (CFG5 : bytes_at psegs m5 (ac_cfg F) (to_bytes (d_cfg d2))),
    forall (IB15 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB35 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR5 : rw_cells psegs m5 RERRNO_A [C4 errv3]),
    forall (SPC5 : astdout_ptr_cells m5),
    forall (MI5o : mem_inv psegs m5),
    forall (STK5 : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (AUX5 : rauxv_okA m5 (ac_ab F)),
    forall (RT5o : RtCellsA.rt_cellsA m5),
    forall (SZS5 : stk_shz0 psegs m5 (ac_sp F) ARM_STACK_A),
    forall (SW5 : stk_shw psegs m5 (ac_sp F) ARM_STACK_A),
    forall (SZV5 : shz0 psegs m5 (V_A F) A_V_SIZE),
    forall (GLOB5 : glob_shzA m5),
    forall (VH5 : vhull_okA RNG2 m5 (V_A F)),
    forall (PEN5 : PenvA.penvA RNG2 m5),
    forall (SLR5 : ∀ i : nat, (i < 16)%nat → slot_repA srep_defA srep_infA m5 (bmapA (d_blocks d2) LBL3) HA LA3 (nth i (pws c2) 0) (nth i (d_h d2) h_empty)),
    forall (LRL5 : lbl_relA (d_blocks d2) LBL3),
    forall (SREP5 : srep_infA m5 (bmapA (d_blocks d2) LBL3) HA pv z st),
    forall (STL5 : stk psegs m5 (ac_lo F) (ac_s1 F)),
    forall (STH5 : stk psegs m5 (ac_s1 F) (ac_sp F)),
    forall (SZW5 : stk_shz0 psegs m5 (ac_s1 F) A_isyncStmt.ISYNC_STACK_A),
    forall (CARS4 : CARS st),
    forall (CAR4 : InflateCarDef.CAR st),
    forall (CARQ4 : InflateCarReq.CARq st),
    forall (CARW4 : InflateCarReq.CARw st),
    forall (BITS4 : is_bits st <= 39),
    forall (WCL4 : InflateInvW.WCL st),
    forall (IN1B : In (HBa p1 A1 8208) (LBa F LA3 LBL3)),
    forall (TLE3 : scr_tailA LA3 = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    let S1v : list (Z * Z) := [(A1 + 16, A1 + 16 + 8192)] in
    forall (SI1 : scr_ivsA LA3 S1v),
    forall (SF1 : scr_factsA F LA3 LBL3 S1v),
    forall (IBY5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)),
    forall (PR05 : presFA AI F (winVA F) m m5),
    forall (FHS : Z.of_nat (cells_size fhi) = 128),
    forall (ALT : ABase.al_top (ac_L F) <= 2 ^ 47),
    forall (TR5 : trrec_okA (ac_L F) m5 (ac_s1 F) (bv_unsigned s0)),
    forall (FSTK2 : rngF RNG2 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS2 : rngF RNG2 (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG2 : rngF RNG2 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (FIMGS2 : rngF RNG2 (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)),
    forall (ist' : inflate_state),
    forall (zr : ZRet),
    forall (d3 : DS),
    forall (s3' : PStateA),
    forall (RNG3 : footprint),
    forall (FPLE3 : fpk (ac_L F) RNG2 RNG3),
    forall (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 : word),
    forall (FR3 : bvmap 5 word),
    forall (fc3 : bv 32),
    forall (m6 : mem),
    forall (FRM3 : frm0 fc3),
    let fr : list N := A_irwStmt.ir2_frA st ist' in
    forall (ED3 : d3 = sd_blocks d2 (bremsA fr (d_blocks d2))),
    forall (HP6 : AHEAPa (ac_L F) RNG3 (psa_m s3') (map to_ablock ((ac_lb F ++ LA3) ++ lremsA fr (d_blocks d2) LBL3) ++ ac_fk F) m6),
    forall (SOE6 : psa_so s3' = psa_so s1'),
    forall (AEF6 : aef_cells psegs PAEF_BLOCK PAEF_EXT m6 d3),
    forall (MI6 : mem_inv psegs m6),
    forall (RT6 : RtCellsA.rt_cellsA m6),
    forall (STK6 : stk psegs m6 (ac_lo F) (ac_s1 F)),
    forall (SZS6 : stk_shz0 psegs m6 (bv_unsigned (wz (ac_s1 F))) A_isyncStmt.ISYNC_STACK_A),
    forall (FRK6 : ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (map to_ablock ((ac_lb F ++ LA3) ++ lremsA fr (d_blocks d2) LBL3) ++ ac_fk F) (ac_s1 F) a → ¬ A_isyncStmt.isyncX (bmapA (d_blocks d2) LBL3) pv st a → m6 (wa a) = m5 (wa a) ∧ (wview psegs m5 (wa a) ≠ None → wview psegs m6 (wa a) ≠ None)),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (CNS : 0 <= zr_consumed zr <= ZIface.zlength inb),
    forall (PERM6 : Permutation (inf_blksA st) (fr ++ inf_blksA ist')),
    forall (SREP6 : srep_infA m6 (bmapA (d_blocks d3) (lremsA fr (d_blocks d2) LBL3)) HA pv (zr_strm zr) ist'),
    forall (CUR6 : A_isyncStmt.zi_cursorsA m6 pv (A1 + 16 + zr_consumed zr) (ZIface.zlength inb - zr_consumed zr) (bv_unsigned no4) (bv_unsigned ao4)),
    forall (CARK : InflateCarDef.CAR st → InflateCarDef.CAR ist'),
    forall (CARQ6 : InflateCarReq.CARq ist'),
    forall (LEAF3 : A_zleafA.tleafA (zliftD (amallocD RESV) afreeD req_fa G0 (λ hk : zhooks zghost, InflateSync.V14.inflateSync_m ivar_16 hk st {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d2 s1') (ITree.Exc.Ok (ist', zr, d3, s3'))),
    forall (g3 : zghost),
    forall (EZL3 : InflateSync.V14.inflateSync_m ivar_16 (hooksD req_fa G0) st {| zc_input := inb; zc_avail_out := 0; zc_strm := z |} {| zg_tick := d_alloc_n d2; zg_sched32 := d_sched32 d2; zg_cfg := d_cfg d2; zg_log := [] |} = Prog.MRet (ist', zr, g3)),
    forall (CWK : InflateCarReq.CARw st → InflateCarReq.CARw ist'),
    forall (HDK : is_head ist' = is_head st ∨ is_head ist' = 0),
    forall (FPLE03 : fpk (ac_L F) RNG RNG3),
    forall (XLO : ∀ a : Z, A_isyncStmt.isyncX (bmapA (d_blocks d2) LBL3) pv st a → a < ATOP),
    forall (K56 : ∀ a : Z, ac_s1 F <= a < ac_sp F → m6 (wa a) = m5 (wa a)),
    ImplA.implMDA RNG3 ((ZArmsGen.hstore slot K_INF (ZO_inf (zr_strm zr) ist') hnv;;; znote psa_so set_so_psa (DslBytes.s "inf_sync in=" ++ udecZ (zlength inb) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ DslBytes.s " tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ nl);;; ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr);;; ret (rc_okZ (zr_rc zr))) d3) s3' (λ (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), A_tr_closeA.arm_tailQA LIB hp AI glob_shzA F RNG 22 d m1 T sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0 p s' RNG' ms' ∨ A_tr_skipA.arm_skipQA LIB hp AI glob_shzA F RNG 22 d m1 T sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0 p s' RNG' ms') (MS (mkR (wz A_A22_walk.A22_RET_SYNC) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) i0 i1 i2 s0 (wz (ac_s1 F)) (wz (zr_rc zr)) i3 i4 i5 i6 i7 i8 i9 (wz pv) (wz (pv + 8)) (wz (Z.of_N 22)) (wz (zlength inb)) (wz (pv ≫ 3 + SHB)) (wz (shadow_of (ac_fr F))) (wz ((pv + 8) ≫ 3 + SHB)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) i10 i11 i12 i13) FR3 (ret_pc (wz A_A22_walk.A22_RET_SYNC)) fc3 None m6 (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn stw h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c m1 MC FSV XK AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM XKT SMF2 TRR S0B LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 A32 ALO ALS AAB AB47 FR32 INB FKR FKA cf INF VSZ SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR TOPW FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS AOKs RM1 RM2 RM3 ESPn WVA FS FBL S1R VLO RSo0 RIMG0 MC1 AF1 AK1 P01 LA1 LBL1 errv1 MO1 flo fhi AF1c FSZw FLO slot hnv z st d1 s1' RNG1 FPLE1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR1 fc1 m3 c1 pv FRM1 MC3 FRC3 PR13 DI1 MF1 WV13 PVR SLT HNR NTH1 PWS1 MF1' FP1 RSo1 RIMG1 AF3 AK3 PR03 C488_3 LA3 LBL3 errv3 MO3 V3 REL3 WF3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 SPC3 MI3 STK3 AUX3 RT3 SZS3 SW3 SZV3 GLOB3 VH3 PEN3 T13 T23 T33 T43 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA3 C13 C23 C33 C43 J13 J23 J33 IN1L B1K B1L PLP1 inb d2 RNG2 FPLE2 v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 FR2 fc2 m4 c2 FRM2 MO4 EH4 EA4 DK4 MF24 DI2 ILEN IBY INB4 PR34 W4 MU4 WM4 KP4 KC4 KF4 KH4 KT4 KA4 KB4 KS4 KN4 FPK12 FPLE02 FP2 RSo2 RIMG2 DW4 C14 AF4 AK4 C488_4 C424_4 C456_4 V4 REL4 WF4 CH4 SCR4 HP4 HA LX4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 SPC4 MI4 STK4 AUX4 RT4 SZS4 SW4 SZV4 GLOB4 VH4 PEN4 SLR4 LRL4 SLT' NTH2 PWS2 ps As ns INsblk EPV SBSZ SREP4 INsL SBK SB3 INsB STL4 STH4 st4 S4 W4' h4 ni4 ai4 no4 ao4 rs4 CNI4 CAI4 CNO4 CAO4 PV0 PV8 SHZ4 C0_4 SH0_4 SH8_4 RQ4 RQS4 RS0_4 ZB4 m5 W5 MU5 WM5 MI5 CC5 C424_5 y11 PFS4 X5 AF5 ZP5 FW5 HP5 AEF5 RT5 ST5 CUR5 MO5 PR45 LX5 AK5 V5 REL5 WF5 CH5 SCR5 HP5o LR5 AEF5o SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 SPC5 MI5o STK5 AUX5 RT5o SZS5 SW5 SZV5 GLOB5 VH5 PEN5 SLR5 LRL5 SREP5 STL5 STH5 SZW5 CARS4 CAR4 CARQ4 CARW4 BITS4 WCL4 IN1B TLE3 S1v SI1 SF1 IBY5 PR05 FHS ALT TR5 FSTK2 FSTKS2 FIMG2 FIMGS2 ist' zr d3 s3' RNG3 FPLE3 i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 FR3 fc3 m6 FRM3 fr ED3 HP6 SOE6 AEF6 MI6 RT6 STK6 SZS6 FRK6 RCR CNS PERM6 SREP6 CUR6 CARK CARQ6 LEAF3 g3 EZL3 CWK HDK FPLE03 XLO K56.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ==== hstore slot K_INF (zr_strm zr, st') hn: the slot re-filed (A_refileIS (F): the window's id may be freed) ==== *)
    assert (FRF6 : forall a, 0 <= a < 2^64 ->
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI
                     (LBa F LA3 (lremsA fr (d_blocks d2) LBL3)) (ac_s1 F) a ->
                   ~ A_refileIS.strm_XIA (bmapA (d_blocks d2) LBL3) pv st a ->
                   m6 (Mem.wa a) = m5 (Mem.wa a) /\ (wview psegs m5 (Mem.wa a) <> None -> wview psegs m6 (Mem.wa a) <> None)).
    { intros a H1 H2 H3. apply FRK6; [exact H1| unfold LBa in H2; rewrite <- app_assoc; exact H2| exact H3]. }
    assert (INCF : incl fr (inf_blksA st)).
    { intros x Hx. apply (Permutation_in _ (Permutation_sym PERM6)). apply in_or_app; left; exact Hx. }
    assert (HP6' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m s3')
                     (LBa F LA3 (lremsA fr (d_blocks d2) LBL3)) m6).
    { unfold LBa. rewrite <- app_assoc in HP6. exact HP6. }
    assert (AEF6' : aef_cells psegs PAEF_BLOCK PAEF_EXT m6 (sd_blocks d2 (bremsA fr (d_blocks d2)))).
    { rewrite ED3 in AEF6. exact AEF6. }
    assert (SREP6' : srep_infA m6 (bmapA (bremsA fr (d_blocks d2)) (lremsA fr (d_blocks d2) LBL3)) HA pv (zr_strm zr) ist').
    { rewrite ED3 in SREP6. exact SREP6. }
    assert (CARSK : LibRepA.CARS st -> LibRepA.CARS ist') by exact (LibRepA.cars_step _ _ CARK (fun _ => CARQ6) CWK).
    assert (HDK' : is_head ist' = 0 \/ is_head ist' = is_head st) by (destruct HDK as [E|E]; [right; exact E| left; exact E]).
    pose proof (REFILE_F F RNG2 RNG3 d2 s1' s3' m5 m6 c2 LA3 LBL3 errv3 HA slot z (zr_strm zr) st ist' hnv pv
                  (ac_s1 F) fr AOKs MO5 LX5 DI2 SLT NTH2 PWS2
                  ltac:(clear - S1R; lia) ltac:(clear - ESPn; lia) FPLE3 FRF6 INCF HP6' SOE6 AEF6' MI6 RT6 STK6
                  SREP6' PERM6 CARSK HDK')
      as (MO6 & PR56 & DIR & LXR).
    rewrite <- ED3 in MO6, DIR, LXR.
    set (dR := A_refileIS.refile_iA d3 slot (zr_strm zr) ist' hnv) in *.
    unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
    pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG3 _ s3' m6 c2)
                  (ex_intro _ LA3 (ex_intro _ (lremsA fr (d_blocks d2) LBL3) (ex_intro _ errv3 MO6)))) as MCR.
    (* ---- the meter ---- *)
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF24) as MF12.
    assert (MF23 : mf 1 d2 d3).
    { rewrite ED3. apply mf_isyA.
      pose proof (mf_pc _ _ _ MF1') as P1. pose proof (mf_fe _ _ _ MF1') as E1.
      pose proof (mf_pc _ _ _ MF12) as P2. pose proof (mf_fe _ _ _ MF12) as E2. lia. }
    assert (MF0R : mf 2 d dR).
    { replace 2 with (1 + 0 + 1 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF1'| exact MF12| lia| lia]| exact MF23| lia| lia]
                       | exact (ArmKitM2A.hstore_mf0 _ _ _ _ MF23)| lia| lia]. }
    assert (PCR : d_pc dR <= d_fe dR) by (pose proof (mf_pc _ _ _ MF0R); pose proof (mf_fe _ _ _ MF0R); lia).
    assert (OBR : d_out_bytes dR + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF0R); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
    assert (FP3 : fpA F RNG3) by (fpAk FPLE03; [ exact FP]).
    (* ---- at m6: the frame (the call keeps [s1, sp): K56), the stream's z_stream (its total_in, its cursors, its
            shadow), its footprint ---- *)
    assert (AF6 : aframeA F T X5 hv sn stw h2 fsv m6).
    { pose proof AF5 as AF5c. unfold aframeA in AF5c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF5c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X5 hv sn stw h2 fsv FSV) in Ha. apply K56. clear - Ha ESPn. lia. }
    destruct (A38_kitA.aframe_slots38A F T X5 hv sn stw h2 fsv m6 AF6) as (C456_6 & _).
    destruct (A38_kitA.frame_rngs38A F RNG3 AOK ESP FP3) as (RSo3 & RIMG3).
    pose proof SREP6 as SR6c.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_hz,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_x_hz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_at_hz
      in SR6c.
    destruct SR6c as (st6 & _ & S6 & W6' & h6 & ZS6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHZ6 & _ & _)).
    destruct ZS6 as (_ & _ & _ & _ & TI6 & _ & _ & _ & _ & _ & TIR6 & _ & _ & _ & _ & _ & _).
    destruct CUR6 as (_ & CAI6 & _ & _).
    pose proof (shz0_atA m6 pv 8 PV8 ltac:(lia) ltac:(lia) ltac:(reflexivity) SHZ6) as SH8_6.
    pose proof (shz0_atA m6 pv 16 PV8 ltac:(lia) ltac:(lia) ltac:(reflexivity) SHZ6) as SH16_6.
    assert (IN6B : In (HBa ps As ns) (map to_ablock ((ac_lb F ++ LA3) ++ lremsA fr (d_blocks d2) LBL3) ++ ac_fk F)).
    { change (HBa ps As ns) with (to_ablock (ps, As, ns)). apply in_or_app; left. apply in_map.
      apply in_or_app; left. apply in_or_app; right. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns pv 112 HP6 IN6B ltac:(lia) ltac:(lia) ltac:(lia))
      as (_ & _ & RQ6 & RQS6).
    assert (RS0_6 : rngF RNG3 (Z.shiftr pv 3 + SHB) 14).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RQS6.
      eapply rng_sub; [exact RQS6| |];
        unfold SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV0 PV8;
        Z.div_mod_to_equations; lia. }
    (* ==== S3: the note "inf_sync in=%lu rc=%d left=%lu tin=%lu" (a22A_s4: rc kept in s4, avail_in and total_in read
            behind their shadow checks) ==== *)
    apply im_prefix.
    eapply (A_A22_walk.a22A_s4 FR3 fc3 (ac_s1 F) (V_A F) _ RNG3 m6 pv (zlength inb - zr_consumed zr)
              (wz (zlength inb)) (wz (zr_rc zr)) (wz (zs_total_in (zr_strm zr))));
      [ exact ZB4 | clear - S1R AL; lia | clear - S1R; lia | zlenS; clear - CNS ILEN; lia
      | exact C456_6 | exact CAI6 | exact (proj1 TI6) | exact SH8_6 | exact SH16_6
      | eapply rng_sub; [exact RQ6| lia| lia] | exact RS0_6 | exact (RSo3 456 ltac:(lia) ltac:(lia)) | ].
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (NOTE F RNG3 dR s3' m6 c2 SYLineA.ZF_inf_sync_r2 _
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (zlength inb);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (zlength inb - zr_consumed zr);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (zs_total_in (zr_strm zr))]
                A_A22_walk.A_FMT65 (ac_s1 F) []);
        [ exact AOKs | exact FP3 | exact MCR | exact SMF0 | exact SMF3
        | unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; unfold ARM_STACK_A in *; lia
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA]; rewrite !Z_to_bv_unsigned; change (bv_modulus 64) with (2^64);
          rewrite A_copyTA.mod64_mod32CT;
          split; [split; [zlenS; lia| apply Z.mod_small; try change (bv_modulus 64) with (2^64); zlenS; lia]|];
          split; [split; [exact RCR| reflexivity]|];
          split; [split; [zlenS; clear - CNS ILEN; lia
                         | apply Z.mod_small; try change (bv_modulus 64) with (2^64); zlenS; clear - CNS ILEN; lia]|];
          split; [split; [exact TIR6| apply Z.mod_small; try change (bv_modulus 64) with (2^64); exact TIR6]| exact I]
        | unfold DslZlib.nl; apply SYLineA.zline_inf_syncSY; [zlenS; lia| exact RCR| zlenS; clear - CNS ILEN; lia| exact TIR6]
        | vm_compute; reflexivity
        | apply sync_line_lenSY | apply sync_line_bytesSY | exact OBR | exact FRM3 ]. }
    cbv beta. intros [[] d7] s7' RNG7 ms7 (FPLE7 & PO7).
    destruct PO7 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR7 & fc7 & m7 & -> & FRM7
                     & Ed7 & MC7 & PR67 & MU7 & WM7 & KP7).
    cbn [snd] in Ed7. subst d7. cbn [fst snd]. cbv beta.
    match type of MC7 with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
    change (A_nsiteS.vnote_dA true l1 dR) with (vnote_d true l1 dR) in *.
    match type of MC7 with MemInvAc _ _ _ _ _ _ _ _ _ ?c => set (c7 := c) in * end.
    pose proof (ArmKitM1A.vnote_d_pcfe true l1 dR) as (P7 & F7e & O7).
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply sync_line_lenSY).
    assert (DI7 : dinv (vnote_d true l1 dR)) by (apply vnote_d_dinv; [lia| exact OBR| exact DIR]).
    assert (MF07 : mf 3 d (vnote_d true l1 dR)).
    { replace 3 with (2 + 1) by reflexivity. eapply mf_trans; [exact MF0R| apply vnote_d_mf; [lia| exact PCR]| lia| lia]. }
    assert (OB7 : d_out_bytes (vnote_d true l1 dR) + 239 < 2^63)
      by (rewrite O7; pose proof (mf_out_bytes _ _ _ MF0R); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
    fptr_as FPLE03 FPLE7 FPLE07.
    assert (FP7 : fpA F RNG7) by (fpAk FPLE07; [ exact FP]).
    (* ---- the stream's msg cell at m7: the slot's representation in the reopened invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG7 _ s7' m7 _) MC7) as (LA7 & LBL7 & errv7 & MO7).
    pose proof MO7 as (_ & _ & _ & _ & _ & HP7 & LR7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _ & _ & _ & _ & _ & _
                       & GLOB7 & _ & _).
    fold (LBa F LA7 LBL7) in HP7.
    destruct LR7 as (HA7 & LX7).
    pose proof LX7 as (_ & (_ & SLR7) & _).
    pose proof (ArmKitM2A.vnote_d_same true l1 dR) as (_ & EH7 & _).
    assert (EH3 : d_h d3 = d_h d2) by (rewrite ED3; reflexivity).
    assert (NTHR : nthN slot (d_h dR) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
    { subst dR. unfold A_refileIS.refile_iA.
      transitivity (nthN slot (set_nthN slot (d_h d3) {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})
                      h_empty); [reflexivity|].
      apply A_hsiteA.nthN_set_nthN_sameA. rewrite EH3, (vw_h_len _ (di_wf _ DI2)). exact SLT'. }
    assert (PWS7 : nthN slot (pws c7) 0 = pv) by exact PWS2.
    pose proof (SLR7 (N.to_nat slot) SLT') as SL7.
    rewrite <- !nthN_nth, PWS7, EH7, NTHR in SL7.
    unfold slot_repA in SL7. cbn [h_kind h_p h_n] in SL7. destruct SL7 as (_ & _ & ILA7 & SREP7).
    destruct ILA7 as ([[ps7 As7] ns7] & INsblk7 & EPV7 & SBSZ7).
    unfold ab3_addr, ab3_size in EPV7, SBSZ7. cbn [fst snd] in EPV7, SBSZ7.
    assert (INs7 : In (ps7, As7, ns7) (ac_lb F ++ LA7 ++ LBL7)).
    { apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk7. }
    pose proof (blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 INs7) as (_ & _ & SB73).
    unfold ab3_addr, ab3_size in SB73. cbn [fst snd] in SB73.
    assert (IN7B : In (HBa ps7 As7 ns7) (LBa F LA7 LBL7)).
    { change (HBa ps7 As7 ns7) with (to_ablock (ps7, As7, ns7)). apply In_LBa_l. exact INs7. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_hz,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_x_hz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_at_hz
      in SREP7.
    destruct SREP7 as (st7 & _ & S7 & W7 & h7 & ZS7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHZ7 & _ & _)).
    destruct ZS7 as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & ZM & MSG7) & _ & _ & _ & _ & _ & PV0' & PV8' & _).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ ps7 As7 ns7 (pv + 48) 8 HP7 IN7B ltac:(lia) ltac:(lia) ltac:(lia))
      as (_ & _ & RQ48 & RQS48).
    assert (RS48 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG7 (shadow_of (pv + 48)) 1).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RQS48.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RQS48| |];
        unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV0' PV8';
        Z.div_mod_to_equations; lia. }
    assert (MSGN : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0).
    { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.zmsg_infA in ZM. rewrite E in ZM.
      destruct ZM as [[_ ->]|[R _]]; [reflexivity| unfold MSG_NULL in R; lia]. }
    assert (MSGT : zs_msg (zr_strm zr) <> MSG_NULL -> 0 < ma /\ A_notemsgS.msg_strA m7 ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))).
    { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.zmsg_infA in ZM.
      destruct ZM as [[Xq _]|[R IN]]; [contradiction|].
      destruct (MSGB_A m7 _ ma MI7 R IN) as (P0 & K).
      destruct (MSGS m7 MI7 GLOB7 _ ma R IN) as (SZ & AW).
      split; [exact P0| exact (K SZ AW)]. }
    (* ==== S4: note_msg(V, s) (a22A_s5) ==== *)
    apply im_prefix.
    eapply (A_A22_walk.a22A_s5 FR7 fc7 (ac_s1 F) (V_A F) _ RNG7 m7 pv).
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (NMSG F RNG7 (vnote_d true l1 dR) s7' m7 c7 LA7 LBL7 errv7 (zr_strm zr) pv ma (ac_s1 F)).
      - exact AOKs.
      - exact FP7.
      - exact MO7.
      - exact SMF0.
      - exact SMF3.
      - unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A. clear - ESPn. lia.
      - clear - ESPn. lia.
      - clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - exact MSG7.
      - clear - PV8'. Z.div_mod_to_equations. lia.
      - clear - PV0'. lia.
      - left. clear - SB73 EPV7 SBSZ7 S1R. lia.
      - clear - SB73 EPV7 SBSZ7 AH. lia.
      - exact (shz0_atA m7 pv 48 PV8' ltac:(clear - PV0'; lia) ltac:(lia) ltac:(reflexivity) SHZ7).
      - exact RQ48.
      - exact RS48.
      - exact MSGN.
      - exact MSGT.
      - exact OB7.
      - exact FRM7. }
    cbv beta. intros [[] d8] s8' RNG8 ms8 (FPLE8 & PO8).
    unfold A_nsiteSo.note_postAo in PO8.
    destruct PO8 as (k0 & k1 & k2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & k3 & k4 & k5 & k6 & FR8 & fc8 & m8 & -> & FRM8
                     & Ed8 & MO8 & PR78 & MU8 & WM8 & KP8).
    cbn [snd] in Ed8. subst d8. cbn [fst snd]. cbv beta.
    set (l2 := A_notemsgS.nm_lineA (zr_strm zr)) in *.
    change (A_nsiteS.vnote_dA true l2 (vnote_d true l1 dR)) with (vnote_d true l2 (vnote_d true l1 dR)) in *.
    assert (LL2 : zlength l2 <= 239) by (subst l2; apply nm_line_lenSD).
    assert (DI8 : dinv (vnote_d true l2 (vnote_d true l1 dR))) by (apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
    assert (MF08 : mf 4 d (vnote_d true l2 (vnote_d true l1 dR))).
    { replace 4 with (3 + 1) by reflexivity.
      eapply mf_trans; [exact MF07| apply vnote_d_mf; [exact LL2| rewrite P7, F7e; exact PCR]| lia| lia]. }
    fptr_as FPLE07 FPLE8 FPLE08.
    assert (FP8 : fpA F RNG8) by (fpAk FPLE08; [ exact FP]).
    pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG8 _ s8' m8 _)
                  (ex_intro _ LA7 (ex_intro _ LBL7 (ex_intro _ errv7 MO8)))) as MC8.
    (* ---- at m7, m8: target_run's frame (the notes keep what lies at or above their sp = s1), the locals, the
            preservation ---- *)
    assert (AF7 : aframeA F T X5 hv sn stw h2 fsv m7).
    { pose proof AF6 as AF6c. unfold aframeA in AF6c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF6c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X5 hv sn stw h2 fsv FSV) in Ha. apply KP7. clear - Ha S1R. lia. }
    assert (AF8 : aframeA F T X5 hv sn stw h2 fsv m8).
    { pose proof AF7 as AF7c. unfold aframeA in AF7c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF7c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X5 hv sn stw h2 fsv FSV) in Ha. apply KP8. clear - Ha S1R. lia. }
    assert (AK6 : afkA F m6) by exact (ASpKitS.afk_keepVA AI F m5 m6 AOK PR56 AK5).
    assert (AK7 : afkA F m7) by exact (ASpKitS.afk_keepVA AI F m6 m7 AOK PR67 AK6).
    assert (AK8 : afkA F m8) by exact (ASpKitS.afk_keepVA AI F m7 m8 AOK PR78 AK7).
    destruct (A38_kitA.aframe_slots38A F T X5 hv sn stw h2 fsv m8 AF8) as (C456_8 & _).
    pose proof (aframe_slot424A F T X5 hv sn stw h2 fsv m8 AF8) as C424_8.
    assert (PR08 : presFA AI F (winVA F) m m8).
    { eapply (ASpPres.presFA_trans AI F); [exact PR05|].
      eapply (ASpPres.presFA_trans AI F); [exact PR56|].
      eapply (ASpPres.presFA_trans AI F); [exact PR67| exact PR78]. }
    destruct (A38_kitA.frame_rngs38A F RNG8 AOK ESP FP8) as (RSo8 & RIMG8).
    assert (RCV : 0 <= rc_okZ (zr_rc zr) <= 2)
      by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); lia).
    (* ---- at m8: the invariant opened, the slot's stream, its cursor cells and shadow ---- *)
    pose proof MO8 as (V8 & REL8 & WF8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & SPC8
                       & MI8 & STK8 & AUX8 & RT8 & SZS8 & SW8 & SZV8 & GLOB8 & VH8 & PEN8).
    fold (LBa F LA7 LBL7) in HP8.
    destruct LR8 as (HA8 & LX8).
    pose proof LX8 as (_ & (_ & SLR8) & _).
    pose proof (ArmKitM2A.vnote_d_same true l2 (vnote_d true l1 dR)) as (_ & EH8 & _).
    assert (NTH8 : nthN slot (d_h (vnote_d true l2 (vnote_d true l1 dR))) h_empty
                   = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})
      by (rewrite EH8, EH7; exact NTHR).
    match type of MO8 with MemInvAo _ _ _ _ _ _ _ _ _ ?c _ _ _ => set (c8 := c) in * end.
    assert (PWS8 : nthN slot (pws c8) 0 = pv) by exact PWS2.
    pose proof (SLR8 (N.to_nat slot) SLT') as SL8.
    rewrite <- !nthN_nth, PWS8, NTH8 in SL8.
    unfold slot_repA in SL8. cbn [h_kind h_p h_n] in SL8. destruct SL8 as (_ & _ & ILA8 & SREP8).
    destruct ILA8 as ([[ps8 As8] ns8] & INsblk8 & EPV8 & SBSZ8).
    unfold ab3_addr, ab3_size in EPV8, SBSZ8. cbn [fst snd] in EPV8, SBSZ8.
    assert (INs8 : In (ps8, As8, ns8) (ac_lb F ++ LA7 ++ LBL7)).
    { apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk8. }
    assert (IN8B : In (HBa ps8 As8 ns8) (LBa F LA7 LBL7)).
    { change (HBa ps8 As8 ns8) with (to_ablock (ps8, As8, ns8)). apply In_LBa_l. exact INs8. }
    pose proof (blkA_range AI _ _ _ F LA7 LBL7 m8 _ HP8 INs8) as (SBK8 & _ & SB83).
    unfold ab3_addr, ab3_size in SBK8, SB83. cbn [fst snd] in SBK8, SB83.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in SBK8.
    pose proof SREP8 as SR8c.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_hz,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_x_hz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_at_hz
      in SR8c.
    destruct SR8c as (st8 & _ & S8 & W8' & h8 & ZS8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHZ8 & _ & _)).
    destruct ZS8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni8 & ai8 & no8 & ao8 & rs8 & CNI8 & CAI8 & CNO8 & CAO8 & _)
                     & _ & _ & _ & _ & PV0_8 & PV8_8 & _).
    assert (C0_8 : rw_cells psegs m8 pv [C8 ni8; C4 ai8]).
    { apply rw_cells_pairA; [| exact CAI8]. replace pv with (pv + AddrA.o_z_stream__next_in) at 1 by (cbn; lia). exact CNI8. }
    pose proof (shz0_atA m8 pv 0 PV8_8 ltac:(lia) ltac:(lia) ltac:(reflexivity) SHZ8) as SH0_8.
    pose proof (shz0_atA m8 pv 8 PV8_8 ltac:(lia) ltac:(lia) ltac:(reflexivity) SHZ8) as SH8_8.
    rewrite Z.add_0_r in SH0_8.
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ ps8 As8 ns8 pv 112 HP8 IN8B ltac:(clear - EPV8; lia)
                ltac:(clear - EPV8 SBSZ8; lia) ltac:(clear; lia))
      as (_ & _ & RQ8 & RQS8).
    assert (RS0_8 : rngF RNG8 (Z.shiftr pv 3 + SHB) 14).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RQS8.
      eapply rng_sub; [exact RQS8| |];
        unfold SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV0_8 PV8_8;
        Z.div_mod_to_equations; lia. }
    (* ==== ret (rc_okZ rc): a22A_s6 (next_in / avail_in cleared; s8 = (rc != 0); s4 = the word 424 = the op index;
            s6 = the word 456 = SHB) and the tail entry + 0x566c ==== *)
    apply A_hsiteA.implMDA_retD'.
    eapply (A_A22_walk.a22A_s6 FR8 fc8 (ac_s1 F) (V_A F) _ RNG8 m8 pv (zr_rc zr) ni8 ai8 (wz SHB) (wz (ax_424 X5)));
      [ exact ZB4 | clear - S1R AL; lia | clear - S1R; lia | exact RCR | exact MI8
      | exact C456_8 | exact C424_8 | exact C0_8 | exact SH0_8 | exact SH8_8
      | eapply rng_sub; [exact RQ8| lia| lia] | exact RS0_8
      | exact (RSo8 456 ltac:(lia) ltac:(lia)) | exact (RSo8 424 ltac:(lia) ltac:(lia)) | ].
    intros m9 MU9 WM9 MI9 CC9 y10.
    set (W9 := [(pv, pv + 12)]) in MU9.
    (* ---- the cursors cleared, as a re-file in place (A_ipushLA.cur_closeA at s1: the frame is not written) ---- *)
    assert (ZP9 : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA7 LBL7) (ac_s1 F) a ->
                  ~ LibRepA.cur_ivlA pv a ->
                  m9 (Mem.wa a) = m8 (Mem.wa a) /\ (wview psegs m8 (Mem.wa a) <> None -> wview psegs m9 (Mem.wa a) <> None)).
    { intros a Ha AC NC. split; [| apply WM9]. apply MU9. rewrite Mem.wa_unsigned by lia. subst W9. cbn [outside].
      unfold LibRepA.cur_ivlA in NC. lia. }
    assert (FW9 : Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range CI (LBa F LA7 LBL7)
                                      (ATOP + 4096) (fst iv) (snd iv - fst iv)) W9).
    { subst W9. constructor; [| constructor].
      right; left. exists (to_ablock (ps8, As8, ns8)). split; [exact (In_LBa_l _ _ _ _ INs8)| cbn; clear - EPV8 SBSZ8; lia]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m8 m9 W9 HP8 MU9 WM9 FW9) as HP9.
    assert (AEF9 : aef_cells psegs PAEF_BLOCK PAEF_EXT m9 (vnote_d true l2 (vnote_d true l1 dR))).
    { apply (ATopKitA.aef_cells_munchNA W9 m8 m9 _ AEF8 MU9 WM9). subst W9.
      constructor; [cbn; clear - SBK8 EPV8 SBSZ8 SB83 AL; lia| constructor]. }
    assert (RT9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m9).
    { apply (A_hclearA.rt_cellsA_munch W9 m8 m9 RT8 MU9 WM9). intros x Hx. subst W9. cbn [outside].
      unfold A_hclearA.A_rt_pages in Hx. clear - Hx SBK8 EPV8 SBSZ8 SB83 AL. repeat split; try exact I; lia. }
    destruct (stk_split psegs m8 (ac_lo F) (ac_s1 F) (ac_sp F) STK8 ltac:(clear - S1R ESPn; lia)) as [STL8 STH8].
    assert (ST9 : stk psegs m9 (ac_lo F) (ac_s1 F)).
    { apply (stk_transport_disjoint psegs W9 m8 m9 (ac_lo F) (ac_s1 F) STL8 MU9 WM9). subst W9. cbn [disjoint_from].
      clear - SBK8 EPV8 SBSZ8 SB83 S1R AL. repeat split; try exact I; lia. }
    assert (CUR9 : exists ni ai no ao : word, LibRepA.zs_curwA m9 pv ni ai no ao).
    { exists (wz 0), (wz 0), no8, ao8. unfold LibRepA.zs_curwA. rewrite Z.add_0_r.
      destruct (proj1 (Startup_kit.rw_cells_app psegs m9 pv [C8 (wz 0)] [C4 (wz 0)]) CC9) as [X1 X2].
      split; [exact X1|]. split; [exact X2|].
      split.
      - eapply rw_cells_transport; [exact CNO8| exact MU9| exact WM9|]. subst W9. cbn [disjoint_from cells_size csize].
        repeat split; try exact I; cbn; lia.
      - eapply rw_cells_transport; [exact CAO8| exact MU9| exact WM9|]. subst W9. cbn [disjoint_from cells_size csize].
        repeat split; try exact I; cbn; lia. }
    destruct (A_ipushLA.cur_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                ACI_SSP ACI_BUFH ACI_RSEG F RNG8 _ s8' m8 m9 c8 LA7 LBL7 errv7 HA8 slot (zr_strm zr) ist' hnv pv (ac_s1 F)
                AOKs MO8 LX8 DI8 SLT NTH8 PWS8
                ltac:(clear - S1R; lia) ltac:(clear - ESPn; lia) ZP9 HP9 AEF9 MI9 RT9 ST9 CUR9)
      as (MO9 & PR89 & LX9).
    pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG8 _ s8' m9 c8)
                  (ex_intro _ LA7 (ex_intro _ LBL7 (ex_intro _ errv7 MO9)))) as MC9.
    assert (AF9 : aframeA F T X5 hv sn stw h2 fsv m9).
    { apply (AFrameWA.aframe_keepA F T X5 hv sn stw h2 fsv W9 m8 m9 FSV AF8 MU9 WM9). subst W9. cbn [disjoint_from].
      clear - PFS4 S1R. repeat split; try exact I; lia. }
    assert (AK9 : afkA F m9) by exact (ASpKitS.afk_keepVA AI F m8 m9 AOK PR89 AK8).
    assert (PR09 : presFA AI F (winVA F) m m9) by (eapply (ASpPres.presFA_trans AI F); [exact PR08| exact PR89]).
    replace (wz (if zr_rc zr =? 0 then 0 else 1)) with (wz (rc_okZ (zr_rc zr)))
      by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
    apply evt_done. cbv beta. left.
    eapply (A_tr_closeA.arm_tailQ_introA LIB hp AI glob_shzA F RNG RNG8 22%N (rc_okZ (zr_rc zr)) d
              (vnote_d true l2 (vnote_d true l1 dR)) s8' T X5 hv sn stw h2 fsv m m9);
      [ exact RCV | ].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG8 d (vnote_d true l2 (vnote_d true l1 dR)) s8' m m9 _ T X5 hv sn stw h2 fsv 4);
      [ exact FPLE08 | exact FP8 | exact ESP | exact AOK | exact MC9 | exact AF9 | exact AK9
      | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR09| exact WVA]
      | exact DI8 | exact MF08 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM8 ].
  Qed.

  Theorem isync_AxTS :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB hp AI glob_shzA exit_kitA 22%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS.
    intros F RNG d s T X hv sn stw h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM XKT SMF2 TRR S0B.
    (* ==== the split: the walk to the tail entry or to the rc 2 entry, then       's closes ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (fun p s' RNG' ms' =>
                 A_tr_closeA.arm_tailQA LIB hp AI glob_shzA F RNG 22%N d m T sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0
                   p s' RNG' ms'
                 \/ A_tr_skipA.arm_skipQA LIB hp AI glob_shzA F RNG 22%N d m T sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0
                      p s' RNG' ms')).
    2: { intros a d' s' RNG' ms' HQ. cbv beta in HQ. destruct HQ as [HQ|HQ].
         - eapply (A_tr_closeA.arm_tailQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF);
             [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ].
         - eapply (A_tr_skipA.arm_skipQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF);
             [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ]. }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    (* THE FRAME-TOP CONJUNCT of actx_okA (its 8th: `ac_sp F - 32 <= al_top (ac_L F)` at ArmStmtA r4) is named TOPW
       here and TOP is CLEARED: no line of this proof uses more than `ac_sp F - 32 <= al_top`, by name or through lia. *)
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    assert (TOPW : ac_sp F - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)) by (clear - TOP; lia).
    clear TOP.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    (* ---- where target_run's fake frame and its real frame lie ---- *)
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) by (clear - FWIN AL; lia).
    clear FWIN FKF.
    assert (S1R : ac_lo F + (ARM_STACK_A - A_TRF_SIZE) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F
                  /\ 0 <= ac_s1 F)
      by (unfold ARM_STACK_A, A_TRF_SIZE in *; clear - ALO ALS AAB AB47 ESPn AL; lia).
    unfold ARM_STACK_A, A_TRF_SIZE in S1R.
    assert (VLO : V_A F + 568 <= ac_lo F) by (unfold V_A, A_V_OFF; clear - FBL S1R; lia).
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 22%N d) with (zstepD 22%N d).
    rewrite Z22. unfold ZArmsGen.op_inf_sync_r2.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo0 & RIMG0).
    (* ==== a22A_s1: a0 = V ; a1 = NULL ; jal want_inf; nothing stored: the memory and the frame are the entry's ==== *)
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 22%N) with A_A22_walk.A22_ENTRY.
    apply (A_A22_walk.a22A_s1 FR fc (ac_s1 F) (V_A F)).
    (* ---- the state at want_inf's entry, under the 11-15 proof's names ---- *)
    pose proof MC as MC1. pose proof AF as AF1. pose proof AK as AK1.
    pose proof (ASpPres.presFA_refl AI F (winVA F) m) as P01.
    set (XK := X) in *. set (m1 := m) in *.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    (* ---- target_run's frame, split at the out slot (the form want_def's site takes) ---- *)
    pose proof AF1 as AF1c. unfold aframeA, aframe_cells in AF1c.
    set (flo := aflo_cells (ac_fr F) T XK) in *.
    set (fhi := afhi_cells sn stw h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T XK w sn stw h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (FLO : Z.of_nat (cells_size flo) = 568) by (unfold flo; rewrite aflo_cells_size; reflexivity).
    (* ==== w <- want_inf (WSITE, hn = 0): no free-trace premise (want_def's), one more: the out slot is a word ==== *)
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    (* SITE CALL (A_wisiteS, the out-slot form, CALLERS OWE (ii)): ONE MORE BULLET after the frame's equation:
       `sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32` (the out slot at s1 + 568 lies below the frame's last 32 bytes) *)
    { eapply (WSITE F RNG d s m1 c LA1 LBL1 errv1 0 (ac_s1 F) flo fhi hv);
        [ exact AOKs | exact FP | exact MO1 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | exact PLP | exact ROOM | exact ARS | exact AF1c
        | rewrite (FSZw hv); lia
        | clear - FLO ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wisiteS.WI_STACK_A, KILL_STACK_A; lia
        | left; reflexivity
        | unfold flo; rewrite aflo_cells_size; reflexivity
        | unfold A_A22_walk.A22_RET_WI; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wisiteS.wiA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR13 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd]. cbv beta iota.
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSo1 & RIMG1).
    assert (HV0 : hv' = hv) by (destruct w as [[[[slot hnv] z] st]|];
                                 [destruct WR as (_ & _ & _ & _ & _ & Xh); cbn [Z.eqb] in Xh; exact Xh
                                 | destruct WR as (_ & Xh); exact (Xh eq_refl)]).
    subst hv'.
    (* ---- at m3: the frame, the locals (the site keeps the callers' frames), the preservation ---- *)
    assert (AF3 : aframeA F T XK hv sn stw h2 fsv m3) by exact FRC3.
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m1 m3 AOK PR13 AK1).
    assert (PR03 : presFA AI F (winVA F) m m3) by exact (ASpPres.presFA_trans AI F _ _ _ _ P01 PR13).
    pose proof (aframe_slot488A F T XK hv sn stw h2 fsv m3 AF3) as C488_3.
    (* ==== t <- zget ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 _ (fun d0 => (d_t d0, d0))); [intros s0'; reflexivity|].
    cbn [fst snd].
    (* the sc_in cell at m3 (scratch_okA's first buffer, 8192 bytes: the block (p1, A1, 8208)) *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & SPC3
                       & MI3 & STK3 & AUX3 & RT3 & SZS3 & SW3 & SZV3 & GLOB3 & VH3 & PEN3).
    fold (LBa F LA3 LBL3) in HP3.
    pose proof SCR3 as (T13 & T23 & T33 & T43 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA3
                        & C13 & C23 & C33 & C43 & J13 & J23 & J33).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA3 ++ LBL3)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; tauto. }
    pose proof (blkA_range AI _ _ _ F LA3 LBL3 m3 _ HP3 IN1L) as (Y1 & _ & Y3).
    unfold ab3_addr, ab3_size in Y1, Y3. cbn [fst snd] in Y1, Y3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in Y1.
    assert (B1L : AddrA.img_hi <= A1 /\ A1 + 8208 <= ATOP) by (clear - Y1 Y3; lia).
    rename Y1 into B1K. clear Y3.
    destruct w as [[[[slot hnv] z] st]|].
    2: { (* ======== no stream: SKIP (target_run + 0x2ba0,          's A_tr_skipA) ======== *)
      destruct WR as (-> & _).
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A22_walk.a22A_s2 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 0 (A1 + 16));
        [ lia | clear - B1L AH; lia | clear - S1R; lia | clear - S1R; lia | exact C488_3 | exact C13
        | exact (RSo1 488 ltac:(lia) ltac:(lia)) | exact RIMG1 | intros _ | intros X0; exfalso; apply X0; reflexivity ].
      apply evt_done. cbv beta. right.
      eapply (A_tr_skipA.arm_skipQ_introA LIB hp AI glob_shzA F RNG RNG1 22%N d d1 s1' T XK hv sn stw h2 fsv m m3).
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG1 d d1 s1' m m3 c1 T XK hv sn stw h2 fsv 1);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC3 | exact FRC3 | exact AK3
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR03| exact WVA]
        | exact DI1 | exact MF1' | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== a stream: the input buffer is staged ======== *)
    destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & _).
    rewrite T13. cbn [negb]. cbv beta iota.
    apply im_prefix.
    eapply (A_A22_walk.a22A_s2 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 pv (A1 + 16));
      [ lia | clear - B1L AH; lia | clear - S1R; lia | clear - S1R; lia | exact C488_3 | exact C13
      | exact (RSo1 488 ltac:(lia) ltac:(lia)) | exact RIMG1 | intros X0; exfalso; clear - X0 PVR; lia | intros _ ].
    apply evt_done.
    (* ==== inb <- stage SC_IN K_ZBUF (STAGE, at sp = s1, i = 0) ==== *)
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite (mfa_prog _ _ _ MF1); exact PLP).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (STAGE F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3 0%nat (A1 + 16) K_ZBUF (ac_s1 F));
        [ exact AOKs | exact FP1 | exact MO3 | exact DI1 | exact PLP1 | lia
        | exact C13 | clear - B1L AH; lia | right; reflexivity
        | unfold ARM_STACK_A, A_stageSo.STAGE_STACK_A; clear - ESPn; lia
        | clear - ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold A_A22_walk.A22_RET_STAGE; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM1 ]. }
    cbv beta. intros [inb d2] s2' RNG2 ms2 (FPLE2 & ES2 & PO2). subst s2'.
    unfold A_stageSo.stage_postAo in PO2.
    destruct PO2 as (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & FR2 & fc2 & m4 & c2 & -> & FRM2
                     & MO4 & EH4 & EA4 & DK4 & MF24 & DI2 & ILEN & IBY & INB4 & PR34 & MU4 & WM4).
    cbn [fst snd]. cbv beta.
    change (Z.of_N (A_stageSo.scr_capA 0)) with 8192 in ILEN, MU4.
    unfold A_stageSo.STAGE_STACK_A in MU4.
    pose proof DK4 as (KP4 & KC4 & KF4 & KH4 & KT4 & KA4 & KB4 & KS4 & KN4 & _).
    assert (FPK12 : fpk (ac_L F) RNG1 RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) RNG1 RNG2 FPLE2).
    assert (FPLE02 : fpk (ac_L F) RNG RNG2)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPK12]).
    assert (FP2 : fpA F RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG2 RNG _ _ m AOKs HP FPK12 FP1).
    destruct (A38_kitA.frame_rngs38A F RNG2 AOK ESP FP2) as (RSo2 & RIMG2).
    (* ---- the stage's writes: V's two words, sc_in's payload, its stack window below s1; apart from the frame and
            sc_in's cell ---- *)
    match type of MU4 with munch ?W0 _ _ => set (W4 := W0) in MU4 end.
    assert (DW4 : forall A0 n0, (A0 + n0 <= V_A F + 16 \/ V_A F + 176 <= A0) ->
                    (A0 + n0 <= A1 + 16 \/ A1 + 16 + 8192 <= A0) ->
                    (A0 + n0 <= ac_s1 F - 4144 \/ ac_s1 F <= A0) -> disjoint_from W4 A0 n0).
    { intros A0 n0 H1 H2 H3. subst W4. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
    assert (C14 : rw_cells psegs m4 AddrA.d_sc_in [C8 (wz (A1 + 16))]).
    { eapply rw_cells_transport; [exact C13| exact MU4| exact WM4|].
      change (Z.of_nat (cells_size [C8 (wz (A1 + 16))])) with 8.
      apply DW4; unfold V_A, A_V_OFF; clear - B1L FBL S1R AL; lia. }
    assert (AF4 : aframeA F T XK hv sn stw h2 fsv m4).
    { apply (A4_ubA.aframe_keep4A F T XK hv sn stw h2 fsv W4 m3 m4 FSV AF3 MU4 WM4).
      apply DW4; clear - VLO B1L S1R; lia. }
    assert (AK4 : afkA F m4) by exact (ASpKitS.afk_keepVA AI F m3 m4 AOK PR34 AK3).
    pose proof (aframe_slot488A F T XK hv sn stw h2 fsv m4 AF4) as C488_4.
    pose proof (aframe_slot424A F T XK hv sn stw h2 fsv m4 AF4) as C424_4.
    destruct (A38_kitA.aframe_slots38A F T XK hv sn stw h2 fsv m4 AF4) as (C456_4 & _).
    (* ---- the invariant at m4, the slot's stream ---- *)
    pose proof MO4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & SPC4
                       & MI4 & STK4 & AUX4 & RT4 & SZS4 & SW4 & SZV4 & GLOB4 & VH4 & PEN4).
    fold (LBa F LA3 LBL3) in HP4.
    destruct LR4 as (HA & LX4).
    pose proof LX4 as (_ & (_ & SLR4) & LRL4 & _).
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hnv |})
      by (rewrite KH4; exact NTH1).
    assert (PWS2 : nthN slot (pws c2) 0 = pv) by (unfold pws; rewrite EH4; exact PWS1).
    pose proof (SLR4 (N.to_nat slot) SLT') as SL4.
    rewrite <- !nthN_nth, PWS2, NTH2 in SL4.
    unfold slot_repA in SL4. cbn [h_kind h_p h_n] in SL4. destruct SL4 as (_ & _ & ILA4 & SREP4).
    destruct ILA4 as ([[ps As] ns] & INsblk & EPV & SBSZ).
    unfold ab3_addr, ab3_size in EPV, SBSZ. cbn [fst snd] in EPV, SBSZ.
    assert (INsL : In (ps, As, ns) (ac_lb F ++ LA3 ++ LBL3)).
    { apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
    pose proof (blkA_range AI _ _ _ F LA3 LBL3 m4 _ HP4 INsL) as (SBK & _ & SB3).
    unfold ab3_addr, ab3_size in SBK, SB3. cbn [fst snd] in SBK, SB3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in SBK.
    assert (INsB : In (HBa ps As ns) (LBa F LA3 LBL3)).
    { change (HBa ps As ns) with (to_ablock (ps, As, ns)). apply In_LBa_l. exact INsL. }
    destruct (stk_split psegs m4 (ac_lo F) (ac_s1 F) (ac_sp F) STK4 ltac:(unfold ARM_STACK_A in *; lia))
      as [STL4 STH4].
    (* ---- the z_stream at m4: its cursor cells, its total_in, its shadow (srep_infA's zsrepA / isk_shA) ---- *)
    pose proof SREP4 as SR4c.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_hz,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_x_hz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_at_hz
      in SR4c.
    destruct SR4c as (st4 & _ & S4 & W4' & h4 & ZS4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHZ4 & _ & _)).
    destruct ZS4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni4 & ai4 & no4 & ao4 & rs4 & CNI4 & CAI4 & CNO4 & CAO4 & _)
                     & _ & _ & _ & _ & PV0 & PV8 & _).
    assert (C0_4 : rw_cells psegs m4 pv [C8 ni4; C4 ai4]).
    { apply rw_cells_pairA; [| exact CAI4]. replace pv with (pv + AddrA.o_z_stream__next_in) at 1 by (cbn; lia). exact CNI4. }
    pose proof (shz0_atA m4 pv 0 PV8 ltac:(lia) ltac:(lia) ltac:(reflexivity) SHZ4) as SH0_4.
    pose proof (shz0_atA m4 pv 8 PV8 ltac:(lia) ltac:(lia) ltac:(reflexivity) SHZ4) as SH8_4.
    rewrite Z.add_0_r in SH0_4.
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns pv 112 HP4 INsB ltac:(lia) ltac:(lia) ltac:(lia))
      as (_ & _ & RQ4 & RQS4).
    assert (RS0_4 : rngF RNG2 (Z.shiftr pv 3 + SHB) 14).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RQS4.
      eapply rng_sub; [exact RQS4| |];
        unfold SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV0 PV8;
        Z.div_mod_to_equations; lia. }
    assert (ZB4 : ASegKitA.zsblkS (ac_s1 F) pv).
    { unfold ASegKitA.zsblkS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
      unfold ARM_STACK_A in *. clear - SBK EPV SBSZ SB3 AL AH ALO ALS AAB AB47 S1R. Z.div_mod_to_equations. lia. }
    (* ==== the cursors set, the op index parked (a22A_s3), then inflateSync(s) ==== *)
    apply im_prefix.
    eapply (A_A22_walk.a22A_s3 FR2 fc2 (ac_s1 F) (V_A F) _ RNG2 m4 pv (A1 + 16) (wz (zlength inb)) ni4 ai4
              (wz (ax_424 XK)));
      [ exact ZB4 | clear - S1R AL; lia | clear - S1R; lia | clear - B1L AH; lia | exact MI4
      | exact C456_4 | exact C488_4 | exact C424_4 | exact C14 | exact C0_4 | exact SH0_4 | exact SH8_4
      | exact RIMG2 | eapply rng_sub; [exact RQ4| lia| lia] | exact RS0_4
      | exact (RSo2 456 ltac:(lia) ltac:(lia)) | exact (RSo2 488 ltac:(lia) ltac:(lia))
      | exact (RSo2 424 ltac:(lia) ltac:(lia)) | ].
    intros m5 MU5 WM5 MI5 CC5 C424_5 y11.
    pose proof ZB4 as ZB4u. unfold ASegKitA.zsblkS in ZB4u. destruct ZB4u as (_ & _ & PFS4 & _).
    set (W5 := [(pv, pv + 12); (ac_s1 F + 424, ac_s1 F + 432)]) in MU5.
    (* ---- the frame at m5: the op index parked in the word 424 (AFrameWA.aframe_setsA), the rest kept ---- *)
    set (X5 := AFrameWA.ascr_set424 XK (Z.of_N 22)).
    assert (AF5 : aframeA F T X5 hv sn stw h2 fsv m5).
    { apply (AFrameWA.aframe_setsA F T XK X5 hv sn stw h2 fsv W5 m4 m5 [(53%nat, Z.of_N 22)] FSV AF4 MU5 WM5).
      - constructor; [intros []| constructor].
      - constructor; [cbn [fst snd]; split; [lia| exact C424_5]| constructor].
      - intros i Hi NI. assert (I53 : i <> 53%nat) by (intros ->; apply NI; left; reflexivity).
        subst W5. cbn [disjoint_from]. clear - Hi I53 PFS4 S1R. repeat split; try exact I; lia.
      - subst W5. cbn [disjoint_from]. clear - PFS4 S1R. repeat split; try exact I; lia.
      - reflexivity. }
    (* ---- the cursor stores as a re-file in place (A_ipushLA.cur_closeA at s1 + 432: the parked word below it) ---- *)
    assert (ZP5 : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA3 LBL3) (ac_s1 F + 432) a ->
                  ~ LibRepA.cur_ivlA pv a ->
                  m5 (Mem.wa a) = m4 (Mem.wa a) /\ (wview psegs m4 (Mem.wa a) <> None -> wview psegs m5 (Mem.wa a) <> None)).
    { intros a Ha AC NC. split; [| apply WM5].
      assert (NS : a < ac_s1 F + 424 \/ ac_s1 F + 432 <= a).
      { destruct AC as [AC|[AC|[AC|AC]]].
        - lia.
        - destruct AC as (iv & Hiv & I1 & I2).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X0.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X0. clear - X0 I1 I2 S1R AL. lia.
        - destruct AC as (b & Hb & R).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b HP4 Hb)
            as (X1 & X2 & X3).
          clear - X1 X2 X3 R S1R AL. lia.
        - destruct AC as (a' & Ha' & E). subst a.
          assert (A47 : 0 <= a' < 2 ^ 47).
          { destruct Ha' as [X0|[X0|X0]].
            - lia.
            - destruct X0 as (iv & Hiv & I1 & I2).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as X2.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X1. lia.
            - destruct X0 as (cls & A0 & n0 & Hb & R).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP4 Hb)
                as (X1 & X2 & X3).
              cbn in X1, X2, X3. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X1. lia. }
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - A47 AL ALO ALS S1R. unfold ARM_STACK_A in *. Z.div_mod_to_equations. lia. }
      apply MU5. rewrite Mem.wa_unsigned by lia. subst W5. cbn [outside].
      unfold LibRepA.cur_ivlA in NC. lia. }
    assert (FW5 : Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range CI (LBa F LA3 LBL3)
                                      (ATOP + 4096) (fst iv) (snd iv - fst iv)) W5).
    { subst W5. constructor; [| constructor; [| constructor]].
      - right; left. exists (to_ablock (ps, As, ns)). split; [exact (In_LBa_l _ _ _ _ INsL)| cbn; lia].
      - left; left. cbn [fst snd]. clear - S1R. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m4 m5 W5 HP4 MU5 WM5 FW5) as HP5.
    assert (AEF5 : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d2).
    { apply (ATopKitA.aef_cells_munchNA W5 m4 m5 d2 AEF4 MU5 WM5). subst W5.
      constructor; [cbn; clear - SBK EPV SBSZ SB3 AL; lia| constructor; [cbn; clear - S1R AL; lia| constructor]]. }
    assert (RT5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m5).
    { apply (A_hclearA.rt_cellsA_munch W5 m4 m5 RT4 MU5 WM5). intros x Hx. subst W5. cbn [outside].
      unfold A_hclearA.A_rt_pages in Hx. clear - Hx SBK EPV SBSZ SB3 S1R AL. repeat split; try exact I; lia. }
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_s1 F + 432)).
    { pose proof (stk_transport_disjoint psegs W5 m4 m5 (ac_lo F) (ac_s1 F) STL4 MU5 WM5) as S2.
      assert (S3 : stk psegs m5 (ac_lo F) (ac_s1 F)).
      { apply S2. subst W5. cbn [disjoint_from]. clear - SBK EPV SBSZ SB3 S1R AL. repeat split; try exact I; lia. }
      pose proof AF5 as AF5c. unfold aframeA, aframe_cells in AF5c.
      pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegs m5 (ac_s1 F)
                                  (aflo_cells (ac_fr F) T X5) (C8 hv :: afhi_cells sn stw h2 fsv)) AF5c)) as FLO5.
      exact (stk_release psegs m5 (ac_lo F) (ac_s1 F) _ S3 (A_tr_closeA.rw_cells_takeA _ _ _ 54 FLO5) ltac:(clear - S1R; lia)). }
    assert (CUR5 : exists ni ai no ao : word, LibRepA.zs_curwA m5 pv ni ai no ao).
    { exists (wz (A1 + 16)), (wz (zlength inb)), no4, ao4. unfold LibRepA.zs_curwA. rewrite Z.add_0_r.
      destruct (proj1 (Startup_kit.rw_cells_app psegs m5 pv [C8 (wz (A1 + 16))] [C4 (wz (zlength inb))]) CC5) as [X1 X2].
      split; [exact X1|]. split; [exact X2|].
      split.
      - eapply rw_cells_transport; [exact CNO4| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from cells_size csize].
        clear - PFS4 S1R. repeat split; try exact I; cbn; lia.
      - eapply rw_cells_transport; [exact CAO4| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from cells_size csize].
        clear - PFS4 S1R. repeat split; try exact I; cbn; lia. }
    destruct (A_ipushLA.cur_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                ACI_SSP ACI_BUFH ACI_RSEG F RNG2 d2 s1' m4 m5 c2 LA3 LBL3 errv3 HA slot z st hnv pv (ac_s1 F + 432)
                AOKs MO4 LX4 DI2 SLT NTH2 PWS2
                ltac:(clear - S1R; lia) ltac:(clear - S1R ESPn; lia) ZP5 HP5 AEF5 MI5 RT5 ST5 CUR5)
      as (MO5 & PR45 & LX5).
    assert (AK5 : afkA F m5) by exact (ASpKitS.afk_keepVA AI F m4 m5 AOK PR45 AK4).
    (* ---- at m5: the invariant opened, the slot's stream, the input buffer's facts ---- *)
    pose proof MO5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5o & LR5 & AEF5o & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & SPC5
                       & MI5o & STK5 & AUX5 & RT5o & SZS5 & SW5 & SZV5 & GLOB5 & VH5 & PEN5).
    fold (LBa F LA3 LBL3) in HP5o.
    pose proof LX5 as (_ & (_ & SLR5) & LRL5 & _).
    pose proof (SLR5 (N.to_nat slot) SLT') as SL5.
    rewrite <- !nthN_nth, PWS2, NTH2 in SL5.
    unfold slot_repA in SL5. cbn [h_kind h_p h_n] in SL5. destruct SL5 as (_ & _ & _ & SREP5).
    destruct (stk_split psegs m5 (ac_lo F) (ac_s1 F) (ac_sp F) STK5 ltac:(unfold ARM_STACK_A in *; lia))
      as [STL5 STH5].
    assert (SZW5 : stk_shz0 psegs m5 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncStmt.ISYNC_STACK_A).
    { unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZS5];
        unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncStmt.ISYNC_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.IR_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in *; lia. }
    (* the slot's carriers (the table invariant's INF_CAR: CAR, CARq, CARw) *)
    assert (CARS4 : LibRepA.CARS st).
    { pose proof LX4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI4 & _).
      pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & ICAR & _).
      unfold LibRepA.CARS.
      refine (ICAR {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hnv |} z st _ eq_refl).
      rewrite <- NTH2, nthN_nth. apply nth_In. rewrite (vw_h_len _ (di_wf _ DI2)). exact SLT'. }
    pose proof (LibRepA.cars_car _ CARS4) as CAR4. pose proof (LibRepA.cars_carq _ CARS4) as CARQ4.
    pose proof (LibRepA.cars_carw _ CARS4) as CARW4.
    pose proof CAR4 as ((_ & _ & BITS4 & _) & WCL4 & _).
    change (is_bits (iset_head st 0)) with (is_bits st) in BITS4.
    (* the input buffer (sc_in's payload, the block (p1, A1, 8208)): its block, its facts at m5 *)
    assert (IN1B : In (HBa p1 A1 8208) (LBa F LA3 LBL3)).
    { change (HBa p1 A1 8208) with (to_ablock (p1, A1, 8208)). apply In_LBa_l. exact IN1L. }
    assert (TLE3 : scr_tailA LA3 = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
    { unfold scr_tailA. rewrite ELA3, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity. }
    set (S1v := [(A1 + 16, A1 + 16 + 8192)]).
    assert (SI1 : scr_ivsA LA3 S1v).
    { intros iv [<-|[]]. exists (p1, A1, 8208). split; [rewrite TLE3; right; right; left; reflexivity|].
      unfold ab3_addr, ab3_size; cbn [fst snd]. lia. }
    pose proof (scr_factsA_of AI _ _ _ F LA3 LBL3 m4 S1v HP4 SI1) as SF1.
    assert (IBY5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB4| exact MU5|]. subst W5. cbn [disjoint_from].
      unfold to_bytes. rewrite length_map.
      pose proof (sfa_blk _ _ _ _ SF1 (A1 + 16, A1 + 16 + 8192) (ps, As, ns) (or_introl eq_refl)
                    ltac:(apply in_or_app; right; apply in_or_app; left; apply LibRepAP.pay_arenaA_sub; exact INsblk)) as SX.
      unfold ab3_addr, ab3_size in SX. cbn [fst snd] in SX.
      clear - ILEN SX EPV SBSZ S1R B1L AL. zlenS. repeat split; try exact I; lia. }
    (* the free's unwinder: target_run's record at m5 (ASpKitS.trrec_keep_mrdA: the frame's top cells and the callers'
       frames are the entry's) *)
    assert (PR05 : presFA AI F (winVA F) m m5).
    { eapply (ASpPres.presFA_trans AI F); [exact PR03|].
      eapply (ASpPres.presFA_trans AI F); [exact PR34| exact PR45]. }
    assert (FHS : Z.of_nat (cells_size fhi) = 128).
    { pose proof (FSZw hv) as E. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.cells_size_app in E.
      cbn [cells_size csize] in E. clear - E FLO. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & ALT & _).
    assert (TR5 : trrec_okA (ac_L F) m5 (ac_s1 F) (bv_unsigned s0)).
    { apply (ASpKitS.trrec_keep_mrdA (ac_L F) m m5 (ac_s1 F) (bv_unsigned s0) TRR). intros a Ha.
      destruct (Z_lt_le_dec a (ac_sp F)) as [LT|GE].
      - eapply (rw_cells_same_mrdSY m m5 (ac_s1 F + 576) fhi (aframe_hiA _ _ _ _ _ _ _ _ m AF)
                  (aframe_hiA _ _ _ _ _ _ _ _ m5 AF5)).
        rewrite FHS. clear - Ha LT S0B ESPn. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd.
        rewrite (proj1 (PR05 a ltac:(lia) ltac:(left; split; [lia| unfold winVA, V_A, A_V_OFF, A_V_SIZE in *; lia]))).
        reflexivity. }
    (* ==== r <- zliftD .. inflateSync_m (ISYNC, through the hooks) ==== *)
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & _).
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { (* the call's LEAF is kept (A_zleafA), for CARw / the header across inflateSync *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.implMDA_leaves.
      eapply ISYNC with (L := ac_L F) (RNG := RNG2) (d := d2) (s := s1') (LB := ac_lb F ++ LA3) (LBL := LBL3) (FK := ac_fk F)
                        (HA := HA) (lo := ac_lo F) (inp := A1 + 16) (no := bv_unsigned no4) (ao := bv_unsigned ao4).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_hook_preA.
        rewrite (unsigned_lit (ac_s1 F)) by (unfold ARM_STACK_A in *; lia).
        repeat match goal with |- _ /\ _ => split end;
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP5o
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact ARS
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
          | |- LibRepA.lbl_relA _ _ => exact LRL5
          | |- aef_cells _ _ _ _ _ => exact AEF5o
          | |- 0 <= d_sched32 _ => exact (proj1 (vw_sched32 _ (di_wf _ DI2)))
          | |- d_sched32 _ < _ => exact (proj2 (vw_sched32 _ (di_wf _ DI2)))
          | |- 0 <= d_alloc_n _ => pose proof (vw_alloc_n _ (di_wf _ DI2)); lia
          | |- d_alloc_n _ + 1 < _ =>
              rewrite KN4; pose proof (mf_alloc_n _ _ _ MF1'); unfold ARM_TICKS_MAX in *; lia
          | |- Forall _ (d_cfg _) => exact (vw_cfg _ (di_wf _ DI2))
          | |- ids_ok _ _ => exact (di_ids _ DI2)
          | |- mem_inv _ _ => exact MI5o
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT5o
          | |- stk _ _ _ _ => exact STL5
          | |- ATOP + 4096 <= _ => exact ALO
          | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; lia
          | |- _ + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncStmt.ISYNC_STACK_A <= _ =>
              unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncStmt.ISYNC_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.IR_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in *; lia
          | |- _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top _ => clear - TOPW ESPn; lia
          | |- _ mod 16 = 0 => clear - A32 ESPn; Z.div_mod_to_equations; lia
          | |- stk_shz0 _ _ _ _ => exact SZW5
          | |- _ = Z_to_bv 64 RATP_A => reflexivity
          | |- bv_unsigned _ mod 2 = 0 =>
              unfold A_A22_walk.A22_RET_SYNC; rewrite unsigned_lit by (cbn; lia); reflexivity
          | |- frm0 _ => exact FRM2
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
              first [exact FSTK2| exact FSTKS2| exact FIMG2| exact FIMGS2]
          | |- ?g => idtac "UNM" g; fail "UNMATCHED"
          end.
      - (* the use-after-return flag (rt_cellsA) *)
        exact (proj1 (proj2 RT5o)).
      - apply sm_free_heapA. exact SMF0.
      - pose proof FP2 as (_ & _ & _ & _ & FAKR2 & _). exact FAKR2.
      - exact FKR.
      - apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]].
      - intros E. vm_compute in E. discriminate E.
      - vm_compute. discriminate.
      - rewrite (unsigned_lit (ac_s1 F)) by lia. clear - TOPW ESPn. lia.
      - intros _. rewrite (unsigned_lit (ac_s1 F)) by lia. pose proof TRR as (_ & T2 & _). exact T2.
      - (* the free's chain from the call's sp = s1: target_run's record (trrec_okA's free row), the ARM22 rows *)
        pose proof TR5 as (_ & _ & _ & CF5).
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        exists (if bv_unsigned s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)
                then [A_MAIN_TR_RA] else []).
        split; [apply CF5; [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.UDEPTH; lia]|].
        unfold A_A22_walk.A22_RET_SYNC. rewrite unsigned_lit by (cbn; lia).
        destruct (_ <? _); cbn [app];
          (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]]).
      - exact SREP5.
      - exact CARQ4.
      - exact CARW4.
      - intros W0. apply (proj1 (proj2 (proj2 CARW4))). rewrite W0. reflexivity.
      - exists (ps, As, ns). split; [| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
        apply in_or_app; right. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk.
      - (* the stream lies below the arm's stack *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA.
        constructor; [right; cbn [snd]; lia|].
        apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv. destruct Hiv as (b & Hb & Hiv).
        destruct (bmapA (d_blocks d2) LBL3 b) as [blk|] eqn:EB; [| destruct Hiv].
        destruct Hiv as [<-|[]]. right. cbn [fst snd].
        assert (INBk : In blk (ac_lb F ++ LA3 ++ LBL3)).
        { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
        pose proof (blkA_range AI _ _ _ F LA3 LBL3 m5 _ HP5o INBk) as (_ & _ & BT). lia.
      - (* the stream's footprint: its z_stream and its blocks, slices of live heap blocks *)
        split.
        + intros P' n' H1 H2 H3.
          apply (A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns P' n' HP5o INsB); lia.
        + intros b blk Hb EB P' n' H1 H2 H3.
          assert (INBk : In blk (ac_lb F ++ LA3 ++ LBL3)).
          { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
          destruct blk as [[pb' Ab'] nb']. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          apply (A_ksiteA.blk_factsK AI _ _ _ _ _ pb' Ab' nb' P' n' HP5o); [| lia| lia| lia].
          change (HBa pb' Ab' nb') with (to_ablock (pb', Ab', nb')). apply In_LBa_l. exact INBk.
      - exact WCL4.
      - clear - BITS4. lia.
      - (* the cursors: next_in = sc_in's payload, avail_in = |inb|; next_out / avail_out as the stream holds them *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncStmt.zi_cursorsA.
        rewrite !Z_to_bv_bv_unsigned.
        destruct (proj1 (Startup_kit.rw_cells_app psegs m5 pv [C8 (wz (A1 + 16))] [C4 (wz (zlength inb))]) CC5) as [X1 X2].
        split; [change (pv + AddrA.o_z_stream__next_in) with (pv + 0); rewrite Z.add_0_r; exact X1|].
        split; [exact X2|].
        split.
        + eapply rw_cells_transport; [exact CNO4| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from cells_size csize].
          clear - PFS4 S1R. repeat split; try exact I; cbn; lia.
        + eapply rw_cells_transport; [exact CAO4| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from cells_size csize].
          clear - PFS4 S1R. repeat split; try exact I; cbn; lia.
      - exact IBY5.
      - exact IBY.
      - zlenS. lia.
      - unfold amem_rng, HIGHMEM_LO, SHB. clear - B1K ILEN AH. zlenS. lia.
      - left. zlenS. clear - ILEN B1L AL ALO. lia.
      - intros NZ. destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ p1 A1 8208 (A1 + 16) (zlength inb) HP5o IN1B
                               ltac:(lia) ltac:(zlenS; lia) NZ) as (SH1 & _ & _ & _).
        split; [exact SH1|].
        exists (to_ablock (p1, A1, 8208)). split; [| cbn; zlenS; lia].
        apply in_or_app; left. apply in_map. rewrite <- app_assoc. exact IN1L.
      - (* the input lies apart from the stream and its blocks *)
        intros a Ha. pose proof (sfa_blk _ _ _ _ SF1) as SFB.
        intros [Hs|(b & blk & Hb & EB & Hr)].
        + unfold fp_strmA in Hs.
          destruct (SFB (A1 + 16, A1 + 16 + 8192) (ps, As, ns) (or_introl eq_refl)
                      ltac:(apply in_or_app; right; apply in_or_app; left; apply LibRepAP.pay_arenaA_sub; exact INsblk))
            as [Xq|Xq]; cbn [fst snd] in Xq; unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; zlenS; lia.
        + destruct (SFB (A1 + 16, A1 + 16 + 8192) blk (or_introl eq_refl)
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ EB)))
            as [Xq|Xq]; cbn [fst snd] in Xq; zlenS; lia.
      - intros NZ. destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ p1 A1 8208 (A1 + 16) (zlength inb) HP5o IN1B
                               ltac:(lia) ltac:(zlenS; lia) NZ) as (_ & _ & RQ1 & RQS1).
        split; [exact RQ1|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RQS1.
        unfold nshz. rewrite !Z.shiftr_div_pow2 by (zlenS; lia). change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (zlenS; clear - NZ B1L; Z.div_mod_to_equations; lia).
        eapply rng_sub; [exact RQS1| |];
          unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - NZ ILEN B1L;
          zlenS; Z.div_mod_to_equations; lia. }
    cbv beta. intros [[ist' zr] d3] s3' RNG3 ms3 [PO3 LEAF3].
    (* the model's row at the call's leaf: CARw kept (InflateCarrier14.carw_sync14), the header kept or cleared
       (DU/ZtKeepQ.isync14_head) *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF3) as (g3 & EZL3).
    cbv beta in EZL3. cbn [fst] in EZL3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarrier14.carw_sync14 _ _ _ _ _ _ _ _ EZL3) as CWK.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.isync14_head _ _ _ _ _ _ _ _ _ EZL3) as HDK.
    cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncStmt.isync_postA] in PO3.
    destruct PO3 as (FPLE3 & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & i8 & i9 & i10 & i11 & i12 & i13 & FR3 & fc3 & m6
                     & -> & FRM3 & ED3 & HP6 & SOE6 & AEF6 & MI6 & RT6 & STK6 & SZS6 & FRK6 & RCR & CNS & PERM6 & SREP6
                     & CUR6 & CARK & CARQ6).
    cbn [fst snd]. cbv beta iota.
    rewrite (unsigned_lit (ac_s1 F)) in STK6, FRK6 by (unfold ARM_STACK_A in *; lia).
    fptr_as FPLE02 FPLE3 FPLE03.
    set (fr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.ir2_frA st ist') in *.
    (* ---- what inflateSync may write lies below ATOP: the stream and its blocks ---- *)
    assert (XLO : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncStmt.isyncX (bmapA (d_blocks d2) LBL3) pv st a
                            -> a < ATOP).
    { intros a [Xq|(b & blk & Hb & EB & Hr)].
      - unfold fp_strmA in Xq. lia.
      - assert (INBk : In blk (ac_lb F ++ LA3 ++ LBL3)).
        { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
        pose proof (blkA_range AI _ _ _ F LA3 LBL3 m5 _ HP5o INBk) as (_ & _ & BT). lia. }
    assert (K56 : forall a, ac_s1 F <= a < ac_sp F -> m6 (Mem.wa a) = m5 (Mem.wa a)).
    { intros a Ha. refine (proj1 (FRK6 a _ _ _)); [unfold ARM_STACK_A in *; lia| left; unfold ARM_STACK_A in *; lia|].
      intros Xq. pose proof (XLO a Xq). unfold ARM_STACK_A in *. lia. }
    exact (isync_tailSY F RNG d s T X hv sn stw h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM XKT SMF2 TRR S0B LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 A32 ALO ALS AAB AB47 FR32 INB FKR FKA cf INF VSZ SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR TOPW FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS AOKs RM1 RM2 RM3 ESPn WVA FS FBL S1R VLO RSo0 RIMG0 MC1 AF1 AK1 P01 LA1 LBL1 errv1 MO1 AF1c FSZw FLO slot hnv z st d1 s1' RNG1 FPLE1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR1 fc1 m3 c1 pv FRM1 MC3 FRC3 PR13 DI1 MF1 WV13 PVR SLT HNR NTH1 PWS1 MF1' FP1 RSo1 RIMG1 AF3 AK3 PR03 C488_3 LA3 LBL3 errv3 MO3 V3 REL3 WF3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 SPC3 MI3 STK3 AUX3 RT3 SZS3 SW3 SZV3 GLOB3 VH3 PEN3 T13 T23 T33 T43 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA3 C13 C23 C33 C43 J13 J23 J33 IN1L B1K B1L PLP1 inb d2 RNG2 FPLE2 v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 FR2 fc2 m4 c2 FRM2 MO4 EH4 EA4 DK4 MF24 DI2 ILEN IBY INB4 PR34 MU4 WM4 KP4 KC4 KF4 KH4 KT4 KA4 KB4 KS4 KN4 FPK12 FPLE02 FP2 RSo2 RIMG2 DW4 C14 AF4 AK4 C488_4 C424_4 C456_4 V4 REL4 WF4 CH4 SCR4 HP4 HA LX4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 SPC4 MI4 STK4 AUX4 RT4 SZS4 SW4 SZV4 GLOB4 VH4 PEN4 SLR4 LRL4 SLT' NTH2 PWS2 ps As ns INsblk EPV SBSZ SREP4 INsL SBK SB3 INsB STL4 STH4 st4 S4 W4' h4 ni4 ai4 no4 ao4 rs4 CNI4 CAI4 CNO4 CAO4 PV0 PV8 SHZ4 C0_4 SH0_4 SH8_4 RQ4 RQS4 RS0_4 ZB4 m5 MU5 WM5 MI5 CC5 C424_5 y11 PFS4 AF5 ZP5 FW5 HP5 AEF5 RT5 ST5 CUR5 MO5 PR45 LX5 AK5 V5 REL5 WF5 CH5 SCR5 HP5o LR5 AEF5o SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 SPC5 MI5o STK5 AUX5 RT5o SZS5 SW5 SZV5 GLOB5 VH5 PEN5 SLR5 LRL5 SREP5 STL5 STH5 SZW5 CARS4 CAR4 CARQ4 CARW4 BITS4 WCL4 IN1B TLE3 SI1 SF1 IBY5 PR05 FHS ALT TR5 FSTK2 FSTKS2 FIMG2 FIMGS2 ist' zr d3 s3' RNG3 FPLE3 i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 FR3 fc3 m6 FRM3 ED3 HP6 SOE6 AEF6 MI6 RT6 STK6 SZS6 FRK6 RCR CNS PERM6 SREP6 CUR6 CARK CARQ6 LEAF3 g3 EZL3 CWK HDK FPLE03 XLO K56).
  Qed.

  (** ===== THE RA-1 INSTANCE (                edition 2) AND THE BUDGET LIFT (   ), as          's A_A23_proof ===== *)
  (** the budget lift's two pure model facts for op 22 (   ; the composition discharges them,    ) *)
  Hypothesis BK22 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 22%N.
  Hypothesis BKK22 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 22%N.

  (**                 edition 2's A_A22_stmt, its body word for word *)
  Theorem A_A22_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf
      (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 22%N.
  Proof. apply ArmBudAS.arm_stmtAxTSB_of0; [| exact BK22| exact BKK22]. exact isync_AxTS. Qed.

                                           
  Theorem A_A22_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A22.A_A22_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A22.A_A22_stmt. exact A_A22_body. Qed.
End Sync22A.
