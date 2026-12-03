(*                      (row A_A20;    ): the r2 text, from           's e11 base of         D17b/DUA/Sp/A20_topTA.v, over
   my r2 walk                          (        , placed), my r2 A20_topCA (its continuation's registers: s2 = the op
   word, s3 = n_in, s4 = cap, s5 = the stream, s6 = the flush, s8 = s + 32) and my r2 A20_rihT. What r2 changes:
   - r2's a20A_s4 stores TWO frame words before its note (152 := s + 32, 168 := rc): the frame record becomes X5
     (ax_152 / ax_168), by my local aflo_set2_20, and the phase invariant is re-closed over those two stack words by
     A8_axA.ax8A_wrW at the concrete library's laws A_libfullA.lr_frame_full / lr_vm_full / lr_arena_full
     (              's         ;              one home,    );
   - a20A_s6 reloads SHB into s6 from the frame slot 456 and puts the op word back into s4; the ihdr report (RIH20) takes
     the frame slot 376 (= &ihdr, cell 47; 11-15: [S1 + 512]); a20A_s12 / a20A_s13 read sc_out as an rw cell and the
     frame slots 128 .. 176, 248 (X5); a20A_s13's end leaves rc in s8 (A_tr_closeA.arm_regs8A, no s10 binder);
   - the lemmas 11-15 cited from A8_tailA (arg_iA: a local copy; mfA_of_mf8: A_libfullA's), A10_topCA (shz0_gran10)
     and A_refileA (pay_arena_InA) are local or placed texts' (A20_kitPA.shz0_gran20, A_refileIG.pay_arena_InA), the
     same statements; MSGS's type is MsgsTopA.msgs_lawA (         's r2 MsgsTopA         ;              one home,
     import it once published). The walk lemmas take F fc S1 vA FB (FB = ac_fr F).
   Everything else as the 11-15 text. *)
(*                   (            's lane): ARM 20 [inf_push] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in
   target_run), THE TOP's TAIL: from inflate's return A20_RET_INF to the clamp entry target_run + 0x58e8, at       's
   phase invariant; the post is       's A_tr_closeA.arm_clampQA (the arm's raw result in s6, the op index back in
   s5). UNREAD. Nothing is called proved.
   THE FORM IS       's A10_topTA.p10o_tailA r2 (arm 10, the deflate twin), WITH        's PATCHED-SHAPE
   A_ipushDA.p20A_tailA's MODEL STEPS (the mover's twin). WHAT IS ARM 20's OWN:
   (1) the walks are       's A_tr_20A r9: a20A_s4 (no frame store: the op index stays parked in s9 since a20A_s3d),
       a20A_s5 (the report), a20A_s6 (the counters note; it puts s5 back from s9 and &ihdr into s3), a20A_s7
       (note_msg), a20A_s12 (keep), a20A_s13 (the four cursors cleared; s6 = push_res20 rc; s8 / s9 back);
   (2) THE INLINED report_ihdr (a20A_s8 .. a20A_s11) IS ONE SECTION HYPOTHESIS [RIH20] (my A20_rihT.rih20o_stmt,
       proved in my A20_rihA): its lines are the twin's (A20_rihS.rih_linesA), at most four, each at most 239 bytes;
   (3) the message facts of an inflate stream (MSGB_A, MSGS: the twin's Section hypotheses, the top's to discharge);
   (4) keep is        's keep-and-clear site A_kcurS (K_RAW), as the twin.
   Every proof is closed; nothing is assumed beyond the named Section hypotheses. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameShA FrameFlagA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit Callee6a FrameA Segs6a FrameOccA DKitDA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_notecntL A_ipushL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_nsiteSo A_rsiteSo A_notemsgS A_kcurS RelroLawsA A_zallocA A_hsiteS A_hsiteA A_nsiteS A_rsiteS ArmFrameA A_copyTA A_libfullA ArmKit25A A_ksiteA A_refileIG A_noteKeepA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A_ipushMA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA ASegKitA A_tr_tailA A_tr_closeA ASpKitS ASpPres A_tr_20A A20_kitPA A20_rihS A20_rihcA A20_rihT MsgsTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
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
Ltac zl := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.
Definition HIDE20 (P : Prop) : Prop := P.
Ltac hide20 H := let T := type of H in change (HIDE20 T) in H.

(** arm 20's note line (the twin's ipush_lineA) *)
Definition ipush_lineA (wb flush inn cap rc left : Z) : list Z :=
  s"inf_push wb=" ++ sdecZ wb ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ inn ++ s" cap=" ++ udecZ cap
  ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ nl.
Lemma ipush_line_lenA : forall wb flush inn cap rc left, 1 <= zlength (ipush_lineA wb flush inn cap rc left) <= 239.
Proof.
  intros. unfold ipush_lineA, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (A_copyTA.sdecZ_lengthCT wb) as L1. pose proof (A_copyTA.sdecZ_lengthCT flush) as L2.
  pose proof (A_copyTA.udecZ_lengthCT inn) as L3. pose proof (A_copyTA.udecZ_lengthCT cap) as L4.
  pose proof (A_copyTA.sdecZ_lengthCT rc) as L5. pose proof (A_copyTA.udecZ_lengthCT left) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ flush). generalize dependent (udecZ inn).
  generalize dependent (udecZ cap). generalize dependent (sdecZ rc). generalize dependent (udecZ left). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ipush_line_bytesA : forall wb flush inn cap rc left,
  Forall (fun ch => 0 <= ch < 256) (ipush_lineA wb flush inn cap rc left).
Proof.
  intros. unfold ipush_lineA, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** note_counters' line (A10_topTA's local copy of the twin's) *)
Definition cnt_lineA (z : zstrm) : list Z :=
  s"  tin=" ++ udecZ (zs_total_in z) ++ s" tout=" ++ udecZ (zs_total_out z) ++ s" adler=" ++ DslZlib.hex8 (zs_adler z)
  ++ s" dtype=" ++ sdecZ (zs_data_type z) ++ nl.
Lemma cnt_lineA_len : forall z, 1 <= zlength (cnt_lineA z) <= 239.
Proof.
  intros z. unfold cnt_lineA, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (A_copyTA.udecZ_lengthCT (zs_total_in z)) as L1. pose proof (A_copyTA.udecZ_lengthCT (zs_total_out z)) as L2.
  pose proof (ATopKitA.hexw_lengthIA 8 (zs_adler z) ltac:(lia)) as L3. pose proof (A_copyTA.sdecZ_lengthCT (zs_data_type z)) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ (zs_total_in z)). generalize dependent (udecZ (zs_total_out z)).
  generalize dependent (DslZlib.hexw 8 (zs_adler z)). generalize dependent (sdecZ (zs_data_type z)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma cnt_lineA_bytes : forall z, Forall (fun ch => 0 <= ch < 256) (cnt_lineA z).
Proof.
  intros. unfold cnt_lineA, nl, DslZlib.hex8.
  repeat first [apply ATopKitA.bytes_ok_hexwIA| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** cells at or above [S] survive a call that keeps every byte at or above [S] *)
Lemma keep_cells20o : forall (m m' : mem) S A cs, 0 <= S -> S <= A ->
  (forall a, S <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
  rw_cells psegs m A cs -> rw_cells psegs m' A cs.
Proof.
  intros m m' S A cs S0 SA K RC. apply (ShadowKitA.rw_cells_munch psegs [(0, S)] m m' A cs RC).
  - intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _].
    pose proof (bv_unsigned_in_range _ x) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Nodes.wa_unsigned_id x). apply K. lia.
  - intros x Hx. cbn [outside]. split; [lia| exact I].
Qed.

(** r2:         A8_tailA's arg_iA (the patched text's l.833-836; A8_tailA is not published) *)
Lemma arg_i20 : forall x i, -2^31 <= i < 2^31 -> x = i -> A_nsiteS.arg_staticA (wz x) (PA_i i).
Proof. intros x i R ->. split; [exact R|]. rewrite unsigned_lit_wrap. apply A_copyTA.mod64_mod32CT. Qed.

(** r2: target_run's frame below the out slot after a20A_s4's two stores (152 := s + 32, 168 := rc: ArmStmtA.ascrA's
    ax_152 / ax_168) under ONE munch (my A20_topCA.aflo_set6_20's proof at two cells: 19 | 1 | 1 | 1 | 49 of the 71) *)
Lemma aflo_set2_20 : forall {rc : runConstT} (m m' : mem) (S1 FB : Z) (T : atrsA) (X : ascrA) (W : list (Z * Z))
    (v152 v168 : Z),
  rw_cells psegs m S1 (aflo_cells FB T X) -> munch W m m' ->
  (forall x, S1 <= x < S1 + 152 -> outside W x) -> (forall x, S1 + 160 <= x < S1 + 168 -> outside W x) ->
  (forall x, S1 + 176 <= x < S1 + 568 -> outside W x) ->
  rw_cells psegs m' (S1 + 152) [C8 (wz v152)] -> rw_cells psegs m' (S1 + 168) [C8 (wz v168)] ->
  rw_cells psegs m' S1
    (aflo_cells FB T (ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) v152 (ax_160 X) v168 (ax_176 X)
                        (ax_248 X) (ax_424 X))).
Proof.
  intros rc m m' S1 FB T X W v152 v168 FLO MU O1 O2 O3 N152 N168.
  set (cs := aflo_cells FB T X) in *.
  assert (E : aflo_cells FB T (ASCRA (ax_112 X) (ax_120 X) (ax_128 X) (ax_136 X) (ax_144 X) v152 (ax_160 X) v168
                                 (ax_176 X) (ax_248 X) (ax_424 X))
              = firstn 19 cs ++ [C8 (wz v152)] ++ firstn 1 (skipn 20 cs) ++ [C8 (wz v168)] ++ skipn 22 cs)
    by reflexivity.
  rewrite E. clear E.
  pose proof (A_tr_closeA.rw_cells_takeA m S1 cs 19 FLO) as P1.
  pose proof (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA m S1 cs 20 FLO)) as P2.
  pose proof (A_tr_closeA.rw_cells_skipA m S1 cs 22 FLO) as P3.
  change (Z.of_nat (cells_size (firstn 20 cs))) with 160 in P2.
  change (Z.of_nat (cells_size (firstn 22 cs))) with 176 in P3.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' S1 _ _)). split.
  { apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P1 MU). intros x Hx.
    change (Z.of_nat (cells_size (firstn 19 cs))) with 152 in Hx. exact (O1 x Hx). }
  change (Z.of_nat (cells_size (firstn 19 cs))) with 152.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 152) _ _)). split; [exact N152|].
  change (Z.of_nat (cells_size [C8 (wz v152)])) with 8. replace (S1 + 152 + 8) with (S1 + 160) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 160) _ _)). split.
  { apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P2 MU). intros x Hx.
    change (Z.of_nat (cells_size (firstn 1 (skipn 20 cs)))) with 8 in Hx. apply O2. lia. }
  change (Z.of_nat (cells_size (firstn 1 (skipn 20 cs)))) with 8. replace (S1 + 160 + 8) with (S1 + 168) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 168) _ _)). split; [exact N168|].
  change (Z.of_nat (cells_size [C8 (wz v168)])) with 8. replace (S1 + 168 + 8) with (S1 + 176) by lia.
  apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P3 MU). intros x Hx.
  change (Z.of_nat (cells_size (skipn 22 cs))) with 392 in Hx. apply O3. lia.
Qed.

(** r2 (    , the Qed gate): every frame slot the tail reads after a20A_s4, taken out of target_run's frame ONCE (each
    take / skip of the 71 cells is a conversion the kernel redoes at the Qed of the main proof) *)
Lemma aframe_slots20 : forall {rc : runConstT} (m : mem) sp FB T X hv sn st h2 fsv,
  rw_cells psegs m sp (aframe_cells FB T X hv sn st h2 fsv) ->
  rw_cells psegs m (sp + 376) [C8 (wz AddrA.d_ihdr)]
  /\ rw_cells psegs m (sp + 456) [C8 (wz SHB)]
  /\ rw_cells psegs m (sp + 472) [C8 (wz A_tr_20A.A20_P51C)]
  /\ rw_cells psegs m (sp + 128) [C8 (wz (ax_128 X)); C8 (wz (ax_136 X)); C8 (wz (ax_144 X))]
  /\ rw_cells psegs m (sp + 152) [C8 (wz (ax_152 X)); C8 (wz (ax_160 X)); C8 (wz (ax_168 X)); C8 (wz (ax_176 X))]
  /\ rw_cells psegs m (sp + 248) [C8 (wz (ax_248 X))].
Proof.
  intros rc m sp FB T X hv sn st h2 fsv H. unfold aframe_cells in H. apply Startup_kit.rw_cells_app in H.
  destruct H as [FLO _].
  split; [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 47 FLO))|].
  split; [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 57 FLO))|].
  split; [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 59 FLO))|].
  split; [exact (A_tr_closeA.rw_cells_takeA _ _ _ 3 (A_tr_closeA.rw_cells_skipA _ _ _ 16 FLO))|].
  split; [exact (A_tr_closeA.rw_cells_takeA _ _ _ 4 (A_tr_closeA.rw_cells_skipA _ _ _ 19 FLO))|].
  exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 31 FLO)).
Qed.

(** the arm's result: 0 for Z_OK and Z_STREAM_END, else 1 (the twin's push_res_eq20, over ASegKitA's push_res20) *)
Lemma push_res_eq20o : forall rcv,
  ASegKitA.push_res20 rcv = (if (rcv =? Z_OK) || (rcv =? Z_STREAM_END) then DSL_OK else DSL_LIBERR).
Proof.
  intros rcv. unfold ASegKitA.push_res20. vm_compute DSL_OK. vm_compute DSL_LIBERR.
  unfold Z_OK, Z_STREAM_END.
  destruct (Z.eqb_spec rcv 0) as [->|N0]; [reflexivity|].
  destruct (Z.eqb_spec rcv 1) as [->|N1]; [reflexivity|]. cbn [orb].
  destruct (Z.leb_spec 0 rcv); destruct (Z.ltb_spec rcv 2); cbn [andb]; try reflexivity; lia.
Qed.

(** the D-state after notes: what they keep *)
Lemma vnote_dA_keep20o : forall l (d : DS), let d' := A_nsiteS.vnote_dA true l d in
  d_h d' = d_h d /\ d_t d' = d_t d /\ d_prog d' = d_prog d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d
  /\ d_out_bytes d' = d_out_bytes d + zlength l.
Proof.
  intros l d. unfold A_nsiteS.vnote_dA. cbv zeta.
  destruct (d_terse d); [repeat split; reflexivity|]. destruct (262144 <? _); repeat split; reflexivity.
Qed.
Lemma vnotes_dA_keep20o : forall ls (d : DS), let d' := A20_rihS.vnotes_dA ls d in
  d_h d' = d_h d /\ d_t d' = d_t d /\ d_prog d' = d_prog d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d.
Proof.
  induction ls as [|l ls IH]; intros d; cbv zeta; [repeat split; reflexivity|].
  unfold A20_rihS.vnotes_dA in *. cbn [fold_left].
  destruct (IH (A_nsiteS.vnote_dA true l d)) as (E1 & E2 & E3 & E4 & E5).
  destruct (vnote_dA_keep20o l d) as (F1 & F2 & F3 & F4 & F5 & _).
  repeat split; congruence.
Qed.
Lemma vnotes_vmcA_h20o : forall ls c, mv_h (A20_rihS.vnotes_vmcA ls c) = mv_h c.
Proof.
  induction ls as [|l ls IH]; intros c; [reflexivity|]. unfold A20_rihS.vnotes_vmcA in *. cbn [fold_left]. rewrite IH.
  reflexivity.
Qed.
Lemma vnotes_dinv20o : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
  d_out_bytes d + 239 * Z.of_nat (length ls) < 2^63 -> dinv d -> dinv (A20_rihS.vnotes_dA ls d).
Proof.
  induction ls as [|l ls IH]; intros d HF OB DI; [exact DI|]. inversion HF as [|? ? H1 H2]; subst.
  unfold A20_rihS.vnotes_dA in *. cbn [fold_left]. cbn [length] in OB. rewrite Nat2Z.inj_succ in OB.
  apply IH; [exact H2| |].
  - destruct (vnote_dA_keep20o l d) as (_ & _ & _ & _ & _ & E). rewrite E. lia.
  - apply (ArmKit25A.vnote_d_dinv true l d H1); [lia| exact DI].
Qed.
Lemma vnotes_mfA20o : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls -> d_pc d <= d_fe d ->
  mfA (Z.of_nat (length ls)) d (A20_rihS.vnotes_dA ls d).
Proof.
  induction ls as [|l ls IH]; intros d HF PC; [exact (A_ksiteA.mfA_refl d PC)|]. inversion HF as [|? ? H1 H2]; subst.
  unfold A20_rihS.vnotes_dA in *. cbn [fold_left length]. rewrite Nat2Z.inj_succ.
  replace (Z.succ (Z.of_nat (length ls))) with (1 + Z.of_nat (length ls)) by lia.
  destruct (vnote_dA_keep20o l d) as (_ & _ & _ & E4 & E5 & _).
  eapply mfA_trans; [apply A_libfullA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true l d H1 PC)| apply IH; [exact H2| congruence]
                    | lia| lia].
Qed.

Section P20oT.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation AX8 := (ax8A LIB LibRepA.hpA AI glob_shzA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites *)
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis RSITE : A_rsiteSo.report_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis MSITE : A_notemsgS.note_msg_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KCUR : A_kcurS.keep_cur_infA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  (** arm 20's inlined report_ihdr (my A20_rihA proves it) *)
  Hypothesis RIH20 : A20_rihT.rih20o_stmt LIB LibRepA.hpA AI glob_shzA.
  (** an inflate stream's message texts (the twin's MSGB_A / MSGS) *)
  Hypothesis MSGB_A : forall m msg p, mem_inv psegs m -> 10 <= msg <= 27 -> In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.MsgA.msgA_addrs msg) ->
    0 < p /\ (shz psegs m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              A_notemsgS.msg_strA m p (ZApiMisc.zmsg msg)).
  Hypothesis MSGS : MsgsTopA.msgs_lawA glob_shzA.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.


  (** a live heap block's bytes and cells survive a note (A10_topTA's note_heapk10 / heap_cells_keep10) *)
  Lemma note_heapk20o : forall F LA LBL RNG st m m' sp (b : ablk3) A bs,
    actx_siteA F -> sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    munch (A_nsiteS.noteWA F sp) m m' ->
    ab3_addr b <= A -> A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b ->
    bytes_at psegs m A bs -> bytes_at psegs m' A bs.
  Proof. exact (A_noteKeepA.note_keeps_heap_bytesA AI FHB). Qed.
  Lemma heap_cells_keep20o : forall F LA LBL RNG st m m' sp (b : ablk3) A cs,
    actx_siteA F -> sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    munch (A_nsiteS.noteWA F sp) m m' ->
    ab3_addr b <= A -> A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b ->
    rw_cells psegs m A cs -> rw_cells psegs m' A cs.
  Proof.
    intros F LA LBL RNG st m m' sp b A cs AOK SPS HP Hb MU H1 H2 RC.
    apply (ShadowKitA.rw_cells_munch psegs _ m m' A cs RC MU). intros x Hx.
    exact (proj2 (A_noteKeepA.note_outside_heapA AI FHB F LA LBL RNG st m sp b x AOK SPS HP Hb ltac:(lia))).
  Qed.

  (** target_run's frame below the out slot, from the whole frame *)
  Lemma aframe_lo20o : forall (m : mem) sp FB T X hv sn st h2 fsv,
    rw_cells psegs m sp (aframe_cells FB T X hv sn st h2 fsv) -> rw_cells psegs m sp (aflo_cells FB T X).
  Proof.
    intros m sp FB T X hv sn st h2 fsv H. unfold aframe_cells in H. apply Startup_kit.rw_cells_app in H. exact (proj1 H).
  Qed.

  (** THE TAIL, from inflate's return to the clamp entry *)
  (**      (the Qed gate): p20o_tailA's last part, from the inlined report_ihdr's return at keep's set-up
      A20_KEEP to the clamp entry (keep, the cursor clears, the end), as a lemma of its own. Its binders are the
      whole context of that point (generated from a Show dump by                   the `set` definitions as `let`,
      image addresses by name); the layout facts AL / AH / BKs are rebuilt here, BKo is not needed *)
  Lemma p20o_keepA :
    forall (F : actxA),
    forall (RNG0 RNG : footprint),
    forall (m00 m0 : mem),
    forall (d00 d0 d4 : DS),
    forall (LA2 LBL : list ablk3),
    forall (ps : list Z),
    forall (K KT : Z),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (errv : word),
    forall (slot : N),
    forall (hn : Z),
    forall (ist ist' : inflate_state),
    forall (zr : ZRet),
    forall (pv : Z),
    forall (inb : list Z),
    forall (b0 b1 bb DI DO : Z),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A3 A4 : Z),
    forall (T : atrsA),
    forall (XS : ascrA),
    forall (sn stw h2 : word),
    forall (fsv : list cell),
    forall (s0 y1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (junk : list byte),
    let sp : Z := ac_sp F - 704 in
    let cap : Z := (b0 + 256 * b1) mod 16385 in
    let fl : Z := bb mod 5 in
    let X4 : ascrA := {| ax_112 := ax_112 XS; ax_120 := ax_120 XS; ax_128 := (pv + 24) ≫ 3 + SHB; ax_136 := pv ≫ 3 + SHB; ax_144 := pv + 24; ax_152 := ax_152 XS; ax_160 := pv + 8; ax_168 := ax_168 XS; ax_176 := (pv + 32) ≫ 3 + SHB; ax_248 := (pv + 8) ≫ 3 + SHB; ax_424 := ax_424 XS |} in
    forall (AOK : actx_okA F),
    forall (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE),
    forall (FP : fpA F RNG0),
    forall (FPLE : AFpZone.fpk (ac_L F) RNG0 RNG),
    forall (FSV : cells_size fsv = 104%nat),
    forall (AX : AX8 F RNG m0 d0 d4 LA2 LBL ps sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv) K d4 s m c [] errv),
    forall (PR00 : presFA AI F (winVA F) m00 m0),
    forall (AFK0 : afkA F m0),
    forall (MFT : mfA KT d00 d4),
    forall (KT0 : 0 <= KT <= 16),
    forall (ROOM : arm_room d00),
    forall (PROG0 : 0 < zlength (d_prog d00)),
    forall (RSV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (SLT : (slot < 16)%N),
    let z : zstrm := zr_strm zr in
    forall (NTH : nthN slot (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}),
    forall (PWSL : nthN slot ps 0 = pv),
    forall (HNR : 0 <= hn < 2 ^ 64),
    forall (ELA : LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, DO - 16, 16400); (p1, DI - 16, 8208)]),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    let out : list Z := zr_output zr in
    forall (CUR : A_infwStmt.zi_cursorsA m pv (DI + zr_consumed zr) (zlength inb - zr_consumed zr) (DO + zlength out) (cap - zlength out)),
    forall (OUT : rw_cells psegs m DO [CB (length out) (to_bytes out); CB (Z.to_nat (cap - zlength out)) junk]),
    forall (ZCR : -4 <= zr_consumed zr <= zlength inb),
    forall (ZOR : zlength out <= cap),
    forall (OUTB : Forall (λ b : Z, 0 <= b < 256) out),
    forall (INL : zlength inb <= 8192),
    forall (B0R : 0 <= b0 < 256),
    forall (B1R : 0 <= b1 < 256),
    forall (BBR : 0 <= bb < 256),
    forall (FC : frm0 fc),
    forall (AOK2 : actx_siteA F),
    forall (MO : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d4 s m c LA2 LBL errv),
    forall (FSZ : sp + Z.of_nat (cells_size (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)) = ac_sp F),
    forall (SPL4 : ac_lo F + 4096 <= sp),
    forall (PR0m : presFA AI F (winVA F) m0 m),
    forall (DI0 : dinv d4),
    forall (PWS : pws c = ps),
    forall (FP2 : fpA F RNG),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA2 LBL) m),
    forall (HA : Z → option Z),
    forall (LX : LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m d4 (pws c) LA2 LBL HA),
    forall (MI : mem_inv psegs m),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INBF : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (FKR : HIDE20 (ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ))),
    forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (VFK : ∃ c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) ∧ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (RV : HIDE20 (amem_rng (V_A F) A_V_SIZE)),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (FSTK2 : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG2 : ExecF.rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (SLOTS : ∀ i : nat, (i < 16)%nat → LibRepA.slot_repA ZdRepA.srep_defA ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d4) LBL) HA LA2 (nth i ps 0) (nth i (d_h d4) h_empty)),
    forall (LEN4 : (4 ≤ length LA2)%nat),
    forall (SLT' : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}),
    forall (PWSi : nth (N.to_nat slot) ps 0 = pv),
    forall (HPV : LibRepA.hpA (Some (ZO_inf z ist')) pv),
    forall (psb : aptrA),
    forall (Asb ksb : Z),
    forall (Hsblk : In (psb, Asb, ksb) (A_hsiteS.pay_arenaA LA2)),
    forall (Epv : pv = Asb + 16),
    forall (Hssz : 16 + 112 <= ksb),
    forall (SRI : ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d4) LBL) HA pv z ist'),
    forall (HsL : In (psb, Asb, ksb) (ac_lb F ++ LA2 ++ LBL)),
    forall (ABR : ABase.ablock_range Asb ksb),
    forall (K0s : 0 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (A16s : Asb mod 16 = 0),
    forall (BKs0 : AddrA.img_hi <= Asb),
    forall (ZB : ASegKitA.zsblkS sp pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVB1 : Asb <= pv),
    forall (PVB2 : pv + 112 <= Asb + ksb),
    forall (PV0 : 0 <= pv),
    forall (PV60 : pv + 112 <= 2 ^ 60),
    forall (SZP : shz psegs m pv 112),
    forall (AWP : Callee6a.asan_win m pv 112),
    forall (RPV : ExecF.rng RNG pv 112),
    forall (WPV : CalleeF6a.win_shad_rng RNG pv 112),
    forall (SZ0P : shz0 psegs m pv 112),
    forall (SHP : ∀ k : Z, 0 <= k < 14 → u8ro psegs m ((pv + 8 * k) ≫ 3 + SHB) [Z_to_bv 8 0]),
    forall (RSH : ExecF.rng RNG (pv ≫ 3 + SHB) 14),
    forall (C176 : rw_cells psegs m (sp + 176) [C8 (wz ((pv + 32) ≫ 3 + SHB))]),
    forall (C248 : rw_cells psegs m (sp + 248) [C8 (wz ((pv + 8) ≫ 3 + SHB))]),
    forall (C568 : rw_cells psegs m (sp + 568) [C8 (wz hn)]),
    forall (CNI : rw_cells psegs m (pv + 0) [C8 (wz (DI + zr_consumed zr))]),
    forall (CAI : rw_cells psegs m (pv + 8) [C4 (wz (zlength inb - zr_consumed zr))]),
    forall (CNO : rw_cells psegs m (pv + 24) [C8 (wz (DO + zlength out))]),
    forall (CAO : rw_cells psegs m (pv + 32) [C4 (wz (cap - zlength out))]),
    forall (SPR : 2 ^ 32 <= sp ∧ sp + 704 <= 2 ^ 47),
    forall (SP0 : 0 <= sp),
    forall (ES : sp = ac_s1 F),
    forall (CAPR : 0 <= cap < 16385),
    forall (FLR : 0 <= fl < 5),
    forall (FLW : 0 <= ASegKitA.inf_flushA fl <= 6),
    forall (m5 : mem),
    let W45 : list (Z * Z) := [(sp + 152, sp + 160); (sp + 168, sp + 176)] in
    forall (MU45 : munch W45 m m5),
    forall (WM45 : wmono psegs m m5),
    forall (MI5 : mem_inv psegs m5),
    forall (N152 : rw_cells psegs m5 (sp + 152) [C8 (wz (pv + 32))]),
    forall (N168 : rw_cells psegs m5 (sp + 168) [C8 (wz (zr_rc zr))]),
    let X5 : ascrA := {| ax_112 := ax_112 X4; ax_120 := ax_120 X4; ax_128 := ax_128 X4; ax_136 := ax_136 X4; ax_144 := ax_144 X4; ax_152 := pv + 32; ax_160 := ax_160 X4; ax_168 := zr_rc zr; ax_176 := ax_176 X4; ax_248 := ax_248 X4; ax_424 := ax_424 X4 |} in
    forall (OUT45 : ∀ x : Z, ¬ sp + 152 <= x < sp + 160 → ¬ sp + 168 <= x < sp + 176 → outside W45 x),
    forall (FLO5 : rw_cells psegs m5 sp (aflo_cells (ac_fr F) T X5)),
    forall (FHI5 : rw_cells psegs m5 (sp + 568) (C8 (wz hn) :: afhi_cells sn stw h2 fsv)),
    forall (FRM5 : rw_cells psegs m5 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)),
    forall (LA24 : (4 ≤ length LA2)%nat),
    forall (AX5 : AX8 F RNG m0 d0 d4 LA2 LBL ps sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv) K d4 s m5 c [] errv),
    forall (MO5 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d4 s m5 c LA2 LBL errv),
    forall (PR05 : presFA AI F (winVA F) m0 m5),
    forall (HP5 : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA2 LBL) m5),
    forall (BYm : bytes_at psegs m DO (to_bytes out)),
    forall (LOUT : Z.of_nat (length (to_bytes out)) = zlength out),
    forall (HoLm : In (p2, DO - 16, 16400) (ac_lb F ++ LA2 ++ LBL)),
    forall (BTom : DO - 16 + 16400 <= ATOP),
    forall (BY5 : bytes_at psegs m5 DO (to_bytes out)),
    let wb : Z := WB_OF hn in
    forall (WBR : - 2 ^ 31 <= wb < 2 ^ 31),
    let line1 : list Z := ipush_lineA wb (ASegKitA.inf_flushA fl) (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr) in
    forall (RM1 : d_pc d00 <= d_fe d00),
    forall (RM2 : d_alloc_n d00 + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d00 + ARM_OUT_MAX < 2 ^ 62),
    forall (OB4 : d_out_bytes d4 + 239 < 2 ^ 63),
    forall (u5 : ()),
    forall (sN1 : PStateA),
    forall (RNG5 : footprint),
    forall (FPLE5 : AFpZone.fpk (ac_L F) RNG RNG5),
    forall (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : word),
    forall (FR5 : bvmap 5 word),
    forall (fc5 : bv 32),
    forall (m6 : mem),
    forall (FC5 : frm0 fc5),
    forall (MO6 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG5 (u5, A_nsiteS.vnote_dA true line1 d4).2 sN1 m6 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) LA2 LBL errv),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (MU56 : munch (A_nsiteS.noteWA F sp) m5 m6),
    forall (WM56 : wmono psegs m5 m6),
    forall (KP56 : ∀ a : Z, sp <= a < 2 ^ 64 → m6 (wa a) = m5 (wa a)),
    forall (SCR6 : scratch_okA m6 (u5, A_nsiteS.vnote_dA true line1 d4).2 LA2),
    forall (HP6 : AHEAPa (ac_L F) RNG5 (psa_m sN1) (LBa F LA2 LBL) m6),
    forall (FP5 : fpA F RNG5),
    forall (FSTK5 : ExecF.rng RNG5 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG5 : ExecF.rng RNG5 65536 (AddrA.img_hi - 65536)),
    forall (LA0' : list ablk3),
    forall (q1 q2 q3 q4 : aptrA),
    forall (B1 B3s B4s : Z),
    forall (k1 k2 k3 : list byte),
    forall (COUT6 : rw_cells psegs m6 AddrA.d_sc_out [C8 (wz DO)]),
    forall (ELA' : LA2 = LA0' ++ [(q4, B4s, 32784); (q3, B3s, 32784); (q2, DO - 16, 16400); (q1, B1, 8208)]),
    forall (HoL : In (p2, DO - 16, 16400) (ac_lb F ++ LA2 ++ LBL)),
    forall (BTo : DO - 16 + 16400 <= ATOP),
    forall (DOR : AddrA.img_hi + 16 <= DO ∧ DO + 16384 <= ATOP),
    forall (BY6 : bytes_at psegs m6 DO (to_bytes out)),
    forall (RDO : ExecF.rng RNG5 DO 16384),
    forall (WDO : ExecF.rng RNG5 (64 * (DO / 64) / 8 + SHB) (64 * ((DO + 16384 + 63) / 64) / 8 + SHB - (64 * (DO / 64) / 8 + SHB))),
    forall (SHD : ∀ x : Z, AsanEmbed.shad x = x / 8 + SHB),
    forall (OL0 : 0 <= zlength out),
    forall (FRM6f : rw_cells psegs m6 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)),
    forall (OB6 : d_out_bytes (A_nsiteS.vnote_dA true line1 d4) + 239 < 2 ^ 63),
    forall (u6 : ()),
    forall (sN2 : PStateA),
    forall (RNG6 : footprint),
    forall (FPLE6 : AFpZone.fpk (ac_L F) RNG5 RNG6),
    forall (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 : word),
    forall (FR6 : bvmap 5 word),
    forall (fc6 : bv 32),
    forall (m7 : mem),
    forall (FC6 : frm0 fc6),
    let rline : list DslBytes.byte := report_line (DslBytes.s "inf_push") (zr_rc zr) out in
    forall (MO7 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG6 (u6, A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)).2 sN2 m7 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) LA2 LBL errv),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (MU67 : munch (A_nsiteS.noteWA F sp) m6 m7),
    forall (WM67 : wmono psegs m6 m7),
    forall (KP67 : ∀ a : Z, sp <= a < 2 ^ 64 → m7 (wa a) = m6 (wa a)),
    forall (HP7 : AHEAPa (ac_L F) RNG6 (psa_m sN2) (LBa F LA2 LBL) m7),
    forall (MI7 : mem_inv psegs m7),
    forall (FPLE5_6 : AFpZone.fpk (ac_L F) RNG RNG6),
    forall (FP6 : fpA F RNG6),
    forall (FSTK6 : ExecF.rng RNG6 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG6 : ExecF.rng RNG6 65536 (AddrA.img_hi - 65536)),
    forall (KEEP3 : ∀ (A : Z) (cs : list cell), Asb <= A → A + Z.of_nat (cells_size cs) <= Asb + ksb → rw_cells psegs m A cs → rw_cells psegs m7 A cs),
    forall (st0 : inflate_state),
    forall (S0 W0 h0 : Z),
    forall (ZcTI : rw_cells psegs m (pv + 16) [C8 (wz (zs_total_in z))]),
    forall (ZcTO : rw_cells psegs m (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (ZcDT : rw_cells psegs m (pv + 88) [C4 (wz (zs_data_type z))]),
    forall (ZcAD : rw_cells psegs m (pv + 96) [C8 (wz (zs_adler z))]),
    forall (ma : Z),
    forall (ZMg : ZiRepA.zmsg_infA (zs_msg z) ma),
    forall (ZcMSc : rw_cells psegs m (pv + 48) [C8 (wz ma)]),
    forall (ZcRI : 0 <= zs_total_in z < 2 ^ 64),
    forall (ZcRO : 0 <= zs_total_out z < 2 ^ 64),
    forall (ZcRA : 0 <= zs_adler z < 2 ^ 64),
    forall (ZcRD : - 2 ^ 31 <= zs_data_type z < 2 ^ 31),
    forall (TI7 : rw_cells psegs m7 (pv + 16) [C8 (wz (zs_total_in z))]),
    forall (TO7 : rw_cells psegs m7 (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (DT7 : rw_cells psegs m7 (pv + 88) [C4 (wz (zs_data_type z))]),
    forall (AD7 : rw_cells psegs m7 (pv + 96) [C8 (wz (zs_adler z))]),
    forall (SZP7 : shz psegs m7 pv 112),
    forall (RPV7 : ExecF.rng RNG6 pv 112),
    forall (WPV7 : CalleeF6a.win_shad_rng RNG6 pv 112),
    forall (SZ0P7 : shz0 psegs m7 pv 112),
    forall (SHP7 : ∀ k : Z, 0 <= k < 14 → u8ro psegs m7 ((pv + 8 * k) ≫ 3 + SHB) [Z_to_bv 8 0]),
    forall (RSH7 : ExecF.rng RNG6 (pv ≫ 3 + SHB) 14),
    forall (FRM7f : rw_cells psegs m7 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)),
    forall (EOB : ∀ (l : list Z) (d : DS), d_out_bytes (A_nsiteS.vnote_dA true l d) = d_out_bytes d + zlength l),
    forall (LL1 : 1 <= zlength line1 <= 239),
    forall (LLR : 1 <= @zlength Z rline <= 239),
    forall (OBX : d_out_bytes d00 <= d_out_bytes d4 <= d_out_bytes d00 + 239 * KT),
    forall (OB7 : d_out_bytes (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) + 239 < 2 ^ 63),
    forall (u7 : ()),
    forall (sN3 : PStateA),
    forall (RNG7 : footprint),
    forall (FPLE7 : AFpZone.fpk (ac_L F) RNG6 RNG7),
    forall (q0 q1' q2' q3' q4' q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : word),
    forall (FR7 : bvmap 5 word),
    forall (fc7 : bv 32),
    forall (m8 : mem),
    forall (FC7 : frm0 fc7),
    let cline : list Z := cnt_lineA z in
    forall (MO8 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG7 (u7, A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))).2 sN3 m8 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) cline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) (zlength cline))) LA2 LBL errv),
    forall (PR78 : presFA AI F (winVA F) m7 m8),
    forall (MU78 : munch (A_nsiteS.noteWA F sp) m7 m8),
    forall (WM78 : wmono psegs m7 m8),
    forall (KP78 : ∀ a : Z, sp <= a < 2 ^ 64 → m8 (wa a) = m7 (wa a)),
    forall (HP8 : AHEAPa (ac_L F) RNG7 (psa_m sN3) (LBa F LA2 LBL) m8),
    forall (MI8 : mem_inv psegs m8),
    forall (GLOB8 : glob_shzA m8),
    forall (FPLE5_7 : AFpZone.fpk (ac_L F) RNG RNG7),
    forall (FP7 : fpA F RNG7),
    forall (FSTK7 : ExecF.rng RNG7 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG7 : ExecF.rng RNG7 65536 (AddrA.img_hi - 65536)),
    forall (MC8 : rw_cells psegs m8 (pv + 48) [C8 (wz ma)]),
    forall (SZP8 : shz psegs m8 pv 112),
    forall (RPV8 : ExecF.rng RNG7 pv 112),
    forall (WPV8 : CalleeF6a.win_shad_rng RNG7 pv 112),
    forall (SZ0P8 : shz0 psegs m8 pv 112),
    forall (MSH8 : u8ro psegs m8 (shadow_of (pv + 48)) [Z_to_bv 8 0]),
    forall (RMS8 : ExecF.rng RNG7 (shadow_of (pv + 48)) 1),
    forall (MSGN : zs_msg z = MSG_NULL → ma = 0),
    forall (MSGT : zs_msg z ≠ MSG_NULL → 0 < ma ∧ A_notemsgS.msg_strA m8 ma (ZApiMisc.zmsg (zs_msg z))),
    forall (LLC : 1 <= zlength cline <= 239),
    forall (OB8 : d_out_bytes (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) + 239 < 2 ^ 63),
    forall (u8 : ()),
    forall (sN4 : PStateA),
    forall (RNG8 : footprint),
    forall (FPLE8 : AFpZone.fpk (ac_L F) RNG7 RNG8),
    forall (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 : word),
    forall (FR8 : bvmap 5 word),
    forall (fc8 : bv 32),
    forall (m9 : mem),
    forall (FC8 : frm0 fc8),
    let mline : list Z := A_notemsgS.nm_lineA z in
    let d9 : DS := A_nsiteS.vnote_dA true mline (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) in
    forall (MO9 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG8 (u8, d9).2 sN4 m9 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) cline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) (zlength cline))) mline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) cline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) (zlength cline))) (zlength mline))) LA2 LBL errv),
    forall (PR89 : presFA AI F (winVA F) m8 m9),
    forall (MU89 : munch (A_nsiteS.noteWA F sp) m8 m9),
    forall (WM89 : wmono psegs m8 m9),
    forall (KP89 : ∀ a : Z, sp <= a < 2 ^ 64 → m9 (wa a) = m8 (wa a)),
    forall (SCR9 : scratch_okA m9 (u8, d9).2 LA2),
    forall (HP9 : AHEAPa (ac_L F) RNG8 (psa_m sN4) (LBa F LA2 LBL) m9),
    forall (HA9 : Z → option Z),
    forall (LX9 : LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m9 (u8, d9).2 (pws (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) cline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) (zlength cline))) mline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) cline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) (zlength cline))) (zlength mline)))) LA2 LBL HA9),
    forall (FP8 : fpA F RNG8),
    forall (FSTK8 : ExecF.rng RNG8 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG8 : ExecF.rng RNG8 65536 (AddrA.img_hi - 65536)),
    forall (LLM : zlength mline <= 239),
    forall (FRM9 : rw_cells psegs m9 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)),
    forall (BY9 : bytes_at psegs m9 DO (to_bytes out)),
    forall (KEEP9 : ∀ (A : Z) (cs : list cell), Asb <= A → A + Z.of_nat (cells_size cs) <= Asb + ksb → rw_cells psegs m A cs → rw_cells psegs m9 A cs),
    forall (K1h : d_h (A_nsiteS.vnote_dA true line1 d4) = d_h d4),
    forall (K1t : d_t (A_nsiteS.vnote_dA true line1 d4) = d_t d4),
    forall (K1p : d_prog (A_nsiteS.vnote_dA true line1 d4) = d_prog d4),
    forall (K1c : d_pc (A_nsiteS.vnote_dA true line1 d4) = d_pc d4),
    forall (K1f : d_fe (A_nsiteS.vnote_dA true line1 d4) = d_fe d4),
    forall (K1o : d_out_bytes (A_nsiteS.vnote_dA true line1 d4) = d_out_bytes d4 + zlength line1),
    forall (K2h : d_h (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) = d_h (A_nsiteS.vnote_dA true line1 d4)),
    forall (K2t : d_t (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) = d_t (A_nsiteS.vnote_dA true line1 d4)),
    forall (K2p : d_prog (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) = d_prog (A_nsiteS.vnote_dA true line1 d4)),
    forall (K2c : d_pc (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) = d_pc (A_nsiteS.vnote_dA true line1 d4)),
    forall (K2f : d_fe (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) = d_fe (A_nsiteS.vnote_dA true line1 d4)),
    forall (K2o : d_out_bytes (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) = d_out_bytes (A_nsiteS.vnote_dA true line1 d4) + zlength rline),
    forall (K3h : d_h (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) = d_h (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))),
    forall (K3t : d_t (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) = d_t (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))),
    forall (K3p : d_prog (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) = d_prog (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))),
    forall (K3c : d_pc (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) = d_pc (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))),
    forall (K3f : d_fe (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) = d_fe (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))),
    forall (K3o : d_out_bytes (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) = d_out_bytes (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) + zlength cline),
    forall (K4h : d_h d9 = d_h (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))),
    forall (K4t : d_t d9 = d_t (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))),
    forall (K4p : d_prog d9 = d_prog (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))),
    forall (K4c : d_pc d9 = d_pc (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))),
    forall (K4f : d_fe d9 = d_fe (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))),
    forall (K4o : d_out_bytes d9 = d_out_bytes (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) + zlength mline),
    forall (OB9 : d_out_bytes d9 + 4 * 239 < 2 ^ 63),
    forall (DI9 : dinv d9),
    forall (PC4 : d_pc d4 <= d_fe d4),
    forall (PC9 : d_pc d9 <= d_fe d9),
    forall (RC9 : A20_rihS.rih_cellsA m9 RNG8 LA2 (ac_lo F) (ac_s1 F) (d_t d9)),
    forall (sR : PStateA),
    forall (RNGR : footprint),
    forall (mR : mem),
    forall (FRR : bvmap 5 word),
    forall (fcR : bv 32),
    forall (yr1 xr5 xr6 xr7 xr10 xr11 xr12 xr13 xr14 xr15 xr16 xr17 xr28 xr29 xr30 xr31 : word),
    forall (FPLER : AFpZone.fpk (ac_L F) RNG8 RNGR),
    forall (FCR : frm0 fcR),
    forall (MOR : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNGR (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d9)) d9) sR mR (A20_rihS.vnotes_vmcA (A20_rihS.rih_linesA (d_t d9)) (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) cline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) (zlength cline))) mline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) cline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) (zlength cline))) (zlength mline)))) LA2 LBL errv),
    forall (PRR : presFA AI F (winVA F) m9 mR),
    forall (KPR : ∀ a : Z, ac_s1 F <= a < 2 ^ 64 → mR (wa a) = m9 (wa a)),
    forall (KHC : ∀ (b : ablk3) (A : Z) (cs : list cell), In b (ac_lb F ++ LA2 ++ LBL) → ab3_addr b <= A → A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b → rw_cells psegs m9 A cs → rw_cells psegs mR A cs),
    forall (KHB : ∀ (b : ablk3) (A : Z) (bs : list byte), In b (ac_lb F ++ LA2 ++ LBL) → ab3_addr b <= A → A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b → bytes_at psegs m9 A bs → bytes_at psegs mR A bs),
    implMDA RNGR ((keepD (amallocD RESV) afreeD K_RAW (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d9)) d9)) sR (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 20 d00 m00 T sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0) (MS (mkR yr1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) xr5 xr6 xr7 s0 (wz (ac_s1 F)) xr10 xr11 xr12 xr13 xr14 xr15 xr16 xr17 (wz (Z.of_N 20)) (wz (zlength inb)) (wz (Z.of_N 20)) (wz pv) (wz SHB) (wz (shadow_of (ac_fr F))) (wz (zlength out)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) xr28 xr29 xr30 xr31) FRR (wz A_tr_20A.A20_KEEP) fcR None mR (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m0 d00 d0 d4 LA2 LBL ps K KT s m c errv slot hn ist ist' zr pv inb b0 b1 bb DI DO LA0 p1 p2
      p3 p4 A3 A4 T XS sn stw h2 fsv s0 y1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc junk sp cap fl X4 AOK ESP
      FP FPLE FSV AX PR00 AFK0 MFT KT0 ROOM PROG0 RSV SLT z NTH PWSL HNR ELA RCR out CUR OUT ZCR ZOR OUTB INL B0R B1R
      BBR FC AOK2 MO FSZ SPL4 PR0m DI0 PWS FP2 HP HA LX MI A32 ALO ALS AAB AB47 FR32 INBF TOP FKR FKA VFK SMF3 UZ2 UZ1
      RV VIM VAB SMF0 SMF32 ATR FSTK2 FIMG2 SLOTS LEN4 SLT' NTHi PWSi HPV psb Asb ksb Hsblk Epv Hssz SRI HsL ABR K0s
      BTs A16s BKs0 ZB PV8 PVB1 PVB2 PV0 PV60 SZP AWP RPV WPV SZ0P SHP RSH C176 C248 C568 CNI CAI CNO CAO SPR SP0 ES
      CAPR FLR FLW m5 W45 MU45 WM45 MI5 N152 N168 X5 OUT45 FLO5 FHI5 FRM5 LA24 AX5 MO5 PR05 HP5 BYm LOUT HoLm BTom BY5
      wb WBR line1 RM1 RM2 RM3 OB4 u5 sN1 RNG5 FPLE5 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 FR5 fc5 m6 FC5
      MO6 PR56 MU56 WM56 KP56 SCR6 HP6 FP5 FSTK5 FIMG5 LA0' q1 q2 q3 q4 B1 B3s B4s k1 k2 k3 COUT6 ELA' HoL BTo DOR BY6
      RDO WDO SHD OL0 FRM6f OB6 u6 sN2 RNG6 FPLE6 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 FR6 fc6 m7 FC6
      rline MO7 PR67 MU67 WM67 KP67 HP7 MI7 FPLE5_6 FP6 FSTK6 FIMG6 KEEP3 st0 S0 W0 h0 ZcTI ZcTO ZcDT ZcAD ma ZMg
      ZcMSc ZcRI ZcRO ZcRA ZcRD TI7 TO7 DT7 AD7 SZP7 RPV7 WPV7 SZ0P7 SHP7 RSH7 FRM7f EOB LL1 LLR OBX OB7 u7 sN3 RNG7
      FPLE7 q0 q1' q2' q3' q4' q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 FR7 fc7 m8 FC7 cline MO8 PR78 MU78 WM78 KP78 HP8 MI8
      GLOB8 FPLE5_7 FP7 FSTK7 FIMG7 MC8 SZP8 RPV8 WPV8 SZ0P8 MSH8 RMS8 MSGN MSGT LLC OB8 u8 sN4 RNG8 FPLE8 e0 e1 e2 e3
      e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 FR8 fc8 m9 FC8 mline d9 MO9 PR89 MU89 WM89 KP89 SCR9 HP9 HA9 LX9 FP8 FSTK8
      FIMG8 LLM FRM9 BY9 KEEP9 K1h K1t K1p K1c K1f K1o K2h K2t K2p K2c K2f K2o K3h K3t K3p K3c K3f K3o K4h K4t K4p K4c
      K4f K4o OB9 DI9 PC4 PC9 RC9 sR RNGR mR FRR fcR yr1 xr5 xr6 xr7 xr10 xr11 xr12 xr13 xr14 xr15 xr16 xr17 xr28 xr29
      xr30 xr31 FPLER FCR MOR PRR KPR KHC KHB.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ABR as (BKs & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BKs.
    hide20 BKs.
      cbv beta.
      set (ls := A20_rihS.rih_linesA (d_t d9)) in *.
      set (d10 := A20_rihS.vnotes_dA ls d9) in *.
      (* its lines: at most four, each at most 239 bytes *)
      assert (RLOK : Forall (fun l => zlength l <= 239) ls /\ (length ls <= 4)%nat).
      { pose proof RC9 as (hq & eq & nq & cq & emq & nmq & cmq & padq & _ & RCASE9).
        unfold ls, A20_rihS.rih_linesA. destruct (zt_ihdr (d_t d9) =? 0); [split; [constructor| cbn; lia]|].
        cbv zeta in RCASE9 |- *.
        destruct RCASE9 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RTI9 & _ & _ & RXL9 & _).
        assert (OPT : forall w o, (length w <= 64)%nat ->
                      Forall (fun l => zlength l <= 239) (A20_rihS.rih_optA w o) /\ (length (A20_rihS.rih_optA w o) <= 1)%nat).
        { intros w [l|] Hw; cbn [A20_rihS.rih_optA length]; [| split; [constructor| lia]].
          split; [constructor; [| constructor]| lia].
          pose proof (ATopKitA.report_line_lenA w 0 l Hw) as X. lia. }
        destruct (OPT (DslBytes.s "  hdr_extra"%string)
                    (ib_extra (ib_lookup (zt_ibufs (d_t d9)) (zt_ihdr (d_t d9)))) ltac:(cbn; lia)) as [O1 L1'].
        destruct (OPT (DslBytes.s "  hdr_name"%string)
                    (ib_name (ib_lookup (zt_ibufs (d_t d9)) (zt_ihdr (d_t d9)))) ltac:(cbn; lia)) as [O2 L2'].
        destruct (OPT (DslBytes.s "  hdr_comm"%string)
                    (ib_comm (ib_lookup (zt_ibufs (d_t d9)) (zt_ihdr (d_t d9)))) ltac:(cbn; lia)) as [O3 L3'].
        assert (NL : zlength (A20_rihS.rih_note_lineA (hd_lookup (zt_heads (d_t d9)) (zt_ihdr (d_t d9)))) <= 239).
        { unfold A20_rihS.rih_note_lineA, zlength, nl. cbv delta [DslBytes.byte].
          set (g := hd_lookup (zt_heads (d_t d9)) (zt_ihdr (d_t d9))) in *.
          pose proof (A_copyTA.sdecZ_lengthCT (gzh_done g)) as L1. pose proof (A_copyTA.sdecZ_lengthCT (gzh_text g)) as L2.
          pose proof (A_copyTA.udecZ_lengthCT (gzh_time g)) as L3. pose proof (A_copyTA.sdecZ_lengthCT (gzh_xflags g)) as L4.
          pose proof (A_copyTA.sdecZ_lengthCT (gzh_os g)) as L5. pose proof (A_copyTA.udecZ_lengthCT (gzh_extra_len g)) as L6.
          pose proof (A_copyTA.sdecZ_lengthCT (gzh_hcrc g)) as L7.
          cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
          generalize dependent (sdecZ (gzh_done g)). generalize dependent (sdecZ (gzh_text g)).
          generalize dependent (udecZ (gzh_time g)). generalize dependent (sdecZ (gzh_xflags g)).
          generalize dependent (sdecZ (gzh_os g)). generalize dependent (udecZ (gzh_extra_len g)).
          generalize dependent (sdecZ (gzh_hcrc g)). intros.
          repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add].
          clear - L1 L2 L3 L4 L5 L6 L7. lia. }   (*      lia over the 7 lengths only (1.9 s u in the whole context) *)
        split.
        - constructor; [exact NL|].
          apply Forall_app; split; [exact O1|]. apply Forall_app; split; [exact O2| exact O3].
        - rewrite !length_app. cbn [length]. lia. }
      destruct RLOK as (RLF & RLL).
      pose proof (vnotes_dA_keep20o ls d9) as (K5h & K5t & K5p & K5c & K5f).
      fold d10 in K5h, K5t, K5p, K5c, K5f.
      assert (DI10 : dinv d10).
      { unfold d10. apply vnotes_dinv20o; [exact RLF| lia| exact DI9]. }
      assert (MF910 : mfA (Z.of_nat (length ls)) d9 d10) by (unfold d10; exact (vnotes_mfA20o ls d9 RLF PC9)).
      assert (PROG10 : 0 < zlength (d_prog d10)).
      { rewrite K5p, K4p, K3p, K2p, K1p, (mfa_prog _ _ _ MFT). exact PROG0. }
      assert (PC10 : d_pc d10 <= d_fe d10) by (rewrite K5c, K5f; exact PC9).
      assert (NTH10 : nthN slot (d_h d10) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |})
        by (rewrite K5h, K4h, K3h, K2h, K1h; exact NTH).
      pose proof MOR as (_ & _ & _ & _ & SCRR & HPR & _). fold (LBa F LA2 LBL) in HPR.
      assert (FPR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNGR) by (fpAk FPLER; exact FP8).
      pose proof FPR as (FSTKR & _ & FIMGR & _).
      (* ---- sc_out's cell, the frame, the produced bytes, the z_stream's cells at mR ---- *)
      pose proof SCRR as (_ & _ & _ & _ & LA0'' & r1' & r2' & r3' & r4' & E1 & E2 & E3 & E4 & i1 & i2 & i3 & ELA''
                          & CINR & COUTR & _).
      assert (EE2 : E2 = DO - 16).
      { clear - ELA ELA''.   (*      the injection's lia over its own equations (1.5 s u in the whole context) *)
        rewrite ELA in ELA''. apply (f_equal (@rev ablk3)) in ELA''. rewrite !rev_app_distr in ELA''. cbn [rev app] in ELA''.
        injection ELA''. intros. lia. }
      subst E2. replace (DO - 16 + 16) with DO in COUTR by lia.
      assert (FRMR : rw_cells psegs mR sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)).
      { apply (keep_cells20o m9 mR sp sp _ SP0 (Z.le_refl _)); [| exact FRM9]. rewrite ES. exact KPR. }
      assert (BYR : bytes_at psegs mR DO (to_bytes out)).
      { apply (KHB (p2, DO - 16, 16400) DO (to_bytes out) HoL); [unfold ab3_addr; cbn; lia| | exact BY9].
        unfold ab3_addr, ab3_size; cbn; rewrite LOUT; clear - ZOR CAPR; zl; lia. }
      assert (KEEPR : forall A cs, Asb <= A -> A + Z.of_nat (cells_size cs) <= Asb + ksb ->
                      rw_cells psegs m A cs -> rw_cells psegs mR A cs).
      { intros A cs H1 H2 RC. apply (KHC (psb, Asb, ksb) A cs HsL); [unfold ab3_addr; cbn; lia| | exact (KEEP9 A cs H1 H2 RC)].
        unfold ab3_addr, ab3_size; cbn; lia. }
      (* ==== a20A_s12: keep(V, K_RAW, sc_out, produced), then the cursor clears (KCUR, A_kcurS) ==== *)
      apply A_hsiteA.implMDA_bindD_cps.
      apply A_zallocA.implMDA_prefix.
      rewrite <- ES.
      eapply (A_tr_20A.a20A_s12 FRR fcR sp (V_A F) (ac_fr F) _ RNGR mR DO (wz (zlength out)));
        [ clear - DOR AH; lia | clear - SPR; lia | clear - SPR; lia
        | exact (proj1 (proj2 (proj2 (aframe_slots20 _ _ _ _ _ _ _ _ _ _ FRMR))))
        | exact COUTR
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKR| |]; subst sp; unfold ARM_STACK_A in *;
            clear - ALS TOP; lia
        | exact FIMGR | ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (KCUR F RNGR d10 sR mR _ LA2 LBL errv K_RAW out DO (p2, DO - 16, 16400) sp
                  (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv) slot z ist' hn pv).
        - exact AOK2.
        - exact FPR.
        - exact MOR.
        - exact DI10.
        - exact PROG10.
        - exact PC10.
        - exact RSV.
        - exact FRMR.
        - rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). subst sp. lia.
        - subst sp. lia.
        - subst sp. clear - A32. Z.div_mod_to_equations. lia.
        - subst sp. unfold ARM_STACK_A, KILL_STACK_A. clear - ALS. lia.
        - left. reflexivity.
        - exact OUTB.
        - (zl; lia).
        - exact BYR.
        - exact HoL.
        - unfold ab3_addr. cbn. lia.
        - (unfold ab3_addr, ab3_size; cbn; zl; lia).
        - vm_compute. reflexivity.
        - exact FCR.
        - exact SLT.
        - exact NTH10.
        - (unfold pws; rewrite vnotes_vmcA_h20o; cbn; rewrite <- PWS in PWSL; exact PWSL). }
      cbv beta. intros [u10 d11] sK RNG10 ms10 (FPLE10 & KPO).
      destruct KPO as (ra & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR10
                       & fc10 & m10 & c10 & -> & FC10 & MC10 & FRM10 & PR10 & DI11 & MF11 & WV10 & CURW & SHC & (RPV10 & RSH10)
                       & CLR).
      cbn [snd] in *.
      apply A_zallocA.implMDA_retD.
      destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA _ RNG10 _ sK m10 _) MC10) as (LA10 & LBL10 & errv10 & MO10).
      pose proof MO10 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI10 & _).
      destruct CURW as (ni' & ai' & no' & ao' & CNI' & CAI' & CNO' & CAO').
      assert (C0' : rw_cells psegs m10 pv [C8 ni'; C4 ai']).
      { apply (proj2 (Startup_kit.rw_cells_app psegs m10 pv [C8 ni'] [C4 ai'])).
        split; [rewrite Z.add_0_r in CNI'; exact CNI'|]. exact CAI'. }
      assert (C24'' : rw_cells psegs m10 (pv + 24) [C8 no'; C4 ao']).
      { apply (proj2 (Startup_kit.rw_cells_app psegs m10 (pv + 24) [C8 no'] [C4 ao'])).
        split; [exact CNO'|]. replace (pv + 24 + Z.of_nat (cells_size [C8 no'])) with (pv + 32) by (cbn; lia). exact CAO'. }
      pose proof (aframe_lo20o _ _ _ _ _ _ _ _ _ _ FRM10) as FLO10.
      assert (FP10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG10) by (fpAk FPLE10; exact FPR).
      pose proof FP10 as (FSTK10 & _ & FIMG10 & FIMGS10 & _).
      (* ==== a20A_s13: the four cursors cleared ; s6 = push_res20 rc ; s8, s9 back ; j the clamp entry ==== *)
      eapply (A_tr_20A.a20A_s13 FR10 fc10 sp (V_A F) (ac_fr F) _ RNG10 m10 pv (zr_rc zr) ni' ai' no' ao').
      { exact ZB. }
      { clear - SPR. lia. }
      { clear - SPR. lia. }
      { exact RCR. }
      { exact MI10. }
      { exact (proj1 (proj2 (proj2 (proj2 (aframe_slots20 _ _ _ _ _ _ _ _ _ _ FRM10))))). }
      { exact (proj1 (proj2 (proj2 (proj2 (proj2 (aframe_slots20 _ _ _ _ _ _ _ _ _ _ FRM10)))))). }
      { exact (proj2 (proj2 (proj2 (proj2 (proj2 (aframe_slots20 _ _ _ _ _ _ _ _ _ _ FRM10)))))). }
      { exact C0'. }
      { exact C24''. }
      { pose proof (SHC 0 ltac:(lia)) as X0. rewrite Z.mul_0_r, Z.add_0_r in X0. exact X0. }
      { exact (SHC 1 ltac:(lia)). }
      { exact (SHC 3 ltac:(lia)). }
      { exact (SHC 4 ltac:(lia)). }
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RPV10| lia| lia]. }
      { exact RSH10. }
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK10| |]; subst sp; unfold ARM_STACK_A in *;
          clear - ALS TOP; lia. }
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK10| |]; subst sp; unfold ARM_STACK_A in *;
          clear - ALS TOP; lia. }
      intros m11 MU11 WM11 MI11 Z0 Z24 z10 z11 z12.
      (* ---- the clears closed (the keep site's continuation) ---- *)
      assert (CW11 : LibRepA.zs_curwA m11 pv (wz 0) (wz 0) (wz 0) (wz 0)).
      { destruct (proj1 (Startup_kit.rw_cells_app psegs m11 pv [C8 (wz 0)] [C4 (wz 0)]) Z0) as [Z0a Z0b].
        destruct (proj1 (Startup_kit.rw_cells_app psegs m11 (pv + 24) [C8 (wz 0)] [C4 (wz 0)]) Z24) as [Z24a Z24b].
        unfold LibRepA.zs_curwA. cbn [cells_size csize Z.of_nat] in Z0b, Z24b.
        split; [rewrite Z.add_0_r; exact Z0a|]. split; [exact Z0b|]. split; [exact Z24a|].
        replace (pv + 32) with (pv + 24 + 8) by lia. exact Z24b. }
      destruct (CLR m11 MU11 WM11 MI11 CW11) as (MC11 & PR1011).
      (* ---- the frame and the locals at m11 ; the preservation from the arm's entry ---- *)
      assert (FRM11 : rw_cells psegs m11 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)).
      { apply (ShadowKitA.rw_cells_munch psegs _ m10 m11 sp _ FRM10 MU11). intros x [Hx _]. cbn [outside].
        unfold HIDE20 in BKs. subst sp. unfold ARM_STACK_A in *.
        clear - Hx BKs BTs Epv Hssz ALO ALS AL AH. repeat split; try exact I; lia. }
      assert (PR0_11 : presFA AI F (winVA F) m0 m11).
      { eapply (A_hsiteA.presFA_transA AI F); [exact PR05|].
        eapply (A_hsiteA.presFA_transA AI F); [exact PR56|].
        eapply (A_hsiteA.presFA_transA AI F); [exact PR67|].
        eapply (A_hsiteA.presFA_transA AI F); [exact PR78|].
        eapply (A_hsiteA.presFA_transA AI F); [exact PR89|].
        eapply (A_hsiteA.presFA_transA AI F); [exact PRR| exact PR1011]. }
      assert (AK11 : afkA F m11) by exact (ASpKitS.afk_keepVA AI F m0 m11 AOK PR0_11 AFK0).
      assert (WVA : forall a, winVA F a -> winArmA F a)
        by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
      assert (PR00_11 : presFA AI F (winArmA F) m00 m11).
      { eapply (ASpPres.presFA_weaken AI F (winVA F)); [| exact WVA].
        eapply (A_hsiteA.presFA_transA AI F); [exact PR00| exact PR0_11]. }
      (* ---- the model frame: KT + 4 notes + the ihdr report's lines ---- *)
      assert (MT : mfA (KT + 4 + Z.of_nat (length ls)) d00 d11).
      { assert (M1 : mfA 1 d4 (A_nsiteS.vnote_dA true line1 d4))
          by (apply A_libfullA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true line1 d4 ltac:(lia) PC4)).
        assert (M2 : mfA 1 (A_nsiteS.vnote_dA true line1 d4) (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))
          by (apply A_libfullA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true rline _ ltac:(lia)); rewrite K1c, K1f; exact PC4).
        assert (M3 : mfA 1 (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))
                       (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))))
          by (apply A_libfullA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true cline _ ltac:(lia)); rewrite K2c, K2f, K1c, K1f;
              exact PC4).
        assert (M4 : mfA 1 (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) d9)
          by (unfold d9; apply A_libfullA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true mline _ LLM);
              rewrite K3c, K3f, K2c, K2f, K1c, K1f; exact PC4).
        replace (KT + 4 + Z.of_nat (length ls)) with (KT + 1 + 1 + 1 + 1 + Z.of_nat (length ls) + 0) by lia.
        eapply mfA_trans; [| exact MF11| lia| lia].
        eapply mfA_trans; [| exact MF910| lia| lia].
        eapply mfA_trans; [| exact M4| lia| lia].
        eapply mfA_trans; [| exact M3| lia| lia].
        eapply mfA_trans; [| exact M2| lia| lia].
        eapply mfA_trans; [exact MFT| exact M1| lia| lia]. }
      assert (FP2' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG10).
      { fptr; [exact FPLE5_7|]. fptr; [exact FPLE8|]. fptr; [exact FPLER| exact FPLE10]. }
      (* ==== the end: the clamp entry (      's post) ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      rewrite (push_res_eq20o (zr_rc zr)).
      subst sp. replace (ac_sp F - 704) with (ac_s1 F) in * by (unfold A_TRF_SIZE in ESP; lia).
      change (wz A_tr_20A.A20_EXIT) with (wz A_tr_tailA.A_T_CLAMP).
      assert (RBX : 0 <= (if ((zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR) < 2 ^ 64)
        by (destruct ((zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END))%bool; [unfold DSL_OK| unfold DSL_LIBERR]; lia).
      refine (A_tr_closeA.arm_clampQ_introA LIB LibRepA.hpA AI glob_shzA F RNG0 RNG10 20%N
                (if ((zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR)
                d00 d11 sK T X5 (wz hn) sn stw h2
                fsv m00 m11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RBX _).
      eapply (A_copyTA.endR_of_mfA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA
                F RNG0 RNG10 d00 d11 sK m00 m11 c10 T X5 (wz hn) sn stw h2 fsv (KT + 4 + Z.of_nat (length ls)));
        [ fptr; [exact FPLE| exact FP2'] | exact FP10 | exact ESP | exact AOK | exact MC11 | exact FRM11 | exact AK11
        | exact PR00_11 | exact DI11 | destruct MT; constructor; assumption
        | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FC10 ].
  Qed.

  (**      (the Qed gate): a part of p20o_tailA, from note_msg's call (a20A_s7) through the inlined report_ihdr (RIH20) to p20o_keepA, as a lemma of its own.
      Its binders are the whole context of that point (generated from a Show dump by                   the `set`
      definitions as `let`, image addresses by name); the layout facts AL / AH / BKs are rebuilt here, BKo is not
      needed *)
  Lemma p20o_msgA :
    forall (F : actxA),
    forall (RNG0 RNG : footprint),
    forall (m00 m0 : mem),
    forall (d00 d0 d4 : DS),
    forall (LA2 LBL : list ablk3),
    forall (ps : list Z),
    forall (K KT : Z),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (errv : word),
    forall (slot : N),
    forall (hn : Z),
    forall (ist ist' : inflate_state),
    forall (zr : ZRet),
    forall (pv : Z),
    forall (inb : list Z),
    forall (b0 b1 bb DI DO : Z),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A3 A4 : Z),
    forall (T : atrsA),
    forall (XS : ascrA),
    forall (sn stw h2 : word),
    forall (fsv : list cell),
    forall (s0 y1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (junk : list byte),
    let sp : Z := ac_sp F - 704 in
    let cap : Z := (b0 + 256 * b1) mod 16385 in
    let fl : Z := bb mod 5 in
    let X4 : ascrA := {| ax_112 := ax_112 XS; ax_120 := ax_120 XS; ax_128 := (pv + 24) ≫ 3 + SHB; ax_136 := pv ≫ 3 + SHB; ax_144 := pv + 24; ax_152 := ax_152 XS; ax_160 := pv + 8; ax_168 := ax_168 XS; ax_176 := (pv + 32) ≫ 3 + SHB; ax_248 := (pv + 8) ≫ 3 + SHB; ax_424 := ax_424 XS |} in
    forall (AOK : actx_okA F),
    forall (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE),
    forall (FP : fpA F RNG0),
    forall (FPLE : AFpZone.fpk (ac_L F) RNG0 RNG),
    forall (FSV : cells_size fsv = 104%nat),
    forall (AX : AX8 F RNG m0 d0 d4 LA2 LBL ps sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv) K d4 s m c [] errv),
    forall (PR00 : presFA AI F (winVA F) m00 m0),
    forall (AFK0 : afkA F m0),
    forall (MFT : mfA KT d00 d4),
    forall (KT0 : 0 <= KT <= 16),
    forall (ROOM : arm_room d00),
    forall (PROG0 : 0 < zlength (d_prog d00)),
    forall (RSV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (SLT : (slot < 16)%N),
    let z : zstrm := zr_strm zr in
    forall (NTH : nthN slot (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}),
    forall (PWSL : nthN slot ps 0 = pv),
    forall (HNR : 0 <= hn < 2 ^ 64),
    forall (ELA : LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, DO - 16, 16400); (p1, DI - 16, 8208)]),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    let out : list Z := zr_output zr in
    forall (CUR : A_infwStmt.zi_cursorsA m pv (DI + zr_consumed zr) (zlength inb - zr_consumed zr) (DO + zlength out) (cap - zlength out)),
    forall (OUT : rw_cells psegs m DO [CB (length out) (to_bytes out); CB (Z.to_nat (cap - zlength out)) junk]),
    forall (ZCR : -4 <= zr_consumed zr <= zlength inb),
    forall (ZOR : zlength out <= cap),
    forall (OUTB : Forall (λ b : Z, 0 <= b < 256) out),
    forall (INL : zlength inb <= 8192),
    forall (B0R : 0 <= b0 < 256),
    forall (B1R : 0 <= b1 < 256),
    forall (BBR : 0 <= bb < 256),
    forall (FC : frm0 fc),
    forall (AOK2 : actx_siteA F),
    forall (MO : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d4 s m c LA2 LBL errv),
    forall (FSZ : sp + Z.of_nat (cells_size (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)) = ac_sp F),
    forall (SPL4 : ac_lo F + 4096 <= sp),
    forall (PR0m : presFA AI F (winVA F) m0 m),
    forall (DI0 : dinv d4),
    forall (PWS : pws c = ps),
    forall (FP2 : fpA F RNG),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA2 LBL) m),
    forall (HA : Z → option Z),
    forall (LX : LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m d4 (pws c) LA2 LBL HA),
    forall (MI : mem_inv psegs m),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INBF : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (FKR : HIDE20 (ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ))),
    forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (VFK : ∃ c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) ∧ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (RV : HIDE20 (amem_rng (V_A F) A_V_SIZE)),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (FSTK2 : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG2 : ExecF.rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (SLOTS : ∀ i : nat, (i < 16)%nat → LibRepA.slot_repA ZdRepA.srep_defA ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d4) LBL) HA LA2 (nth i ps 0) (nth i (d_h d4) h_empty)),
    forall (LEN4 : (4 ≤ length LA2)%nat),
    forall (SLT' : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}),
    forall (PWSi : nth (N.to_nat slot) ps 0 = pv),
    forall (HPV : LibRepA.hpA (Some (ZO_inf z ist')) pv),
    forall (psb : aptrA),
    forall (Asb ksb : Z),
    forall (Hsblk : In (psb, Asb, ksb) (A_hsiteS.pay_arenaA LA2)),
    forall (Epv : pv = Asb + 16),
    forall (Hssz : 16 + 112 <= ksb),
    forall (SRI : ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d4) LBL) HA pv z ist'),
    forall (HsL : In (psb, Asb, ksb) (ac_lb F ++ LA2 ++ LBL)),
    forall (ABR : ABase.ablock_range Asb ksb),
    forall (K0s : 0 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (A16s : Asb mod 16 = 0),
    forall (BKs0 : AddrA.img_hi <= Asb),
    forall (ZB : ASegKitA.zsblkS sp pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVB1 : Asb <= pv),
    forall (PVB2 : pv + 112 <= Asb + ksb),
    forall (PV0 : 0 <= pv),
    forall (PV60 : pv + 112 <= 2 ^ 60),
    forall (SZP : shz psegs m pv 112),
    forall (AWP : Callee6a.asan_win m pv 112),
    forall (RPV : ExecF.rng RNG pv 112),
    forall (WPV : CalleeF6a.win_shad_rng RNG pv 112),
    forall (SZ0P : shz0 psegs m pv 112),
    forall (SHP : ∀ k : Z, 0 <= k < 14 → u8ro psegs m ((pv + 8 * k) ≫ 3 + SHB) [Z_to_bv 8 0]),
    forall (RSH : ExecF.rng RNG (pv ≫ 3 + SHB) 14),
    forall (C176 : rw_cells psegs m (sp + 176) [C8 (wz ((pv + 32) ≫ 3 + SHB))]),
    forall (C248 : rw_cells psegs m (sp + 248) [C8 (wz ((pv + 8) ≫ 3 + SHB))]),
    forall (C568 : rw_cells psegs m (sp + 568) [C8 (wz hn)]),
    forall (CNI : rw_cells psegs m (pv + 0) [C8 (wz (DI + zr_consumed zr))]),
    forall (CAI : rw_cells psegs m (pv + 8) [C4 (wz (zlength inb - zr_consumed zr))]),
    forall (CNO : rw_cells psegs m (pv + 24) [C8 (wz (DO + zlength out))]),
    forall (CAO : rw_cells psegs m (pv + 32) [C4 (wz (cap - zlength out))]),
    forall (SPR : 2 ^ 32 <= sp ∧ sp + 704 <= 2 ^ 47),
    forall (SP0 : 0 <= sp),
    forall (ES : sp = ac_s1 F),
    forall (CAPR : 0 <= cap < 16385),
    forall (FLR : 0 <= fl < 5),
    forall (FLW : 0 <= ASegKitA.inf_flushA fl <= 6),
    forall (m5 : mem),
    let W45 : list (Z * Z) := [(sp + 152, sp + 160); (sp + 168, sp + 176)] in
    forall (MU45 : munch W45 m m5),
    forall (WM45 : wmono psegs m m5),
    forall (MI5 : mem_inv psegs m5),
    forall (N152 : rw_cells psegs m5 (sp + 152) [C8 (wz (pv + 32))]),
    forall (N168 : rw_cells psegs m5 (sp + 168) [C8 (wz (zr_rc zr))]),
    let X5 : ascrA := {| ax_112 := ax_112 X4; ax_120 := ax_120 X4; ax_128 := ax_128 X4; ax_136 := ax_136 X4; ax_144 := ax_144 X4; ax_152 := pv + 32; ax_160 := ax_160 X4; ax_168 := zr_rc zr; ax_176 := ax_176 X4; ax_248 := ax_248 X4; ax_424 := ax_424 X4 |} in
    forall (OUT45 : ∀ x : Z, ¬ sp + 152 <= x < sp + 160 → ¬ sp + 168 <= x < sp + 176 → outside W45 x),
    forall (FLO5 : rw_cells psegs m5 sp (aflo_cells (ac_fr F) T X5)),
    forall (FHI5 : rw_cells psegs m5 (sp + 568) (C8 (wz hn) :: afhi_cells sn stw h2 fsv)),
    forall (FRM5 : rw_cells psegs m5 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)),
    forall (LA24 : (4 ≤ length LA2)%nat),
    forall (AX5 : AX8 F RNG m0 d0 d4 LA2 LBL ps sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv) K d4 s m5 c [] errv),
    forall (MO5 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d4 s m5 c LA2 LBL errv),
    forall (PR05 : presFA AI F (winVA F) m0 m5),
    forall (HP5 : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA2 LBL) m5),
    forall (BYm : bytes_at psegs m DO (to_bytes out)),
    forall (LOUT : Z.of_nat (length (to_bytes out)) = zlength out),
    forall (HoLm : In (p2, DO - 16, 16400) (ac_lb F ++ LA2 ++ LBL)),
    forall (BTom : DO - 16 + 16400 <= ATOP),
    forall (BY5 : bytes_at psegs m5 DO (to_bytes out)),
    let wb : Z := WB_OF hn in
    forall (WBR : - 2 ^ 31 <= wb < 2 ^ 31),
    let line1 : list Z := ipush_lineA wb (ASegKitA.inf_flushA fl) (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr) in
    forall (RM1 : d_pc d00 <= d_fe d00),
    forall (RM2 : d_alloc_n d00 + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d00 + ARM_OUT_MAX < 2 ^ 62),
    forall (OB4 : d_out_bytes d4 + 239 < 2 ^ 63),
    forall (u5 : ()),
    forall (sN1 : PStateA),
    forall (RNG5 : footprint),
    forall (FPLE5 : AFpZone.fpk (ac_L F) RNG RNG5),
    forall (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : word),
    forall (FR5 : bvmap 5 word),
    forall (fc5 : bv 32),
    forall (m6 : mem),
    forall (FC5 : frm0 fc5),
    forall (MO6 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG5 (u5, A_nsiteS.vnote_dA true line1 d4).2 sN1 m6 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) LA2 LBL errv),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (MU56 : munch (A_nsiteS.noteWA F sp) m5 m6),
    forall (WM56 : wmono psegs m5 m6),
    forall (KP56 : ∀ a : Z, sp <= a < 2 ^ 64 → m6 (wa a) = m5 (wa a)),
    forall (SCR6 : scratch_okA m6 (u5, A_nsiteS.vnote_dA true line1 d4).2 LA2),
    forall (HP6 : AHEAPa (ac_L F) RNG5 (psa_m sN1) (LBa F LA2 LBL) m6),
    forall (FP5 : fpA F RNG5),
    forall (FSTK5 : ExecF.rng RNG5 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG5 : ExecF.rng RNG5 65536 (AddrA.img_hi - 65536)),
    forall (LA0' : list ablk3),
    forall (q1 q2 q3 q4 : aptrA),
    forall (B1 B3s B4s : Z),
    forall (k1 k2 k3 : list byte),
    forall (COUT6 : rw_cells psegs m6 AddrA.d_sc_out [C8 (wz DO)]),
    forall (ELA' : LA2 = LA0' ++ [(q4, B4s, 32784); (q3, B3s, 32784); (q2, DO - 16, 16400); (q1, B1, 8208)]),
    forall (HoL : In (p2, DO - 16, 16400) (ac_lb F ++ LA2 ++ LBL)),
    forall (BTo : DO - 16 + 16400 <= ATOP),
    forall (DOR : AddrA.img_hi + 16 <= DO ∧ DO + 16384 <= ATOP),
    forall (BY6 : bytes_at psegs m6 DO (to_bytes out)),
    forall (RDO : ExecF.rng RNG5 DO 16384),
    forall (WDO : ExecF.rng RNG5 (64 * (DO / 64) / 8 + SHB) (64 * ((DO + 16384 + 63) / 64) / 8 + SHB - (64 * (DO / 64) / 8 + SHB))),
    forall (SHD : ∀ x : Z, AsanEmbed.shad x = x / 8 + SHB),
    forall (OL0 : 0 <= zlength out),
    forall (FRM6f : rw_cells psegs m6 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)),
    forall (OB6 : d_out_bytes (A_nsiteS.vnote_dA true line1 d4) + 239 < 2 ^ 63),
    forall (u6 : ()),
    forall (sN2 : PStateA),
    forall (RNG6 : footprint),
    forall (FPLE6 : AFpZone.fpk (ac_L F) RNG5 RNG6),
    forall (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 : word),
    forall (FR6 : bvmap 5 word),
    forall (fc6 : bv 32),
    forall (m7 : mem),
    forall (FC6 : frm0 fc6),
    let rline : list DslBytes.byte := report_line (DslBytes.s "inf_push") (zr_rc zr) out in
    forall (MO7 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG6 (u6, A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)).2 sN2 m7 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) LA2 LBL errv),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (MU67 : munch (A_nsiteS.noteWA F sp) m6 m7),
    forall (WM67 : wmono psegs m6 m7),
    forall (KP67 : ∀ a : Z, sp <= a < 2 ^ 64 → m7 (wa a) = m6 (wa a)),
    forall (HP7 : AHEAPa (ac_L F) RNG6 (psa_m sN2) (LBa F LA2 LBL) m7),
    forall (MI7 : mem_inv psegs m7),
    forall (FPLE5_6 : AFpZone.fpk (ac_L F) RNG RNG6),
    forall (FP6 : fpA F RNG6),
    forall (FSTK6 : ExecF.rng RNG6 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG6 : ExecF.rng RNG6 65536 (AddrA.img_hi - 65536)),
    forall (KEEP3 : ∀ (A : Z) (cs : list cell), Asb <= A → A + Z.of_nat (cells_size cs) <= Asb + ksb → rw_cells psegs m A cs → rw_cells psegs m7 A cs),
    forall (st0 : inflate_state),
    forall (S0 W0 h0 : Z),
    forall (ZcTI : rw_cells psegs m (pv + 16) [C8 (wz (zs_total_in z))]),
    forall (ZcTO : rw_cells psegs m (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (ZcDT : rw_cells psegs m (pv + 88) [C4 (wz (zs_data_type z))]),
    forall (ZcAD : rw_cells psegs m (pv + 96) [C8 (wz (zs_adler z))]),
    forall (ma : Z),
    forall (ZMg : ZiRepA.zmsg_infA (zs_msg z) ma),
    forall (ZcMSc : rw_cells psegs m (pv + 48) [C8 (wz ma)]),
    forall (ZcRI : 0 <= zs_total_in z < 2 ^ 64),
    forall (ZcRO : 0 <= zs_total_out z < 2 ^ 64),
    forall (ZcRA : 0 <= zs_adler z < 2 ^ 64),
    forall (ZcRD : - 2 ^ 31 <= zs_data_type z < 2 ^ 31),
    forall (TI7 : rw_cells psegs m7 (pv + 16) [C8 (wz (zs_total_in z))]),
    forall (TO7 : rw_cells psegs m7 (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (DT7 : rw_cells psegs m7 (pv + 88) [C4 (wz (zs_data_type z))]),
    forall (AD7 : rw_cells psegs m7 (pv + 96) [C8 (wz (zs_adler z))]),
    forall (SZP7 : shz psegs m7 pv 112),
    forall (RPV7 : ExecF.rng RNG6 pv 112),
    forall (WPV7 : CalleeF6a.win_shad_rng RNG6 pv 112),
    forall (SZ0P7 : shz0 psegs m7 pv 112),
    forall (SHP7 : ∀ k : Z, 0 <= k < 14 → u8ro psegs m7 ((pv + 8 * k) ≫ 3 + SHB) [Z_to_bv 8 0]),
    forall (RSH7 : ExecF.rng RNG6 (pv ≫ 3 + SHB) 14),
    forall (FRM7f : rw_cells psegs m7 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)),
    forall (EOB : ∀ (l : list Z) (d : DS), d_out_bytes (A_nsiteS.vnote_dA true l d) = d_out_bytes d + zlength l),
    forall (LL1 : 1 <= zlength line1 <= 239),
    forall (LLR : 1 <= @zlength Z rline <= 239),
    forall (OBX : d_out_bytes d00 <= d_out_bytes d4 <= d_out_bytes d00 + 239 * KT),
    forall (OB7 : d_out_bytes (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) + 239 < 2 ^ 63),
    forall (u7 : ()),
    forall (sN3 : PStateA),
    forall (RNG7 : footprint),
    forall (FPLE7 : AFpZone.fpk (ac_L F) RNG6 RNG7),
    forall (q0 q1' q2' q3' q4' q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : word),
    forall (FR7 : bvmap 5 word),
    forall (fc7 : bv 32),
    forall (m8 : mem),
    forall (FC7 : frm0 fc7),
    let cline : list Z := cnt_lineA z in
    forall (MO8 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG7 (u7, A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))).2 sN3 m8 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) cline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) rline (Tr2.Sp.U_vnote.vnote_emitted (Tr2.Sp.U_vnote.vnote_vmc 1 c line1 (Tr2.Sp.U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) (zlength cline))) LA2 LBL errv),
    forall (PR78 : presFA AI F (winVA F) m7 m8),
    forall (MU78 : munch (A_nsiteS.noteWA F sp) m7 m8),
    forall (WM78 : wmono psegs m7 m8),
    forall (KP78 : ∀ a : Z, sp <= a < 2 ^ 64 → m8 (wa a) = m7 (wa a)),
    forall (HP8 : AHEAPa (ac_L F) RNG7 (psa_m sN3) (LBa F LA2 LBL) m8),
    forall (MI8 : mem_inv psegs m8),
    forall (GLOB8 : glob_shzA m8),
    forall (FPLE5_7 : AFpZone.fpk (ac_L F) RNG RNG7),
    forall (FP7 : fpA F RNG7),
    forall (FSTK7 : ExecF.rng RNG7 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG7 : ExecF.rng RNG7 65536 (AddrA.img_hi - 65536)),
    forall (MC8 : rw_cells psegs m8 (pv + 48) [C8 (wz ma)]),
    forall (SZP8 : shz psegs m8 pv 112),
    forall (RPV8 : ExecF.rng RNG7 pv 112),
    forall (WPV8 : CalleeF6a.win_shad_rng RNG7 pv 112),
    forall (SZ0P8 : shz0 psegs m8 pv 112),
    forall (MSH8 : u8ro psegs m8 (shadow_of (pv + 48)) [Z_to_bv 8 0]),
    forall (RMS8 : ExecF.rng RNG7 (shadow_of (pv + 48)) 1),
    forall (MSGN : zs_msg z = MSG_NULL → ma = 0),
    forall (MSGT : zs_msg z ≠ MSG_NULL → 0 < ma ∧ A_notemsgS.msg_strA m8 ma (ZApiMisc.zmsg (zs_msg z))),
    forall (LLC : 1 <= zlength cline <= 239),
    forall (OB8 : d_out_bytes (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) + 239 < 2 ^ 63),
    implMDA RNG7 ((ZArmsGen.note_msg psa_so set_so_psa z;;; ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr");;; keepD (amallocD RESV) afreeD K_RAW (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))) sN3 (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 20 d00 m00 T sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0) (MS (mkR (wz A_tr_20A.A20_RET_N2) (wz sp) (wz (ac_gp F)) (wz RATP_A) q0 q1' q2' s0 (wz sp) q3' q4' q5 q6 q7 q8 q9 q10 (wz (Z.of_N 20)) (wz (zlength inb)) (wz (Z.of_N 20)) (wz pv) (wz SHB) (wz (shadow_of (ac_fr F))) (wz (zlength out)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) q11 q12 q13 q14) FR7 (ret_pc (wz A_tr_20A.A20_RET_N2)) fc7 None m8 (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m0 d00 d0 d4 LA2 LBL ps K KT s m c errv slot hn ist ist' zr pv inb b0 b1 bb DI DO LA0 p1 p2
      p3 p4 A3 A4 T XS sn stw h2 fsv s0 y1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc junk sp cap fl X4 AOK ESP
      FP FPLE FSV AX PR00 AFK0 MFT KT0 ROOM PROG0 RSV SLT z NTH PWSL HNR ELA RCR out CUR OUT ZCR ZOR OUTB INL B0R B1R
      BBR FC AOK2 MO FSZ SPL4 PR0m DI0 PWS FP2 HP HA LX MI A32 ALO ALS AAB AB47 FR32 INBF TOP FKR FKA VFK SMF3 UZ2 UZ1
      RV VIM VAB SMF0 SMF32 ATR FSTK2 FIMG2 SLOTS LEN4 SLT' NTHi PWSi HPV psb Asb ksb Hsblk Epv Hssz SRI HsL ABR K0s
      BTs A16s BKs0 ZB PV8 PVB1 PVB2 PV0 PV60 SZP AWP RPV WPV SZ0P SHP RSH C176 C248 C568 CNI CAI CNO CAO SPR SP0 ES
      CAPR FLR FLW m5 W45 MU45 WM45 MI5 N152 N168 X5 OUT45 FLO5 FHI5 FRM5 LA24 AX5 MO5 PR05 HP5 BYm LOUT HoLm BTom BY5
      wb WBR line1 RM1 RM2 RM3 OB4 u5 sN1 RNG5 FPLE5 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 FR5 fc5 m6 FC5
      MO6 PR56 MU56 WM56 KP56 SCR6 HP6 FP5 FSTK5 FIMG5 LA0' q1 q2 q3 q4 B1 B3s B4s k1 k2 k3 COUT6 ELA' HoL BTo DOR BY6
      RDO WDO SHD OL0 FRM6f OB6 u6 sN2 RNG6 FPLE6 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 FR6 fc6 m7 FC6
      rline MO7 PR67 MU67 WM67 KP67 HP7 MI7 FPLE5_6 FP6 FSTK6 FIMG6 KEEP3 st0 S0 W0 h0 ZcTI ZcTO ZcDT ZcAD ma ZMg
      ZcMSc ZcRI ZcRO ZcRA ZcRD TI7 TO7 DT7 AD7 SZP7 RPV7 WPV7 SZ0P7 SHP7 RSH7 FRM7f EOB LL1 LLR OBX OB7 u7 sN3 RNG7
      FPLE7 q0 q1' q2' q3' q4' q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 FR7 fc7 m8 FC7 cline MO8 PR78 MU78 WM78 KP78 HP8 MI8
      GLOB8 FPLE5_7 FP7 FSTK7 FIMG7 MC8 SZP8 RPV8 WPV8 SZ0P8 MSH8 RMS8 MSGN MSGT LLC OB8.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ABR as (BKs & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BKs.
    hide20 BKs.
    (* ==== a20A_s7: note_msg(V, s) (the opened site) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    apply A_zallocA.implMDA_prefix.
    eapply (A_tr_20A.a20A_s7 FR7 fc7 sp (V_A F) (ac_fr F) _ RNG7 m8 pv).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (MSITE F RNG7 _ sN3 m8 _ LA2 LBL errv z pv ma sp).
      - exact AOK2.
      - exact FP7.
      - exact MO8.
      - exact SMF0.
      - exact SMF3.
      - subst sp. clear - ALS. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - subst sp. lia.
      - subst sp. clear - A32. Z.div_mod_to_equations. lia.
      - exact MC8.
      - clear - PV8. Z.div_mod_to_equations. lia.
      - lia.
      - left. unfold HIDE20 in BKs. lia.
      - lia.
      - exact MSH8.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RPV8| lia| lia].
      - exact RMS8.
      - exact MSGN.
      - exact MSGT.
      - exact OB8.
      - exact FC7. }
    cbv beta. intros [u8 d8] sN4 RNG8 ms8 (FPLE8 & PO8).
    destruct PO8 as (e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & FR8 & fc8 & m9 & ->
                     & FC8 & ED8 & MO9 & PR89 & MU89 & WM89 & KP89).
    cbn [snd] in ED8. subst d8. cbn [fst snd].
    pose proof MO9 as (_ & _ & _ & _ & SCR9 & HP9 & LR9 & _). fold (LBa F LA2 LBL) in HP9.
    destruct LR9 as (HA9 & LX9).
    assert (FP8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG8) by (fpAk FPLE8; exact FP7).
    pose proof FP8 as (FSTK8 & _ & FIMG8 & _).
    set (mline := A_notemsgS.nm_lineA z) in *.
    set (d9 := A_nsiteS.vnote_dA true mline (A_nsiteS.vnote_dA true cline
                 (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))) in *.
    assert (LLM : zlength mline <= 239).
    { unfold mline, A_notemsgS.nm_lineA. destruct (zs_msg z =? MSG_NULL); [vm_compute; discriminate|].
      exact (proj2 (ATopKitA.report_line_lenA (DslBytes.s "  msg"%string) 0 (ZApiMisc.zmsg (zs_msg z)) ltac:(cbn; lia))). }
    (* ---- the arm's frame at m9 (every call kept the bytes at or above sp) ---- *)
    assert (FRM9 : rw_cells psegs m9 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)).
    { apply (keep_cells20o m8 m9 sp sp _ SP0 (Z.le_refl _) KP89).
      apply (keep_cells20o m7 m8 sp sp _ SP0 (Z.le_refl _) KP78).
      exact FRM7f. }
    (* ---- the produced bytes at m9 (three more notes, each keeping a live heap block) ---- *)
    assert (BY9 : bytes_at psegs m9 DO (to_bytes out)).
    { assert (SPS : sp <= ac_sp F) by (subst sp; lia).
      assert (B1' : ab3_addr (p2, DO - 16, 16400) <= DO) by (unfold ab3_addr; cbn; lia).
      assert (B2' : DO + Z.of_nat (length (to_bytes out)) <= ab3_addr (p2, DO - 16, 16400) + ab3_size (p2, DO - 16, 16400))
        by (unfold ab3_addr, ab3_size; cbn; rewrite LOUT; clear - ZOR CAPR; zl; lia).
      apply (note_heapk20o F LA2 LBL RNG7 _ m8 m9 sp _ DO _ AOK2 SPS HP8 HoL MU89 B1' B2').
      apply (note_heapk20o F LA2 LBL RNG6 _ m7 m8 sp _ DO _ AOK2 SPS HP7 HoL MU78 B1' B2').
      apply (note_heapk20o F LA2 LBL RNG5 _ m6 m7 sp _ DO _ AOK2 SPS HP6 HoL MU67 B1' B2').
      exact BY6. }
    (* ---- the z_stream's cursor cells at m9 (kept from m by the four calls) ---- *)
    assert (KEEP9 : forall A cs, Asb <= A -> A + Z.of_nat (cells_size cs) <= Asb + ksb ->
                    rw_cells psegs m A cs -> rw_cells psegs m9 A cs).
    { intros A cs H1 H2 RC.
      assert (RC8 : rw_cells psegs m8 A cs).
      { eapply (heap_cells_keep20o F LA2 LBL RNG6 _ m7 m8 sp (psb, Asb, ksb));
          [exact AOK2| | exact HP7| exact HsL| exact MU78| unfold ab3_addr; cbn; clear - H1; lia
          | unfold ab3_addr, ab3_size; cbn; clear - H2; lia| exact (KEEP3 A cs H1 H2 RC)].
        subst sp. clear; lia. }
      eapply (heap_cells_keep20o F LA2 LBL RNG7 _ m8 m9 sp (psb, Asb, ksb));
        [exact AOK2| | exact HP8| exact HsL| exact MU89| unfold ab3_addr; cbn; clear - H1; lia
        | unfold ab3_addr, ab3_size; cbn; clear - H2; lia| exact RC8].
      subst sp. clear; lia. }
    (* ---- the D-state at the ihdr report: dinv, the program, the slot ---- *)
    pose proof (vnote_dA_keep20o line1 d4) as (K1h & K1t & K1p & K1c & K1f & K1o).
    pose proof (vnote_dA_keep20o rline (A_nsiteS.vnote_dA true line1 d4)) as (K2h & K2t & K2p & K2c & K2f & K2o).
    pose proof (vnote_dA_keep20o cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))
      as (K3h & K3t & K3p & K3c & K3f & K3o).
    pose proof (vnote_dA_keep20o mline (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline
                                                   (A_nsiteS.vnote_dA true line1 d4)))) as (K4h & K4t & K4p & K4c & K4f & K4o).
    fold d9 in K4h, K4t, K4p, K4c, K4f, K4o.
    assert (OB9 : d_out_bytes d9 + 4 * 239 < 2^63).
    { rewrite K4o, K3o, K2o, K1o. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    assert (DI9 : dinv d9).
    { unfold d9. apply (ArmKit25A.vnote_d_dinv true mline _ LLM);
        [(rewrite !EOB; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; clear - OBX RM3 KT0 LL1 LLR LLC; lia)|].
      apply (ArmKit25A.vnote_d_dinv true cline _ ltac:(lia));
        [(rewrite !EOB; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; clear - OBX RM3 KT0 LL1 LLR; lia)|].
      apply (ArmKit25A.vnote_d_dinv true rline _ ltac:(lia));
        [(rewrite !EOB; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; clear - OBX RM3 KT0 LL1; lia)|].
      apply (ArmKit25A.vnote_d_dinv true line1 _ ltac:(lia));
        [(unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; clear - OBX RM3 KT0; lia)| exact DI0]. }
    assert (PC4 : d_pc d4 <= d_fe d4)
      by (pose proof (mfa_pc _ _ _ MFT) as X1; pose proof (mfa_fe _ _ _ MFT) as X2; clear - X1 X2; lia).
    assert (PC9 : d_pc d9 <= d_fe d9) by (rewrite K4c, K3c, K2c, K1c, K4f, K3f, K2f, K1f; exact PC4).
    (* ==== the inlined report_ihdr (RIH20: my A20_rihA) ==== *)
    assert (RC9 : A20_rihS.rih_cellsA m9 RNG8 LA2 (ac_lo F) (ac_s1 F) (d_t d9))
      by exact (A20_rihcA.rih_cells_ofA AI F LA2 LBL RNG8 _ m9 d9 _ HA9 (ac_s1 F) AOK2 HP9 LX9).
    rewrite ES.
    eapply (RIH20 F RNG8 d9 sN4 m9 _ LA2 LBL errv).
    - exact AOK2.
    - exact FP8.
    - exact MO9.
    - exact SMF0.
    - exact SMF3.
    - exact ESP.
    - rewrite <- ES. exact (proj1 (aframe_slots20 _ _ _ _ _ _ _ _ _ _ FRM9)).
    - exact RC9.
    - exact OB9.
    - exact FC8.
    - intros sR RNGR mR FRR fcR yr1 xr5 xr6 xr7 xr10 xr11 xr12 xr13 xr14 xr15 xr16 xr17 xr28 xr29 xr30 xr31
             FPLER FCR MOR PRR KPR KHC KHB.
      exact (p20o_keepA F RNG0 RNG m00 m0 d00 d0 d4 LA2 LBL ps K KT s m c errv slot hn ist ist' zr pv inb b0 b1 bb DI
      DO LA0 p1 p2 p3 p4 A3 A4 T XS sn stw h2 fsv s0 y1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc junk AOK ESP
      FP FPLE FSV AX PR00 AFK0 MFT KT0 ROOM PROG0 RSV SLT NTH PWSL HNR ELA RCR CUR OUT ZCR ZOR OUTB INL B0R B1R BBR FC
      AOK2 MO FSZ SPL4 PR0m DI0 PWS FP2 HP HA LX MI A32 ALO ALS AAB AB47 FR32 INBF TOP FKR FKA VFK SMF3 UZ2 UZ1 RV VIM
      VAB SMF0 SMF32 ATR FSTK2 FIMG2 SLOTS LEN4 SLT' NTHi PWSi HPV psb Asb ksb Hsblk Epv Hssz SRI HsL ABR K0s BTs A16s
      BKs0 ZB PV8 PVB1 PVB2 PV0 PV60 SZP AWP RPV WPV SZ0P SHP RSH C176 C248 C568 CNI CAI CNO CAO SPR SP0 ES CAPR FLR
      FLW m5 MU45 WM45 MI5 N152 N168 OUT45 FLO5 FHI5 FRM5 LA24 AX5 MO5 PR05 HP5 BYm LOUT HoLm BTom BY5 WBR RM1 RM2 RM3
      OB4 u5 sN1 RNG5 FPLE5 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 FR5 fc5 m6 FC5 MO6 PR56 MU56 WM56 KP56
      SCR6 HP6 FP5 FSTK5 FIMG5 LA0' q1 q2 q3 q4 B1 B3s B4s k1 k2 k3 COUT6 ELA' HoL BTo DOR BY6 RDO WDO SHD OL0 FRM6f
      OB6 u6 sN2 RNG6 FPLE6 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 FR6 fc6 m7 FC6 MO7 PR67 MU67 WM67 KP67
      HP7 MI7 FPLE5_6 FP6 FSTK6 FIMG6 KEEP3 st0 S0 W0 h0 ZcTI ZcTO ZcDT ZcAD ma ZMg ZcMSc ZcRI ZcRO ZcRA ZcRD TI7 TO7
      DT7 AD7 SZP7 RPV7 WPV7 SZ0P7 SHP7 RSH7 FRM7f EOB LL1 LLR OBX OB7 u7 sN3 RNG7 FPLE7 q0 q1' q2' q3' q4' q5 q6 q7
      q8 q9 q10 q11 q12 q13 q14 FR7 fc7 m8 FC7 MO8 PR78 MU78 WM78 KP78 HP8 MI8 GLOB8 FPLE5_7 FP7 FSTK7 FIMG7 MC8 SZP8
      RPV8 WPV8 SZ0P8 MSH8 RMS8 MSGN MSGT LLC OB8 u8 sN4 RNG8 FPLE8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
      FR8 fc8 m9 FC8 MO9 PR89 MU89 WM89 KP89 SCR9 HP9 HA9 LX9 FP8 FSTK8 FIMG8 LLM FRM9 BY9 KEEP9 K1h K1t K1p K1c K1f
      K1o K2h K2t K2p K2c K2f K2o K3h K3t K3p K3c K3f K3o K4h K4t K4p K4c K4f K4o OB9 DI9 PC4 PC9 RC9 sR RNGR mR FRR
      fcR yr1 xr5 xr6 xr7 xr10 xr11 xr12 xr13 xr14 xr15 xr16 xr17 xr28 xr29 xr30 xr31 FPLER FCR MOR PRR KPR KHC KHB).
  Qed.

  Lemma p20o_tailA : forall (F : actxA) (RNG0 RNG : footprint) (m00 m0 : mem) (d00 d0 d4 : DS) LA2 LBL ps K KT
      s m c errv (slot : N) (hn : Z) (ist ist' : inflate_state) (zr : ZRet) (pv : Z) (inb : list Z) (b0 b1 bb DI DO : Z)
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A3 A4 : Z)
      (T : atrsA) (XS : ascrA) (sn stw h2 : word) (fsv : list cell) (s0 : word)
      (y1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32) junk,
    let sp := ac_sp F - 704 in
    let cap := (b0 + 256 * b1) mod 16385 in
    let fl := bb mod 5 in
    let X4 := ASCRA (ax_112 XS) (ax_120 XS) (Z.shiftr (pv + 24) 3 + SHB) (Z.shiftr pv 3 + SHB) (pv + 24) (ax_152 XS)
                    (pv + 8) (ax_168 XS) (Z.shiftr (pv + 32) 3 + SHB) (Z.shiftr (pv + 8) 3 + SHB) (ax_424 XS) in
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG -> cells_size fsv = 104%nat ->
    AX8 F RNG m0 d0 d4 LA2 LBL ps sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv) K d4 s m c [] errv ->
    presFA AI F (winVA F) m00 m0 -> afkA F m0 ->
    A_ksiteS.mfA KT d00 d4 -> 0 <= KT <= 16 -> arm_room d00 -> 0 < zlength (d_prog d00) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    (slot < 16)%N ->
    nthN slot (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hn |} ->
    nthN slot ps 0 = pv -> 0 <= hn < 2^64 ->
    LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, DO - 16, 16400); (p1, DI - 16, 8208)] ->
    -2^31 <= zr_rc zr < 2^31 ->
    A_infwStmt.zi_cursorsA m pv (DI + zr_consumed zr) (zlength inb - zr_consumed zr)
      (DO + zlength (zr_output zr)) (cap - zlength (zr_output zr)) ->
    rw_cells psegs m DO [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                         CB (Z.to_nat (cap - zlength (zr_output zr))) junk] ->
    -4 <= zr_consumed zr <= zlength inb -> zlength (zr_output zr) <= cap ->
    Forall (fun b => 0 <= b < 256) (zr_output zr) ->
    zlength inb <= 8192 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= bb < 256 -> frm0 fc ->
    implMDA RNG (A_ipushMA.p20A_tailM RESV hn ist (zlength inb) cap (ASegKitA.inf_flushA fl) zr d4) s
      (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 20%N d00 m00 T sn stw fsv (wz (ac_gp F)) (wz RATP_A)
         s0)
      (MS (mkR y1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz sp) (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
               (wz (Z.of_N 20%N)) (wz (zlength inb)) (wz cap) (wz pv) (wz (ASegKitA.inf_flushA fl))
               (wz (shadow_of (ac_fr F))) (wz (pv + 32)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) t3 t4 t5 t6)
          FR (ret_pc (wz A_tr_20A.A20_RET_INF)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m0 d00 d0 d4 LA2 LBL ps K KT s m c errv slot hn ist ist' zr pv inb b0 b1 bb DI DO LA0 p1 p2 p3
           p4 A3 A4 T XS sn stw h2 fsv s0 y1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc junk sp cap fl X4
           AOK ESP FP FPLE FSV AX PR00 AFK0 MFT KT0 ROOM PROG0 RSV SLT NTH PWSL HNR ELA RCR CUR OUT ZCR ZOR OUTB INL
           B0R B1R BBR FC.
    pose proof (actx_okA_site F AOK) as AOK2.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0m & _ & _ & _ & _ & _ & DI0 & PWS & _ & _).
    assert (FP2 : fpA F RNG) by (fpAk FPLE; exact FP).
    pose proof MO as (_ & _ & _ & _ & _ & HP & LR & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    fold (LBa F ([] ++ LA2) LBL) in HP. cbn [app] in HP, LR, MO.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INBF & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF32 & ATR).
    hide20 FKR. hide20 RV.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FP2 as (FSTK2 & _ & FIMG2 & _).
    destruct LR as (HA & LX).
    pose proof LX as (_ & (_ & SLOTS) & _ & _ & _ & LEN4 & _).
    rewrite PWS in SLOTS.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (NTHi : nth (N.to_nat slot) (d_h d4) h_empty
                   = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hn |})
      by (rewrite <- nthN_nth; exact NTH).
    assert (PWSi : nth (N.to_nat slot) ps 0 = pv) by (rewrite <- nthN_nth; exact PWSL).
    pose proof (SLOTS (N.to_nat slot) SLT') as SR. rewrite NTHi, PWSi in SR.
    unfold LibRepA.slot_repA in SR. cbn [h_p h_kind h_n] in SR.
    destruct SR as (_ & HPV & ([[psb Asb] ksb] & Hsblk & Epv & Hssz) & SRI).
    unfold ab3_addr, ab3_size in Epv, Hssz. cbn [fst snd] in Epv, Hssz.
    (* ---- the z_stream: its block, its shadow ---- *)
    assert (HsL : In (psb, Asb, ksb) (ac_lb F ++ LA2 ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hsblk).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ psb Asb ksb HP
                  (In_LBa_l _ _ _ _ HsL)) as (_ & ABR & _ & _ & _ & _).
    pose proof ABR as (BKs & K0s & BTs & A16s).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BKs.
    assert (BKs0 : AddrA.img_hi <= Asb) by (clear - BKs; lia).
    assert (ZB : ASegKitA.zsblkS sp pv).
    { unfold ASegKitA.zsblkS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
      subst sp. unfold ARM_STACK_A in *. clear - BKs Epv Hssz BTs AL AH ALO ALS AAB AB47. unfold HIDE20 in *.
      Z.div_mod_to_equations. lia. }
    hide20 BKs.
    assert (PV8 : pv mod 8 = 0) by (clear - A16s Epv; Z.div_mod_to_equations; lia).
    assert (PVB1 : Asb <= pv) by (clear - Epv; lia).
    assert (PVB2 : pv + 112 <= Asb + ksb) by (clear - Epv Hssz; lia).
    assert (PV0 : 0 <= pv) by (clear - Epv BKs0; lia).
    assert (PV60 : pv + 112 <= 2 ^ 60) by (clear - PVB2 BTs AH; lia).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m psb Asb ksb pv 112 HP (In_LBa_l _ _ _ _ HsL) PVB1 PVB2 ltac:(clear; lia))
      as (SZP & AWP & RPV & WPV).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DKitDA.shz_shz0D psegs m pv 112
                  ltac:(clear - PV8; Z.div_mod_to_equations; lia) PV0 ltac:(clear; lia) SZP)
      as SZ0P.
    assert (SHP : forall k, 0 <= k < 14 -> u8ro psegs m (Z.shiftr (pv + 8 * k) 3 + SHB) [Z_to_bv 8 0])
      by (intros k Hk; exact (A20_kitPA.shz0_gran20 m pv 112 k SZ0P PV8 PV0 PV60 ltac:(clear - Hk; lia)
                                ltac:(clear - Hk; lia))).
    assert (RSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (Z.shiftr pv 3 + SHB) 14).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPV.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPV| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV8 BKs0 Epv; Z.div_mod_to_equations; lia. }
    (* ---- target_run's frame: the words the tail reads ---- *)
    pose proof (aframe_lo20o _ _ _ _ _ _ _ _ _ _ FRM) as FLO.
    (* r2: a20A_s4 reads the slots 176 (the shadow of s + 32) and 248 (that of s + 8) and overwrites 152 and 168 *)
    assert (C176 : rw_cells psegs m (sp + 176) [C8 (wz (Z.shiftr (pv + 32) 3 + SHB))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 22 FLO)).
    assert (C248 : rw_cells psegs m (sp + 248) [C8 (wz (Z.shiftr (pv + 8) 3 + SHB))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 31 FLO)).
    assert (Q152 : rw_cells psegs m (sp + 152) [CB 8 (le8 (wz (ax_152 XS)))])
      by exact (ASegKitA.c8_cb8S psegs m (sp + 152) (wz (ax_152 XS))
                  (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 19 FLO))).
    assert (Q168 : rw_cells psegs m (sp + 168) [CB 8 (le8 (wz (ax_168 XS)))])
      by exact (ASegKitA.c8_cb8S psegs m (sp + 168) (wz (ax_168 XS))
                  (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 21 FLO))).
    assert (C568 : rw_cells psegs m (sp + 568) [C8 (wz hn)]).
    { pose proof FRM as FRMc. unfold aframe_cells in FRMc.
      destruct (proj1 (Startup_kit.rw_cells_app psegs m sp (aflo_cells (ac_fr F) T X4) _) FRMc) as [_ FHIc].
      rewrite aflo_cells_size in FHIc. change (Z.of_nat 568) with 568 in FHIc.
      exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 FHIc). }
    (* ---- the cursors ---- *)
    pose proof CUR as (CNI & CAI & CNO & CAO).
    assert (SPR : 2 ^ 32 <= sp /\ sp + 704 <= 2 ^ 47) by (subst sp; unfold ARM_STACK_A in *; lia).
    assert (SP0 : 0 <= sp) by (clear - SPR; lia).
    assert (ES : sp = ac_s1 F) by (subst sp; unfold A_TRF_SIZE in ESP; lia).
    pose proof (Z.mod_pos_bound (b0 + 256 * b1) 16385 ltac:(lia)) as CAPR. pose proof (Z.mod_pos_bound bb 5 ltac:(lia)) as FLR.
    fold cap fl in CAPR, FLR.
    assert (FLW : 0 <= ASegKitA.inf_flushA fl <= 6).
    { assert (C : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
      destruct C as [E|[E|[E|[E|E]]]]; rewrite E; cbn; lia. }
    set (out := zr_output zr) in *.
    (* ==== a20A_s4: back from inflate: avail_out, avail_in ; the note's registers ; jal dsl_note ==== *)
    unfold A_ipushMA.p20A_tailM. cbv zeta.
    apply A_zallocA.implMDA_prefix.
    eapply (A_tr_20A.a20A_s4 FR fc sp (V_A F) (ac_fr F) _ RNG m pv (zlength inb) cap (cap - zlength out)
              (zlength inb - zr_consumed zr) hn (wz (zr_rc zr)) (wz (ASegKitA.inf_flushA fl))
              (le8 (wz (ax_152 XS))) (le8 (wz (ax_168 XS)))).
    { exact ZB. }
    { clear - SPR. lia. }
    { clear - SPR. lia. }
    { clear - INL. zl. lia. }
    { clear - ZOR. zl. lia. }
    { clear - CAPR. lia. }
    { clear - ZCR INL. zl. lia. }
    { exact HNR. }
    { exact MI. }
    { exact C176. }
    { exact C248. }
    { exact C568. }
    { exact Q152. }
    { exact Q168. }
    { exact CAI. }
    { exact CAO. }
    { exact (SHP 1 ltac:(lia)). }
    { exact (SHP 4 ltac:(lia)). }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RPV| lia| lia]. }
    { exact RSH. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    intros m5 MU45 WM45 MI5 N152 N168.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ---- r2: the two stored frame words (the record X5), the phase invariant re-closed (A8_axA.ax8A_wrW) ---- *)
    set (X5 := ASCRA (ax_112 X4) (ax_120 X4) (ax_128 X4) (ax_136 X4) (ax_144 X4) (pv + 32) (ax_160 X4) (zr_rc zr)
                     (ax_176 X4) (ax_248 X4) (ax_424 X4)).
    set (W45 := [(sp + 152, sp + 160); (sp + 168, sp + 176)]) in MU45.
    assert (OUT45 : forall x, ~ (sp + 152 <= x < sp + 160) -> ~ (sp + 168 <= x < sp + 176) -> outside W45 x).
    { intros x H1 H2. subst W45. cbn [outside]. repeat split; try exact I; lia. }
    assert (FLO5 : rw_cells psegs m5 sp (aflo_cells (ac_fr F) T X5)).
    { apply (aflo_set2_20 m m5 sp (ac_fr F) T X4 W45 (pv + 32) (zr_rc zr) FLO MU45);
        [ intros x Hx; apply OUT45; lia | intros x Hx; apply OUT45; lia | intros x Hx; apply OUT45; lia
        | exact N152 | exact N168 ]. }
    assert (FHI5 : rw_cells psegs m5 (sp + 568) (C8 (wz hn) :: afhi_cells sn stw h2 fsv)).
    { pose proof FRM as FRMc. unfold aframe_cells in FRMc.
      destruct (proj1 (Startup_kit.rw_cells_app psegs m sp (aflo_cells (ac_fr F) T X4) _) FRMc) as [_ FHIc].
      rewrite aflo_cells_size in FHIc. change (Z.of_nat 568) with 568 in FHIc.
      apply (ShadowKitA.rw_cells_munch psegs W45 m m5 _ _ FHIc MU45). intros x [Hx _]. apply OUT45; lia. }
    assert (FRM5 : rw_cells psegs m5 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)).
    { unfold aframe_cells. apply (proj2 (Startup_kit.rw_cells_app psegs m5 sp _ _)). split; [exact FLO5|].
      rewrite aflo_cells_size. change (Z.of_nat 568) with 568. exact FHI5. }
    assert (LA24 : (4 <= length LA2)%nat) by (rewrite ELA, length_app; cbn [length]; lia).
    assert (AX5 : AX8 F RNG m0 d0 d4 LA2 LBL ps sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv) K d4 s m5 c []
                    errv).
    { eapply (A8_axA.ax8A_wrW LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full
                A_libfullA.lr_arena_full GS_FRAME ACI_FILE ACI_BUF
                F RNG m0 d0 d4 LA2 LBL ps sp _ _ K d4 s m m5 c [] errv W45 []);
        [ exact AX | exact AOK2 | exact LA24 | exact MU45 | exact WM45 | exact MI5
        | subst W45; constructor; [left; cbn [fst snd]; subst sp; lia| constructor; [left; cbn [fst snd]; subst sp; lia|
          constructor]]
        | intros iv []
        | exact FRM5
        | rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity ]. }
    clear FRM FLO Q152 Q168.
    pose proof AX5 as (MO5 & _ & _ & _ & PR05 & _).
    cbn [app] in MO5.
    pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _). fold (LBa F LA2 LBL) in HP5.
    (* the produced bytes: at m (OUT), at m5 (the two stores are in the frame, above the heap) *)
    assert (BYm : bytes_at psegs m DO (to_bytes out)).
    { destruct (proj1 (Startup_kit.rw_cells_app psegs m DO
                         [CB (length out) (to_bytes out)] [CB (Z.to_nat (cap - zlength out)) junk]) OUT) as [O1 _].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at psegs m DO _ O1) as X.
      cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X. exact X. }
    assert (LOUT : Z.of_nat (length (to_bytes out)) = zlength out)
      by (unfold to_bytes; rewrite length_map; reflexivity).
    assert (HoLm : In (p2, DO - 16, 16400) (ac_lb F ++ LA2 ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right.
      right; right; left; reflexivity. }
    pose proof (blkA_range AI _ _ _ F LA2 LBL m _ HP HoLm) as (_ & _ & BTom).
    unfold ab3_addr, ab3_size in BTom. cbn [fst snd] in BTom.
    assert (BY5 : bytes_at psegs m5 DO (to_bytes out)).
    { eapply ShadowKitA.bytes_at_munch; [exact BYm| exact MU45|]. intros i Hi. apply OUT45;
        subst sp; unfold ARM_STACK_A in *; clear - Hi LOUT BTom ZOR CAPR ALO ALS AL; zl; lia. }
    (* ==== the note: "inf_push wb=%d flush=%d in=%u cap=%u rc=%d left=%u\n" (the opened note site) ==== *)
    set (wb := DslZlib.WB_OF hn).
    assert (WBR : -2^31 <= wb < 2^31).
    { unfold wb, DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound hn (2^8) ltac:(lia)). lia. }
    set (line1 := ipush_lineA wb (ASegKitA.inf_flushA fl) (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr)).
    change (DslBytes.s "inf_push wb=" ++ sdecZ (DslZlib.WB_OF hn) ++ DslBytes.s " flush=" ++ sdecZ (ASegKitA.inf_flushA fl)
            ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ cap ++ DslBytes.s " rc="
            ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) with line1.
    pose proof ROOM as (RM1 & RM2 & RM3).
    assert (OB4 : d_out_bytes d4 + 239 < 2^63).
    { pose proof (mfa_out_bytes _ _ _ MFT) as X. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG d4 s m5 c LA2 LBL errv ZF_inf_push_wb line1
                [PA_i wb; PA_i (ASegKitA.inf_flushA fl); PA_lu (zlength inb); PA_lu cap; PA_i (zr_rc zr);
                 PA_lu (zlength inb - zr_consumed zr)]
                A_tr_20A.A_FMT63 sp []).
      - exact AOK2.
      - exact FP2.
      - exact MO5.
      - exact SMF0.
      - exact SMF3.
      - subst sp. clear - ALS. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - zl. cbn [length Z.of_nat]. subst sp. lia.
      - subst sp. clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [lia| split; [cbn [length Z.of_nat]; lia| intros i Hi; cbn [length] in Hi; lia]].
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA app].
        split; [apply arg_i20; [exact WBR| reflexivity]|].
        split; [apply arg_i20; [lia| reflexivity]|].
        split; [split; [clear - INL; zl; lia| rewrite unsigned_lit by (clear - INL; zl; lia); reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [apply arg_i20; [exact RCR| reflexivity]|].
        split; [split; [clear - INL ZCR; zl; lia| rewrite unsigned_lit by (clear - INL ZCR; zl; lia); reflexivity]| exact I].
      - unfold line1, ipush_lineA, nl. apply A_ipushL.zline_inf_push; zl; lia.
      - vm_compute. reflexivity.
      - exact (ipush_line_lenA _ _ _ _ _ _).
      - exact (ipush_line_bytesA _ _ _ _ _ _).
      - exact OB4.
      - exact FC. }
    cbv beta. intros [u5 d5] sN1 RNG5 ms5 (FPLE5 & PO5).
    destruct PO5 as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FR5 & fc5 & m6 & ->
                     & FC5 & ED5 & MO6 & PR56 & MU56 & WM56 & KP56).
    cbn [snd] in ED5. subst d5. cbn [fst snd].
    pose proof MO6 as (_ & _ & _ & _ & SCR6 & HP6 & _).
    fold (LBa F LA2 LBL) in HP6.
    assert (FP5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG5) by (fpAk FPLE5; exact FP2).
    pose proof FP5 as (FSTK5 & _ & FIMG5 & _).
    (* ---- the scratch: sc_out = DO, its block, its cell (scratch_okA at m6) ---- *)
    pose proof SCR6 as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3s & B4s & k1 & k2 & k3 & ELA' & _ & COUT6
                        & _).
    assert (EB2 : B2 = DO - 16).
    { rewrite ELA in ELA'. apply (f_equal (@rev ablk3)) in ELA'. rewrite !rev_app_distr in ELA'. cbn [rev app] in ELA'.
      injection ELA'. intros. lia. }
    subst B2. replace (DO - 16 + 16) with DO in COUT6 by lia.
    assert (HoL : In (p2, DO - 16, 16400) (ac_lb F ++ LA2 ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right.
      right; right; left; reflexivity. }
    pose proof (blkA_range AI _ _ _ F LA2 LBL m6 _ HP6 HoL) as (BKo & _ & BTo).
    unfold ab3_addr, ab3_size in BKo, BTo. cbn [fst snd] in BKo, BTo.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKo.
    hide20 BKo.
    assert (DOR : AddrA.img_hi + 16 <= DO /\ DO + 16384 <= ATOP) by (unfold HIDE20 in BKo; clear - BKo BTo; lia).
    (* ---- the produced bytes at m6: at m5 (BY5), kept by the note ---- *)
    assert (BY6 : bytes_at psegs m6 DO (to_bytes out)).
    { eapply (note_heapk20o F LA2 LBL RNG _ m5 m6 sp (p2, DO - 16, 16400)); [exact AOK2| | exact HP5| exact HoL
             | exact MU56| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; rewrite LOUT; zl; lia| exact BY5].
      subst sp. lia. }
    (* the payload's footprint and shadow at m6 (the heap's block facts) *)
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m6 p2 (DO - 16) 16400 DO 16384 HP6 (In_LBa_l _ _ _ _ HoL)
                ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RDO & WDO).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WDO.
    assert (SHD : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x = x / 8 + SHB)
      by (intros x; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; rewrite Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; lia).
    rewrite !SHD in WDO.
    assert (OL0 : 0 <= zlength out) by (clear; zl; lia).
    (* ---- the frame at m6 (the note kept every byte at or above sp) ---- *)
    assert (FRM6f : rw_cells psegs m6 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv))
      by exact (keep_cells20o m5 m6 sp sp _ SP0 (Z.le_refl _) KP56 FRM5).
    (* ==== a20A_s5: back from the note: dsl_report(V, "inf_push", rc, sc_out, produced) (the opened report site) ==== *)
    replace (cap - (cap - zlength out)) with (zlength out) by lia.
    apply A_hsiteA.implMDA_bindD_cps.
    apply A_zallocA.implMDA_prefix.
    eapply (A_tr_20A.a20A_s5 FR5 fc5 sp (V_A F) (ac_fr F) _ RNG5 m6 DO (wz (zr_rc zr)) (wz (zlength out)));
      [ clear - DOR AH; lia | clear - SPR; lia | clear - SPR; lia
      | exact (proj1 (proj2 (proj2 (aframe_slots20 _ _ _ _ _ _ _ _ _ _ FRM6f))))
      | exact COUT6
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK5| |]; subst sp; unfold ARM_STACK_A in *;
          clear - ALS TOP; lia
      | exact FIMG5 | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    assert (OB6 : d_out_bytes (A_nsiteS.vnote_dA true line1 d4) + 239 < 2^63).
    { assert (E : d_out_bytes (A_nsiteS.vnote_dA true line1 d4) = d_out_bytes d4 + zlength line1).
      { unfold A_nsiteS.vnote_dA. destruct (d_terse d4); [reflexivity|]. destruct (262144 <? _); reflexivity. }
      rewrite E. pose proof (ipush_line_lenA wb (ASegKitA.inf_flushA fl) (zlength inb) cap (zr_rc zr)
                               (zlength inb - zr_consumed zr)) as LL.
      fold line1 in LL.
      pose proof (mfa_out_bytes _ _ _ MFT) as X. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (RSITE F RNG5 (A_nsiteS.vnote_dA true line1 d4) sN1 m6 _ LA2 LBL errv (DslBytes.s "inf_push"%string) out
                A_tr_20A.A_FMT104 DO (zr_rc zr) sp (wz (zr_rc zr))).
      - exact AOK2.
      - exact FP5.
      - exact MO6.
      - exact SMF0.
      - exact SMF3.
      - subst sp. clear - ALS. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - subst sp. lia.
      - subst sp. clear - A32. Z.div_mod_to_equations. lia.
      - vm_compute. reflexivity.
      - unfold zlength. cbn. lia.
      - exact RCR.
      - rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
        rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
      - exact OUTB.
      - exact BY6.
      - intros NZ. exact (proj1 (A_ksiteA.blk_factsK AI _ _ _ _ m6 p2 (DO - 16) 16400 DO (zlength out) HP6
                                   (In_LBa_l _ _ _ _ HoL) ltac:(lia) ltac:(lia) NZ)).
      - lia.
      - lia.
      - left. lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RDO| lia| lia].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WDO| |].
        + rewrite shadow_of_div. clear - DOR. unfold SHB. Z.div_mod_to_equations. lia.
        + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - DOR OL0 ZOR CAPR. unfold SHB. Z.div_mod_to_equations. lia.
      - exact OB6.
      - exact FC5. }
    cbv beta. intros [u6 d6] sN2 RNG6 ms6 (FPLE6 & PO6).
    destruct PO6 as (o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & o8 & o9 & o10 & o11 & o12 & o13 & o14 & FR6 & fc6 & m7 & ->
                     & FC6 & ED6 & MO7 & PR67 & MU67 & WM67 & KP67).
    cbn [snd] in ED6. subst d6. cbn [fst snd].
    pose proof MO7 as (_ & _ & _ & _ & _ & HP7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _).
    fold (LBa F LA2 LBL) in HP7.
    fptr_as FPLE5 FPLE6 FPLE5_6.
    pose proof (ltac:(fpAk FPLE5_6; exact FP2) : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG6) as FP6.
    pose proof FP6 as (FSTK6 & _ & FIMG6 & _).
    (* ---- the stream's z_stream cells: at m, kept to m7 (r2: the two frame stores, then two notes) ---- *)
    assert (KEEP3 : forall A cs, Asb <= A -> A + Z.of_nat (cells_size cs) <= Asb + ksb ->
                    rw_cells psegs m A cs -> rw_cells psegs m7 A cs).
    { intros A cs H1 H2 RC.
      assert (RC5 : rw_cells psegs m5 A cs).
      { apply (ShadowKitA.rw_cells_munch psegs W45 m m5 A cs RC MU45). intros x [Hx1 Hx2]. apply OUT45;
          subst sp; unfold ARM_STACK_A in *; clear - Hx1 Hx2 H1 H2 BTs ALO ALS AL; lia. }
      assert (RC6 : rw_cells psegs m6 A cs).
      { eapply (heap_cells_keep20o F LA2 LBL RNG _ m5 m6 sp (psb, Asb, ksb));
          [exact AOK2| | exact HP5| exact HsL| exact MU56| unfold ab3_addr; cbn; clear - H1; lia
          | unfold ab3_addr, ab3_size; cbn; clear - H2; lia| exact RC5].
        subst sp. clear; lia. }
      eapply (heap_cells_keep20o F LA2 LBL RNG5 _ m6 m7 sp (psb, Asb, ksb));
        [exact AOK2| | exact HP6| exact HsL| exact MU67| unfold ab3_addr; cbn; clear - H1; lia
        | unfold ab3_addr, ab3_size; cbn; clear - H2; lia| exact RC6].
      subst sp. clear; lia. }
    set (z := zr_strm zr) in *.
    pose proof SRI as (st0 & _ & S0 & W0 & h0 & ZSm & _).
    destruct ZSm as (_ & _ & _ & _ & ZcTI & ZcTO & ZcDT & ZcAD & ZcMS & _ & ZcRI & ZcRO & ZcRA & ZcRD & _).
    assert (TI7 : rw_cells psegs m7 (pv + AddrA.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))])
      by (apply KEEP3; [clear - PVB1; lia| cbn; clear - PVB2; lia| exact ZcTI]).
    assert (TO7 : rw_cells psegs m7 (pv + AddrA.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))])
      by (apply KEEP3; [clear - PVB1; lia| cbn; clear - PVB2; lia| exact ZcTO]).
    assert (DT7 : rw_cells psegs m7 (pv + AddrA.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))])
      by (apply KEEP3; [clear - PVB1; lia| cbn; clear - PVB2; lia| exact ZcDT]).
    assert (AD7 : rw_cells psegs m7 (pv + AddrA.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))])
      by (apply KEEP3; [clear - PVB1; lia| cbn; clear - PVB2; lia| exact ZcAD]).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m7 psb Asb ksb pv 112 HP7 (In_LBa_l _ _ _ _ HsL) PVB1 PVB2
                ltac:(clear; lia)) as (SZP7 & _ & RPV7 & WPV7).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DKitDA.shz_shz0D psegs m7 pv 112
                  ltac:(clear - PV8; Z.div_mod_to_equations; lia) PV0 ltac:(clear; lia) SZP7) as SZ0P7.
    assert (SHP7 : forall k, 0 <= k < 14 -> u8ro psegs m7 (Z.shiftr (pv + 8 * k) 3 + SHB) [Z_to_bv 8 0])
      by (intros k Hk; exact (A20_kitPA.shz0_gran20 m7 pv 112 k SZ0P7 PV8 PV0 PV60 ltac:(clear - Hk; lia)
                                ltac:(clear - Hk; lia))).
    assert (RSH7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG6 (Z.shiftr pv 3 + SHB) 14).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPV7.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPV7| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV8 BKs0 Epv; Z.div_mod_to_equations; lia. }
    (* ---- the frame at m7 (the report kept every byte at or above sp) ---- *)
    assert (FRM7f : rw_cells psegs m7 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv))
      by exact (keep_cells20o m6 m7 sp sp _ SP0 (Z.le_refl _) KP67 FRM6f).
    (* ==== a20A_s6: note_counters inlined: total_in, total_out, adler, data_type ; s5 back ; dsl_note ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    apply A_zallocA.implMDA_prefix.
    eapply (A_tr_20A.a20A_s6 FR6 fc6 sp (V_A F) (ac_fr F) _ RNG6 m7 pv (zs_data_type z) (wz (Z.of_N 20%N))
              (Z_to_bv 64 (zs_total_in z)) (Z_to_bv 64 (zs_total_out z)) (Z_to_bv 64 (zs_adler z))).
    { exact ZB. }
    { clear - SPR. lia. }
    { clear - SPR. lia. }
    { exact ZcRD. }
    { exact (proj1 (proj2 (aframe_slots20 _ _ _ _ _ _ _ _ _ _ FRM7f))). }
    { exact (proj1 TI7). }
    { exact (proj1 TO7). }
    { exact (proj1 DT7). }
    { exact (proj1 AD7). }
    { exact (SHP7 2 ltac:(lia)). }
    { exact (SHP7 5 ltac:(lia)). }
    { exact (SHP7 12 ltac:(lia)). }
    { exact (SHP7 11 ltac:(lia)). }
    { exact RPV7. }
    { exact RSH7. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK6| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    set (rline := report_line (DslBytes.s "inf_push"%string) (zr_rc zr) out) in *.
    assert (EOB : forall l (d : DS), d_out_bytes (A_nsiteS.vnote_dA true l d) = d_out_bytes d + zlength l).
    { intros l d. unfold A_nsiteS.vnote_dA. destruct (d_terse d); [reflexivity|]. destruct (262144 <? _); reflexivity. }
    assert (LL1 : 1 <= zlength line1 <= 239) by exact (ipush_line_lenA _ _ _ _ _ _).
    assert (LLR : 1 <= @zlength Z rline <= 239)
      by exact (ATopKitA.report_line_lenA (DslBytes.s "inf_push"%string) (zr_rc zr) out ltac:(cbn; lia)).
    pose proof (mfa_out_bytes _ _ _ MFT) as OBX.
    assert (OB7 : d_out_bytes (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) + 239 < 2^63).
    { rewrite !EOB. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG6 (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) sN2 m7 _ LA2 LBL errv
                ZF_tin (cnt_lineA z) [PA_lu (zs_total_in z); PA_lu (zs_total_out z); PA_lu (zs_adler z);
                                       PA_i (zs_data_type z)]
                A_tr_20A.A_FMT113 sp []).
      - exact AOK2.
      - exact FP6.
      - exact MO7.
      - exact SMF0.
      - exact SMF3.
      - subst sp. clear - ALS. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - zl. cbn [length Z.of_nat]. subst sp. lia.
      - subst sp. clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [lia| split; [cbn [length Z.of_nat]; lia| intros i Hi; cbn [length] in Hi; lia]].
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA app].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [apply arg_i20; [exact ZcRD| reflexivity]| exact I].
      - unfold cnt_lineA, nl. apply A_notecntL.zline_tin; lia.
      - vm_compute. reflexivity.
      - exact (cnt_lineA_len z).
      - exact (cnt_lineA_bytes z).
      - exact OB7.
      - exact FC6. }
    cbv beta. intros [u7 d7] sN3 RNG7 ms7 (FPLE7 & PO7).
    destruct PO7 as (q0 & q1' & q2' & q3' & q4' & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & FR7 & fc7 & m8 & ->
                     & FC7 & ED7 & MO8 & PR78 & MU78 & WM78 & KP78).
    cbn [snd] in ED7. subst d7. cbn [fst snd].
    pose proof MO8 as (_ & _ & _ & _ & _ & HP8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _ & _ & _ & _ & _ & _ & GLOB8
                       & _).
    fold (LBa F LA2 LBL) in HP8.
    fptr_as FPLE5_6 FPLE7 FPLE5_7.
    pose proof (ltac:(fpAk FPLE5_7; exact FP2) : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG7) as FP7.
    pose proof FP7 as (FSTK7 & _ & FIMG7 & _).
    (* ---- s->msg's cell at m8 (kept from m), its shadow byte and footprint (the heap's block facts at m8) ---- *)
    destruct ZcMS as (ma & ZMg & ZcMSc).
    assert (MC8 : rw_cells psegs m8 (pv + 48) [C8 (wz ma)]).
    { eapply (heap_cells_keep20o F LA2 LBL RNG6 _ m7 m8 sp (psb, Asb, ksb));
        [exact AOK2| | exact HP7| exact HsL| exact MU78| unfold ab3_addr; cbn; clear - PVB1; lia
        | unfold ab3_addr, ab3_size; cbn; clear - PVB2; lia
        | apply KEEP3; [clear - PVB1; lia| cbn; clear - PVB2; lia| exact ZcMSc]].
      subst sp. clear; lia. }
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m8 psb Asb ksb pv 112 HP8 (In_LBa_l _ _ _ _ HsL) PVB1 PVB2
                ltac:(clear; lia)) as (SZP8 & _ & RPV8 & WPV8).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DKitDA.shz_shz0D psegs m8 pv 112
                  ltac:(clear - PV8; Z.div_mod_to_equations; lia) PV0 ltac:(clear; lia) SZP8) as SZ0P8.
    assert (MSH8 : u8ro psegs m8 (shadow_of (pv + 48)) [Z_to_bv 8 0])
      by exact (A20_kitPA.shz0_gran20 m8 pv 112 6 SZ0P8 PV8 PV0 PV60 ltac:(clear; lia) ltac:(clear; lia)).
    assert (RMS8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG7 (shadow_of (pv + 48)) 1).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPV8.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPV8| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV8 BKs0 Epv;
          Z.div_mod_to_equations; lia. }
    assert (MSGN : zs_msg z = MSG_NULL -> ma = 0).
    { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.zmsg_infA in ZMg. rewrite E in ZMg.
      destruct ZMg as [[_ ->]|[R _]]; [reflexivity| unfold MSG_NULL in R; lia]. }
    assert (MSGT : zs_msg z <> MSG_NULL -> 0 < ma /\ A_notemsgS.msg_strA m8 ma (ZApiMisc.zmsg (zs_msg z))).
    { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.zmsg_infA in ZMg.
      destruct ZMg as [[X _]|[R IN]]; [contradiction|].
      destruct (MSGB_A m8 _ ma MI8 R IN) as (P0 & KM).
      destruct (MSGS m8 MI8 GLOB8 _ ma R IN) as (SZ & AW).
      split; [exact P0| exact (KM SZ AW)]. }
    set (cline := cnt_lineA z) in *.
    assert (LLC : 1 <= zlength cline <= 239) by exact (cnt_lineA_len z).
    assert (OB8 : d_out_bytes (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))
                  + 239 < 2^63).
    { rewrite !EOB. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    exact (p20o_msgA F RNG0 RNG m00 m0 d00 d0 d4 LA2 LBL ps K KT s m c errv slot hn ist ist' zr pv inb b0 b1 bb DI DO
      LA0 p1 p2 p3 p4 A3 A4 T XS sn stw h2 fsv s0 y1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc junk AOK ESP FP
      FPLE FSV AX PR00 AFK0 MFT KT0 ROOM PROG0 RSV SLT NTH PWSL HNR ELA RCR CUR OUT ZCR ZOR OUTB INL B0R B1R BBR FC
      AOK2 MO FSZ SPL4 PR0m DI0 PWS FP2 HP HA LX MI A32 ALO ALS AAB AB47 FR32 INBF TOP FKR FKA VFK SMF3 UZ2 UZ1 RV VIM
      VAB SMF0 SMF32 ATR FSTK2 FIMG2 SLOTS LEN4 SLT' NTHi PWSi HPV psb Asb ksb Hsblk Epv Hssz SRI HsL ABR K0s BTs A16s
      BKs0 ZB PV8 PVB1 PVB2 PV0 PV60 SZP AWP RPV WPV SZ0P SHP RSH C176 C248 C568 CNI CAI CNO CAO SPR SP0 ES CAPR FLR
      FLW m5 MU45 WM45 MI5 N152 N168 OUT45 FLO5 FHI5 FRM5 LA24 AX5 MO5 PR05 HP5 BYm LOUT HoLm BTom BY5 WBR RM1 RM2 RM3
      OB4 u5 sN1 RNG5 FPLE5 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 FR5 fc5 m6 FC5 MO6 PR56 MU56 WM56 KP56
      SCR6 HP6 FP5 FSTK5 FIMG5 LA0' q1 q2 q3 q4 B1 B3s B4s k1 k2 k3 COUT6 ELA' HoL BTo DOR BY6 RDO WDO SHD OL0 FRM6f
      OB6 u6 sN2 RNG6 FPLE6 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 FR6 fc6 m7 FC6 MO7 PR67 MU67 WM67 KP67
      HP7 MI7 FPLE5_6 FP6 FSTK6 FIMG6 KEEP3 st0 S0 W0 h0 ZcTI ZcTO ZcDT ZcAD ma ZMg ZcMSc ZcRI ZcRO ZcRA ZcRD TI7 TO7
      DT7 AD7 SZP7 RPV7 WPV7 SZ0P7 SHP7 RSH7 FRM7f EOB LL1 LLR OBX OB7 u7 sN3 RNG7 FPLE7 q0 q1' q2' q3' q4' q5 q6 q7
      q8 q9 q10 q11 q12 q13 q14 FR7 fc7 m8 FC7 MO8 PR78 MU78 WM78 KP78 HP8 MI8 GLOB8 FPLE5_7 FP7 FSTK7 FIMG7 MC8 SZP8
      RPV8 WPV8 SZ0P8 MSH8 RMS8 MSGN MSGT LLC OB8).
  Qed.
End P20oT.
