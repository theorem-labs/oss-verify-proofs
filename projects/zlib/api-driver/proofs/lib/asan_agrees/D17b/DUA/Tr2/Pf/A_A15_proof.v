(*           (r2,           ): ROW A_A15 PROOF (asan_agrees). Theorem A_A15_proof : D17b.DUA.Tr2.Seg.A_A15.A_A15_stmt,
   from A_A15_body by ArmBudAS.arm_stmtAxTSB_of0 (BK15, BKK15:    ) over ArmStmtAS.arm_stmtAxTS_of and the two lifts
   reset15_Ax / reset15_AxT of the core reset15_A : arm_stmtA .. 15 at the LibRepA instance (RA-1 ed.2).
   SOURCE:           's relabel e12                                       (the 11-15         top of arm 15,       's r1),
   carried to r2's arm 15 by hand:
   - THE MODEL is ZArmsGen.op_inf_reset_r2: which = the first byte's low bit (11-15: the byte mod 3, three modes). r2 has
     no inflateResetKeep: 11-15's IRK, REFILE_S and pure_refileR are gone. which 0 = inflateReset (a hook call); which 1 =
     two more bytes (the window bits: ZArmsGen.iwb_of = ASegKitA.iwb5S), inflateReset2 (a hook call), and on Z_OK the
     slot's n := nwb + 64.
   - THE MACHINE is r2's target_run arm 15 (my walk D17b/DUA/Tr2/Pf/A_A15_head, target_run+0xfd0 .. the accounting tail
     at target_run+0x5660). No frame word 496 is written (11-15's st496 step is gone: the memory after the first read
     stays). The scan's row base V + 208 is the frame word 24 (offset 192, [aframe_w192_15]). s6 = SHB comes back from
     the frame word 456 (A38_kitA.aframe_slots38A). When the first read finds no byte (pc >= fe), the code goes to
     target_run+0x208c (a15A_s2n) and the model reads 0: which 0.
   - The which 0 and which 1 paths are the Section lemmas reset0_path15 / reset1_path15 (cuts at Show dumps by
                 's                        , every context name a premise;     ). reset0_path15 serves the byte branch
     and the no-byte branch: its free registers (a1 .. a4, s3) are variables.
   THE PATH: a15A_s0 (the out slot := 0: [st568_close15]) ; want_inf (WSITE, hn = the out slot's address) ; a15A_s1 (the
   first inlined read). A byte: A38_kitA.rd8_closeA, then a15A_s2: no stream -> the clamp with DSL_SKIP | which 0 ->
   reset0_path15 | which 1 -> reset1_path15. No byte: rd8_closeA over the unchanged memory, then a15A_s2n: no stream ->
   DSL_SKIP | reset0_path15. Each path: the hook call (IR / IR2), the re-file (REFILE_F), [a15A_r0 | a15A_r2 (rc != 0:
   the note with the old wb | rc = 0: a15A_scan, a15A_hit, [vat_hn15] / [vat_hset15], the invariant at the slot's new n
   by LibRepAP.LU_SAME_A_ok and A_hputLA.minv_closeG, the note with the new wb)], the note (NOTE), a15A_end, the clamp
   (A_tr_closeA.arm_clampQ_introA, A38_kitA.endR38).
   THE FRAME-TOP CONJUNCT of actx_okA (the weak form `ac_sp F - 32 <= al_top (ac_L F)`) is read at ONE line (marked) and
   named TOPw there; every later `.. <= al_top ..` fact is marked and uses TOPw only.
   HELPERS: from the kits where a kit has them (ATopKitA, A38_kitA, A4_ubA, AFrameWA); the rest stand in this text, each
   marked "CANDIDATE FOR A KIT": the context-free ones in Section Help15, the ones that need the top's hypotheses at the
   head of Section Reset15A (aframe_out15, aframe_w192_15, vat_hn15, vat_hset15, st568_close15).
   SECTION HYPOTHESES (other texts' statements or image facts, taken as the built tops take them): Z15 (the arm family's
   equation, op_inf_reset_r2), GS_ACI, ACI_FILE, ACI_BUF (the image ranges the closes read), WSITE
   (A_wisiteS.want_inf_siteA_stmt), NOTE (A_nsiteS.note_siteA_stmt), HCI (A_hookStmt.hook_ciA), IR, IR2 (A_irwStmt),
   REFILE_F (A_refileIS.refile_infFA_stmt); Section Reset15Ax adds BK15 / BKK15 (   ). The representation's laws are
   theorems here (A8_tailA.lr_frame_full / lr_vm_full; LibRepFullA.rep_lawsA_full).
   11-15 HISTORY (      's r1 against r0): the Section of the top declares no exit_kitA, so reset15_A ends at
   `arm_stmtA .. LIB hp AI glob_shzA 15`; the lifts stand in their own Section Reset15Ax. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateSync InflateCarReq InflateCarrier14.   (* zlib 1.4 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zleafA.   (* the hook calls' leaves *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsInf1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsInf2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtKeepU ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_armexitA A_zallocA A_sitesA ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA PenvKeepA A_nsiteS A_copyTA ArmKitM1A ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wisiteS A_ksiteS A_ksiteA LibRepAP A_refileIS A_hputLA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA A_inlrdPA A_tr_tailA A_tr_closeA AFrameWA ASpKitS ASpPres AFpZoneA ATopKitA ASegKitA A4_ubA A38_kitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A15_head.   (*            the r2 walk (11-15: A15_segA) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_irwStmt A_irStmt A_irkStmt ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS.   (* the lifts to the row's form *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A15.   (* the row's statement, edition 2 (RA-1) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rw_app := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Ltac zlenS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F'
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).

(* ================= THE CONTEXT-FREE HELPERS (the patched top's, by its mover's twin in tm9:                       
   cfd24b9b; names kept). EACH IS A CANDIDATE FOR A KIT. The patched top's choice_zR / udigits_aux_lengthR /
   udecZ_lengthR / sdecZ_lengthR are NOT here: ATopKitA has them (choice_zA, udigits_aux_lengthIA, udecZ_lengthIA,
   sdecZ_lengthIA) and they are cited from it. ================= *)
Section Help15.
(* CANDIDATE FOR A KIT (the twin's l.76-96) *)
(** inflateReset / inflateResetKeep keep the stream's block ids (U_reset.ireset_blks, at LibRepA.inf_blksA) *)
Lemma ireset_blksR : forall (keep : bool) st z st' z' rc,
  (if keep then InflateApi2.inflateResetKeep_m st z else InflateApi2.inflateReset_m st z) = (st', z', rc) ->
  inf_blksA st' = inf_blksA st.
Proof.
  intros keep st z st' z' rc E. unfold InflateApi2.inflateResetKeep_m, InflateApi2.inflateReset_m in E.
  destruct (Inflate.inflateStateCheck st) eqn:Hc.
  - assert (E' : st' = st).
    { destruct keep; [unfold Inflate.inflateResetKeep in E| unfold Inflate.inflateReset in E]; rewrite Hc in E;
        cbv beta iota in E; congruence. }
    subst st'. reflexivity.
  - destruct keep.
    + destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsInf2.iresetkeep_shape st z Hc) as (s2 & z2 & E2 & K & _).
      rewrite E2 in E. injection E as <- _ _.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsInf1.ikp in K. injection K as K1 K2 _ _.
      unfold inf_blksA. rewrite K1, K2. reflexivity.
    + destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsInf2.ireset_shape st z Hc) as (s2 & z2 & E2 & K & _).
      rewrite E2 in E. injection E as <- _ _.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsInf1.ikp in K. injection K as K1 K2 _ _.
      unfold inf_blksA. rewrite K1, K2. reflexivity.
Qed.

(* CANDIDATE FOR A KIT x2 (the twin's l.113-130; the two length lemmas they lean on are cited from ATopKitA): the
   note's line, dsl.c's "inf_reset which=%u wb=%d rc=%d\n" *)
Lemma reset_line_lenR : forall (w : N) b r,
  1 <= zlength (DslBytes.s "inf_reset which="%string ++ udecN w ++ DslBytes.s " wb="%string ++ sdecZ b
                ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl) <= 239.
Proof.
  intros w b r. unfold zlength, DslZlib.nl, udecN. cbv delta [DslBytes.byte].
  pose proof (ATopKitA.udecZ_lengthIA (Z.of_N w)) as L1. pose proof (ATopKitA.sdecZ_lengthIA b) as L2.
  pose proof (ATopKitA.sdecZ_lengthIA r) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ (Z.of_N w)). generalize dependent (sdecZ b). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma reset_line_bytesR : forall (w : N) b r,
  Forall (fun ch => 0 <= ch < 256) (DslBytes.s "inf_reset which="%string ++ udecN w ++ DslBytes.s " wb="%string ++ sdecZ b
                                    ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl).
Proof.
  intros w b r. unfold DslZlib.nl, udecN.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(* CANDIDATE FOR A KIT (the twin's l.132-139) *)
(** inflateReset2 frees only the stream's own window (A_irwStmt.ir2_frA) *)
Lemma ir2_fr_inclR : forall st st', incl (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.ir2_frA st st') (inf_blksA st).
Proof.
  intros st st' x. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.ir2_frA.
  destruct (is_window_blk st) as [bw|] eqn:E; destruct (is_window_blk st'); intros H; try destruct H as [<-|[]];
    try destruct H.
  unfold inf_blksA. rewrite E. cbn. right; left; reflexivity.
Qed.

(* CANDIDATE FOR A KIT (the twin's l.141-152; the scan's model is ASegKitA.r2_scanA here, the patched
   A_tr_RS5A.r2_scanA there) *)
(** the inlined dsl_hset's scan: it cannot miss a slot holding kind 4 and the word d *)
Lemma r2_scan_noneR : forall hs d i c j n, ASegKitA.r2_scanA hs d i c = None -> (i <= j < i + c)%nat ->
  nth_error hs j = Some (4, d, n) -> False.
Proof.
  intros hs d i c. revert i. induction c as [|c IH]; intros i j n H R E; [lia|].
  cbn [ASegKitA.r2_scanA] in H.
  destruct (nth_error hs i) as [[[k p] n0]|] eqn:Ei.
  - destruct (Nat.eq_dec j i) as [->|NE].
    + rewrite E in Ei. injection Ei as <- <- _. rewrite !Z.eqb_refl in H. cbn in H. discriminate.
    + destruct ((k =? 4) && (p =? d)) eqn:Ek; [discriminate|]. exact (IH (S i) j n H ltac:(lia) E).
  - apply nth_error_None in Ei. assert (j < length hs)%nat by (apply nth_error_Some; congruence). lia.
Qed.

(* CANDIDATE FOR A KIT (the twin's l.163-176) *)
(** the table invariant's inflate-slot facts, for a slot whose object stays and whose n changes (       's
    A_refileIA.zt_slot_ok_refileIA, restated) *)
Lemma zt_slot_ok_reR : forall (d : DS) e z st z' st' hn, ZtInvU.ztinv d -> In e (d_h d) ->
  h_p e = Some (ZO_inf z st) -> (LibRepA.CARS st -> LibRepA.CARS st') ->
  (is_head st' = 0 \/ is_head st' = is_head st) ->
  zt_slot_okA (d_t d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn |}.
Proof.
  intros d e z st z' st' hn H Hin Hp HC HH.
  pose proof H as (_ & _ & _ & _ & _ & IF & _ & (_ & RI) & IC & _).
  unfold zt_slot_okA. cbn [h_p]. split; [| exact (HC (IC e z st Hin Hp))].
  destruct HH as [H0|E]; [left; exact H0|]. rewrite E.
  destruct (Z.eq_dec (is_head st) 0) as [H0|H0]; [left; exact H0| right].
  destruct (RI e z st Hin Hp) as [X|X]; [contradiction|]. split; [exact X| exact (IF e z st Hin Hp H0)].
Qed.

(* CANDIDATE FOR A KIT x2 (the twin's l.178-183) *)
(** the meter's room and a block-table step, out of the arm's large context (its lias there cost seconds each) *)
Lemma mf_obR : forall k (d d' : DS), mf k d d' -> 0 <= k <= 32 -> d_out_bytes d + ARM_OUT_MAX < 2^62 ->
  d_out_bytes d' + 239 < 2^63.
Proof. intros k d d' M K R. pose proof (mf_out_bytes _ _ _ M). unfold ARM_OUT_MAX, ARM_NOTES_MAX in R. lia. Qed.
Lemma mf_blocksR : forall (d : DS) bl, d_pc d <= d_fe d -> mf 0 d (sd_blocks d bl).
Proof. intros d bl H. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(* CANDIDATE FOR A KIT x3 (the twin's l.185-208) *)
(** a pure call's write set (A_irwStmt.strm_ivlsIA ++ the free stack), address by address *)
Lemma outside_appR : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[l h] W1 IH]; cbn [app outside]; intros W2 x H1 H2; [exact H2|].
  destruct H1 as [A B]. split; [exact A| apply IH; assumption].
Qed.
Lemma outside_blk_ivlsR : forall (L : N -> option ablk3) ids x, ~ fp_blksA L ids x ->
  outside (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA L ids) x.
Proof.
  intros L ids x. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA.
  induction ids as [|b ids IH]; intros NF; cbn [flat_map]; [exact I|].
  apply outside_appR.
  - destruct (L b) as [blk|] eqn:EB; cbn [outside]; [| exact I]. split; [| exact I].
    intros R. apply NF. exists b, blk. split; [left; reflexivity|]. split; [exact EB| exact R].
  - apply IH. intros (b' & blk' & Hb' & EB' & R'). apply NF. exists b', blk'. split; [right; exact Hb'|]. split; assumption.
Qed.
Lemma Forall_blk_ivlsR : forall (P : Z * Z -> Prop) (L : N -> option ablk3) ids,
  (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA L ids).
Proof.
  intros P L ids H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA.
  apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv. destruct Hiv as (b & Hb & Hiv).
  destruct (L b) as [blk|] eqn:EB; [destruct Hiv as [<-|[]]; exact (H b blk Hb EB)| destruct Hiv].
Qed.
End Help15.

Section Reset15A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  (* the concrete representation's frame / VM laws (proved for LibRepFullA:       's A_libfullA), as A4A takes them *)
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.
  (* the representations' own laws at the concrete representation: a theorem (the patched top takes them as its
     hypothesis REPL) *)
  #[local] Abbreviation REPL := LibRepFullA.rep_lawsA_full.
  (** r2: the arm family has op_inf_reset_r2 at index 15 (dsl.c l.1229-1247: which = byte & 1; no ResetKeep) *)
  Hypothesis Z15 : zstepD 15%N = ZArmsGen.op_inf_reset_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the closes read *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites, at the Orig twins of their statements: want_inf, the note *)
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  (** the two library calls (A_irwStmt, r2): inflateReset and inflateReset2 (zlib 1.4: hook calls); r2's arm 15 has
      no inflateResetKeep *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis IR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.inflateReset_stmtA AI RESV.
  Hypothesis IR2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.inflateReset2_stmtA AI RESV.
  (** the slot re-filed after an in-place hook call (A_refileIS (F)); r2 has no pure call here, so no (S) *)
  Hypothesis REFILE_F : A_refileIS.refile_infFA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.

  (* CANDIDATE FOR A KIT (mine; AFrameWA / A38_kitA name no lemma for the out slot): the out slot's word, read off the
     frame *)
  Lemma aframe_out15 : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 568) [C8 hv].
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
    pose proof (proj2 (proj1 (rw_app psegs m (ac_s1 F) (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv)) H))
      as H1.
    assert (E : Z.of_nat (cells_size (aflo_cells (ac_fr F) T X)) = 568) by reflexivity.
    rewrite E in H1.
    exact (proj1 (proj1 (rw_app psegs m (ac_s1 F + 568) [C8 hv] (afhi_cells sn st h2 fsv)) H1)).
  Qed.

  (* r2 (         ): the frame word 192 holds the address of V's first handle row's n cell (r2 ArmStmtA.aflo_cells,
     word 24: FB + A_V_OFF + 208; 11-15: the word 176, index 22); the inlined dsl_hset's scan reads it *)
  Lemma aframe_w192_15 : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 192) [C8 (wz (V_A F + 208))].
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
    pose proof (proj1 (proj1 (rw_app psegs m (ac_s1 F) (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv)) H))
      as H0.
    exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 24 H0)).
  Qed.

  (* CANDIDATE FOR A KIT x2 (mine;       's A4_segA.a4A_found does both inside its segment lemma;       's a15A_found
     hands the raw cell): one handle row's n cell read off V's record, and V's record with that cell rewritten *)
  Lemma vat_hn15 : forall (m : mem) (vA : Z) (v : vmc) (j : nat) (k p n0 : Z),
    VAT psegs m vA v -> length (mv_h v) = NHANDLES -> nth_error (mv_h v) j = Some (k, p, n0) ->
    rw_cells psegs m (vA + 208 + 24 * Z.of_nat j) [C8 (wz n0)].
  Proof.
    intros m vA v j k p n0 V HL NTH.
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V. destruct V as (_ & VH & _).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (k, p, n0) post)) in VH. destruct VH as (_ & VE & _).
    rewrite LPRE in VE. unfold hcell in VE.
    pose proof (A_tr_closeA.rw_cells_skipA m _ _ 3 VE) as X0.
    change (Z.of_nat (cells_size (firstn 3 [C4 (wz k); C4 (wz 0); C8 (wz p); C8 (wz n0)]))) with 16 in X0.
    cbn [skipn] in X0.
    replace (vA + 192 + 24 * Z.of_nat j + 16) with (vA + 208 + 24 * Z.of_nat j) in X0 by lia. exact X0.
  Qed.

  Lemma vat_hset15 : forall (m m' : mem) (vA : Z) (v : vmc) (j : nat) (k p n0 nv : Z),
    VAT psegs m vA v -> length (mv_h v) = NHANDLES -> nth_error (mv_h v) j = Some (k, p, n0) ->
    munch [(vA + 208 + 24 * Z.of_nat j, vA + 208 + 24 * Z.of_nat j + 8)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (vA + 208 + 24 * Z.of_nat j) [C8 (wz nv)] ->
    VAT psegs m' vA (set_h v (set_nth j (mv_h v) (k, p, nv))).
  Proof.
    intros m m' vA v j k p n0 nv V HL NTH MU WM CN.
    assert (JL : (j < 16)%nat) by (unfold NHANDLES in HL; rewrite <- HL; apply nth_error_Some; congruence).
    apply (proj1 (VAT_hsplit psegs m vA v HL)) in V. destruct V as (VLO' & VH & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). subst j. rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs m (vA + 192) pre (k, p, n0) post)) in VH. destruct VH as (VH1 & VE & VH2).
    unfold hcell in VE.
    assert (HL1 : Z.of_nat (cells_size (hcells pre)) = 24 * Z.of_nat (length pre))
      by (rewrite hcells_size, Nat2Z.inj_mul; reflexivity).
    assert (HL2 : Z.of_nat (cells_size (hcells post)) = 24 * (15 - Z.of_nat (length pre))).
    { rewrite hcells_size, Nat2Z.inj_mul. change (Z.of_nat 24) with 24. f_equal.
      rewrite EHS, length_app in HL. cbn [length] in HL. unfold NHANDLES in HL. lia. }
    assert (HL' : length (mv_h (set_h v (set_nth (length pre) (mv_h v) (k, p, nv)))) = NHANDLES)
      by (cbn [mv_h set_h]; rewrite length_set_nth; exact HL).
    apply (proj2 (VAT_hsplit psegs _ vA _ HL')). cbn [mv_h set_h].
    rewrite EHS, ASegKitA.set_nth_mid.
    split; [| split].
    - eapply ShadowKitA.rw_cells_munch; [exact VLO'| exact MU|]. intros x Hx. rewrite vcells_lo_size in Hx. cbn [outside]. lia.
    - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre (k, p, nv) post)).
      split; [| split].
      + eapply ShadowKitA.rw_cells_munch; [exact VH1| exact MU|]. intros x Hx. rewrite HL1 in Hx. cbn [outside]. lia.
      + unfold hcell.
        apply (AFrameWA.rw_cells_set_cellS m m' (vA + 192 + 24 * Z.of_nat (length pre)) [C4 (wz k); C4 (wz 0); C8 (wz p)] []
                 (C8 (wz n0)) (C8 (wz nv)) VE eq_refl); [| exact WM|].
        * change (Z.of_nat (cells_size [C4 (wz k); C4 (wz 0); C8 (wz p)])) with 16.
          change (Z.of_nat (csize (C8 (wz n0)))) with 8.
          replace (vA + 192 + 24 * Z.of_nat (length pre) + 16) with (vA + 208 + 24 * Z.of_nat (length pre)) by lia.
          exact MU.
        * change (Z.of_nat (cells_size [C4 (wz k); C4 (wz 0); C8 (wz p)])) with 16.
          replace (vA + 192 + 24 * Z.of_nat (length pre) + 16) with (vA + 208 + 24 * Z.of_nat (length pre)) by lia.
          exact CN.
      + eapply ShadowKitA.rw_cells_munch; [exact VH2| exact MU|]. intros x Hx. rewrite HL2 in Hx. cbn [outside]. lia.
    - eapply ShadowKitA.rw_cells_munch; [exact VHI| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. lia.
  Qed.

  (* CANDIDATE FOR A KIT (mine; A38_kitA.st496_closeA's twin for the out slot, the frame word 568): the out slot
     stored: the invariant at the same D-state and V record, the frame with the new out word, the locals, the
     preservation over V's window. Its proof is st496_closeA's with AFrameWA.rw_cells_set_cellS at the frame's own
     split (A4A l.307-331 does the same inline) *)
  Lemma st568_close15 : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (w : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    munch [(ac_s1 F + 568, ac_s1 F + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    rw_cells psegs m' (ac_s1 F + 568) [C8 w] ->
    MemInvAc LIB hp AI glob_shzA F RNG d s m' c /\ presFA AI F (winVA F) m m'
    /\ aframeA F T X w sn st h2 fsv m' /\ afkA F m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv T X hv sn st h2 fsv w AOK ESP MO FSV AF AK MU WM MI' C568.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & _).
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    unfold ARM_STACK_A in S1R.   (* r2: layout38A states ARM_STACK_A - 704 (11-15: the literal); an atom to lia *)
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (LO1 : ac_lo F <= ac_s1 F) by (clear - S1R; lia).
    assert (EFL : Z.of_nat (cells_size (aflo_cells (ac_fr F) T X)) = 568) by reflexivity.
    assert (AF' : aframeA F T X w sn st h2 fsv m').
    { pose proof AF as AF0. unfold aframeA, aframe_cells in AF0 |- *.
      apply (AFrameWA.rw_cells_set_cellS m m' (ac_s1 F) (aflo_cells (ac_fr F) T X) (afhi_cells sn st h2 fsv)
               (C8 hv) (C8 w) AF0 eq_refl); [| exact WM|].
      - rewrite EFL. change (Z.of_nat (csize (C8 hv))) with 8.
        replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) by lia. exact MU.
      - rewrite EFL. exact C568. }
    assert (STK' : stk psegs m' (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T X w sn st h2 fsv [(ac_s1 F + 568, ac_s1 F + 576)] m m' FSV ESP LO1 STK MU WM);
        [| exact AF'].
      cbn [disjoint_from]. split; [left; lia| exact I]. }
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      cbn [disjoint_from]. split; [left; clear - VLO S1R; lia| exact I]. }
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d d s m m' [(ac_s1 F + 568, ac_s1 F + 576)] c c
                LA LBL errv MO AOKs MU WM) as (MC' & PR).
    { apply warmA_cons_stk; [clear - S1R; lia| clear - ESPn; lia| apply warmA_nil]. }
    { constructor; [right; cbn [fst snd]; clear - S1R ESPn; lia| constructor]. }
    { exact MI'. }
    { exact STK'. }
    { exact V'. }
    { exact REL. }
    { exact WF. }
    { exact (dkeepA_refl d). }
    { reflexivity. }
    { reflexivity. }
    split; [exact MC'|]. split; [exact PR|]. split; [exact AF'|].
    exact (ASpKitS.afk_keepVA AI F m m' AOK PR AK).
  Qed.

  (* r2 (         ): 11-15's pure_refileR (the ResetKeep path's re-file (S)) is gone with that path: r2's arm 15 has no
     inflateResetKeep; both its resets are hook calls, re-filed by (F) *)

  (*      speed (         , profiled k77): a whole-context lia at the hook sites spends its time in Zify's div/mod
     elimination over the byte facts (`_ mod 2`, `_ mod 5`): drop the hypotheses that mention mod or div first, plain
     lia as the fallback *)
  Local Ltac lia_nm :=
    first [ (repeat match goal with
                    | H : context [Z.modulo _ _] |- _ => clear H
                    | H : context [Z.div _ _] |- _ => clear H
                    end); lia
          | lia ].

  (** [reset0_path15] (         ): the which=0 path (inflateReset, the re-file (F), the note, the exit), shared by the byte and no-byte branches. A cut of reset15_A's proof at a Show dump (            's                        ,
      every context name a premise;                      AddrA names for the dump's decimals, ATOP's bounds
      re-derived from rc). *)
  Lemma reset0_path15 :
    forall (w11 w12 w13 w14 w19 : word) (F : actxA)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (T : atrsA)
      (X : ascrA)
      (hv : word)
      (sn : word)
      (st : word)
      (h2 : word)
      (fsv : list cell)
      (ra : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s5 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : actx_okA F)
      (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE)
      (FP : fpA F RNG)
      (c : vmc)
      (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c)
      (FSV : cells_size fsv = 104%nat)
      (AF : aframeA F T X hv sn st h2 fsv m)
      (AK : afkA F m)
      (DI : dinv d)
      (ROOM : arm_room d)
      (PLP : 0 < zlength (d_prog d))
      (BOK : d_n_ok d < d_budget d)
      (BLE : d_n_liberr d < d_budget d)
      (BSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV)
      (FRM : frm0 fc)
      (LA : list ablk3)
      (LBL : list ablk3)
      (errv : word)
      (V : VAT psegs m (V_A F) c)
      (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c)
      (WF : vm_wf d)
      (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA)
      (SCR : scratch_okA m d LA)
      (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m)
      (LR : LIB m d (pws c) LA LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SO : stdout_file m (psa_so s))
      (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)))
      (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)))
      (IB1 : ab3_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F))
      (ERR : rw_cells psegs m RERRNO_A [C4 errv])
      (SPC : astdout_ptr_cells m)
      (MI : mem_inv psegs m)
      (STK : stk psegs m (ac_lo F) (ac_sp F))
      (AUX : rauxv_okA m (ac_ab F))
      (RTC : RtCellsA.rt_cellsA m)
      (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A)
      (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A)
      (SHZV : shz0 psegs m (V_A F) A_V_SIZE)
      (GLOB : glob_shzA m)
      (VHU : vhull_okA RNG m (V_A F))
      (PEN : PenvA.penvA RNG m)
      (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv)
      (A32 : ac_sp F mod 32 = 0)
      (ALO : ATOP + 4096 <= ac_lo F)
      (ALS : ac_lo F + ARM_STACK_A <= ac_sp F)
      (AAB : ac_sp F <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (FR32 : ac_fr F mod 32 = 0)
      (INB : In (ac_buf F) (ac_lb F))
      (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ))
      (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b))
      (VFK : exists c : Z, In (FKBa c (ac_fr F)) (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c)
      (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3)
      (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F)))
      (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F)))
      (RV : amem_rng (V_A F) A_V_SIZE)
      (VIM : AddrA.img_hi <= V_A F)
      (VAB : V_A F + A_V_SIZE <= ac_ab F)
      (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0)
      (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3)
      (ATR : atraces_okA (ac_L F))
      (TOPw : ac_sp F - 32 <= ABase.al_top (ac_L F))
      (AOKs : actx_siteA F)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31)
      (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62)
      (ESPn : ac_sp F = ac_s1 F + 704)
      (WVA : forall a : Z, winVA F a -> winArmA F a)
      (S1R : ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2 ^ 47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
      (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP)
      (VLO : V_A F + VSIZE <= ac_lo F)
      (RSo0 : forall o : Z, 0 <= o -> o + 8 <= 672 -> rngF RNG (ac_s1 F + o) 8)
      (RIMG0 : rngF RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (C568 : rw_cells psegs m (ac_s1 F + 568) [C8 hv])
      (m1 : mem)
      (C568' : rw_cells psegs m1 (ac_s1 F + 568) [C8 (wz 0)])
      (MI1 : mem_inv psegs m1)
      (MU01 : munch [(ac_s1 F + 568, ac_s1 F + 576)] m m1)
      (WM01 : wmono psegs m m1)
      (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d s m1 c)
      (P01 : presFA AI F (winVA F) m m1)
      (AF1 : aframeA F T X (wz 0) sn st h2 fsv m1)
      (AK1 : afkA F m1)
      (LA1 : list ablk3)
      (LBL1 : list ablk3)
      (errv1 : word)
      (MO1 : MemInvAo LIB hp AI glob_shzA F RNG d s m1 c LA1 LBL1 errv1)
      (flo : list cell)
      (Eflo : flo = aflo_cells (ac_fr F) T X)
      (fhi : list cell)
      (Efhi : fhi = afhi_cells sn st h2 fsv)
      (FSZw : forall w : word, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704)
      (EFL : Z.of_nat (cells_size flo) = 568)
      (slot : N)
      (hnv : Z)
      (z : zstrm)
      (ist : inflate_state)
      (d1 : DS)
      (s1' : PStateA)
      (RNG1 : footprint)
      (FPLE1 : fpk (ac_L F) RNG RNG1)
      (u0 : word)
      (u1 : word)
      (u2 : word)
      (e1 : word)
      (e2 : word)
      (e3 : word)
      (e4 : word)
      (e5 : word)
      (e6 : word)
      (e7 : word)
      (u3 : word)
      (u4 : word)
      (u5 : word)
      (u6 : word)
      (FR1 : bvmap 5 word)
      (fc1 : bv 32)
      (m3 : mem)
      (c1 : vmc)
      (pv : Z)
      (FRM1 : frm0 fc1)
      (MC3 : MemInvAc LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1)
      (FRC3 : rw_cells psegs m3 (ac_s1 F) (flo ++ C8 (wz hnv) :: fhi))
      (PR13 : presFA AI F (winVA F) m1 m3)
      (DI1 : dinv d1)
      (MF1 : A_ksiteS.mfA 1 d d1)
      (WV13 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA1) a -> wview psegs m1 (wa a) <> None -> wview psegs m3 (wa a) <> None)
      (PVR : 0 < pv < 2 ^ 64)
      (SLT : (slot < 16)%N)
      (HNR : 0 <= hnv < 2 ^ 64)
      (NTH1 : nthN slot (d_h d1) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      (PWS1 : nthN slot (pws c1) 0 = pv)
      (MF1' : mf 1 d d1)
      (FP1 : fpA F RNG1)
      (FSTK1 : rngF RNG1 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F))
      (FSTKS1 : rngF RNG1 (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F)))
      (FIMG1 : rngF RNG1 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (FIMGS1 : rngF RNG1 (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo))
      (FAKR1 : AFake_iface.afake_rng (ac_L F) RNG1)
      (FV1 : rngF RNG1 (V_A F) A_V_SIZE)
      (FVS1 : rngF RNG1 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE)))
      (FFR1 : rngF RNG1 (ac_fr F) 2048)
      (FFRS1 : rngF RNG1 (shadow_of (ac_fr F)) 256)
      (RSo1 : forall o : Z, 0 <= o -> o + 8 <= 672 -> rngF RNG1 (ac_s1 F + o) 8)
      (RIMG1 : rngF RNG1 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (PVR0 : 0 <= pv < 2 ^ 64)
      (AF3 : aframeA F T X (wz hnv) sn st h2 fsv m3)
      (AK3 : afkA F m3)
      (PR03 : presFA AI F (winVA F) m m3)
      (LA3 : list ablk3)
      (LBL3 : list ablk3)
      (errv3 : word)
      (MO3 : MemInvAo LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3)
      (d2 : DS)
      (Ed2 : d2 = (u8DA d1).2)
      (ECH : choiceDA 2 d1 = ((Z.to_N (u8DA d1).1 mod 2)%N, d2))
      (PLP1 : 0 < zlength (d_prog d1))
      (P : list byte)
      (EP : P = to_bytes (d_prog d1))
      (c2 : vmc)
      (Ec2 : c2 = set_pc c1 (u8_pc c1))
      (V3' : VAT psegs m3 (V_A F) c1)
      (PB3 : u8ro psegs m3 (mv_prog c1) P)
      (MI3 : mem_inv psegs m3)
      (PRE3 : u8_pre (V_A F) c1 P)
      (PL3 : 0 < mv_prog_len c1)
      (SZP3 : shz psegs m3 (mv_prog c1) (mv_prog_len c1))
      (RV3 : amem_rng (V_A F) VSIZE)
      (RP3 : amem_rng (mv_prog c1) (mv_prog_len c1))
      (FV3 : rngF RNG1 (V_A F) VSIZE)
      (FP3 : rngF RNG1 (mv_prog c1) (mv_prog_len c1))
      (FPS3 : rngF RNG1 (shadow_of (mv_prog c1)) (Z.of_nat (nshz (mv_prog c1) (mv_prog_len c1))))
      (m4 : mem)
      (y16 : word)
      (MI4 : mem_inv psegs m4)
      (UB1 : (u8DA d1).1 = u8_val c1 P)
      (MC4 : MemInvAc LIB hp AI glob_shzA F RNG1 d2 s1' m4 c2)
      (AF4 : aframeA F T X (wz hnv) sn st h2 fsv m4)
      (AK4 : afkA F m4)
      (PR04 : presFA AI F (winVA F) m m4)
      (DI2 : dinv d2)
      (MF02 : mf 1 d d2)
      (K12 : dkeepA d1 d2)
      (BR8 : 0 <= u8_val c1 P < 256)
      (BR1 : 0 <= (u8DA d1).1 < 256)
      (WR2 : 0 <= u8_val c1 P mod 2 < 2)
      (LA4 : list ablk3)
      (LBL4 : list ablk3)
      (errv4 : word)
      (MO4 : MemInvAo LIB hp AI glob_shzA F RNG1 d2 s1' m4 c2 LA4 LBL4 errv4)
      (C568_4 : rw_cells psegs m4 (ac_s1 F + 568) [C8 (wz hnv)])
      (HN0 : (ac_s1 F + 568 =? 0) = false)
      (E2P : d_prog d2 = d_prog d1)
      (E2C : d_cfg d2 = d_cfg d1)
      (E2F : d_fe d2 = d_fe d1)
      (E2H : d_h d2 = d_h d1)
      (E2T : d_t d2 = d_t d1)
      (E2A : d_arena d2 = d_arena d1)
      (E2B : d_blocks d2 = d_blocks d1)
      (E2S : d_sched32 d2 = d_sched32 d1)
      (E2N : d_alloc_n d2 = d_alloc_n d1)
      (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      (PWS2 : nthN slot (pws c2) 0 = pv)
      (SLT' : (N.to_nat slot < 16)%nat)
      (WBR : -64 <= WB_OF hnv < 192)
      (y15' : word)
      (Hw0 : u8_val c1 P mod 2 = 0),
    ExecF.evtF psegs RNG1 (fun ms' : machine_state => ImplA.implMDA RNG1 ((' (st', z', rc0, wb', hn') <- (if (Z.to_N (u8DA d1).1 mod 2 =? 0)%N then ' (st', z', rc0) <- zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => InflateSync.inflateResetH_m hk ist z);; ret (st', z', rc0, WB_OF hnv, hnv) else bs <- dsl_choice 8;; md <- dsl_choice 5;; ' (st', z', rc0) <- zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => InflateApi2.inflateReset2_m hk ist z (ZArmsGen.iwb_of (8 + Z.of_N bs) md));; (if rc0 =? Z_OK then ret (st', z', rc0, ZArmsGen.iwb_of (8 + Z.of_N bs) md, ZArmsGen.iwb_of (8 + Z.of_N bs) md + WB_BIAS) else ret (st', z', rc0, WB_OF hnv, hnv)));; ZArmsGen.hstore slot K_INF (ZO_inf z' st') hn';;; znote psa_so set_so_psa (DslBytes.s "inf_reset which=" ++ udecN (Z.to_N (u8DA d1).1 mod 2) ++ DslBytes.s " wb=" ++ sdecZ wb' ++ DslBytes.s " rc=" ++ sdecZ rc0 ++ nl);;; ret (rc_okZ rc0)) d2) s1' (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 15 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0) ms') (MS (mkR (wz A_A15_head.A15_RET_R0) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) (wz pv) w11 w12 w13 w14 y15' y16 e7 (wz pv) w19 (wz (Z.of_N 15)) (wz (WB_OF hnv)) (wz SHB) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 160)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) u3 u4 u5 u6) FR1 (wz AddrA.f_inflateReset) fc1 None m4 (seg_rom psegs)).
  Proof.
    intros w11 w12 w13 w14 w19 F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 A32 ALO ALS AAB AB47 FR32 INB FKR FKA VFK SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR TOPw AOKs RM1 RM2 RM3 ESPn WVA S1R FBL VLO RSo0 RIMG0 C568 m1 C568' MI1 MU01 WM01 MC1 P01 AF1 AK1 LA1 LBL1 errv1 MO1 flo Eflo fhi Efhi FSZw EFL slot hnv z ist d1 s1' RNG1 FPLE1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR1 fc1 m3 c1 pv FRM1 MC3 FRC3 PR13 DI1 MF1 WV13 PVR SLT HNR NTH1 PWS1 MF1' FP1 FSTK1 FSTKS1 FIMG1 FIMGS1 FAKR1 FV1 FVS1 FFR1 FFRS1 RSo1 RIMG1 PVR0 AF3 AK3 PR03 LA3 LBL3 errv3 MO3 d2 Ed2 ECH PLP1 P EP c2 Ec2 V3' PB3 MI3 PRE3 PL3 SZP3 RV3 RP3 FV3 FP3 FPS3 m4 y16 MI4 UB1 MC4 AF4 AK4 PR04 DI2 MF02 K12 BR8 BR1 WR2 LA4 LBL4 errv4 MO4 C568_4 HN0 E2P E2C E2F E2H E2T E2A E2B E2S E2N NTH2 PWS2 SLT' WBR y15' Hw0.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in S1R.
    apply evt_done.
    (* ---- the model: which = 0 ---- *)
    assert (EW : (Z.to_N (fst (A_hsiteS.u8DA d1)) mod 2)%N = 0%N).
    { apply N2Z.inj. rewrite ATopKitA.choice_zA by lia. cbn [Z.of_N]. rewrite UB1. exact Hw0. }
    rewrite EW. cbn [N.eqb].
    apply A_hsiteA.implMDA_bindD_cps.
    (* ---- the slot's stream at m4, and what the hook call asks of it ---- *)
    pose proof MO4 as (_ & _ & _ & _ & _ & HP4 & LR4 & AEF4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK4 & _ & RT4 & SZS4 & _).
    fold (LBa F LA4 LBL4) in HP4.
    destruct LR4 as (HA4 & LX4).
    pose proof LX4 as (_ & (_ & SLR4) & LRL4 & _).
    pose proof (SLR4 (N.to_nat slot) SLT') as SL4.
    rewrite <- !nthN_nth, PWS2, NTH2 in SL4.
    unfold slot_repA in SL4. cbn [h_kind h_p h_n] in SL4. destruct SL4 as (_ & _ & ILA4 & SREP4).
    destruct ILA4 as (sblk & INsblk & EPV & SBSZ).
    assert (INsL : In sblk (ac_lb F ++ LA4 ++ LBL4)).
    { apply in_or_app; right; apply in_or_app; left.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
    pose proof (blkA_range AI _ _ _ F LA4 LBL4 m4 _ HP4 INsL) as (_ & _ & SB3).
    destruct (stk_split psegs m4 (ac_lo F) (ac_s1 F) (ac_sp F) STK4 ltac:(clear - S1R ESPn; lia)) as [STL4 _].
    assert (CARS4 : LibRepA.CARS ist).
    { pose proof LX4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI4 & _).
      pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & ICAR & _).
      apply (ICAR {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} z ist); [| reflexivity].
      rewrite <- NTH2, nthN_nth. apply nth_In. rewrite (vw_h_len _ (di_wf _ DI2)). exact SLT'. }
    assert (ZAP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA (bmapA (d_blocks d2) LBL4) pv ist (ac_lo F)
                    (wz (ac_s1 F))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA.
      constructor; [right; cbn [snd]; unfold ab3_addr, ab3_size in *; lia|].
      apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv. destruct Hiv as (b0 & Hb & Hiv).
      destruct (bmapA (d_blocks d2) LBL4 b0) as [blk|] eqn:EB; [| destruct Hiv].
      destruct Hiv as [<-|[]]. right. cbn [fst snd].
      assert (INBk : In blk (ac_lb F ++ LA4 ++ LBL4)).
      { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
      pose proof (blkA_range AI _ _ _ F LA4 LBL4 m4 _ HP4 INBk) as (_ & _ & BT). lia. }
    assert (ZSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG1 m4 (bmapA (d_blocks d2) LBL4) pv ist).
    { split.
      - intros P' n' H1 H2 H3.
        destruct sblk as [[ps As] ns]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
        apply (A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns P' n' HP4); [| lia| lia| lia].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap ps) As ns)
          with (to_ablock (ps, As, ns)). apply In_LBa_l. exact INsL.
      - intros b0 blk Hb EB P' n' H1 H2 H3.
        assert (INBk : In blk (ac_lb F ++ LA4 ++ LBL4)).
        { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
        destruct blk as [[pb' Ab'] nb']. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
        apply (A_ksiteA.blk_factsK AI _ _ _ _ _ pb' Ab' nb' P' n' HP4); [| lia| lia| lia].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb') Ab' nb')
          with (to_ablock (pb', Ab', nb')). apply In_LBa_l. exact INBk. }
    (* ==== inflateReset(s) (IR, a hook call; a library statement) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.implMDA_leaves.
      eapply IR with (L := ac_L F) (RNG := RNG1) (d := d2) (s := s1') (LB := ac_lb F ++ LA4) (LBL := LBL4) (FK := ac_fk F)
                     (HA := HA4) (lo := ac_lo F).
      - (* zi_hook_preA *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_hook_preA.
        rewrite (MState.unsigned_lit (ac_s1 F)) by (clear - S1R; lia).
        repeat match goal with |- _ /\ _ => split end;
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP4
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact ARS
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
          | |- LibRepA.lbl_relA _ _ => exact LRL4
          | |- aef_cells _ _ _ _ _ => exact AEF4
          | |- 0 <= d_sched32 _ => exact (proj1 (vw_sched32 _ (di_wf _ DI2)))
          | |- d_sched32 _ < _ => exact (proj2 (vw_sched32 _ (di_wf _ DI2)))
          | |- 0 <= d_alloc_n _ => pose proof (vw_alloc_n _ (di_wf _ DI2)); lia_nm
          | |- d_alloc_n _ + 1 < _ => pose proof (mf_alloc_n _ _ _ MF02); unfold ARM_TICKS_MAX in *; lia_nm
          | |- Forall _ (d_cfg _) => exact (vw_cfg _ (di_wf _ DI2))
          | |- ids_ok _ _ => exact (di_ids _ DI2)
          | |- mem_inv _ _ => exact MI4
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT4
          | |- stk _ _ _ _ => exact STL4
          | |- ATOP + 4096 <= _ => exact ALO
          | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; clear - ALO AL; lia
          | |- _ + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.IR_STACK_A <= _ =>
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.IR_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK; clear - S1R; lia
          (* USES THE FRAME-TOP CONJUNCT, IN ITS WEAK FORM (TOPw): the call's sp = s1 = ac_sp F - 704 <= al_top *)
          | |- _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top _ => clear - TOPw ESPn; lia
          | |- _ mod 16 = 0 => clear - A32 ESPn; Z.div_mod_to_equations; lia
          | |- stk_shz0 _ _ _ _ =>
              unfold stk_shz0 in *; eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs);
              [| | | | | exact SZS4];
              unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.IR_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in *; lia_nm
          | |- _ = Z_to_bv 64 RATP_A => reflexivity
          | |- bv_unsigned _ mod 2 = 0 =>
              unfold A_A15_head.A15_RET_R0; rewrite MState.unsigned_lit by (cbn; lia); reflexivity
          | |- frm0 _ => exact FRM1
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
              first [exact FSTK1| exact FSTKS1| exact FIMG1| exact FIMGS1]
          | |- ?g => idtac "UNM0" g; fail "UNMATCHED"
          end.
      - (* free's trace at the zfree hook's tail call *)
        apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]].
      - (* the stream represented *) exact SREP4.
      - (* CARq *) exact (LibRepA.cars_carq _ CARS4).
      - (* CARw *) exact (LibRepA.cars_carw _ CARS4).
      - (* the z_stream in a block of LB *)
        exists sblk. split; [| unfold ab3_addr, ab3_size in *; lia].
        apply in_or_app; right. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.In_lib_arenaA.
        apply LibRepAP.pay_arenaA_sub. exact INsblk.
      - (* apart from the free stack *) exact ZAP.
      - (* in the footprint *) exact ZSF. }
    cbv beta. intros [[[ist' z'] rcv] d7] s7' RNG7 ms7 [PO7 LEAF7].
    (* the model's row at the call's leaf: CARw kept (InflateCarrier14.carw_resetH); CAR and CARq are the post's *)
    assert (WS7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw ist ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw ist').
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF7) as (g7 & EZL7).
      cbv beta in EZL7. cbn [fst] in EZL7.
      intros CW. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarrier14.carw_resetH _ _ _ _ _ _ _ _ _ EZL7 CW). }
    cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.irw_postA] in PO7.
    destruct PO7 as (FPLE7 & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & i8 & i9 & i10 & i11 & i12 & i13 & FR7 & fc7 & m7
                     & -> & FRM7 & ED7 & HP7 & SOE7 & AEF7 & MI7 & RT7 & STK7 & SZS7 & FRK7 & RCR & PERM7 & SREP7 & CAR7
                     & HD07 & HDN7 & CQ7).
    cbn [fst snd]. cbv beta iota.
    subst d7.
    rewrite (MState.unsigned_lit (ac_s1 F)) in STK7, FRK7 by (clear - S1R; lia).
    set (fr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.ir2_frA ist ist') in *.
    assert (FPLE07 : fpk (ac_L F) RNG RNG7)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPLE7]).
    (* ---- what inflateReset kept: the frame at and above sp (the frame rule) ---- *)
    assert (K47 : forall a, ac_s1 F <= a < ac_sp F -> m7 (Mem.wa a) = m4 (Mem.wa a)).
    { intros a Ha. refine (proj1 (FRK7 a _ _ _)); [clear - Ha S1R ESPn; lia| left; clear - Ha S1R ESPn; lia|].
      intros [X0|(b0 & blk & Hb & EB & R)].
      - unfold fp_strmA in X0. clear - X0 Ha EPV SBSZ SB3 ALO S1R. unfold ab3_addr, ab3_size in *. lia.
      - assert (INBk : In blk (ac_lb F ++ LA4 ++ LBL4)).
        { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
        pose proof (blkA_range AI _ _ _ F LA4 LBL4 m4 _ HP4 INBk) as (_ & _ & BT).
        clear - R Ha BT ALO S1R. unfold ab3_addr, ab3_size in *. lia. }
    (* ---- the slot re-filed (A_refileIS (F)) ---- *)
    destruct (REFILE_F F RNG1 RNG7 d2 s1' s7' m4 m7 c2 LA4 LBL4 errv4 HA4 slot z z' ist ist' hnv pv (ac_s1 F) fr
                AOKs MO4 LX4 DI2 SLT NTH2 PWS2
                ltac:(clear - S1R; lia)
                ltac:(clear - ESPn; lia) FPLE7
                ltac:(intros a H1 H2 H3; apply FRK7; [exact H1| unfold LBa in H2; rewrite <- app_assoc; exact H2
                                                     | unfold A_refileIS.strm_XIA in H3; exact H3])
                (ir2_fr_inclR ist ist')
                ltac:(unfold LBa; rewrite <- app_assoc in HP7; exact HP7) SOE7 AEF7 MI7 RT7 STK7
                SREP7 PERM7 (LibRepA.cars_step _ _ CAR7 (fun _ => CQ7) WS7)
                ltac:(destruct (Z.eq_dec rcv Z_OK) as [R|R]; [left; exact (HD07 R)| right; rewrite (HDN7 R); reflexivity]))
      as (MO7 & PR47 & DIF & LXF).
    set (d7 := sd_blocks d2 (bremsA fr (d_blocks d2))) in *.
    set (dF := A_refileIS.refile_iA d7 slot z' ist' hnv) in *.
    assert (AF7 : aframeA F T X (wz hnv) sn st h2 fsv m7).
    { pose proof AF4 as AF4c. unfold aframeA in AF4c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF4c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X (wz hnv) sn st h2 fsv FSV) in Ha. apply K47. clear - Ha ESPn. lia. }
    assert (AK7 : afkA F m7) by exact (ASpKitS.afk_keepVA AI F m4 m7 AOK PR47 AK4).
    assert (PR07 : presFA AI F (winVA F) m m7) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR04 PR47).
    assert (MF07 : mf 1 d d7).
    { replace 1 with (1 + 0) by reflexivity.
      eapply mf_trans; [exact MF02| exact (mf_blocksR d2 _ (mf_pcfe _ _ _ MF02))| lia| lia]. }
    assert (FP7 : fpA F RNG7)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG7 RNG _ _ m AOKs HP FPLE7 FP1).
    (* ---- the call's result filed in the model, then the code to the note (a15A_r0: a2 = which = 0) ---- *)
    apply A_hsiteA.implMDA_retD'.
    eapply (A_A15_head.a15A_r0 FR7 fc7 (ac_s1 F) (V_A F) _ RNG7 m7 (wz rcv) (wz (DslZlib.WB_OF hnv))).
    apply evt_done. cbv beta iota.
    unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
    pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG7 dF s7' m7 c2)
                  (ex_intro _ LA4 (ex_intro _ (lremsA fr (d_blocks d2) LBL4) (ex_intro _ errv4 MO7)))) as MC7.
    assert (MF0F : mf 1 d dF).
    { replace 1 with (1 + 0) by reflexivity.
      eapply mf_trans; [exact MF07| exact (ArmKitM2A.hstore_mf0 _ _ _ _ MF07)| lia| lia]. }
    assert (PCF : d_pc dF <= d_fe dF) by exact (mf_pcfe _ _ _ MF0F).
    assert (OBF : d_out_bytes dF + 239 < 2^63) by exact (mf_obR _ _ _ MF0F ltac:(lia) RM3).
    (* ==== dsl_note(V, "inf_reset which=%u wb=%d rc=%d\n", 0, wb, rc) (NOTE) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { (* SITE-CALL[NOTE0] : A_nsiteS.note_siteA_stmt; one bullet per premise, in the statement's order *)
      eapply (NOTE F RNG7 dF s7' m7 c2 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_reset_which _
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_u 0;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (DslZlib.WB_OF hnv);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv]
                A_A15_head.A15_FMT (ac_s1 F) []).
      - (* actx_siteA F *) exact AOKs.
      - (* fpA F RNG7 *) exact FP7.
      - (* MemInvAc at m7 *) exact MC7.
      - (* sm_free, class 0 *) exact SMF0.
      - (* sm_free, class 3 *) exact SMF3.
      - (* the note's stack room below sp *) unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A. clear - ESPn. lia.
      (* CALLER OWES, HERE (the rows note e8df6630, section 4 (iii)): NO NEW BULLET: the next premise is
         `sp + 8 * zlength stw <= ac_sp F - 32` over the set; from the frame's own layout (ESPn) *)
      - (* sp + 8 * zlength stw <= ac_sp F - 32 *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength. cbn [length Z.of_nat]. clear - ESPn. lia.
      - (* sp mod 16 = 0 *) clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - (* the stacked varargs: none *)
        cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil. clear - S1R. lia.
      - (* the format in the image *) vm_compute. reflexivity.
      - (* the arguments in a2, a3, a4 (r2: a2 = which = 0 is a literal) *)
        cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA]. rewrite !Z_to_bv_unsigned. try unfold bv_wrap.
        change (bv_modulus 64) with (2^64). rewrite !A_copyTA.mod64_mod32CT.
        split; [split; [lia| reflexivity]|].
        split; [split; [lia| unfold DslZlib.WB_OF, DslZlib.WB_BIAS; change 255 with (Z.ones 8); rewrite Z.land_ones by lia;
                             reflexivity]|].
        split; [split; [exact RCR| reflexivity]| exact I].
      - (* the line renders *)
        unfold DslZlib.nl. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlines.zline_inf_reset; [lia| lia| exact RCR].
      - (* no floating-point conversion *) vm_compute. reflexivity.
      - (* the line's length *) apply reset_line_lenR.
      - (* the line's bytes *) apply reset_line_bytesR.
      - (* the output meter's room *) exact OBF.
      - (* frm0 *) exact FRM7. }
    cbv beta. intros [[] d8] s8' RNG8 ms8 (FPLE8 & PO8).
    destruct PO8 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR8 & fc8 & m8 & -> & FRM8
                     & Ed8 & MC8 & PR78 & MU8 & WM8 & KP8).
    cbn [snd] in Ed8. subst d8. cbn [fst snd]. cbv beta.
    match type of MC8 with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
    change (A_nsiteS.vnote_dA true l1 dF) with (vnote_d true l1 dF) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply reset_line_lenR).
    assert (DI8 : dinv (vnote_d true l1 dF)) by (apply vnote_d_dinv; [lia| exact OBF| exact DIF]).
    assert (MF08 : mf 2 d (vnote_d true l1 dF)).
    { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF0F| apply vnote_d_mf; [lia| exact PCF]| lia| lia]. }
    assert (FPLE08 : fpk (ac_L F) RNG RNG8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE07| exact FPLE8]).
    assert (FP8 : fpA F RNG8)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG7 RNG8 RNG _ _ m AOKs HP FPLE8 FP7).
    destruct (A38_kitA.frame_rngs38A F RNG8 AOK ESP FP8) as (RSo8 & RIMG8).
    (* ---- at m8: target_run's frame (at or above sp: the note keeps it), the locals, the preservation ---- *)
    assert (AF8 : aframeA F T X (wz hnv) sn st h2 fsv m8).
    { pose proof AF7 as AF7c. unfold aframeA in AF7c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF7c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X (wz hnv) sn st h2 fsv FSV) in Ha. apply KP8. clear - Ha S1R. lia. }
    assert (AK8 : afkA F m8) by exact (ASpKitS.afk_keepVA AI F m7 m8 AOK PR78 AK7).
    destruct (A38_kitA.aframe_slots38A F T X (wz hnv) sn st h2 fsv m8 AF8) as (C456_8 & _).
    assert (PR08 : presFA AI F (winVA F) m m8) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR07 PR78).
    assert (RCV : 0 <= rc_okZ rcv <= 2)
      by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
    (* ==== ret (rc_okZ rc): a15A_end (s8 = (rc != 0) ; s6 = SHB, back from the frame word 456) and the clamp ==== *)
    apply A_hsiteA.implMDA_retD'.
    eapply (A_A15_head.a15A_end FR8 fc8 (ac_s1 F) (V_A F) _ RNG8 m8 rcv);
      [ exact RCR | clear - S1R; lia | clear - S1R; lia | exact C456_8 | exact (RSo8 456 ltac:(lia) ltac:(lia)) | ].
    replace (wz (if rcv =? 0 then 0 else 1)) with (wz (rc_okZ rcv))
      by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
    apply evt_done.
    eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG8 15%N (rc_okZ rcv) d (vnote_d true l1 dF) s8'
              T X (wz hnv) sn st h2 fsv m m8);
      [ clear - RCV; lia | ].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG8 d (vnote_d true l1 dF) s8' m m8 _ T X (wz hnv) sn st h2 fsv 2);
      [ exact FPLE08 | exact FP8 | exact ESP | exact AOK | exact MC8 | exact AF8 | exact AK8
      | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR08| exact WVA]
      | exact DI8 | exact MF08 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM8 ].
  Qed.

  (** [reset1_path15] (         ): the which=1 path (two more reads, inflateReset2, the re-file (F); rc != Z_OK: the note with the old wb; rc = Z_OK: the inlined dsl_hset's scan and hit, the note; the exit). A cut of reset15_A's proof at a Show dump (            's                        ,
      every context name a premise;                      AddrA names for the dump's decimals, ATOP's bounds
      re-derived from rc). *)
  Lemma reset1_path15 :
    forall (F : actxA)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (T : atrsA)
      (X : ascrA)
      (hv : word)
      (sn : word)
      (st : word)
      (h2 : word)
      (fsv : list cell)
      (ra : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s5 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : actx_okA F)
      (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE)
      (FP : fpA F RNG)
      (c : vmc)
      (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c)
      (FSV : cells_size fsv = 104%nat)
      (AF : aframeA F T X hv sn st h2 fsv m)
      (AK : afkA F m)
      (DI : dinv d)
      (ROOM : arm_room d)
      (PLP : 0 < zlength (d_prog d))
      (BOK : d_n_ok d < d_budget d)
      (BLE : d_n_liberr d < d_budget d)
      (BSK : d_n_skip d < d_budget d)
      (NB0 : d_nbits d = 0)
      (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV)
      (FRM : frm0 fc)
      (LA : list ablk3)
      (LBL : list ablk3)
      (errv : word)
      (V : VAT psegs m (V_A F) c)
      (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c)
      (WF : vm_wf d)
      (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA)
      (SCR : scratch_okA m d LA)
      (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m)
      (LR : LIB m d (pws c) LA LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SO : stdout_file m (psa_so s))
      (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)))
      (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)))
      (IB1 : ab3_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F))
      (ERR : rw_cells psegs m RERRNO_A [C4 errv])
      (SPC : astdout_ptr_cells m)
      (MI : mem_inv psegs m)
      (STK : stk psegs m (ac_lo F) (ac_sp F))
      (AUX : rauxv_okA m (ac_ab F))
      (RTC : RtCellsA.rt_cellsA m)
      (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A)
      (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A)
      (SHZV : shz0 psegs m (V_A F) A_V_SIZE)
      (GLOB : glob_shzA m)
      (VHU : vhull_okA RNG m (V_A F))
      (PEN : PenvA.penvA RNG m)
      (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv)
      (A32 : ac_sp F mod 32 = 0)
      (ALO : ATOP + 4096 <= ac_lo F)
      (ALS : ac_lo F + ARM_STACK_A <= ac_sp F)
      (AAB : ac_sp F <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (FR32 : ac_fr F mod 32 = 0)
      (INB : In (ac_buf F) (ac_lb F))
      (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ))
      (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b))
      (VFK : exists c : Z, In (FKBa c (ac_fr F)) (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c)
      (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3)
      (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F)))
      (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F)))
      (RV : amem_rng (V_A F) A_V_SIZE)
      (VIM : AddrA.img_hi <= V_A F)
      (VAB : V_A F + A_V_SIZE <= ac_ab F)
      (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0)
      (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3)
      (ATR : atraces_okA (ac_L F))
      (TOPw : ac_sp F - 32 <= ABase.al_top (ac_L F))
      (AOKs : actx_siteA F)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31)
      (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62)
      (ESPn : ac_sp F = ac_s1 F + 704)
      (WVA : forall a : Z, winVA F a -> winArmA F a)
      (S1R : ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2 ^ 47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
      (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP)
      (VLO : V_A F + VSIZE <= ac_lo F)
      (RSo0 : forall o : Z, 0 <= o -> o + 8 <= 672 -> rngF RNG (ac_s1 F + o) 8)
      (RIMG0 : rngF RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (C568 : rw_cells psegs m (ac_s1 F + 568) [C8 hv])
      (m1 : mem)
      (C568' : rw_cells psegs m1 (ac_s1 F + 568) [C8 (wz 0)])
      (MI1 : mem_inv psegs m1)
      (MU01 : munch [(ac_s1 F + 568, ac_s1 F + 576)] m m1)
      (WM01 : wmono psegs m m1)
      (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d s m1 c)
      (P01 : presFA AI F (winVA F) m m1)
      (AF1 : aframeA F T X (wz 0) sn st h2 fsv m1)
      (AK1 : afkA F m1)
      (LA1 : list ablk3)
      (LBL1 : list ablk3)
      (errv1 : word)
      (MO1 : MemInvAo LIB hp AI glob_shzA F RNG d s m1 c LA1 LBL1 errv1)
      (flo : list cell)
      (Eflo : flo = aflo_cells (ac_fr F) T X)
      (fhi : list cell)
      (Efhi : fhi = afhi_cells sn st h2 fsv)
      (FSZw : forall w : word, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704)
      (EFL : Z.of_nat (cells_size flo) = 568)
      (slot : N)
      (hnv : Z)
      (z : zstrm)
      (ist : inflate_state)
      (d1 : DS)
      (s1' : PStateA)
      (RNG1 : footprint)
      (FPLE1 : fpk (ac_L F) RNG RNG1)
      (u0 : word)
      (u1 : word)
      (u2 : word)
      (e1 : word)
      (e2 : word)
      (e3 : word)
      (e4 : word)
      (e5 : word)
      (e6 : word)
      (e7 : word)
      (u3 : word)
      (u4 : word)
      (u5 : word)
      (u6 : word)
      (FR1 : bvmap 5 word)
      (fc1 : bv 32)
      (m3 : mem)
      (c1 : vmc)
      (pv : Z)
      (FRM1 : frm0 fc1)
      (MC3 : MemInvAc LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1)
      (FRC3 : rw_cells psegs m3 (ac_s1 F) (flo ++ C8 (wz hnv) :: fhi))
      (PR13 : presFA AI F (winVA F) m1 m3)
      (DI1 : dinv d1)
      (MF1 : A_ksiteS.mfA 1 d d1)
      (WV13 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA1) a -> wview psegs m1 (wa a) <> None -> wview psegs m3 (wa a) <> None)
      (PVR : 0 < pv < 2 ^ 64)
      (SLT : (slot < 16)%N)
      (HNR : 0 <= hnv < 2 ^ 64)
      (NTH1 : nthN slot (d_h d1) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      (PWS1 : nthN slot (pws c1) 0 = pv)
      (MF1' : mf 1 d d1)
      (FP1 : fpA F RNG1)
      (FSTK1 : rngF RNG1 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F))
      (FSTKS1 : rngF RNG1 (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F)))
      (FIMG1 : rngF RNG1 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (FIMGS1 : rngF RNG1 (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo))
      (FAKR1 : AFake_iface.afake_rng (ac_L F) RNG1)
      (FV1 : rngF RNG1 (V_A F) A_V_SIZE)
      (FVS1 : rngF RNG1 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE)))
      (FFR1 : rngF RNG1 (ac_fr F) 2048)
      (FFRS1 : rngF RNG1 (shadow_of (ac_fr F)) 256)
      (RSo1 : forall o : Z, 0 <= o -> o + 8 <= 672 -> rngF RNG1 (ac_s1 F + o) 8)
      (RIMG1 : rngF RNG1 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (PVR0 : 0 <= pv < 2 ^ 64)
      (AF3 : aframeA F T X (wz hnv) sn st h2 fsv m3)
      (AK3 : afkA F m3)
      (PR03 : presFA AI F (winVA F) m m3)
      (LA3 : list ablk3)
      (LBL3 : list ablk3)
      (errv3 : word)
      (MO3 : MemInvAo LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3)
      (d2 : DS)
      (Ed2 : d2 = (u8DA d1).2)
      (ECH : choiceDA 2 d1 = ((Z.to_N (u8DA d1).1 mod 2)%N, d2))
      (PLP1 : 0 < zlength (d_prog d1))
      (P : list byte)
      (EP : P = to_bytes (d_prog d1))
      (c2 : vmc)
      (Ec2 : c2 = set_pc c1 (u8_pc c1))
      (V3' : VAT psegs m3 (V_A F) c1)
      (PB3 : u8ro psegs m3 (mv_prog c1) P)
      (MI3 : mem_inv psegs m3)
      (PRE3 : u8_pre (V_A F) c1 P)
      (PL3 : 0 < mv_prog_len c1)
      (SZP3 : shz psegs m3 (mv_prog c1) (mv_prog_len c1))
      (RV3 : amem_rng (V_A F) VSIZE)
      (RP3 : amem_rng (mv_prog c1) (mv_prog_len c1))
      (FV3 : rngF RNG1 (V_A F) VSIZE)
      (FP3 : rngF RNG1 (mv_prog c1) (mv_prog_len c1))
      (FPS3 : rngF RNG1 (shadow_of (mv_prog c1)) (Z.of_nat (nshz (mv_prog c1) (mv_prog_len c1))))
      (m4 : mem)
      (y15 : word)
      (y16 : word)
      (LT : mv_pc c1 < mv_frame_end c1)
      (V4 : VAT psegs m4 (V_A F) (set_pc c1 (u8_pc c1)))
      (PB4 : u8ro psegs m4 (mv_prog c1) P)
      (MI4 : mem_inv psegs m4)
      (SZP4 : shz psegs m4 (mv_prog c1) (mv_prog_len c1))
      (MU34 : munch [(V_A F + 16, V_A F + 24)] m3 m4)
      (WM34 : wmono psegs m3 m4)
      (UB1 : (u8DA d1).1 = u8_val c1 P)
      (MC4 : MemInvAc LIB hp AI glob_shzA F RNG1 d2 s1' m4 c2)
      (AF4 : aframeA F T X (wz hnv) sn st h2 fsv m4)
      (AK4 : afkA F m4)
      (PR04 : presFA AI F (winVA F) m m4)
      (DI2 : dinv d2)
      (MF02 : mf 1 d d2)
      (K12 : dkeepA d1 d2)
      (BR8 : 0 <= u8_val c1 P < 256)
      (BR1 : 0 <= (u8DA d1).1 < 256)
      (WR2 : 0 <= u8_val c1 P mod 2 < 2)
      (LA4 : list ablk3)
      (LBL4 : list ablk3)
      (errv4 : word)
      (MO4 : MemInvAo LIB hp AI glob_shzA F RNG1 d2 s1' m4 c2 LA4 LBL4 errv4)
      (C568_4 : rw_cells psegs m4 (ac_s1 F + 568) [C8 (wz hnv)])
      (HN0 : (ac_s1 F + 568 =? 0) = false)
      (E2P : d_prog d2 = d_prog d1)
      (E2C : d_cfg d2 = d_cfg d1)
      (E2F : d_fe d2 = d_fe d1)
      (E2H : d_h d2 = d_h d1)
      (E2T : d_t d2 = d_t d1)
      (E2A : d_arena d2 = d_arena d1)
      (E2B : d_blocks d2 = d_blocks d1)
      (E2S : d_sched32 d2 = d_sched32 d1)
      (E2N : d_alloc_n d2 = d_alloc_n d1)
      (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      (PWS2 : nthN slot (pws c2) 0 = pv)
      (SLT' : (N.to_nat slot < 16)%nat)
      (WBR : -64 <= WB_OF hnv < 192)
      (y10' : word)
      (y15' : word)
      (Hw1 : u8_val c1 P mod 2 = 1),
    ExecF.evtF psegs RNG1 (fun ms' : machine_state => ImplA.implMDA RNG1 ((' (st', z', rc0, wb', hn') <- (if (Z.to_N (u8DA d1).1 mod 2 =? 0)%N then ' (st', z', rc0) <- zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => InflateSync.inflateResetH_m hk ist z);; ret (st', z', rc0, WB_OF hnv, hnv) else bs <- dsl_choice 8;; md <- dsl_choice 5;; ' (st', z', rc0) <- zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => InflateApi2.inflateReset2_m hk ist z (ZArmsGen.iwb_of (8 + Z.of_N bs) md));; (if rc0 =? Z_OK then ret (st', z', rc0, ZArmsGen.iwb_of (8 + Z.of_N bs) md, ZArmsGen.iwb_of (8 + Z.of_N bs) md + WB_BIAS) else ret (st', z', rc0, WB_OF hnv, hnv)));; ZArmsGen.hstore slot K_INF (ZO_inf z' st') hn';;; znote psa_so set_so_psa (DslBytes.s "inf_reset which=" ++ udecN (Z.to_N (u8DA d1).1 mod 2) ++ DslBytes.s " wb=" ++ sdecZ wb' ++ DslBytes.s " rc=" ++ sdecZ rc0 ++ nl);;; ret (rc_okZ rc0)) d2) s1' (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 15 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0) ms') (MS (mkR (wz A_A15_head.A15_RET_WI) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) y10' (wz (mv_pc c1)) (wz (mv_frame_end c1)) (wz (mv_prog c1)) (wz (mv_pc c1 + 1)) y15' y16 e7 (wz pv) (wz 1) (wz (Z.of_N 15)) (wz (WB_OF hnv)) (wz SHB) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 160)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) u3 u4 u5 u6) FR1 (wz A_A15_head.A15_W1) fc1 None m4 (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 A32 ALO ALS AAB AB47 FR32 INB FKR FKA VFK SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR TOPw AOKs RM1 RM2 RM3 ESPn WVA S1R FBL VLO RSo0 RIMG0 C568 m1 C568' MI1 MU01 WM01 MC1 P01 AF1 AK1 LA1 LBL1 errv1 MO1 flo Eflo fhi Efhi FSZw EFL slot hnv z ist d1 s1' RNG1 FPLE1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR1 fc1 m3 c1 pv FRM1 MC3 FRC3 PR13 DI1 MF1 WV13 PVR SLT HNR NTH1 PWS1 MF1' FP1 FSTK1 FSTKS1 FIMG1 FIMGS1 FAKR1 FV1 FVS1 FFR1 FFRS1 RSo1 RIMG1 PVR0 AF3 AK3 PR03 LA3 LBL3 errv3 MO3 d2 Ed2 ECH PLP1 P EP c2 Ec2 V3' PB3 MI3 PRE3 PL3 SZP3 RV3 RP3 FV3 FP3 FPS3 m4 y15 y16 LT V4 PB4 MI4 SZP4 MU34 WM34 UB1 MC4 AF4 AK4 PR04 DI2 MF02 K12 BR8 BR1 WR2 LA4 LBL4 errv4 MO4 C568_4 HN0 E2P E2C E2F E2H E2T E2A E2B E2S E2N NTH2 PWS2 SLT' WBR y10' y15' Hw1.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in S1R.
    (* the path unfolds / converts through P, d2, c2: local definitions again, as at the cut *)
    subst P d2 c2.
    set (P := to_bytes (d_prog d1)) in *. set (d2 := snd (A_hsiteS.u8DA d1)) in *. set (c2 := set_pc c1 (u8_pc c1)) in *.
      apply evt_done.
      (* ---- the model: which = 1 ; bs <- dsl_choice 8 ; md <- dsl_choice 5 ---- *)
      assert (EW : (Z.to_N (fst (A_hsiteS.u8DA d1)) mod 2)%N = 1%N).
      { apply N2Z.inj. rewrite ATopKitA.choice_zA by lia. cbn [Z.of_N]. rewrite UB1. exact Hw1. }
      rewrite EW. cbn [N.eqb].
      apply A_hsiteA.implMDA_bindD_cps.
      apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 8) (A_hsiteA.choiceDA 8));
        [intros st0; apply A_hsiteA.dsl_choice_runA|].
      assert (ECH8 : A_hsiteA.choiceDA 8 d2 = ((Z.to_N (fst (A_hsiteS.u8DA d2)) mod 8)%N, snd (A_hsiteS.u8DA d2)))
        by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d2); reflexivity).
      rewrite ECH8. cbn [fst snd].
      set (d3 := snd (A_hsiteS.u8DA d2)) in *.
      set (c3 := set_pc c2 (u8_pc c2)) in *.
      apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 5) (A_hsiteA.choiceDA 5));
        [intros st0; apply A_hsiteA.dsl_choice_runA|].
      assert (ECH5 : A_hsiteA.choiceDA 5 d3 = ((Z.to_N (fst (A_hsiteS.u8DA d3)) mod 5)%N, snd (A_hsiteS.u8DA d3)))
        by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d3); reflexivity).
      rewrite ECH5. cbn [fst snd].
      set (d4 := snd (A_hsiteS.u8DA d3)) in *.
      set (c4 := set_pc c3 (u8_pc c3)) in *.
      cbv zeta.
      (* ---- the machine: the SECOND inlined read (a15A_rd2), closed by A38_kitA.rd8_closeA ---- *)
      apply im_prefix.
      assert (EP2 : to_bytes (d_prog d2) = P) by (unfold P; rewrite E2P; reflexivity).
      assert (PLP2 : 0 < zlength (d_prog d2)) by (rewrite E2P; exact PLP1).
      destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d2 s1' m4 c2 LA4 LBL4 errv4 AOKs FP1 MO4 PLP2)
        as (V4' & PB4' & _ & PRE4' & PL4' & SZP4' & RV4' & RP4' & FV4' & FP4' & FPS4' & _).
      rewrite EP2 in PB4', PRE4'.
      (* r2: a15A_rd2 reads its record as the one after the first read (a1 = pc - 1, a4 = pc) *)
      assert (EPC2 : mv_pc c2 = mv_pc c1 + 1).
      { change (mv_pc c2) with (u8_pc c1). unfold u8_pc. rewrite (proj2 (Z.ltb_lt _ _) LT). reflexivity. }
      replace (wz (mv_pc c1)) with (wz (mv_pc c2 - 1)) by (rewrite EPC2; f_equal; lia).
      replace (wz (mv_pc c1 + 1)) with (wz (mv_pc c2)) by (rewrite EPC2; reflexivity).
      change (wz (mv_frame_end c1)) with (wz (mv_frame_end c2)).
      change (wz (mv_prog c1)) with (wz (mv_prog c2)).
      eapply (A_A15_head.a15A_rd2 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m4 c2 P);
        [ exact V4' | exact PB4' | exact MI4 | exact PRE4' | exact PL4' | exact SZP4' | exact RV4' | exact RP4' | exact FV4'
        | exact FP4' | exact FPS4'
        | rewrite EPC2; destruct PRE3 as (WFc1 & _); pose proof (wf_pc c1 WFc1) as Rpc; unfold zu64 in Rpc; lia
        | ].
      intros m6 z10 z14 V6 PB6 MI6 SZP6 MU46 WM46.
      destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 1 d2 d3 s1' m4 m6 c2 LA4 LBL4 errv4
                  T X (wz hnv) sn st h2 fsv AOK ESP MO4 eq_refl DI2 MF02 ltac:(lia) FSV AF4 AK4 PR04 V6 MI6 MU46 WM46)
        as (UB2 & MC6 & AF6 & AK6 & PR06 & DI3 & MF03 & K23).
      rewrite EP2 in UB2. fold c3 in MC6.
      pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & _).
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d3 s1' m6 c3) MC6) as (LA6 & LBL6 & errv6 & MO6).
      (* ---- the THIRD inlined read (a15A_rd3: s4 = the new window bits ; jal inflateReset2) ---- *)
      assert (EP3 : to_bytes (d_prog d3) = P) by (rewrite E3P; exact EP2).
      assert (PLP3 : 0 < zlength (d_prog d3)) by (rewrite E3P; exact PLP2).
      destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d3 s1' m6 c3 LA6 LBL6 errv6 AOKs FP1 MO6 PLP3)
        as (V6' & PB6' & _ & PRE6 & PL6 & SZP6' & RV6 & RP6 & FV6 & FP6 & FPS6 & _).
      rewrite EP3 in PB6', PRE6.
      pose proof (u8_val_range c2 P) as BR2. pose proof (u8_val_range c3 P) as BR3.
      assert (BRb2 : 0 <= fst (A_hsiteS.u8DA d2) < 256) by (rewrite UB2; exact BR2).
      set (bs := Z.land (u8_val c2 P) 7) in *.
      assert (BSR : 0 <= bs < 8).
      { unfold bs. rewrite (ASegKitA.land7_mod8A (u8_val c2 P)) by (clear - BR2; lia). apply Z.mod_pos_bound. lia. }
      set (md5 := u8_val c3 P mod 5) in *.
      assert (M5R : 0 <= md5 < 5) by (unfold md5; apply Z.mod_pos_bound; lia).
      set (nwb := ASegKitA.iwb5S bs md5) in *.
      assert (NWR : -15 <= nwb <= 47).
      { assert (C5 : md5 = 0 \/ md5 = 1 \/ md5 = 2 \/ md5 = 3 \/ md5 = 4) by (clear - M5R; lia).
        unfold nwb. destruct C5 as [E|[E|[E|[E|E]]]]; rewrite E; cbv [ASegKitA.iwb5S]; clear - BSR; lia. }
      change (wz (mv_frame_end c2)) with (wz (mv_frame_end c3)).
      change (wz (mv_prog c2)) with (wz (mv_prog c3)).
      eapply (A_A15_head.a15A_rd3 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m6 bs (wz pv) _ (wz (DslZlib.WB_OF hnv)) c3 P);
        [ exact V6' | exact PB6' | exact MI6 | exact PRE6 | exact PL6 | exact SZP6' | exact RV6 | exact RP6 | exact FV6
        | exact FP6 | exact FPS6 | exact BSR | ].
      intros m7 z12 z13 V7 PB7 MI7 SZP7 MU67 WM67.
      change (ASegKitA.iwb5S bs (u8_val c3 P mod 5)) with nwb.
      destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 1 d3 d4 s1' m6 m7 c3 LA6 LBL6 errv6
                  T X (wz hnv) sn st h2 fsv AOK ESP MO6 eq_refl DI3 MF03 ltac:(lia) FSV AF6 AK6 PR06 V7 MI7 MU67 WM67)
        as (UB3 & MC7 & AF7 & AK7 & PR07 & DI4 & MF04 & K34).
      rewrite EP3 in UB3. fold c4 in MC7.
      assert (BRb3 : 0 <= fst (A_hsiteS.u8DA d3) < 256) by (rewrite UB3; exact BR3).
      pose proof K34 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & _).
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d4 s1' m7 c4) MC7) as (LA7 & LBL7 & errv7 & MO7).
      (* ---- the model's window bits are the machine's (ZArmsGen.iwb_of = ASegKitA.iwb5S at the two bytes) ---- *)
      assert (ENWB : ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d2)) mod 8))
                       (Z.to_N (fst (A_hsiteS.u8DA d3)) mod 5) = nwb).
      { assert (EB : Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d2)) mod 8) = bs).
        { rewrite (ATopKitA.choice_zA (fst (A_hsiteS.u8DA d2)) 8) by (clear - BRb2; lia).
          cbn [Z.of_N]. rewrite UB2. unfold bs. symmetry. apply ASegKitA.land7_mod8A. clear - BR2. lia. }
        assert (EM : Z.of_N (Z.to_N (fst (A_hsiteS.u8DA d3)) mod 5) = md5).
        { rewrite (ATopKitA.choice_zA (fst (A_hsiteS.u8DA d3)) 5) by (clear - BRb3; lia).
          cbn [Z.of_N]. rewrite UB3. reflexivity. }
        rewrite EB. unfold nwb.
        remember ((Z.to_N (fst (A_hsiteS.u8DA d3)) mod 5)%N) as qN eqn:EQ in EM |- *. clear EQ.
        assert (C5 : (qN = 0%N /\ md5 = 0) \/ (qN = 1%N /\ md5 = 1) \/ (qN = 2%N /\ md5 = 2) \/ (qN = 3%N /\ md5 = 3)
                     \/ (qN = 4%N /\ md5 = 4)) by (clear - EM M5R; lia).
        destruct C5 as [[E1 E2]|[[E1 E2]|[[E1 E2]|[[E1 E2]|[E1 E2]]]]]; rewrite E1, E2;
          cbv [ZArmsGen.iwb_of ASegKitA.iwb5S N.eqb Pos.eqb]; lia. }
      (* ---- the slot's stream at m7, and what the hook call asks of it ---- *)
      pose proof MO7 as (_ & _ & _ & _ & _ & HP7 & LR7 & AEF7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK7 & _ & RT7 & SZS7 & _).
      fold (LBa F LA7 LBL7) in HP7.
      destruct LR7 as (HA7 & LX7).
      pose proof LX7 as (_ & (_ & SLR7) & LRL7 & _).
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
        by (rewrite E4H, E3H; exact NTH2).
      assert (PWS4 : nthN slot (pws c4) 0 = pv) by exact PWS2.
      pose proof (SLR7 (N.to_nat slot) SLT') as SL7.
      rewrite <- !nthN_nth, PWS4, NTH4 in SL7.
      unfold slot_repA in SL7. cbn [h_kind h_p h_n] in SL7. destruct SL7 as (_ & _ & ILA7 & SREP7).
      destruct ILA7 as (sblk & INsblk & EPV & SBSZ).
      assert (INsL : In sblk (ac_lb F ++ LA7 ++ LBL7)).
      { apply in_or_app; right; apply in_or_app; left.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
      pose proof (blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 INsL) as (_ & _ & SB3).
      destruct (stk_split psegs m7 (ac_lo F) (ac_s1 F) (ac_sp F) STK7 ltac:(clear - S1R ESPn; lia)) as [STL7 _].
      assert (ZAP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA (bmapA (d_blocks d4) LBL7) pv ist (ac_lo F)
                      (wz (ac_s1 F))).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA.
        constructor; [right; cbn [snd]; unfold ab3_addr, ab3_size in *; lia|].
        apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv. destruct Hiv as (b0 & Hb & Hiv).
        destruct (bmapA (d_blocks d4) LBL7 b0) as [blk|] eqn:EB; [| destruct Hiv].
        destruct Hiv as [<-|[]]. right. cbn [fst snd].
        assert (INBk : In blk (ac_lb F ++ LA7 ++ LBL7)).
        { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
        pose proof (blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 INBk) as (_ & _ & BT). lia. }
      assert (ZSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG1 m7 (bmapA (d_blocks d4) LBL7) pv ist).
      { split.
        - intros P' n' H1 H2 H3.
          destruct sblk as [[ps As] ns]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          apply (A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns P' n' HP7); [| lia| lia| lia].
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap ps) As ns)
            with (to_ablock (ps, As, ns)). apply In_LBa_l. exact INsL.
        - intros b0 blk Hb EB P' n' H1 H2 H3.
          assert (INBk : In blk (ac_lb F ++ LA7 ++ LBL7)).
          { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
          destruct blk as [[pb' Ab'] nb']. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          apply (A_ksiteA.blk_factsK AI _ _ _ _ _ pb' Ab' nb' P' n' HP7); [| lia| lia| lia].
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb') Ab' nb')
            with (to_ablock (pb', Ab', nb')). apply In_LBa_l. exact INBk. }
      (* ==== inflateReset2(s, nwb) (IR2: a hook call; a library statement) ==== *)
      apply evt_done. cbv beta.
      rewrite ENWB.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply im_mono.
      { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.implMDA_leaves.
        eapply IR2 with (L := ac_L F) (RNG := RNG1) (d := d4) (s := s1') (LB := ac_lb F ++ LA7) (LBL := LBL7) (FK := ac_fk F)
                        (HA := HA7) (lo := ac_lo F).
        - (* zi_hook_preA *)
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_hook_preA.
          rewrite (MState.unsigned_lit (ac_s1 F)) by (clear - S1R; lia).
          repeat match goal with |- _ /\ _ => split end;
            lazymatch goal with
            | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP7
            | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact ARS
            | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
            | |- LibRepA.lbl_relA _ _ => exact LRL7
            | |- aef_cells _ _ _ _ _ => exact AEF7
            | |- 0 <= d_sched32 _ => exact (proj1 (vw_sched32 _ (di_wf _ DI4)))
            | |- d_sched32 _ < _ => exact (proj2 (vw_sched32 _ (di_wf _ DI4)))
            | |- 0 <= d_alloc_n _ => pose proof (vw_alloc_n _ (di_wf _ DI4)); lia_nm
            | |- d_alloc_n _ + 1 < _ => pose proof (mf_alloc_n _ _ _ MF04); unfold ARM_TICKS_MAX in *; lia_nm
            | |- Forall _ (d_cfg _) => exact (vw_cfg _ (di_wf _ DI4))
            | |- ids_ok _ _ => exact (di_ids _ DI4)
            | |- mem_inv _ _ => exact MI7
            | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT7
            | |- stk _ _ _ _ => exact STL7
            | |- ATOP + 4096 <= _ => exact ALO
            | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; clear - ALO AL; lia
            | |- _ + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.IR2W_STACK_A <= _ =>
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.IR2W_STACK_A,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK; clear - S1R; lia
            (* USES THE FRAME-TOP CONJUNCT, IN ITS WEAK FORM (TOPw): the call's sp = s1 = ac_sp F - 704 <= al_top *)
            | |- _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top _ => clear - TOPw ESPn; lia
            | |- _ mod 16 = 0 => clear - A32 ESPn; Z.div_mod_to_equations; lia
            | |- stk_shz0 _ _ _ _ =>
                unfold stk_shz0 in *; eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs);
                [| | | | | exact SZS7];
                unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.IR2W_STACK_A,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in *; lia_nm
            | |- _ = Z_to_bv 64 RATP_A => reflexivity
            | |- bv_unsigned _ mod 2 = 0 =>
                unfold A_A15_head.A15_RET_R2; rewrite MState.unsigned_lit by (cbn; lia); reflexivity
            | |- frm0 _ => exact FRM1
            | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
                first [exact FSTK1| exact FSTKS1| exact FIMG1| exact FIMGS1]
            | |- ?g => idtac "UNM2" g; fail "UNMATCHED"
            end.
        - (* free's trace at the zfree hook's tail call *)
          apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]].
        - (* the stream represented *) exact SREP7.
        - (* the z_stream in a block of LB *)
          exists sblk. split; [| unfold ab3_addr, ab3_size in *; lia].
          apply in_or_app; right. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.In_lib_arenaA.
          apply LibRepAP.pay_arenaA_sub. exact INsblk.
        - (* apart from the free stack *) exact ZAP.
        - (* in the footprint *) exact ZSF.
        - (* windowBits a sign-extended int *) clear - NWR. lia. }
      cbv beta. intros [[[ist' z'] rcv] d8] s8' RNG8 ms8 [PO8 LEAF8].
      (* the model's row at the call's leaf: CARq and CARw across inflateReset2 (DU/ZtKeepQ) *)
      assert (QS8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq ist ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq ist').
      { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF8) as (g8 & EZL8).
        cbv beta in EZL8. cbn [fst] in EZL8.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.ireset2_m_carq _ _ _ _ _ _ _ _ _ _ EZL8). }
      assert (WS8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw ist ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw ist').
      { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF8) as (g8 & EZL8).
        cbv beta in EZL8. cbn [fst] in EZL8.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.ireset2_m_carw _ _ _ _ _ _ _ _ _ _ EZL8). }
      cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.ir2w_postA] in PO8.
      destruct PO8 as (FPLE8 & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & i8 & i9 & i10 & i11 & i12 & i13 & FR8 & fc8 & m8
                       & -> & FRM8 & ED8 & HP8 & SOE8 & AEF8 & MI8 & RT8 & STK8 & SZS8 & FRK8 & RCR & PERM8 & SREP8 & CAR8
                       & HD08 & HDN8).
      cbn [fst snd]. cbv beta iota.
      subst d8.
      rewrite (MState.unsigned_lit (ac_s1 F)) in STK8, FRK8 by (clear - S1R; lia).
      set (fr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.ir2_frA ist ist') in *.
      assert (FPLE08 : fpk (ac_L F) RNG RNG8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPLE8]).
      (* ---- what inflateReset2 kept: the frame at and above sp (the frame rule) ---- *)
      assert (K78 : forall a, ac_s1 F <= a < ac_sp F -> m8 (Mem.wa a) = m7 (Mem.wa a)).
      { intros a Ha. refine (proj1 (FRK8 a _ _ _)); [clear - Ha S1R ESPn; lia| left; clear - Ha S1R ESPn; lia|].
        intros [X0|(b0 & blk & Hb & EB & R)].
        - unfold fp_strmA in X0. clear - X0 Ha EPV SBSZ SB3 ALO S1R. unfold ab3_addr, ab3_size in *. lia.
        - assert (INBk : In blk (ac_lb F ++ LA7 ++ LBL7)).
          { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
          pose proof (blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 INBk) as (_ & _ & BT).
          clear - R Ha BT ALO S1R. unfold ab3_addr, ab3_size in *. lia. }
      (* ---- the slot re-filed (A_refileIS (F)) ---- *)
      destruct (REFILE_F F RNG1 RNG8 d4 s1' s8' m7 m8 c4 LA7 LBL7 errv7 HA7 slot z z' ist ist' hnv pv (ac_s1 F) fr
                  AOKs MO7 LX7 DI4 SLT NTH4 PWS4
                  ltac:(clear - S1R; lia)
                  ltac:(clear - ESPn; lia) FPLE8
                  ltac:(intros a H1 H2 H3; apply FRK8; [exact H1| unfold LBa in H2; rewrite <- app_assoc; exact H2
                                                       | unfold A_refileIS.strm_XIA in H3; exact H3])
                  (ir2_fr_inclR ist ist')
                  ltac:(unfold LBa; rewrite <- app_assoc in HP8; exact HP8) SOE8 AEF8 MI8 RT8 STK8
                  SREP8 PERM8 (LibRepA.cars_step _ _ CAR8 QS8 WS8)
                  ltac:(destruct (Z.eq_dec rcv Z_OK) as [R|R]; [left; exact (HD08 R)| right; rewrite (HDN8 R); reflexivity]))
        as (MO8 & PR78 & DIF & LXF).
      set (d8 := sd_blocks d4 (bremsA fr (d_blocks d4))) in *.
      set (dF := A_refileIS.refile_iA d8 slot z' ist' hnv) in *.
      set (LBL8 := lremsA fr (d_blocks d4) LBL7) in *.
      assert (AF8 : aframeA F T X (wz hnv) sn st h2 fsv m8).
      { pose proof AF7 as AF7c. unfold aframeA in AF7c |- *.
        eapply A_hsiteA.rw_cells_agreeA; [exact AF7c|]. intros a Ha.
        rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X (wz hnv) sn st h2 fsv FSV) in Ha. apply K78. clear - Ha ESPn. lia. }
      assert (AK8 : afkA F m8) by exact (ASpKitS.afk_keepVA AI F m7 m8 AOK PR78 AK7).
      assert (PR08 : presFA AI F (winVA F) m m8) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR07 PR78).
      assert (MF08 : mf 1 d d8).
      { replace 1 with (1 + 0) by reflexivity.
        eapply mf_trans; [exact MF04| exact (mf_blocksR d4 _ (mf_pcfe _ _ _ MF04))| lia| lia]. }
      assert (MF0F : mf 1 d dF).
      { replace 1 with (1 + 0) by reflexivity.
        eapply mf_trans; [exact MF08| exact (ArmKitM2A.hstore_mf0 _ _ _ _ MF08)| lia| lia]. }
      assert (FP8 : fpA F RNG8)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG8 RNG _ _ m AOKs HP FPLE8 FP1).
      destruct (A38_kitA.frame_rngs38A F RNG8 AOK ESP FP8) as (RSo8 & RIMG8).
      pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG8 dF s8' m8 c4)
                    (ex_intro _ LA7 (ex_intro _ LBL8 (ex_intro _ errv7 MO8)))) as MC8.
      (* r2: the scan's row base V + 208 is target_run's frame word 24 (offset 192) *)
      pose proof (aframe_w192_15 F T X (wz hnv) sn st h2 fsv m8 AF8) as C192_8.
      destruct (Z.eqb_spec rcv Z_OK) as [RC0|RC1].
      2: { (* ======== rc <> Z_OK: the slot keeps its n; the note with the OLD wb ======== *)
        apply A_hsiteA.implMDA_retD'.
        eapply (A_A15_head.a15A_r2 FR8 fc8 (ac_s1 F) (V_A F) _ RNG8 m8 rcv nwb (wz pv) _ (wz (DslZlib.WB_OF hnv)));
          [ exact RCR | clear - NWR; lia | clear - S1R; lia | clear - S1R; lia | exact C192_8
          | exact (RSo8 192 ltac:(lia) ltac:(lia))
          | intros RNZ | intros RZ; exfalso; apply RC1; unfold Z_OK; exact RZ ].
        apply evt_done. cbv beta iota.
        unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
        assert (PCF : d_pc dF <= d_fe dF) by exact (mf_pcfe _ _ _ MF0F).
        assert (OBF : d_out_bytes dF + 239 < 2^63) by exact (mf_obR _ _ _ MF0F ltac:(lia) RM3).
        apply A_hsiteA.implMDA_bindD_cps.
        eapply im_mono.
        { (* SITE-CALL[NOTE1a] : A_nsiteS.note_siteA_stmt; one bullet per premise, in the statement's order *)
          eapply (NOTE F RNG8 dF s8' m8 c4 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_reset_which _
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_u 1;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (DslZlib.WB_OF hnv);
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv]
                    A_A15_head.A15_FMT (ac_s1 F) []).
          - (* actx_siteA F *) exact AOKs.
          - (* fpA F RNG8 *) exact FP8.
          - (* MemInvAc at m8 *) exact MC8.
          - (* sm_free, class 0 *) exact SMF0.
          - (* sm_free, class 3 *) exact SMF3.
          - (* the note's stack room below sp *) unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A. clear - ESPn. lia.
          (* CALLER OWES, HERE (the rows note e8df6630, section 4 (iii)): NO NEW BULLET: the next premise is
             `sp + 8 * zlength stw <= ac_sp F - 32` over the set; from the frame's own layout (ESPn) *)
          - (* sp + 8 * zlength stw <= ac_sp F - 32 *)
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength. cbn [length Z.of_nat]. clear - ESPn. lia.
          - (* sp mod 16 = 0 *) clear - A32 ESPn. Z.div_mod_to_equations. lia.
          - (* the stacked varargs: none *)
            cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil. clear - S1R. lia.
          - (* the format in the image *) vm_compute. reflexivity.
          - (* the arguments in a2, a3, a4 (r2: a2 = which = 1 is a literal) *)
            cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA]. rewrite !Z_to_bv_unsigned. try unfold bv_wrap.
            change (bv_modulus 64) with (2^64). rewrite !A_copyTA.mod64_mod32CT.
            split; [split; [lia| reflexivity]|].
            split; [split; [lia| unfold DslZlib.WB_OF, DslZlib.WB_BIAS; change 255 with (Z.ones 8); rewrite Z.land_ones by lia;
                                 reflexivity]|].
            split; [split; [exact RCR| reflexivity]| exact I].
          - (* the line renders *)
            unfold DslZlib.nl. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlines.zline_inf_reset; [lia| lia| exact RCR].
          - (* no floating-point conversion *) vm_compute. reflexivity.
          - (* the line's length *) apply reset_line_lenR.
          - (* the line's bytes *) apply reset_line_bytesR.
          - (* the output meter's room *) exact OBF.
          - (* frm0 *) exact FRM8. }
        cbv beta. intros [[] d9] s9' RNG9 ms9 (FPLE9 & PO9).
        destruct PO9 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR9 & fc9 & m9 & -> & FRM9
                         & Ed9 & MC9 & PR89 & MU9 & WM9 & KP9).
        cbn [snd] in Ed9. subst d9. cbn [fst snd]. cbv beta.
        match type of MC9 with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
        change (A_nsiteS.vnote_dA true l1 dF) with (vnote_d true l1 dF) in *.
        assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply reset_line_lenR).
        assert (DI9 : dinv (vnote_d true l1 dF)) by (apply vnote_d_dinv; [lia| exact OBF| exact DIF]).
        assert (MF09 : mf 2 d (vnote_d true l1 dF)).
        { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF0F| apply vnote_d_mf; [lia| exact PCF]| lia| lia]. }
        assert (FPLE09 : fpk (ac_L F) RNG RNG9)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE08| exact FPLE9]).
        assert (FP9 : fpA F RNG9)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG8 RNG9 RNG _ _ m AOKs HP FPLE9 FP8).
        destruct (A38_kitA.frame_rngs38A F RNG9 AOK ESP FP9) as (RSo9 & RIMG9).
        assert (AF9 : aframeA F T X (wz hnv) sn st h2 fsv m9).
        { pose proof AF8 as AF8c. unfold aframeA in AF8c |- *.
          eapply A_hsiteA.rw_cells_agreeA; [exact AF8c|]. intros a Ha.
          rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X (wz hnv) sn st h2 fsv FSV) in Ha. apply KP9. clear - Ha S1R. lia. }
        assert (AK9 : afkA F m9) by exact (ASpKitS.afk_keepVA AI F m8 m9 AOK PR89 AK8).
        destruct (A38_kitA.aframe_slots38A F T X (wz hnv) sn st h2 fsv m9 AF9) as (C456_9 & _).
        assert (PR09 : presFA AI F (winVA F) m m9) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR08 PR89).
        assert (RCV : 0 <= rc_okZ rcv <= 2)
          by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
        apply A_hsiteA.implMDA_retD'.
        eapply (A_A15_head.a15A_end FR9 fc9 (ac_s1 F) (V_A F) _ RNG9 m9 rcv);
          [ exact RCR | clear - S1R; lia | clear - S1R; lia | exact C456_9 | exact (RSo9 456 ltac:(lia) ltac:(lia)) | ].
        replace (wz (if rcv =? 0 then 0 else 1)) with (wz (rc_okZ rcv))
          by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
        apply evt_done.
        eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG9 15%N (rc_okZ rcv) d (vnote_d true l1 dF) s9'
                  T X (wz hnv) sn st h2 fsv m m9);
          [ clear - RCV; lia | ].
        eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG9 d (vnote_d true l1 dF) s9' m m9 _ T X (wz hnv) sn st h2 fsv 2);
          [ exact FPLE09 | exact FP9 | exact ESP | exact AOK | exact MC9 | exact AF9 | exact AK9
          | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR09| exact WVA]
          | exact DI9 | exact MF09 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM9 ]. }
      (* ======== rc = Z_OK: the inlined dsl_hset files the slot's new n := nwb + 64 ======== *)
      apply A_hsiteA.implMDA_retD'.
      unfold Z_OK in RC0. subst rcv.
      eapply (A_A15_head.a15A_r2 FR8 fc8 (ac_s1 F) (V_A F) _ RNG8 m8 0 nwb (wz pv) _ (wz (DslZlib.WB_OF hnv)));
        [ lia | clear - NWR; lia | clear - S1R; lia | clear - S1R; lia | exact C192_8 | exact (RSo8 192 ltac:(lia) ltac:(lia))
        | intros X0; exfalso; apply X0; reflexivity | intros _ ].
      (* ---- the slot's handle in V, (4, pv, hnv); V's record at m8 ---- *)
      pose proof MO8 as (V8 & REL8 & _ & _ & SCR8 & HP8' & _ & _ & SO8 & _ & _ & _ & _ & _ & _ & _ & _ & STK8' & _ & _ & SZS8'
                         & _).
      fold (LBa F LA7 LBL8) in HP8'.
      pose proof REL8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & _ & HSR8 & _ & _).
      assert (PLPF : 0 < zlength (d_prog dF)) by (rewrite (mf_prog _ _ _ MF0F); exact PLP).
      destruct (ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG8 dF s8' m8 c4 AOKs MC8 PLPF) as (WFC8 & _).
      assert (LC4 : length (mv_h c4) = 16%nat) by exact (wf_h_len c4 WFC8).
      assert (NTHF : nthN slot (d_h dF) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |}).
      { unfold dF, A_refileIS.refile_iA.
        transitivity (nthN slot (set_nthN slot (d_h d8) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})
                        h_empty); [reflexivity|].
        apply A_hsiteA.nthN_set_nthN_sameA. change (d_h d8) with (d_h d4). rewrite (vw_h_len _ (di_wf _ DI4)). exact SLT'. }
      assert (NE4 : nth_error (mv_h c4) (N.to_nat slot) = Some (4, pv, hnv)).
      { assert (HR0 : h_rel hp (nth (N.to_nat slot) (d_h dF) h_empty) (nth (N.to_nat slot) (mv_h c4) hzero))
          by (apply hs_rel_nth; [exact HSR8| pose proof (hs_rel_length _ _ _ HSR8); lia]).
        rewrite <- nthN_nth, NTHF in HR0.
        destruct (nth (N.to_nat slot) (mv_h c4) hzero) as [[k p] n] eqn:EC.
        assert (EC' : nth_error (mv_h c4) (N.to_nat slot) = Some (k, p, n))
          by (rewrite (nth_error_nth' _ hzero) by lia; rewrite EC; reflexivity).
        cbn in HR0. destruct HR0 as (Ek & _ & _ & En).
        assert (EN : nth_error (pws c4) (N.to_nat slot) = Some p) by (unfold pws; rewrite nth_error_map, EC'; reflexivity).
        assert (EP : p = pv) by (rewrite <- PWS4, nthN_nth; symmetry; apply nth_error_nth; exact EN).
        rewrite EC'. unfold K_INF in Ek. subst p n k. reflexivity. }
      assert (V0 : 0 <= V_A F) by (unfold V_A, A_V_OFF; clear - FBL; lia).
      assert (V47 : V_A F + 648 <= 2^47) by (unfold VSIZE in VLO; clear - VLO S1R; lia).
      pose proof FP8 as (_ & _ & _ & _ & _ & FV8 & _).
      (* ---- the scan finds the slot (its word is no other occupied slot's) ---- *)
      replace (wz (V_A F + 208)) with (wz (V_A F + 208 + 24 * Z.of_nat 0)) by (f_equal; lia).
      eapply (A_A15_head.a15A_scan FR8 fc8 (ac_s1 F) (V_A F) 16%nat 0%nat _ RNG8 m8 pv (mv_h c4));
        [ exact LC4 | exact (wf_h c4 WFC8) | exact PVR0 | exact V0 | exact V47
        | exact (proj1 (proj2 (proj1 (VAT_hsplit psegs m8 (V_A F) c4 LC4) V8))) | exact FV8 | reflexivity | lia
        | intros HN; exfalso; exact (r2_scan_noneR _ _ _ _ (N.to_nat slot) _ HN ltac:(lia) NE4)
        | intros j n q12 q13 q14 HS NEj ].
      assert (EJ : j = N.to_nat slot).
      { destruct (Nat.eq_dec j (N.to_nat slot)) as [E0|NEQ]; [exact E0| exfalso].
        assert (JL : (j < 16)%nat) by (rewrite <- LC4; apply nth_error_Some; congruence).
        pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HSR8 NEj) as (Kj & _ & _ & _).
        pose proof LXF as (_ & (_ & SLRF) & _ & _ & _ & _ & _ & _ & SWAF & _).
        pose proof (SLRF j JL) as (KJ & _).
        apply (SWAF j (N.to_nat slot) JL SLT' NEQ).
        - intros E0. rewrite E0 in KJ. cbn [kind_ofA] in KJ. lia.
        - rewrite <- nthN_nth, NTHF. discriminate.
        - assert (EJ1 : nth_error (pws c4) j = Some pv) by (unfold pws; rewrite nth_error_map, NEj; reflexivity).
          rewrite (nth_error_nth _ _ _ EJ1). rewrite <- nthN_nth, PWS4. reflexivity. }
      subst j. rewrite NE4 in NEj. injection NEj as <-.
      (* ---- the hit: the slot's n := nwb + 64 in V (a15A_hit), V's record rebuilt (vat_hset15) ---- *)
      pose proof (vat_hn15 m8 (V_A F) c4 (N.to_nat slot) 4 pv hnv V8 LC4 NE4) as CN8.
      eapply (A_A15_head.a15A_hit FR8 fc8 (ac_s1 F) (V_A F) _ RNG8 m8 (V_A F + 208 + 24 * Z.of_nat (N.to_nat slot))
                (wz hnv) (wz (nwb + 64)) (wz 1) (wz nwb) _);
        [ clear - V0; lia | clear - V47 SLT'; lia | exact MI8 | exact CN8
        | eapply rng_sub; [exact FV8| clear; lia| unfold A_V_SIZE; clear - SLT'; lia] | ].
      intros m9 MU9 WM9 MI9 CN9.
      pose proof (vat_hset15 m8 m9 (V_A F) c4 (N.to_nat slot) 4 pv hnv (nwb + 64) V8 LC4 NE4 MU9 WM9 CN9) as V9.
      (* ---- the invariant at the slot's new n (LibRepAP.LU_SAME_A_ok, A_hputLA.minv_closeG; A4_hsetA's form) ---- *)
      set (c9 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c4 (set_nth (N.to_nat slot) (mv_h c4) (4, pv, nwb + 64))) in *.
      set (eN := {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := nwb + 64 |}).
      set (dN := sd_h d8 (set_nthN slot (d_h d8) eN)).
      assert (PWS9 : pws c9 = pws c4).
      { unfold c9. rewrite A_hsiteA.pws_set_hA, A_hsiteA.map_set_nthA. cbn [fst snd].
        apply A_hsiteA.set_nth_nth_errorA. unfold pws. rewrite nth_error_map, NE4. reflexivity. }
      assert (EQN : sd_h dF (set_nthN slot (d_h dF) eN) = dN).
      { unfold dN, dF, A_refileIS.refile_iA. cbn [d_h sd_h]. rewrite !set_nthN_set_nth, A_hsiteA.set_nth_set_nthA.
        reflexivity. }
      set (W9 := [(V_A F + 208 + 24 * Z.of_nat (N.to_nat slot), V_A F + 208 + 24 * Z.of_nat (N.to_nat slot) + 8)]) in MU9.
      assert (WA9 : A_minvA.warmA F W9 []).
      { subst W9. apply warmA_cons_V; [clear; lia| unfold A_V_SIZE; clear - SLT'; lia|]. apply warmA_nil. }
      assert (DW9 : forall A0 n0, A0 + n0 <= V_A F + 208 + 24 * Z.of_nat (N.to_nat slot)
                                  \/ V_A F + 208 + 24 * Z.of_nat (N.to_nat slot) + 8 <= A0 -> disjoint_from W9 A0 n0)
        by (intros A0 n0 H; subst W9; cbn [disjoint_from]; split; [exact H| exact I]).
      destruct VFK as (cf & INF & VSZ).
      assert (VBLK : forall b, In b (ac_lb F ++ LA7 ++ LBL8) ->
                       ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
      { intros b Hb.
        assert (IB : In (to_ablock b) (LBa F LA7 LBL8)) by (apply In_LBa_l; exact Hb).
        assert (IV : In (FKBa cf (ac_fr F)) (LBa F LA7 LBL8)) by (apply In_LBa_fk; exact INF).
        assert (NEb : to_ablock b <> FKBa cf (ac_fr F)) by (destruct b as [[p0 A0] k0]; discriminate).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP8' IB IV NEb)
          as D.
        destruct b as [[p0 A0] k0].
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
          in D.
        clear - D VSZ. unfold ab3_addr, ab3_size, V_A, A_V_OFF, A_V_SIZE in *. cbn [fst snd] in *. lia. }
      assert (STK9 : stk psegs m9 (ac_lo F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact STK8'| exact MU9| exact WM9|]. apply DW9. right.
        unfold VSIZE in VLO. clear - VLO SLT'. lia. }
      assert (SO9 : stdout_file m9 (psa_so s8')).
      { eapply (A_hsiteA.stdout_file_munchA W9 m8 m9); [exact SO8| exact MU9| exact WM9| |]; apply DW9; left;
          clear - VIM; lia. }
      assert (SZ9 : stk_shz0 psegs m9 (ac_sp F) ARM_STACK_A).
      { unfold stk_shz0, shz0, u8ro in SZS8' |- *.
        eapply bytes_at_transport; [exact SZS8'| exact MU9|].
        rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia).
        apply DW9. rewrite shadow_of_div. unfold amem_rng, SHB, HIGHMEM_LO, ARM_STACK_A, A_V_SIZE, VSIZE in *.
        clear - AL AH ALO ALS AAB AB47 RV VIM SLT' VLO. Z.div_mod_to_equations. lia. }
      assert (SCR9 : scratch_okA m9 dN LA7).
      { eapply (A_hsiteA.scratch_okA_munchA W9 m8 m9 dF dN LA7); [exact SCR8| reflexivity| exact MU9| exact WM9| | | | |].
        1-4: apply DW9; left; clear - VIM; lia.
        intros bq Hbq. pose proof (VBLK bq ltac:(apply in_or_app; right; apply in_or_app; left; exact Hbq)) as VB.
        apply DW9. unfold A_V_SIZE in VB. clear - VB SLT'. lia. }
      assert (DIN : dinv dN).
      { rewrite <- EQN. apply ArmKitM2A.hstore_dinv; [exact DIF| reflexivity| unfold K_INF; lia| clear - NWR; lia]. }
      assert (REL9 : vm_rel hp (ac_pay F) (ac_cfg F) dN c9).
      { pose proof REL8 as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18
                            & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
        rewrite <- EQN. unfold c9. unfold vm_rel. cbn -[zlength set_nthN set_nth].
        repeat (split; [assumption|]). split; [| split; assumption].
        rewrite set_nthN_set_nth.
        apply A_hsiteA.hs_rel_putA; [exact HSR| first [lia| rewrite LC4; lia| rewrite <- (hs_rel_length _ _ _ HSR); lia]|].
        pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HSR NE4) as HR. rewrite <- nthN_nth, NTHF in HR.
        unfold eN. cbn in HR |- *. destruct HR as (Ek & Hp & Hr & _).
        split; [exact Ek|]. split; [exact Hp|]. split; [exact Hr| reflexivity]. }
      assert (LXN : librepAx srep_defA srep_infA trepA tfpA m8 dN (pws c4) LA7 LBL8 HA7).
      { pose proof LXF as ((STA & FR1x) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
        pose proof (SLOTS (N.to_nat slot) SLT') as SRi. rewrite <- !nthN_nth, NTHF in SRi. unfold slot_repA in SRi.
        cbn [h_kind h_p h_n kind_ofA] in SRi. destruct SRi as (_ & HPV & ILA & SRP).
        assert (LS : librepAx srep_defA srep_infA trepA tfpA m8 (sd_h dF (set_nth (N.to_nat slot) (d_h dF) eN))
                       (set_nth (N.to_nat slot) (pws c4) (nth (N.to_nat slot) (pws c4) 0)) LA7 LBL8 HA7).
        { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.LU_SAME_A_ok srep_defA srep_infA trepA tfpA REPL
                   m8 m8 dF (pws c4) LA7 LBL8 HA7 (N.to_nat slot) eN
                   (nth (N.to_nat slot) (pws c4) 0) LXF SLT').
          - rewrite <- nthN_nth, NTHF. unfold eN. cbn [h_p obj_blksA]. apply Permutation_refl.
          - intros a Ha HPa. split; [reflexivity| exact (fun X1 => X1)].
          - unfold slot_repA, eN. cbn [h_kind h_p h_n kind_ofA]. split; [reflexivity|].
            rewrite nthN_nth in HPV, ILA, SRP. split; [exact HPV|]. split; [exact ILA| exact SRP].
          - intros _ a FS TF. apply (SAP (N.to_nat slot) a SLT'); [rewrite <- nthN_nth, NTHF; reflexivity| exact FS| exact TF].
          - intros _ j Hj NE Oj. apply (SWA j (N.to_nat slot) Hj SLT' NE Oj). rewrite <- nthN_nth, NTHF. discriminate.
          - apply (zt_slot_ok_reR dF (nth (N.to_nat slot) (d_h dF) h_empty) z' ist' z' ist' (nwb + 64) ZTI).
            + apply nth_In. rewrite HL16. exact SLT'.
            + rewrite <- nthN_nth, NTHF. reflexivity.
            + exact (fun X1 => X1).
            + right; reflexivity.
          - unfold bytes_tfp_newA, eN. cbn [h_p]. exact I. }
        rewrite (A_hsiteA.set_nth_nth_errorA (pws c4) (N.to_nat slot) (nth (N.to_nat slot) (pws c4) 0)) in LS
          by (apply nth_error_nth'; rewrite PL16; exact SLT').
        rewrite <- set_nthN_set_nth in LS. rewrite EQN in LS. exact LS. }
      assert (MC9 : MemInvAc LIB hp AI glob_shzA F RNG8 dN s8' m9 c9).
      { apply (A_hputLA.minv_closeG hp AI glob_shzA GS_ACI ACI_FILE ACI_BUF _ LIB LR_FRAMEc
                 F RNG8 dF dN s8' m8 m9 W9 c4 c9 LA7 LBL8 errv7 MO8 AOKs MU9 WM9 WA9 MI9 STK9 SO9 SZ9
                 SCR9 V9 REL9 (di_wf _ DIN));
          [ rewrite PWS9; exists HA7; exact LXN | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
          | reflexivity ]. }
      pose proof (A_minvA.presF_armA AI F RNG8 s8' LA7 LBL8 m8 m9 W9 [] HP8' AOKs MU9 WM9 WA9
                    (fun iv H => match H with end)) as P89.
      assert (AF9 : aframeA F T X (wz hnv) sn st h2 fsv m9).
      { apply (A4_ubA.aframe_keep4A F T X (wz hnv) sn st h2 fsv W9 m8 m9 FSV AF8 MU9 WM9).
        apply DW9. right. unfold VSIZE in VLO. clear - VLO S1R SLT'. lia. }
      assert (AK9 : afkA F m9) by exact (ASpKitS.afk_keepVA AI F m8 m9 AOK P89 AK8).
      assert (PR09 : presFA AI F (winVA F) m m9) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR08 P89).
      (* ==== the model: hstore at n := nwb + WB_BIAS; the note "inf_reset which=1 wb=nwb rc=0" ==== *)
      apply evt_done. cbv beta iota.
      unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
      assert (MF0N : mf 1 d dN).
      { replace 1 with (1 + 0) by reflexivity.
        eapply mf_trans; [exact MF08| exact (ArmKitM2A.hstore_mf0 _ _ _ _ MF08)| lia| lia]. }
      assert (PCN : d_pc dN <= d_fe dN) by exact (mf_pcfe _ _ _ MF0N).
      assert (OBN : d_out_bytes dN + 239 < 2^63) by exact (mf_obR _ _ _ MF0N ltac:(lia) RM3).
      apply A_hsiteA.implMDA_bindD_cps.
      eapply im_mono.
      { (* SITE-CALL[NOTE1b] : A_nsiteS.note_siteA_stmt; one bullet per premise, in the statement's order *)
        eapply (NOTE F RNG8 dN s8' m9 c9 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_reset_which _
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_u 1;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i nwb;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i 0]
                  A_A15_head.A15_FMT (ac_s1 F) []).
        - (* actx_siteA F *) exact AOKs.
        - (* fpA F RNG8 *) exact FP8.
        - (* MemInvAc at m9 *) exact MC9.
        - (* sm_free, class 0 *) exact SMF0.
        - (* sm_free, class 3 *) exact SMF3.
        - (* the note's stack room below sp *) unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A. clear - ESPn. lia.
        (* CALLER OWES, HERE (the rows note e8df6630, section 4 (iii)): NO NEW BULLET: the next premise is
           `sp + 8 * zlength stw <= ac_sp F - 32` over the set; from the frame's own layout (ESPn) *)
        - (* sp + 8 * zlength stw <= ac_sp F - 32 *)
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength. cbn [length Z.of_nat]. clear - ESPn. lia.
        - (* sp mod 16 = 0 *) clear - A32 ESPn. Z.div_mod_to_equations. lia.
        - (* the stacked varargs: none *)
          cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil. clear - S1R. lia.
        - (* the format in the image *) vm_compute. reflexivity.
        - (* the arguments in a2, a3, a4 (r2: a2 = which = 1 is a literal) *)
          cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA]. rewrite !Z_to_bv_unsigned. try unfold bv_wrap.
          change (bv_modulus 64) with (2^64). rewrite !A_copyTA.mod64_mod32CT.
          split; [split; [lia| reflexivity]|]. split; [split; [lia| reflexivity]|].
          split; [split; [lia| reflexivity]| exact I].
        - (* the line renders *)
          unfold DslZlib.nl. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlines.zline_inf_reset; [lia| lia| lia].
        - (* no floating-point conversion *) vm_compute. reflexivity.
        - (* the line's length *) apply reset_line_lenR.
        - (* the line's bytes *) apply reset_line_bytesR.
        - (* the output meter's room *) exact OBN.
        - (* frm0 *) exact FRM8. }
      cbv beta. intros [[] d10] s10' RNG10 ms10 (FPLE10 & PO10).
      destruct PO10 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR10 & fc10 & m10 & ->
                        & FRM10 & Ed10 & MC10 & PR910 & MU10 & WM10 & KP10).
      cbn [snd] in Ed10. subst d10. cbn [fst snd]. cbv beta.
      match type of MC10 with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
      change (A_nsiteS.vnote_dA true l1 dN) with (vnote_d true l1 dN) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply reset_line_lenR).
      assert (DI10 : dinv (vnote_d true l1 dN)) by (apply vnote_d_dinv; [lia| exact OBN| exact DIN]).
      assert (MF010 : mf 2 d (vnote_d true l1 dN)).
      { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF0N| apply vnote_d_mf; [lia| exact PCN]| lia| lia]. }
      assert (FPLE010 : fpk (ac_L F) RNG RNG10)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE08| exact FPLE10]).
      assert (FP10 : fpA F RNG10)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG8 RNG10 RNG _ _ m AOKs HP FPLE10 FP8).
      destruct (A38_kitA.frame_rngs38A F RNG10 AOK ESP FP10) as (RSo10 & RIMG10).
      assert (AF10 : aframeA F T X (wz hnv) sn st h2 fsv m10).
      { pose proof AF9 as AF9c. unfold aframeA in AF9c |- *.
        eapply A_hsiteA.rw_cells_agreeA; [exact AF9c|]. intros a Ha.
        rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X (wz hnv) sn st h2 fsv FSV) in Ha. apply KP10. clear - Ha S1R. lia. }
      assert (AK10 : afkA F m10) by exact (ASpKitS.afk_keepVA AI F m9 m10 AOK PR910 AK9).
      destruct (A38_kitA.aframe_slots38A F T X (wz hnv) sn st h2 fsv m10 AF10) as (C456_10 & _).
      assert (PR010 : presFA AI F (winVA F) m m10) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR09 PR910).
      assert (RCV0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; cbn; lia).
      (* ==== ret (rc_okZ 0): a15A_end (s8 = 0 ; s6 = SHB, back from the frame word 456) and the clamp ==== *)
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A15_head.a15A_end FR10 fc10 (ac_s1 F) (V_A F) _ RNG10 m10 0);
        [ lia | clear - S1R; lia | clear - S1R; lia | exact C456_10 | exact (RSo10 456 ltac:(lia) ltac:(lia)) | ].
      apply evt_done.
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG10 15%N (rc_okZ 0) d (vnote_d true l1 dN) s10'
                T X (wz hnv) sn st h2 fsv m m10);
        [ clear - RCV0; lia | ].
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG10 d (vnote_d true l1 dN) s10' m m10 _ T X (wz hnv) sn st h2 fsv 2);
        [ exact FPLE010 | exact FP10 | exact ESP | exact AOK | exact MC10 | exact AF10 | exact AK10
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR010| exact WVA]
        | exact DI10 | exact MF010 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM10 ].
  Qed.

  (** THE STATEMENT: the contract's arm_stmtA at k = 15, word for word *)
  Theorem reset15_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 15%N.
  Proof.
    unfold arm_stmtA.
    (* r2's arm_stmtA has no s6 / s10 in its register list (ArmStmtA.arm_regsA: s6 = SHB, s10 = V are fixed) *)
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* ==== the split: the walk to the clamp entry, then       's close (r2: no s10 argument) ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 15%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         exact (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                  F RNG 15%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                  a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    (* USES THE FRAME-TOP CONJUNCT (TOP; the weak form `ac_sp F - 32 <= al_top (ac_L F)`): ONLY HERE, to name it TOPw *)
    assert (TOPw : ac_sp F - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)) by (clear - TOP; lia).
    clear TOP.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    unfold ARM_STACK_A in S1R.   (* r2: layout38A states ARM_STACK_A - 704 *)
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 15%N d) with (zstepD 15%N d).
    rewrite Z15. unfold ZArmsGen.op_inf_reset_r2.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo0 & RIMG0).
    (* ==== a15A_s0: the out slot := 0 ; a1 = the out slot's address ; a0 = V ; jal want_inf ==== *)
    pose proof (aframe_out15 F T X hv sn st h2 fsv m AF) as C568.
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 15%N) with A_A15_head.A15_ENTRY.
    eapply (A_A15_head.a15A_s0 FR fc (ac_s1 F) (V_A F) _ RNG m hv);
      [ exact C568 | exact MI | clear - S1R; lia | clear - S1R; lia | exact (RSo0 568 ltac:(lia) ltac:(lia)) | ].
    intros m1 C568' MI1 MU01 WM01.
    (* ---- the invariant at m1 (the out slot was written): st568_close15 ---- *)
    destruct (st568_close15 F RNG d s m m1 c LA LBL errv T X hv sn st h2 fsv (wz 0) AOK ESP MO0 FSV AF AK MU01 WM01 MI1 C568')
      as (MC1 & P01 & AF1 & AK1).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    (* ---- target_run's frame, split at the out slot (the form want_inf's site takes) ---- *)
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (EFL : Z.of_nat (cells_size flo) = 568) by reflexivity.
    (* ==== w <- want_inf (WSITE, hn's address = the out slot) ==== *)
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { (* SITE-CALL[WSITE] : A_wisiteS.want_inf_siteA_stmt; one bullet per premise, in the statement's order *)
      eapply (WSITE F RNG d s m1 c LA1 LBL1 errv1 (ac_s1 F + 568) (ac_s1 F) flo fhi (wz 0)).
      - (* actx_siteA F *) exact AOKs.
      - (* fpA F RNG *) exact FP.
      - (* MemInvAo at m1 *) exact MO1.
      - (* dinv d *) exact DI.
      - (* sm_free, class 0 *) exact SMF0.
      - (* sm_free, class 3 *) exact SMF3.
      - (* the zalloc hook's malloc trace *)
        apply atraces_inA; [exact ATR| unfold ATRACES_A; first [left; reflexivity| cbn [In]; tauto]].
      - (* 0 < zlength (d_prog d) *) exact PLP.
      - (* arm_room d *) exact ROOM.
      - (* aresv_ok *) exact ARS.
      - (* the frame's cells at sp *) exact AF1.
      - (* sp + the frame's size = ac_sp F *) rewrite (FSZw (wz 0)). clear - ESPn. lia.
      - (* THE OUT-SLOT FORM `sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32`, from the frame's own layout *)
        rewrite EFL. clear - ESPn. lia.
      - (* sp mod 16 = 0 *) clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - (* room below sp for want_inf *)
        unfold ARM_STACK_A, A_wisiteS.WI_STACK_A, KILL_STACK_A. clear - ESPn. lia.
      - (* hn = 0 \/ hn = sp + the size of the cells below the slot *) right. rewrite EFL. reflexivity.
      - (* the slot is a word *) rewrite EFL. reflexivity.
      - (* ra even *) unfold A_A15_head.A15_RET_WI. rewrite MState.unsigned_lit by (cbn; lia). reflexivity.
      - (* frm0 fc *) exact FRM. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wisiteS.wiA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR13 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd]. cbv beta iota.
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & FAKR1 & FV1 & FVS1 & FFR1 & FFRS1).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSo1 & RIMG1).
    assert (PVR0 : 0 <= pv < 2^64) by (destruct w as [[[[? ?] ?] ?]|]; destruct WR as (X0 & _); lia).
    (* ---- at m3: the frame, the locals (the site keeps the callers' frames), the preservation ---- *)
    assert (AF3 : aframeA F T X hv' sn st h2 fsv m3) by exact FRC3.
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m1 m3 AOK PR13 AK1).
    assert (PR03 : presFA AI F (winVA F) m m3) by exact (ASpPres.presFA_trans AI F _ _ _ _ P01 PR13).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    (* ==== which <- dsl_choice 2 (r2: byte & 1): the model, then the inlined read (a15A_s1) ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 2) (A_hsiteA.choiceDA 2));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH : A_hsiteA.choiceDA 2 d1 = ((Z.to_N (fst (A_hsiteS.u8DA d1)) mod 2)%N, snd (A_hsiteS.u8DA d1)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d1); reflexivity).
    rewrite ECH. cbn [fst snd].
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite (mf_prog _ _ _ MF1'); exact PLP).
    set (P := to_bytes (d_prog d1)) in *.
    set (d2 := snd (A_hsiteS.u8DA d1)) in *.
    set (c2 := set_pc c1 (u8_pc c1)) in *.
    apply im_prefix.
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3 AOKs FP1 MO3 PLP1)
      as (V3' & PB3 & MI3 & PRE3 & PL3 & SZP3 & RV3 & RP3 & FV3 & FP3 & FPS3 & _).
    fold P in PB3, PRE3.
    eapply (A_A15_head.a15A_s1 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 (wz pv) c1 P);
      [ exact V3' | exact PB3 | exact MI3 | exact PRE3 | exact PL3 | exact SZP3 | exact RV3 | exact RP3 | exact FV3
      | exact FP3 | exact FPS3 | | ].
    2: { (* ======== r2: NO BYTE (pc >= fe: the read gives 0, nothing moves) -> +0x208c (a15A_s2n) ======== *)
      intros GE.
      apply evt_done.
      (* ---- the model's read at pc >= fe gives 0 and moves nothing: rd8_closeA over m3 (no write) ---- *)
      assert (EUC : u8_pc c1 = mv_pc c1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      assert (SPE : forall v : vmc, set_pc v (mv_pc v) = v) by (intros v; destruct v; reflexivity).
      assert (V4 : VAT psegs m3 (V_A F) (set_pc c1 (u8_pc c1))) by (rewrite EUC, SPE; exact V3').
      destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 1 d1 d2 s1' m3 m3 c1 LA3 LBL3 errv3
                  T X hv' sn st h2 fsv AOK ESP MO3 eq_refl DI1 MF1' ltac:(lia) FSV AF3 AK3 PR03 V4 MI3
                  (munch_refl [(V_A F + 16, V_A F + 24)] m3) (wmono_refl psegs m3))
        as (UB1 & MC4 & AF4 & AK4 & PR04 & DI2 & MF02 & K12).
      fold P in UB1. fold c2 in MC4.
      clear V4 SPE.
      assert (MI4 : mem_inv psegs m3) by exact MI3.
      pose proof (u8_val_range c1 P) as BR8.
      assert (BR1 : 0 <= fst (A_hsiteS.u8DA d1) < 256) by (rewrite UB1; exact BR8).
      pose proof (Z.mod_pos_bound (u8_val c1 P) 2 ltac:(lia)) as WR2.
      assert (U0 : u8_val c1 P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d2 s1' m3 c2) MC4) as (LA4 & LBL4 & errv4 & MO4).
      pose proof (aframe_out15 F T X hv' sn st h2 fsv m3 AF4) as C568_4.
      destruct w as [[[[slot hnv] z] ist]|].
      2: { (* ======== no stream: SKIP (a15A_s2n's first exit: s8 = 2, the accounting tail) ======== *)
        destruct WR as (-> & _).
        apply A_hsiteA.implMDA_retD'.
        pose proof (bv_unsigned_in_range 64 hv') as HVR. unfold bv_modulus in HVR.
        eapply (A_A15_head.a15A_s2n FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 0 (bv_unsigned hv'));
          [ lia | lia | clear - S1R; lia | clear - S1R; lia
          | rewrite Z_to_bv_bv_unsigned; exact C568_4 | exact (RSo1 568 ltac:(lia) ltac:(lia))
          | intros _ | intros X0; exfalso; apply X0; reflexivity ].
        apply evt_done.
        eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG1 15%N DSL_SKIP d d2 s1' T X hv' sn st h2 fsv m m3);
          [unfold DSL_SKIP; lia|].
        eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG1 d d2 s1' m m3 _ T X hv' sn st h2 fsv 1);
          [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC4 | exact AF4 | exact AK4
          | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR04| exact WVA]
          | exact DI2 | exact MF02 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
      (* ======== a stream and no byte: which = the read's 0 -> inflateReset (the byte branch's reset path) ======== *)
      destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & HVE).
      assert (HN0 : (ac_s1 F + 568 =? 0) = false) by (apply Z.eqb_neq; clear - S1R; lia).
      rewrite HN0 in HVE. subst hv'.
      cbv beta iota zeta.
      pose proof K12 as (E2P & E2C & E2F & E2H & E2T & E2A & E2B & E2S & E2N & _).
      assert (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
        by (rewrite E2H; exact NTH1).
      assert (PWS2 : nthN slot (pws c2) 0 = pv) by exact PWS1.
      assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
      assert (WBR : -64 <= DslZlib.WB_OF hnv < 192).
      { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
        pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)). lia. }
      apply im_prefix.
      eapply (A_A15_head.a15A_s2n FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 pv hnv);
        [ lia | exact HNR | clear - S1R; lia | clear - S1R; lia | exact C568_4 | exact (RSo1 568 ltac:(lia) ltac:(lia))
        | intros X0; exfalso; clear - X0 PVR; lia | intros _ ].
      assert (Hw0 : u8_val c1 P mod 2 = 0) by (rewrite U0; reflexivity).
      exact (reset0_path15 _ _ _ _ _ F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 A32 ALO ALS AAB AB47 FR32 INB FKR FKA VFK SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR TOPw AOKs RM1 RM2 RM3 ESPn WVA S1R FBL VLO RSo0 RIMG0 C568 m1 C568' MI1 MU01 WM01 MC1 P01 AF1 AK1 LA1 LBL1 errv1 MO1 flo eq_refl fhi eq_refl FSZw EFL slot hnv z ist d1 s1' RNG1 FPLE1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR1 fc1 m3 c1 pv FRM1 MC3 FRC3 PR13 DI1 MF1 WV13 PVR SLT HNR NTH1 PWS1 MF1' FP1 FSTK1 FSTKS1 FIMG1 FIMGS1 FAKR1 FV1 FVS1 FFR1 FFRS1 RSo1 RIMG1 PVR0 AF3 AK3 PR03 LA3 LBL3 errv3 MO3 d2 eq_refl ECH PLP1 P eq_refl c2 eq_refl V3' PB3 MI3 PRE3 PL3 SZP3 RV3 RP3 FV3 FP3 FPS3 m3 _ MI4 UB1 MC4 AF4 AK4 PR04 DI2 MF02 K12 BR8 BR1 WR2 LA4 LBL4 errv4 MO4 C568_4 HN0 E2P E2C E2F E2H E2T E2A E2B E2S E2N NTH2 PWS2 SLT' WBR _ Hw0).
    }
    (* ======== a byte: the read moved V's cursor (m4) ======== *)
    intros m4 y15 y16 LT V4 PB4 MI4 SZP4 MU34 WM34.
    apply evt_done.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 m d 1 d1 d2 s1' m3 m4 c1 LA3 LBL3 errv3
                T X hv' sn st h2 fsv AOK ESP MO3 eq_refl DI1 MF1' ltac:(lia) FSV AF3 AK3 PR03 V4 MI4 MU34 WM34)
      as (UB1 & MC4 & AF4 & AK4 & PR04 & DI2 & MF02 & K12).
    fold P in UB1. fold c2 in MC4.
    pose proof (u8_val_range c1 P) as BR8.
    assert (BR1 : 0 <= fst (A_hsiteS.u8DA d1) < 256) by (rewrite UB1; exact BR8).
    pose proof (Z.mod_pos_bound (u8_val c1 P) 2 ltac:(lia)) as WR2.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d2 s1' m4 c2) MC4) as (LA4 & LBL4 & errv4 & MO4).
    pose proof (aframe_out15 F T X hv' sn st h2 fsv m4 AF4) as C568_4.
    destruct w as [[[[slot hnv] z] ist]|].
    2: { (* ======== no stream: SKIP (a15A_s2's first exit: s8 = 2, the accounting tail) ======== *)
      destruct WR as (-> & _).
      apply A_hsiteA.implMDA_retD'.
      pose proof (bv_unsigned_in_range 64 hv') as HVR. unfold bv_modulus in HVR.
      eapply (A_A15_head.a15A_s2 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m4 0 (bv_unsigned hv') c1 P);
        [ lia | lia | clear - S1R; lia | clear - S1R; lia | exact PRE3 | exact LT | exact PB4 | exact RP3 | exact FP3
        | rewrite Z_to_bv_bv_unsigned; exact C568_4
        | exact (RSo1 568 ltac:(lia) ltac:(lia))
        | intros _
        | intros y15' X0; exfalso; apply X0; reflexivity
        | intros y10' y15' X0; exfalso; apply X0; reflexivity ].
      apply evt_done.
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG1 15%N DSL_SKIP d d2 s1' T X hv' sn st h2 fsv m m4);
        [unfold DSL_SKIP; lia|].
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG1 d d2 s1' m m4 _ T X hv' sn st h2 fsv 1);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC4 | exact AF4 | exact AK4
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR04| exact WVA]
        | exact DI2 | exact MF02 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== a stream: the byte's low bit chooses ======== *)
    destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & HVE).
    assert (HN0 : (ac_s1 F + 568 =? 0) = false) by (apply Z.eqb_neq; clear - S1R; lia).
    rewrite HN0 in HVE. subst hv'.
    cbv beta iota zeta.
    pose proof K12 as (E2P & E2C & E2F & E2H & E2T & E2A & E2B & E2S & E2N & _).
    assert (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      by (rewrite E2H; exact NTH1).
    assert (PWS2 : nthN slot (pws c2) 0 = pv) by exact PWS1.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (WBR : -64 <= DslZlib.WB_OF hnv < 192).
    { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)). lia. }
    (* ==== a15A_s2: s != NULL ; s5 = WB_OF hn ; which = the byte & 1 (r2: no frame word written) ==== *)
    apply im_prefix.
    eapply (A_A15_head.a15A_s2 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m4 pv hnv c1 P);
      [ lia | exact HNR | clear - S1R; lia | clear - S1R; lia | exact PRE3 | exact LT | exact PB4 | exact RP3 | exact FP3
      | exact C568_4 | exact (RSo1 568 ltac:(lia) ltac:(lia))
      | intros X0; exfalso; clear - X0 PVR; lia
      | intros y15' _ Hw0
      | intros y10' y15' _ Hw1 ].
    2: { (* ======== which 1: two more inlined reads, inflateReset2 (a HOOK call), the re-file (F); on Z_OK the inlined
              dsl_hset files the slot's new n ; the note ; the exit (r2: no frame word written; memory m4) ======== *)
        exact (reset1_path15 F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 A32 ALO ALS AAB AB47 FR32 INB FKR FKA VFK SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR TOPw AOKs RM1 RM2 RM3 ESPn WVA S1R FBL VLO RSo0 RIMG0 C568 m1 C568' MI1 MU01 WM01 MC1 P01 AF1 AK1 LA1 LBL1 errv1 MO1 flo eq_refl fhi eq_refl FSZw EFL slot hnv z ist d1 s1' RNG1 FPLE1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR1 fc1 m3 c1 pv FRM1 MC3 FRC3 PR13 DI1 MF1 WV13 PVR SLT HNR NTH1 PWS1 MF1' FP1 FSTK1 FSTKS1 FIMG1 FIMGS1 FAKR1 FV1 FVS1 FFR1 FFRS1 RSo1 RIMG1 PVR0 AF3 AK3 PR03 LA3 LBL3 errv3 MO3 d2 eq_refl ECH PLP1 P eq_refl c2 eq_refl V3' PB3 MI3 PRE3 PL3 SZP3 RV3 RP3 FV3 FP3 FPS3 m4 y15 y16 LT V4 PB4 MI4 SZP4 MU34 WM34 UB1 MC4 AF4 AK4 PR04 DI2 MF02 K12 BR8 BR1 WR2 LA4 LBL4 errv4 MO4 C568_4 HN0 E2P E2C E2F E2H E2T E2A E2B E2S E2N NTH2 PWS2 SLT' WBR y10' y15' Hw1).
    }
    (* ======== which 0: inflateReset (zlib 1.4: a HOOK call), the re-file (F), the note, the exit ======== *)
    (* the byte-read facts the reset path does not use: dropped, so the path is the no-byte branch's too *)
    clear y15 LT V4 PB4 SZP4 MU34 WM34.
        exact (reset0_path15 (wz (mv_pc c1)) (wz (mv_frame_end c1)) (wz (mv_prog c1)) (wz (mv_pc c1 + 1)) (wz 0) F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 A32 ALO ALS AAB AB47 FR32 INB FKR FKA VFK SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR TOPw AOKs RM1 RM2 RM3 ESPn WVA S1R FBL VLO RSo0 RIMG0 C568 m1 C568' MI1 MU01 WM01 MC1 P01 AF1 AK1 LA1 LBL1 errv1 MO1 flo eq_refl fhi eq_refl FSZw EFL slot hnv z ist d1 s1' RNG1 FPLE1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR1 fc1 m3 c1 pv FRM1 MC3 FRC3 PR13 DI1 MF1 WV13 PVR SLT HNR NTH1 PWS1 MF1' FP1 FSTK1 FSTKS1 FIMG1 FIMGS1 FAKR1 FV1 FVS1 FFR1 FFRS1 RSo1 RIMG1 PVR0 AF3 AK3 PR03 LA3 LBL3 errv3 MO3 d2 eq_refl ECH PLP1 P eq_refl c2 eq_refl V3' PB3 MI3 PRE3 PL3 SZP3 RV3 RP3 FV3 FP3 FPS3 m4 y16 MI4 UB1 MC4 AF4 AK4 PR04 DI2 MF02 K12 BR8 BR1 WR2 LA4 LBL4 errv4 MO4 C568_4 HN0 E2P E2C E2F E2H E2T E2A E2B E2S E2N NTH2 PWS2 SLT' WBR y15' Hw0).
  Qed.
End Reset15A.

(* ================= THE TWO FORMS THE MACHINE RECORD ASKS, IN THEIR OWN SECTION (r1): the Section above holds only what
   the top uses, so `reset15_A` has no spare argument; `exit_kitA` is a Variable of THIS Section only, declared with
   the others (so the lifts' arguments come in the sibling tops' order), and the hypotheses are the top's, word for
   word (r2: ten, IRK and REFILE_S gone), then BK15 / BKK15 for the row's form. ================= *)
Section Reset15Ax.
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
  (* the concrete representation's frame / VM laws (proved for LibRepFullA:       's A_libfullA), as A4A takes them *)
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.
  (* the representations' own laws at the concrete representation: a theorem (the patched top takes them as its
     hypothesis REPL) *)
  #[local] Abbreviation REPL := LibRepFullA.rep_lawsA_full.
  (** r2: the arm family has op_inf_reset_r2 at index 15 (dsl.c l.1229-1247: which = byte & 1; no ResetKeep) *)
  Hypothesis Z15 : zstepD 15%N = ZArmsGen.op_inf_reset_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the closes read *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites, at the Orig twins of their statements: want_inf, the note *)
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  (** the two library calls (A_irwStmt, r2): inflateReset and inflateReset2 (zlib 1.4: hook calls); r2's arm 15 has
      no inflateResetKeep *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis IR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.inflateReset_stmtA AI RESV.
  Hypothesis IR2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.inflateReset2_stmtA AI RESV.
  (** the slot re-filed after an in-place hook call (A_refileIS (F)); r2 has no pure call here, so no (S) *)
  Hypothesis REFILE_F : A_refileIS.refile_infFA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.

  (** the two forms, by the contract's own lifts *)
  Theorem reset15_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 15%N.
  Proof. apply arm_stmtAx_of. eapply reset15_A; eassumption. Qed.
  Theorem reset15_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 15%N.
  Proof. apply arm_stmtAxT_of. exact reset15_Ax. Qed.

  (** r2 (         , as          's A23Inst): the budget lift's two pure model facts for op 15 (   ; the composition
      discharges them,    ), then the row's form *)
  Hypothesis BK15 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 15%N.
  Hypothesis BKK15 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 15%N.

  (**                 edition 2's A_A15_stmt, its body word for word *)
  Theorem A_A15_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 15%N.
  Proof.
    apply ArmBudAS.arm_stmtAxTSB_of0; [| exact BK15| exact BKK15].
    apply ArmStmtAS.arm_stmtAxTS_of. exact reset15_AxT.
  Qed.

                                           
  Theorem A_A15_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A15.A_A15_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A15.A_A15_stmt. exact A_A15_body. Qed.
End Reset15Ax.
