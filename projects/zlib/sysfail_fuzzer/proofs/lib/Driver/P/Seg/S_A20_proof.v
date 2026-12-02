(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2 InflateSync.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepInf_r2 LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface P_fr_lib Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model P_aflag PA_stageS P_u16_u64 TakeModelS PA_mut PA_a26S P_infO_lib P_infpush_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS stage_siteS_stmt LibRepP RMalloc_ifaceP keep_capS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_inf_site_stmtOS inflate_sitePS note_siteGS report_siteGPS
     note_msg_siteOS report_ihdr_siteS keep_siteOS keep_cur_infO_stmtS LibRepCurInf_r2 LibRepCurDef_r2 LibRepMsg_r2 LibRepRih_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A20_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_ipushL A_notecntL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RihLinesS DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma rw_cells_nil20S : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Definition al16S (x : Z) : Prop := x mod 16 = 0.
Definition al8S (x : Z) : Prop := x mod 8 = 0.
Lemma cells_size_map_C8_20S : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

 
Lemma opnd_pre_of_u8_20 : forall vA v payload, u8_pre vA v payload -> P_u16_u64.opnd_pre vA v payload.
Proof.
  intros vA v payload (W & _ & P0 & VB & L & LE & FE & PP & SEP).
  unfold P_u16_u64.opnd_pre. refine (conj W (conj _ (conj VB (conj L (conj LE (conj FE (conj _ SEP))))))); lia.
Qed.
 
Lemma u8_pre_pc20 : forall vA v payload pc', u8_pre vA v payload -> mv_pc v <= pc' <= mv_frame_end v ->
  u8_pre vA (set_pc v pc') payload.
Proof.
  intros vA v payload pc' (WF & AL & VP & VB & PL & LE & FE & PP & SEP) R.
  split; [destruct WF; split; cbn; try assumption; unfold zu64 in *; lia|]. cbn. repeat split; try assumption; lia.
Qed.
 
Definition push_line20 (wb fl inn cap rcx left : Z) : list Z :=
  s"inf_push wb=" ++ sdecZ wb ++ s" flush=" ++ sdecZ fl ++ s" in=" ++ udecZ inn ++ s" cap=" ++ udecZ cap
  ++ s" rc=" ++ sdecZ rcx ++ s" left=" ++ udecZ left ++ nl.
Lemma push_line20_len : forall wb fl inn cap rcx left, 1 <= zlength (push_line20 wb fl inn cap rcx left) <= 239.
Proof.
  intros wb fl inn cap rcx left. unfold push_line20, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length wb) as L1. pose proof (PA_model.sdecZ_length fl) as L2.
  pose proof (PA_model.udecZ_length inn) as L3. pose proof (PA_model.udecZ_length cap) as L4.
  pose proof (PA_model.sdecZ_length rcx) as L5. pose proof (PA_model.udecZ_length left) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ fl). generalize dependent (udecZ inn).
  generalize dependent (udecZ cap). generalize dependent (sdecZ rcx). generalize dependent (udecZ left). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma push_line20_bytes : forall wb fl inn cap rcx left, Forall (fun ch => 0 <= ch < 256) (push_line20 wb fl inn cap rcx left).
Proof.
  intros. unfold push_line20, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
 
Definition cnt_line20 (tin tout adler dtype : Z) : list Z :=
  s"  tin=" ++ udecZ tin ++ s" tout=" ++ udecZ tout ++ s" adler=" ++ DslZlib.hex8 adler ++ s" dtype=" ++ sdecZ dtype ++ nl.
Lemma cnt_line20_len : forall a b c e, 1 <= zlength (cnt_line20 a b c e) <= 239.
Proof.
  intros a b c e. unfold cnt_line20, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length a) as L1. pose proof (PA_model.udecZ_length b) as L2.
  pose proof (PA_a26S.hex8_length c) as L3. pose proof (PA_model.sdecZ_length e) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ a). generalize dependent (udecZ b). generalize dependent (DslZlib.hex8 c).
  generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma cnt_line20_bytes : forall a b c e, Forall (fun ch => 0 <= ch < 256) (cnt_line20 a b c e).
Proof.
  intros. unfold cnt_line20, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply PA_a26S.bytes_ok_hex8| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
 
Lemma rih_note_len20 : forall g, zlength (RihLinesS.rih_note_line g) <= 239.
Proof.
  intros g. unfold RihLinesS.rih_note_line, zlength, nl. cbv delta [DslBytes.byte].
  repeat match goal with
    | |- context [sdecZ ?x] => let L := fresh "L" in pose proof (PA_model.sdecZ_length x) as L;
                               cbv delta [DslBytes.byte] in L; generalize dependent (sdecZ x); intros
    | |- context [udecZ ?x] => let L := fresh "L" in pose proof (PA_model.udecZ_length x) as L;
                               cbv delta [DslBytes.byte] in L; generalize dependent (udecZ x); intros
  end.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma rih_opt_ok20 : forall w o, Forall (fun l => zlength l <= 239) (RihLinesS.rih_opt w o) /\ (length (RihLinesS.rih_opt w o) <= 1)%nat.
Proof.
  intros w o. unfold RihLinesS.rih_opt. destruct o as [bs|]; [| split; [constructor| cbn; lia]].
  split; [| cbn; lia]. constructor; [| constructor]. unfold zlength. rewrite firstn_length.
  match goal with |- context [Nat.min 239 ?x] => pose proof (Nat.le_min_l 239 x) as Y end. lia.
Qed.
Lemma rih_lines_ok20 : forall t, Forall (fun l => zlength l <= 239) (RihLinesS.rih_lines t) /\ (length (RihLinesS.rih_lines t) <= 4)%nat.
Proof.
  intros t. unfold RihLinesS.rih_lines. destruct (zt_ihdr t =? 0); [split; [constructor| cbn; lia]|].
  cbv zeta.
  match goal with |- context [RihLinesS.rih_opt _ ?a ++ RihLinesS.rih_opt _ ?b ++ RihLinesS.rih_opt _ ?e] =>
    destruct (rih_opt_ok20 (s"  hdr_extra") a) as [F1 N1]; destruct (rih_opt_ok20 (s"  hdr_name") b) as [F2 N2];
    destruct (rih_opt_ok20 (s"  hdr_comm") e) as [F3 N3] end.
  split.
  - apply Forall_app. split; [constructor; [apply rih_note_len20| constructor]|].
    apply Forall_app. split; [exact F1|]. apply Forall_app. split; [exact F2| exact F3].
  - rewrite !length_app. cbn [length]. lia.
Qed.
 
Lemma vnotes_h20 : forall ls (d : DS), d_h (report_ihdr_siteS.vnotes_d_S ls d) = d_h d.
Proof.
  unfold report_ihdr_siteS.vnotes_d_S. induction ls as [|l ls IH]; intros d; [reflexivity|].
  cbn [fold_left]. rewrite IH. exact (proj1 (proj2 (PA_model.vnote_d_same true l d))).
Qed.
Lemma vnotes_mf20 : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls -> d_pc d <= d_fe d ->
  mf (Z.of_nat (length ls)) d (report_ihdr_siteS.vnotes_d_S ls d).
Proof.
  unfold report_ihdr_siteS.vnotes_d_S. induction ls as [|l ls IH]; intros d FA PC.
  - cbn. apply mf_refl; [lia| exact PC].
  - cbn [fold_left length]. inversion FA as [|? ? Hl FA']; subst.
    pose proof (PA_model.vnote_d_mf true l d Hl PC) as M1.
    assert (PC1 : d_pc (PA_model.vnote_d true l d) <= d_fe (PA_model.vnote_d true l d))
      by (pose proof (mf_pc _ _ _ M1); pose proof (mf_fe _ _ _ M1); lia).
    pose proof (IH _ FA' PC1) as M2.
    replace (Z.of_nat (S (length ls))) with (1 + Z.of_nat (length ls)) by lia.
    eapply mf_trans; [exact M1| exact M2| lia| lia].
Qed.
Lemma vnotes_dinv20 : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
  d_out_bytes d + 239 * Z.of_nat (length ls) < 2^63 -> dinv d -> dinv (report_ihdr_siteS.vnotes_d_S ls d).
Proof.
  unfold report_ihdr_siteS.vnotes_d_S. induction ls as [|l ls IH]; intros d FA OB DI; [exact DI|].
  cbn [fold_left length] in *. inversion FA as [|? ? Hl FA']; subst.
  pose proof (DinvKeepD.dinv_pc d DI) as PC.
  pose proof (PA_model.vnote_d_mf true l d Hl PC) as M1. pose proof (mf_out_bytes _ _ _ M1) as OB1.
  apply IH; [exact FA'| lia| apply PA_model.vnote_d_dinv; [exact Hl| lia| exact DI]].
Qed.
 
Lemma vnotes_vmc_h20 : forall ls c, mv_h (report_ihdr_siteS.vnotes_vmc_S ls c) = mv_h c.
Proof.
  unfold report_ihdr_siteS.vnotes_vmc_S. induction ls as [|l ls IH]; intros c; [reflexivity|].
  cbn [fold_left]. rewrite IH. reflexivity.
Qed.
 
Lemma munch_widen20 : forall WS WS' m m', (forall a, outside WS' a -> outside WS a) -> munch WS m m' -> munch WS' m m'.
Proof. intros WS WS' m m' H MU. unfold munch in *. intros w Hw. apply MU. apply H. exact Hw. Qed.
 
Lemma presS_munch20 {rc : runConstT} : forall F (W : Z -> Prop) (WS : list (Z * Z)) m m',
  munch WS m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F W a -> outside WS a) ->
  presS F W m m'.
Proof.
  intros F W WS m m' MU WM HO a Ha HC.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. apply HO; assumption.
Qed.
 
Lemma presS_mono20 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
Proof.
  intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.
 
Lemma nthN_set_back20 : forall {A} (l : list A) (i : N) (a d0 : A), nthN i l d0 <> d0 -> nthN i (set_nthN i l a) d0 = a.
Proof.
  intros A l. induction l as [|x t IH]; intros i a d0 H; [cbn in H; congruence|].
  cbn [nthN set_nthN] in H |- *. destruct (i =? 0)%N eqn:E.
  - cbn [nthN]. rewrite E. reflexivity.
  - cbn [nthN]. rewrite E. apply IH. exact H.
Qed.
Lemma arg_lu_of20 : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof. intros u R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact R. Qed.
Lemma lib_arena_scr : forall (LA0 : list block) b4 b3 b2 b1, lib_arena (LA0 ++ [b4; b3; b2; b1]) = LA0 ++ [b4].
Proof.
  intros LA0 b4 b3 b2 b1. unfold lib_arena. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite firstn_app. rewrite firstn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.
Lemma s20_flush_inf : forall i, 0 <= i < 5 -> s20_flush i = ZArmsGen.inf_flushes (Z.to_N i).
Proof. intros i R. assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4) as [->|[->|[->|[->| ->]]]] by lia; reflexivity. Qed.
Lemma inf_flushes_range : forall i, 0 <= i < 5 -> Z_NO_FLUSH <= ZArmsGen.inf_flushes (Z.to_N i) <= Z_TREES.
Proof. intros i R. assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4) as [->|[->|[->|[->| ->]]]] by lia; vm_compute; split; discriminate. Qed.
Lemma u8_val_aflag20 : forall v P, u8_val v P = P_aflag.u8_val v P.
Proof. reflexivity. Qed.
Lemma u8_pc_aflag20 : forall v, u8_pc v = P_aflag.u8_pc v.
Proof. reflexivity. Qed.

Section Arm20S.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_inf  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep      : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_SLOT_INF : LR_SLOT_INF_lawS librep srep_inf trep tfp hfp.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
  Hypothesis KILL_S : kill_stmtS.KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT_S : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis WANT : want_inf_site_stmtOS.want_inf_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis STAGE : stage_siteS_stmt.stage_siteS_stmt librep hp.
  Hypothesis INFL : inflate_sitePS.inflate_sitePS_stmt librep hp srep_inf trep tfp hfp.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis REPORT : report_siteGPS.report_siteGPS_stmt.
  Hypothesis MSG : note_msg_siteOS.note_msg_siteOS_stmt.
  Hypothesis RIH : report_ihdr_siteS.report_ihdr_siteS_stmt.
  Hypothesis KEEPC : keep_cur_infO_stmtS.keep_cur_infO_stmtS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis CUR_CELLS : LibRepCurInf_r2.LibRepCur_inf4_cells_r2_stmt librep hp.
  Hypothesis CUR_FRAME : LibRepCurInf_r2.LibRepCur_inf4_frame_r2_stmt librep hp.
  Hypothesis CUR_CNT : LibRepCurInf_r2.LibRepCur_inf_cnt_r2_stmt librep hp.
  Hypothesis LR_INF_MSG : LibRepMsg_r2.LR_INF_MSG_stmt librep.
  Hypothesis LR_RIH : LibRepRih_r2.LR_RIH_stmt librep.
   
  Hypothesis KFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    hput_siteS.pend_lawsS KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp (keep_capS.keep_viewS librep bs pv)
      kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
  Hypothesis Z20S : zstepS 20%N = ZArmsGen.op_inf_push raw_malloc raw_free ps_so set_so_ps.
   
  Hypothesis BK20S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 20%N.
  Hypothesis BKK20S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 20%N.

   
  Lemma infpush_S_tail :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (s3 s5 s8 s9 s10 s11 : bv 64),
    forall (sv : list (bv 64)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (LSV : eq (Datatypes.length sv) 13%nat),
    forall (ALO : Z.le ATOP (ac_lo F)),
    forall (ARS : Z.le (Z.add (ac_lo F) 65536) (Z.sub (ac_sp F) 336)),
    forall (ATR : Z.le (Z.add (ac_sp F) 1232) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) (Z.mul 239 64)) (Z.pow 2 62)),
    forall (EVO : eq S_V_OFF 480),
    forall (SPD16 : al16S (Z.sub (ac_sp F) 336)),
    forall (LA LBL : list block),
    forall (l0 l2 : list (bv 8)),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    forall (d2 : dstate bptr zt zobj),
    forall (st2 : PState),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (pv : Z),
    forall (MF2 : mf (Z.add 1 GzCloseM.GZCLOSE_TICKS_S) d d2),
    forall (SLT : N.lt slot 16),
    forall (HNR : and (Z.le 0 hnv) (Z.lt hnv (Z.pow 2 64))),
    forall (NTH : eq (nthN slot (d_h d2) h_empty) {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (LA2 LBL2 : list block),
    forall (HP2 : RHEAP st2 (app (ac_lb F) (app LA2 LBL2)) m2),
    forall (PVR : and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))),
    forall (PR02 : presS F (S_A15_lib.W15S F) m m2),
    forall (A2 : Z),
    forall (C1 : Z.lt 0 A2),
    forall (C2 : eq (Z.modulo A2 16) 0),
    forall (C3 : Z.le 0 16400),
    forall (C4 : Z.le (Z.add A2 16400) ATOP),
    forall (C5 : or (Z.le (Z.add A2 16400) 65536) (Z.le 1667072 A2)),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (m3 : forall _ : bv 64, option (bv 8)),
    forall (c3 : vmc),
    forall (MF23 : mf 0 d2 d3),
    forall (ILEN : Z.le (zlength inb) 8192),
    forall (PR23 : presS F (winVS F) m2 m3),
    forall (LC03 : rw_cells psegsS m3 (Z.sub (ac_sp F) 336) (cons (CB 112 l0) nil)),
    forall (N3 : rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) 336) 112) (cons (C8 (Z_to_bv 64 hnv)) nil)),
    forall (LC23 : rw_cells psegsS m3 (Z.add (Z.add (Z.sub (ac_sp F) 336) 112) 8) (cons (CB 112 l2) nil)),
    forall (SV3 : rw_cells psegsS m3 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (map C8 sv)),
    forall (P : list (bv 8)),
    forall (oc : N),
    forall (c4 : vmc),
    forall (b : Z),
    forall (d5 : dstate bptr zt zobj),
    forall (c5 : vmc),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (MU4 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m3 m4),
    forall (WM4 : wmono psegsS m3 m4),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU45 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m4 m5),
    forall (WM45 : wmono psegsS m4 m5),
    forall (MF35 : mf 0 d3 d5),
    forall (DI5 : dinv d5),
    forall (PR34 : presS F (fun a : Z => and (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) 16) a) (Z.lt a (Z.add (Z.add (ac_sp F) S_V_OFF) 24))) m3 m4),
    forall (PR45 : presS F (fun a : Z => and (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) 16) a) (Z.lt a (Z.add (Z.add (ac_sp F) S_V_OFF) 24))) m4 m5),
    forall (EH5 : eq (d_h d5) (d_h d2)),
    forall (PWS5 : eq (nthN slot (pws c5) 0) pv),
    forall (PVPOS : Z.lt 0 pv),
    forall (PVTOP : Z.le (Z.add pv 112) ATOP),
    forall (pz : bptr),
    forall (Az tz : Z),
    forall (INZ : In (pair (pair pz Az) tz) (lib_arena LA2)),
    forall (EPZ : eq pv (Z.add Az 16)),
    forall (TPZ : Z.le (Z.add pv 112) (Z.add Az tz)),
    forall (INZL : In (pair (pair pz Az) tz) (app (ac_lb F) (app LA2 LBL2))),
    forall (Q4 : Z.le (Z.add Az tz) ATOP),
    forall (Q5 : or (Z.le (Z.add Az tz) 65536) (Z.le 1667072 Az)),
    forall (PSL : Z.le (Z.add PDSL_STATICS 24) 140735332483072),
    forall (PSI : and (Z.le 65536 PDSL_STATICS) (Z.le (Z.add PDSL_STATICS 24) 1667072)),
    forall (FLR : and (Z.le 0 (Z.modulo (u8_val c4 P) 5)) (Z.lt (Z.modulo (u8_val c4 P) 5) 5)),
    forall (OCR : and (Z.le 0 (Z.modulo (TakeModelS.u16_val c3 P) 16385)) (Z.lt (Z.modulo (TakeModelS.u16_val c3 P) 16385) 16385)),
    forall (INL0 : Z.le 0 (zlength inb)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU56 : munch (cons (pair pv (Z.add pv 12)) (cons (pair (Z.add pv 24) (Z.add pv 36)) nil)) m5 m6),
    forall (WM56 : wmono psegsS m5 m6),
    forall (EW : eq (N.modulo (Z.to_N b) 5) (Z.to_N (Z.modulo (u8_val c4 P) 5))),
    forall (OCE : eq (Z.of_N oc) (Z.modulo (TakeModelS.u16_val c3 P) 16385)),
    forall (AN5 : Z.lt (Z.add (d_alloc_n d5) inflate_sitePS.ZIF_TICKS_S) (Z.pow 2 31)),
    forall (ist' : inflate_state),
    forall (zr : ZRet),
    forall (hd' : GzHeader.gz_header),
    forall (d6 : dstate bptr zt zobj),
    forall (st6 : PState),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : bv 64),
    forall (FR6 : bvmap 5 (bv 64)),
    forall (fc6 : bv 32),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (nb : list (prod N (prod bptr Z))),
    forall (junk' : list (bv 8)),
    forall (FRM6 : frm0 fc6),
    forall (RCL : Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)),
    forall (RCH : Z.lt (zr_rc zr) (Z.pow 2 31)),
    forall (ED6 : eq d6 (sd_alloc_n (sd_blocks d5 (app nb (d_blocks d5))) (d_alloc_n d6))),
    forall (AN6L : Z.le (d_alloc_n d5) (d_alloc_n d6)),
    forall (AN6H : Z.le (d_alloc_n d6) (Z.add (d_alloc_n d5) inflate_sitePS.ZIF_TICKS_S)),
    forall (NBR : forall (b : N) (_ : In b (map fst nb)), and (Z.le (d_alloc_n d5) (Z.of_N b)) (Z.lt (Z.of_N b) (d_alloc_n d6))),
    forall (NDN : List.NoDup (map fst nb)),
    forall (MC7 : MemInvSc librep hp F (let d2 := inflate_sitePS.hd_put_sync_dS (is_head ist) hd' d6 in sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})) st6 m7 c5),
    forall (PR67 : presS F (winVS F) m6 m7),
    forall (SCO7 : rw_cells psegsS m7 (Z.add PDSL_STATICS 16) (cons (C8 (wz (Z.add A2 16))) nil)),
    forall (CNL : Z.le (-4) (zr_consumed zr)),
    forall (CNH : Z.le (zr_consumed zr) (zlength inb)),
    forall (OUTL : Z.le (zlength (zr_output zr)) (Z.of_N oc)),
    forall (OUTB : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (AI7 : rw_cells psegsS m7 (Z.add (nthN slot (pws c5) 0) 8) (cons (Cells.C4 (wz (Z.sub (zlength inb) (zr_consumed zr)))) nil)),
    forall (AO7 : rw_cells psegsS m7 (Z.add (nthN slot (pws c5) 0) 32) (cons (Cells.C4 (wz (Z.sub (Z.of_N oc) (zlength (zr_output zr))))) nil)),
    forall (OUTC : rw_cells psegsS m7 (Z.add A2 16) (cons (CB (Datatypes.length (zr_output zr)) (to_bytes (zr_output zr))) (cons (CB (Z.to_nat (Z.sub (Z.of_N oc) (zlength (zr_output zr)))) junk') nil))),
    forall (HLOC : GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP)),
    forall (RM2 : Z.lt (Z.add (d_alloc_n d) 64) (Z.pow 2 31)),
    implM psegsS (bindD (ZArmsGen.hd_put_sync (is_head ist) hd') (fun _ : unit => bindD (ZArmsGen.hstore slot K_INF (ZO_inf (zr_strm zr) ist') hnv) (fun _ : unit => bindD (znote ps_so set_so_ps (app (s "inf_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (ZArmsGen.inf_flushes (N.modulo (Z.to_N b) 5))) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.of_N oc)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (fun _ : unit => bindD (zreport ps_so set_so_ps (s "inf_push") (zr_rc zr) (zr_output zr)) (fun _ : unit => bindD (ZArmsGen.note_counters ps_so set_so_ps (zr_strm zr)) (fun _ : unit => bindD (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr)) (fun _ : unit => bindD (ZArmsGen.report_ihdr ps_so set_so_ps (s "hdr")) (fun _ : unit => bindD (ZArmsD.keepD raw_malloc raw_free K_RAW (zr_output zr)) (fun _ : unit => ret (if orb (Z.eqb (zr_rc zr) Z_OK) (Z.eqb (zr_rc zr) Z_STREAM_END) then DSL_OK else DSL_LIBERR))))))))) d6) st6 (arm_postS librep hp F 20 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S_A20_RET_INF) (wz (Z.sub (ac_sp F) 336)) (wz (ac_gp F)) (wz RATP) t0' t1' t2' (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) (wz (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (nthN slot (pws c5) 0)) s3 (Z_to_bv 64 (Z.of_N oc)) s5 (Z_to_bv 64 (ZArmsGen.inf_flushes (N.modulo (Z.to_N b) 5))) (Z_to_bv 64 PDSL_STATICS) s8 s9 s10 s11 t3' t4' t5' t6') FR6 (Z_to_bv 64 S_A20_RET_INF) fc6 None m7 (seg_rom psegsS)).
  Proof using CUR_CNT HPUT_S KEEPC KFILE KILL_S LR_FRAME LR_INF_MSG LR_RIH LR_VM MSG NOTE REPORT RIH TW.
    intros F d s3 s5 s8 s9 s10 s11 sv m AOK LSV ALO ARS ATR AB47 INB AL AH RM3 EVO SPD16 LA LBL l0 l2 slot hnv z ist d2 st2 m2 pv MF2 SLT HNR NTH LA2 LBL2 HP2 PVR PR02 A2 C1 C2 C3 C4 C5 inb d3 m3 c3 MF23 ILEN PR23 LC03 N3 LC23 SV3 P oc c4 b d5 c5 m4 MU4 WM4 m5 MU45 WM45 MF35 DI5 PR34 PR45 EH5 PWS5 PVPOS PVTOP pz Az tz INZ EPZ TPZ INZL Q4 Q5 PSL PSI FLR OCR INL0 m6 MU56 WM56 EW OCE AN5 ist' zr hd' d6 st6 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR6 fc6 m7 nb junk' FRM6 RCL RCH ED6 AN6L AN6H NBR NDN MC7 PR67 SCO7 CNL CNH OUTL OUTB AI7 AO7 OUTC HLOC RM2.
         
        eapply (S_A15_lib.implMD_run_bindS (ZArmsGen.hd_put_sync (is_head ist) hd')
                  (fun d0 => (tt, inflate_sitePS.hd_put_sync_dS (is_head ist) hd' d0)));
          [intros st0; unfold ZArmsGen.hd_put_sync, inflate_sitePS.hd_put_sync_dS; destruct (is_head ist =? 0);
           first [reflexivity]|].
        cbn [fst snd].
        unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind.
        rewrite PWS5 in *.
         
        assert (KEEP37 : forall A cs, rw_cells psegsS m3 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                           rw_cells psegsS m7 A cs).
        { intros A cs H HA HB.
          assert (H4 : rw_cells psegsS m4 A cs) by (eapply rw_cells_transport; [exact H| exact MU4| exact WM4| cbn; split; [lia| exact I]]).
          assert (H5 : rw_cells psegsS m5 A cs) by (eapply rw_cells_transport; [exact H4| exact MU45| exact WM45| cbn; split; [lia| exact I]]).
          assert (H6 : rw_cells psegsS m6 A cs).
          { eapply rw_cells_transport; [exact H5| exact MU56| exact WM56|]. cbn.
            clear - HA HB EVO EPZ TPZ Q4 AL ALO ARS. unfold ARM_STACK_S in *. first [lia]. }
          eapply PA_hnO.rw_cells_presS_keepO; [exact H6| exact PR67| | |].
          - clear - HA. unfold S_DS_FRAME. lia.
          - clear - HB EVO AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. first [lia].
          - intros a Ha X. unfold winVS in X. clear - Ha X HB. lia. }
        pose proof (KEEP37 _ _ N3 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as N7.
        pose proof (KEEP37 _ _ LC03 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC07.
        pose proof (KEEP37 _ _ LC23 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC27.
        pose proof (KEEP37 _ _ SV3 ltac:(unfold S_DS_SAVES_OFF; lia)
                      ltac:(rewrite cells_size_map_C8_20S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia)) as SV7.
         
        assert (ZOL0 : 0 <= zlength (zr_output zr)) by (unfold zlength; lia).
        assert (OCB : Z.of_N oc <= 16384) by (rewrite OCE; clear - OCR; lia).
        apply PA_fr_lib.implM_prefix'.
        eapply (s20_s5 _ (ac_sp F - 336) pv hnv (zlength inb) (Z.of_N oc) (zlength inb - zr_consumed zr)
                  (Z.of_N oc - zlength (zr_output zr)) (ZArmsGen.inf_flushes (Z.to_N b mod 5)) (wz (zr_rc zr)) m7 FR6 fc6).
        * lia.
        * clear - PVTOP AH. lia.
        * clear - AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
        * clear - AL ALO ARS ATR AB47 INB AH EVO. unfold ARM_STACK_S in *. lia.
        * clear - OUTL ZOL0 OCB. lia.
        * clear - OCB. lia.
        * clear - CNL CNH ILEN INL0. lia.
        * clear - ILEN INL0. lia.
        * pose proof (inf_flushes_range (u8_val c4 P mod 5) FLR) as FR5. rewrite <- EW in FR5.
          unfold Z_NO_FLUSH, Z_TREES in FR5. clear - FR5. lia.
        * exact N7.
        * exact AI7.
        * exact AO7.
        * replace (Z.of_N oc - (Z.of_N oc - zlength (zr_output zr))) with (zlength (zr_output zr)) by lia.
          apply evt_done.
           
          set (D7 := sd_h (inflate_sitePS.hd_put_sync_dS (is_head ist) hd' d6)
                       (set_nthN slot (d_h (inflate_sitePS.hd_put_sync_dS (is_head ist) hd' d6))
                          {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})) in *.
          assert (EOB7 : d_out_bytes D7 = d_out_bytes d5).
          { subst D7. rewrite ED6. unfold inflate_sitePS.hd_put_sync_dS. destruct (is_head ist =? 0); reflexivity. }
          assert (MF05 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0) d d5).
          { eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| gzt; lia| lia]| exact MF35| gzt; lia| lia]. }
          assert (OB7 : d_out_bytes D7 + 239 < 2^63).
          { rewrite EOB7. pose proof (mf_out_bytes _ _ _ MF05) as OBH. gzt. clear - OBH RM3. lia. }
          assert (WBR : -2^31 <= WB_OF hnv < 2^31).
          { unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
            pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)) as L0. clear - L0. lia. }
          pose proof (inf_flushes_range (u8_val c4 P mod 5) FLR) as FR5. rewrite <- EW in FR5. unfold Z_NO_FLUSH, Z_TREES in FR5.
           
          eapply implMD_bind.
          { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) D7 st6 m7 c5 ZF_inf_push_wb _
                      [PA_i (WB_OF hnv); PA_i (ZArmsGen.inf_flushes (Z.to_N b mod 5)); PA_lu (zlength inb); PA_lu (Z.of_N oc);
                       PA_i (zr_rc zr); PA_lu (zlength inb - zr_consumed zr)] S_A20_FMT_PUSH [] []).
            - exact AOK.
            - exact MC7.
            - apply rw_cells_nil20S. clear - AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
            - exact SPD16.
            - unfold S_DS_FRAME; lia.
            - assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
              clear - ND AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *.
              first [lia].
            - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil20S.
              clear - AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - vm_compute; reflexivity.
            - cbn [note_siteGS.args_static_S Pf_iface.args_static app].
              split; [apply S_A15_lib.arg_i_ofS; exact WBR|].
              split; [apply S_A15_lib.arg_i_ofS; clear - FR5; lia|].
              split; [apply arg_lu_of20; clear - ILEN INL0; lia|].
              split; [apply arg_lu_of20; clear - OCB; lia|].
              split; [apply S_A15_lib.arg_i_ofS; clear - RCL RCH; lia|].
              split; [apply arg_lu_of20; clear - CNL CNH ILEN INL0; lia| exact I].
            - unfold nl. apply A_ipushL.zline_inf_push; clear - WBR FR5 ILEN INL0 OCB RCL RCH CNL CNH; lia.
            - unfold ZF_inf_push_wb; vm_compute; reflexivity.
            - apply push_line20_len.
            - apply push_line20_bytes.
            - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia.
            - exact OB7.
            - exact FRM6. }
          cbv beta. intros [] d8 st8 ms8 PO8.
          destruct PO8 as (o0 & o1 & o2 & y0' & y1' & y2' & y3' & y4' & y5' & y6' & y7' & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FRM8 & Ed8
                           & MC8 & FC8 & PR78 & MU78 & WM78).
          cbn [snd] in Ed8, MC8. subst d8.
          rewrite (ret_pc_even S_A20_RET_NOTE) by (unfold S_A20_RET_NOTE; cbn; lia).
           
          assert (SOF : PDSL_STATICS + 24 <= AddrPS.d___stdout_FILE \/ AddrPS.d___stdout_FILE + 232 <= PDSL_STATICS + 8)
            by (first [left; apply Zle_bool_imp_le; vm_compute; reflexivity| right; apply Zle_bool_imp_le; vm_compute; reflexivity]).
          assert (SOB : PDSL_STATICS + 24 <= (addr! (AddrPS.d_stdout__buf + 0x8))
                        \/ (addr! (AddrPS.d_stdout__buf + 0x8)) + 1024 <= PDSL_STATICS + 8)
            by (first [left; apply Zle_bool_imp_le; vm_compute; reflexivity| right; apply Zle_bool_imp_le; vm_compute; reflexivity]).
          assert (IMI : AddrPS.img_lo <= AddrPS.d___stdout_FILE /\ AddrPS.d___stdout_FILE + 232 <= AddrPS.img_hi
                        /\ AddrPS.img_lo <= (addr! (AddrPS.d_stdout__buf + 0x8)) /\ (addr! (AddrPS.d_stdout__buf + 0x8)) + 1024 <= AddrPS.img_hi)
            by (repeat split; apply Zle_bool_imp_le; vm_compute; reflexivity).
          assert (IMT : AddrPS.img_hi <= 140735332483072) by (apply Zle_bool_imp_le; vm_compute; reflexivity).
           
          assert (SCO8 : rw_cells psegsS m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { eapply rw_cells_transport; [exact SCO7| exact MU78| exact WM78|]. cbn.
            clear - SOF SOB PSI PSL EVO AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *.
            first [lia]. }
          assert (OUTL0 : Z.of_nat (length (to_bytes (zr_output zr))) = zlength (zr_output zr))
            by (unfold zlength; rewrite PA_fr_lib.to_bytes_length; reflexivity).
          assert (OUT8 : bytes_at psegsS m8 (A2 + 16) (to_bytes (zr_output zr))).
          { pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) OUTC) as [OC1 _].
            eapply rw_cells_bytes_at in OC1. cbn [cells_bytes cbytes] in OC1. rewrite app_nil_r in OC1.
            eapply bytes_at_transport; [exact OC1| exact MU78|]. unfold note_siteGS.noteW_GS. cbn [disjoint_from]. rewrite OUTL0.
            clear - OUTL0 OUTL OCB ZOL0 C1 C2 C3 C4 C5 IMI IMT EVO AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *.
            first [lia]. }
           
          assert (PC5 : d_pc d5 <= d_fe d5)
            by (pose proof (mf_pc _ _ _ MF35) as Y1; pose proof (mf_fe _ _ _ MF35) as Y2; clear - Y1 Y2; lia).
          assert (MF57 : mf 2 d5 D7).
          { subst D7. rewrite ED6. unfold inflate_sitePS.hd_put_sync_dS. unfold inflate_sitePS.ZIF_TICKS_S in AN6L, AN6H.
            clear - AN6L AN6H PC5.
            destruct (is_head ist =? 0); constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
          assert (MF07 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 2) d D7) by (eapply mf_trans; [exact MF05| exact MF57| gzt; lia| lia]).
          set (l1 := s "inf_push wb=" ++ _) in *.
          assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply push_line20_len).
          assert (PC7 : d_pc D7 <= d_fe D7)
            by (pose proof (mf_pc _ _ _ MF07) as Y1; pose proof (mf_fe _ _ _ MF07) as Y2; clear - Y1 Y2; lia).
          assert (MF08 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 2 + 1) d (note_siteGS.vnote_d_S true l1 D7)).
          { eapply mf_trans; [exact MF07| apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PC7]| gzt; lia| lia]. }
          assert (OB8 : d_out_bytes (note_siteGS.vnote_d_S true l1 D7) + 239 * 6 < 2^63).
          { pose proof (mf_out_bytes _ _ _ MF08) as OBH. gzt. clear - OBH RM3. lia. }
           
          assert (KEEP78 : forall A cs, rw_cells psegsS m7 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                             rw_cells psegsS m8 A cs).
          { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR78| | |].
            - clear - HA. unfold S_DS_FRAME. lia.
            - clear - HB EVO AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - intros a Ha X. unfold winVS in X. clear - Ha X HB. lia. }
          pose proof (KEEP78 _ _ N7 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as N8.
          pose proof (KEEP78 _ _ LC07 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC08.
          pose proof (KEEP78 _ _ LC27 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC28.
          pose proof (KEEP78 _ _ SV7 ltac:(unfold S_DS_SAVES_OFF; clear; lia)
                        ltac:(rewrite cells_size_map_C8_20S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; clear; lia)) as SV8.
           
          apply PA_fr_lib.implM_prefix'.
          eapply (s20_s6 _ (A2 + 16) m8 FR8 fc8); [clear - C1 C4 AH; lia| exact SCO8|].
          apply evt_done.
          eapply implMD_bind.
          { assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
            eapply (REPORT librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) (note_siteGS.vnote_d_S true l1 D7) st8 m8 _
                      (s "inf_push") (zr_output zr) S_A20_STR_PUSH (A2 + 16) (zr_rc zr) []).
            - exact AOK.
            - exact MC8.
            - apply rw_cells_nil20S. clear - AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
            - exact SPD16.
            - unfold S_DS_FRAME; lia.
            - clear - ND AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - vm_compute; reflexivity.
            - cbn. lia.
            - clear - RCL RCH. lia.
            - exact OUTB.
            - unfold u8ro. first [exact OUT8].
            - clear - C1 C4 AH. lia.
            - clear - C1 C4 AH OUTL OCB ZOL0. lia.
            - clear - OB8. lia.
            - exact FRM8. }
          cbv beta. intros [] d9 st9 ms9 PO9.
          destruct PO9 as (o0' & o1' & o2' & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & o3' & o4' & o5' & o6' & FR9 & fc9 & m9 & -> & FRM9
                           & Ed9 & MC9 & FC9 & PR89 & MU89 & WM89).
          cbn [snd] in Ed9, MC9. subst d9.
          rewrite (ret_pc_even S_A20_RET_REPORT) by (unfold S_A20_RET_REPORT; cbn; lia).
          set (lr := firstn 239 (report_line (s "inf_push") (zr_rc zr) (zr_output zr))) in *.
          set (D9 := PA_model.vnote_d true lr (PA_model.vnote_d true l1 D7)) in *.
          lazymatch type of MC9 with MemInvSc _ _ _ _ _ _ ?cc => set (c9 := cc) in MC9 end.
          assert (EH6 : d_h d6 = d_h d5) by (rewrite ED6; reflexivity).
          assert (EH9 : d_h D9 = set_nthN slot (d_h d2) {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
          { assert (EH97 : d_h D9 = d_h D7).
            { subst D9. pose proof (PA_model.vnote_d_same true lr (PA_model.vnote_d true l1 D7)) as (_ & X1 & _).
              pose proof (PA_model.vnote_d_same true l1 D7) as (_ & X2 & _). rewrite X1, X2. reflexivity. }
            rewrite EH97. subst D7. cbn [d_h sd_h].
            assert (EHP : d_h (inflate_sitePS.hd_put_sync_dS (is_head ist) hd' d6) = d_h d2).
            { unfold inflate_sitePS.hd_put_sync_dS. destruct (is_head ist =? 0); cbn [d_h sd_t]; congruence. }
            rewrite EHP. reflexivity. }
          assert (NTH9 : h_p (nthN slot (d_h D9) h_empty) = Some (ZO_inf (zr_strm zr) ist')).
          { rewrite EH9, nthN_set_back20; [reflexivity|]. rewrite NTH. unfold h_empty. discriminate. }
          assert (PWS9 : nthN slot (pws c9) 0 = pv) by (unfold pws; change (mv_h c9) with (mv_h c5); exact PWS5).
          destruct (CUR_CNT F D9 st9 m9 c9 slot (zr_strm zr) ist' AOK MC9 SLT NTH9) as (TI & TO & DT & AD & TIR & TOR & ADR & DTR).
          rewrite PWS9 in TI, TO, DT, AD.
           
          assert (KEEP89 : forall A cs, rw_cells psegsS m8 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                             rw_cells psegsS m9 A cs).
          { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR89| | |].
            - clear - HA. unfold S_DS_FRAME. lia.
            - clear - HB EVO AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - intros a Ha X. unfold winVS in X. clear - Ha X HB. lia. }
          pose proof (KEEP89 _ _ N8 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as N9.
          pose proof (KEEP89 _ _ LC08 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC09.
          pose proof (KEEP89 _ _ LC28 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC29.
          pose proof (KEEP89 _ _ SV8 ltac:(unfold S_DS_SAVES_OFF; clear; lia)
                        ltac:(rewrite cells_size_map_C8_20S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; clear; lia)) as SV9.
           
          apply PA_fr_lib.implM_prefix'.
          eapply (s20_s7 _ pv (zs_data_type (zr_strm zr)) (Z_to_bv 64 (zs_total_in (zr_strm zr)))
                    (Z_to_bv 64 (zs_total_out (zr_strm zr))) (Z_to_bv 64 (zs_adler (zr_strm zr))) m9 FR9 fc9);
            [lia| clear - PVTOP AH; lia| exact DTR| exact TI| exact TO| exact DT| exact AD|].
          apply evt_done.
           
          assert (LLR : zlength lr <= 239).
          { subst lr. unfold zlength. rewrite firstn_length.
            match goal with |- context [Nat.min 239 ?x] => pose proof (Nat.le_min_l 239 x) as Y end. clear - Y. lia. }
          assert (PC8 : d_pc (PA_model.vnote_d true l1 D7) <= d_fe (PA_model.vnote_d true l1 D7))
            by (pose proof (mf_pc _ _ _ MF08) as Y1; pose proof (mf_fe _ _ _ MF08) as Y2; clear - Y1 Y2; lia).
          assert (MF09 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 2 + 1 + 1) d D9).
          { eapply mf_trans; [exact MF08| apply PA_model.vnote_d_mf; [exact LLR| exact PC8]| gzt; lia| lia]. }
          assert (OB9 : d_out_bytes D9 + 239 * 5 < 2^63).
          { pose proof (mf_out_bytes _ _ _ MF09) as OBH. gzt. clear - OBH RM3. lia. }
           
          unfold ZArmsGen.note_counters.
          eapply implMD_bind.
          { assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
            eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) D9 st9 m9 c9 ZF_tin _
                      [PA_lu (zs_total_in (zr_strm zr)); PA_lu (zs_total_out (zr_strm zr)); PA_lu (zs_adler (zr_strm zr));
                       PA_i (zs_data_type (zr_strm zr))] S_A20_FMT_CNT [] []).
            - exact AOK.
            - exact MC9.
            - apply rw_cells_nil20S. clear - AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
            - exact SPD16.
            - unfold S_DS_FRAME; lia.
            - clear - ND AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil20S.
              clear - AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - vm_compute; reflexivity.
            - cbn [note_siteGS.args_static_S Pf_iface.args_static app].
              split; [apply arg_lu_of20; exact TIR|].
              split; [apply arg_lu_of20; exact TOR|].
              split; [apply arg_lu_of20; exact ADR|].
              split; [apply S_A15_lib.arg_i_ofS; exact DTR| exact I].
            - unfold nl. first [apply A_notecntL.zline_tin; assumption].
            - unfold ZF_tin; vm_compute; reflexivity.
            - apply cnt_line20_len.
            - apply cnt_line20_bytes.
            - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia.
            - clear - OB9. lia.
            - exact FRM9. }
          cbv beta. intros [] d10 st10 ms10 PO10.
          destruct PO10 as (u0 & u1 & u2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & u3 & u4 & u5 & u6 & FR10 & fc10 & m10 & -> & FRM10
                            & Ed10 & MC10 & FC10 & PR910 & MU910 & WM910).
          cbn [snd] in Ed10, MC10. subst d10.
          rewrite (ret_pc_even S_A20_RET_CNT) by (unfold S_A20_RET_CNT; cbn; lia).
          set (lc := s "  tin=" ++ _) in *.
          set (D10 := PA_model.vnote_d true lc D9) in *.
          lazymatch type of MC10 with MemInvSc _ _ _ _ _ _ ?cc => set (c10 := cc) in MC10 end.
          assert (EH10 : d_h D10 = d_h D9) by (subst D10; exact (proj1 (proj2 (PA_model.vnote_d_same true lc D9)))).
          assert (NTH10 : nthN slot (d_h D10) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
          { rewrite EH10, EH9, nthN_set_back20; [reflexivity|]. rewrite NTH. unfold h_empty. discriminate. }
          assert (PWS10 : nthN slot (pws c10) 0 = pv) by (unfold pws; change (mv_h c10) with (mv_h c5); exact PWS5).
          pose proof MC10 as (LA10 & LBL10 & V10 & REL10 & WF10 & CH10 & SCR10 & HP10 & CB10 & LR10 & AEF10 & SO10 & PAY10 & CFG10 & IB110
                              & IB210 & IB310 & ERR10 & UP10 & UR10 & SYS10 & SB10 & MEMI10 & ST10 & AUX10 & GZ10).
          destruct (LR_INF_MSG _ _ _ _ _ _ _ _ _ _ _ LR10 HP10 SLT NTH10) as (ma & ZM & MAC & MAL).
          rewrite PWS10 in MAC, MAL.
           
          assert (LLC : 1 <= zlength lc <= 239) by (subst lc; apply cnt_line20_len).
          assert (PC9 : d_pc D9 <= d_fe D9)
            by (pose proof (mf_pc _ _ _ MF09) as Y1; pose proof (mf_fe _ _ _ MF09) as Y2; clear - Y1 Y2; lia).
          assert (MF010 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 2 + 1 + 1 + 1) d D10).
          { eapply mf_trans; [exact MF09| apply PA_model.vnote_d_mf; [clear - LLC; lia| exact PC9]| gzt; lia| lia]. }
          assert (OB10 : d_out_bytes D10 + 239 * 4 < 2^63).
          { pose proof (mf_out_bytes _ _ _ MF010) as OBH. gzt. clear - OBH RM3. lia. }
          assert (KEEP910 : forall A cs, rw_cells psegsS m9 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                              rw_cells psegsS m10 A cs).
          { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR910| | |].
            - clear - HA. unfold S_DS_FRAME. lia.
            - clear - HB EVO AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - intros a Ha X. unfold winVS in X. clear - Ha X HB. lia. }
          pose proof (KEEP910 _ _ N9 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as N10.
          pose proof (KEEP910 _ _ LC09 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC010.
          pose proof (KEEP910 _ _ LC29 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC210.
          pose proof (KEEP910 _ _ SV9 ltac:(unfold S_DS_SAVES_OFF; clear; lia)
                        ltac:(rewrite cells_size_map_C8_20S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; clear; lia)) as SV10.
           
          apply PA_fr_lib.implM_prefix'.
          eapply (s20_s8 _ m10 FR10 fc10).
          apply evt_done.
          eapply implMD_bind.
          { assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
            eapply (MSG librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) D10 st10 m10 c10 (zr_strm zr) pv ma []).
            - exact AOK.
            - exact MC10.
            - apply rw_cells_nil20S. clear - AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
            - exact SPD16.
            - unfold S_DS_FRAME; lia.
            - clear - ND AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - exact ZM.
            - exact MAC.
            - exact MAL.
            - lia.
            - clear - PVTOP AL ALO. first [lia].
            - clear - OB10. lia.
            - exact FRM10. }
          cbv beta. intros [] d11 st11 ms11 PO11.
          destruct PO11 as (g0 & g1 & g2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & FR11 & fc11 & m11 & -> & FRM11
                            & Ed11 & MC11 & FC11 & PR1011 & MU1011 & WM1011).
          cbn [snd] in Ed11, MC11. subst d11.
          rewrite (ret_pc_even S_A20_RET_MSG) by (unfold S_A20_RET_MSG; cbn; lia).
          set (D11 := PA_model.vnote_d true (note_msg_siteOS.nm_linePS (zr_strm zr)) D10) in *.
          lazymatch type of MC11 with MemInvSc _ _ _ _ _ _ ?cc => set (c11 := cc) in MC11 end.
          assert (LLM : zlength (note_msg_siteOS.nm_linePS (zr_strm zr)) <= 239).
          { unfold note_msg_siteOS.nm_linePS. destruct (zs_msg (zr_strm zr) =? MSG_NULL).
            - vm_compute. discriminate.
            - unfold zlength. rewrite firstn_length.
              match goal with |- context [Nat.min 239 ?x] => pose proof (Nat.le_min_l 239 x) as Y end. clear - Y. lia. }
          assert (PC10 : d_pc D10 <= d_fe D10)
            by (pose proof (mf_pc _ _ _ MF010) as Y1; pose proof (mf_fe _ _ _ MF010) as Y2; clear - Y1 Y2; lia).
          assert (MF011 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 2 + 1 + 1 + 1 + 1) d D11).
          { eapply mf_trans; [exact MF010| apply PA_model.vnote_d_mf; [exact LLM| exact PC10]| gzt; lia| lia]. }
          assert (OB11 : d_out_bytes D11 + 239 * 4 < 2^63).
          { pose proof (mf_out_bytes _ _ _ MF011) as OBH. gzt. clear - OBH RM3. lia. }
           
          apply PA_fr_lib.implM_prefix'.
          eapply (s20_s9 _ m11 FR11 fc11).
          apply evt_done.
          eapply implMD_bind.
          { assert (RD : (report_ihdr_siteS.S_RIH_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in RD.
            eapply (RIH librep hp LR_FRAME LR_VM LR_RIH TW F (ac_sp F - 336) D11 st11 m11 c11 []).
            - exact AOK.
            - exact MC11.
            - apply rw_cells_nil20S. clear - AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
            - exact SPD16.
            - unfold S_DS_FRAME; lia.
            - clear - RD AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - clear - OB11. lia.
            - exact FRM11. }
          cbv beta. intros [] d12 st12 ms12 PO12.
          destruct PO12 as (k0 & k1 & k2 & n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & k3 & k4 & k5 & k6 & FR12 & fc12 & m12 & -> & FRM12
                            & Ed12 & MC12 & FC12 & PR1112 & MU1112 & WM1112).
          cbn [snd] in Ed12, MC12. subst d12.
          rewrite (ret_pc_even S_A20_RET_RIH) by (unfold S_A20_RET_RIH; cbn; lia).
          set (D12 := report_ihdr_siteS.vnotes_d_S (RihLinesS.rih_lines (d_t D11)) D11) in *.
          lazymatch type of MC12 with MemInvSc _ _ _ _ _ _ ?cc => set (c12 := cc) in MC12 end.
          destruct (rih_lines_ok20 (d_t D11)) as [RLF RLN].
          assert (PC11 : d_pc D11 <= d_fe D11)
            by (pose proof (mf_pc _ _ _ MF011) as Y1; pose proof (mf_fe _ _ _ MF011) as Y2; clear - Y1 Y2; lia).
          assert (MF012 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 2 + 1 + 1 + 1 + 1 + 4) d D12).
          { eapply mf_mono; [eapply mf_trans; [exact MF011| exact (vnotes_mf20 _ _ RLF PC11)| gzt; lia| lia]| clear - RLN; lia]. }
          assert (EH12 : d_h D12 = d_h D9).
          { subst D12. rewrite vnotes_h20. subst D11. rewrite (proj1 (proj2 (PA_model.vnote_d_same _ _ _))). exact EH10. }
           
          pose proof MC12 as NLX. apply MemInvSc_NL in NLX. destruct NLX as (LAk & LBLk & NLk & LRk).
           
          assert (TRS : forall mA mB, munch (note_siteGS.noteW_GS F (ac_sp F - 336)) mA mB -> wmono psegsS mA mB ->
                          rw_cells psegsS mA (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] ->
                          bytes_at psegsS mA (A2 + 16) (to_bytes (zr_output zr)) ->
                          rw_cells psegsS mB (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]
                          /\ bytes_at psegsS mB (A2 + 16) (to_bytes (zr_output zr))).
          { intros mA mB MU WM SX BX. split.
            - eapply rw_cells_transport; [exact SX| exact MU| exact WM|]. cbn.
              clear - SOF SOB PSI PSL EVO AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - eapply bytes_at_transport; [exact BX| exact MU|]. unfold note_siteGS.noteW_GS. cbn [disjoint_from]. rewrite OUTL0.
              clear - OUTL0 OUTL OCB ZOL0 C1 C2 C3 C4 C5 IMI IMT EVO AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia. }
          destruct (TRS _ _ MU89 WM89 SCO8 OUT8) as [SCO9 OUT9].
          destruct (TRS _ _ MU910 WM910 SCO9 OUT9) as [SCO10 OUT10].
          destruct (TRS _ _ MU1011 WM1011 SCO10 OUT10) as [SCO11 OUT11].
          destruct (TRS _ _ MU1112 WM1112 SCO11 OUT11) as [SCO12 OUT12].
           
          pose proof NLk as (Vk & RELk & WFk & CHk & SCRk & HPk & _).
          destruct SCRk as (T1k & T2k & T3k & T4k & LA0k & p1k & p2k & p3k & p4k & A1k & A2k & A3k & A4k & j1k & j2k & j3k & ELAk & SCCk
                            & J1k & J2k & J3k).
          pose proof (proj2 (proj1 (rw_cells_app psegsS _ _ [_] _) SCCk)) as SCCk2.
          pose proof (proj1 (proj1 (rw_cells_app psegsS _ _ [_] _) SCCk2)) as SCk2.
          change (Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1k + 16))])) with 8 in SCk2.
          replace (PDSL_STATICS + 8 + 8) with (PDSL_STATICS + 16) in SCk2 by lia.
          assert (IN2k : In (p2k, A2k, 16400) (ac_lb F ++ LAk ++ LBLk)).
          { rewrite ELAk. apply in_or_app; right; apply in_or_app; left; apply in_or_app; right. right; right; left; reflexivity. }
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPk IN2k) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
          assert (EA2 : A2k = A2).
          { pose proof (P_infO_lib.rw_cells_C8_eqO m12 (PDSL_STATICS + 16) _ _ SCO12 SCk2) as EW2.
            apply (f_equal (@bv_unsigned 64)) in EW2. rewrite !unsigned_lit in EW2 by (clear - C1 C4 G1 G4 AH; lia).
            clear - EW2. lia. }
           
          assert (DI6 : dinv d6).
          { rewrite ED6. unfold inflate_sitePS.ZIF_TICKS_S in AN6L, AN6H. unfold inflate_sitePS.ZIF_TICKS_S in AN5.
            apply P_infpush_lib.dinv_hookS; [exact DI5| | clear - AN6L AN6H AN5; lia].
            apply (P_infpush_lib.ids_ok_grant20 nb (d_blocks d5) (d_alloc_n d5) (d_alloc_n d6));
              [exact (di_ids _ DI5)| clear - AN6L; lia| exact NBR| exact NDN]. }
          assert (DIP : dinv (inflate_sitePS.hd_put_sync_dS (is_head ist) hd' d6)).
          { unfold inflate_sitePS.hd_put_sync_dS. destruct (is_head ist =? 0); [exact DI6| apply P_infpush_lib.dinv_sd_t20; exact DI6]. }
          assert (DI7 : dinv D7).
          { subst D7. apply S_A15_lib.hstore_dinvS; [exact DIP| reflexivity| unfold K_INF; lia| exact HNR]. }
          assert (DI8 : dinv (PA_model.vnote_d true l1 D7)) by (apply PA_model.vnote_d_dinv; [clear - LL1; lia| exact OB7| exact DI7]).
          assert (DI9 : dinv D9) by (subst D9; apply PA_model.vnote_d_dinv; [exact LLR| clear - OB8; lia| exact DI8]).
          assert (DI10 : dinv D10) by (subst D10; apply PA_model.vnote_d_dinv; [clear - LLC; lia| clear - OB9; lia| exact DI9]).
          assert (DI11 : dinv D11) by (subst D11; apply PA_model.vnote_d_dinv; [exact LLM| clear - OB10; lia| exact DI10]).
          assert (DI12 : dinv D12) by (subst D12; apply vnotes_dinv20; [exact RLF| clear - OB11 RLN; lia| exact DI11]).
           
          assert (KEEP1012 : forall A cs, rw_cells psegsS m10 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                               rw_cells psegsS m12 A cs).
          { intros A cs H HA HB.
            assert (HLO : ac_sp F - S_DS_FRAME <= A) by (clear - HA; unfold S_DS_FRAME; lia).
            assert (HHI : A + Z.of_nat (cells_size cs) <= 2^64) by (clear - HB EVO AL ALO ARS ATR AB47 INB AH; unfold ARM_STACK_S in *; lia).
            assert (HW : forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ winVS F a) by (intros a Ha X; unfold winVS in X; clear - Ha X HB; lia).
            eapply PA_hnO.rw_cells_presS_keepO; [| exact PR1112| exact HLO| exact HHI| exact HW].
            eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR1011| exact HLO| exact HHI| exact HW]. }
          pose proof (KEEP1012 _ _ N10 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as N12.
          pose proof (KEEP1012 _ _ LC010 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC012.
          pose proof (KEEP1012 _ _ LC210 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC212.
          pose proof (KEEP1012 _ _ SV10 ltac:(unfold S_DS_SAVES_OFF; clear; lia)
                        ltac:(rewrite cells_size_map_C8_20S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; clear; lia)) as SV12.
           
          apply PA_fr_lib.implM_prefix'.
          eapply (s20_s10 _ (A2 + 16) m12 FR12 fc12); [clear - C1 C4 AH; lia| exact SCO12|].
          apply evt_done.
          assert (NTH12 : nthN slot (d_h D12) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
          { rewrite EH12, EH9, nthN_set_back20; [reflexivity|]. rewrite NTH. unfold h_empty. discriminate. }
          assert (PWS12 : nthN slot (pws c12) 0 = pv).
          { unfold pws. subst c12. rewrite vnotes_vmc_h20. change (mv_h c11) with (mv_h c5). exact PWS5. }
           
          assert (LOCW : forall W a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.locale_tlsP a -> pclientS F W a).
          { intros W a Ha. right. right.
            destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kit_cells_imgP a (or_intror (or_intror Ha))) as (I1 & I2 & I3 & I4 & I5).
            split; [exact I1|]. intros [X|[X|[X|X]]]; [exact (I2 X)| exact (I3 X)| exact (I4 X)| exact (I5 X)]. }
          assert (LKP : forall W mA mB, presS F W mA mB -> GzLocaleP.LOCALE_OK psegsS mA (Z_to_bv 64 RATP) ->
                          GzLocaleP.LOCALE_OK psegsS mB (Z_to_bv 64 RATP)).
          { intros W mA mB PRx Hx. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.LOCALE_OK_magreeP (pclientS F W) mA mB PRx (LOCW W) Hx). }
          assert (HLOC5 : GzLocaleP.LOCALE_OK psegsS m5 (Z_to_bv 64 RATP)).
          { eapply LKP; [exact PR45|]. eapply LKP; [exact PR34|]. eapply LKP; [exact PR23|]. eapply LKP; [exact PR02| exact HLOC]. }
          assert (HLOC6 : GzLocaleP.LOCALE_OK psegsS m6 (Z_to_bv 64 RATP)).
          { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.LOCALE_OK_magreeP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.locale_tlsP m5 m6);
              [| intros a Ha; exact Ha| exact HLOC5].
            intros a Ha HC. apply (DrvAgree.magree_of_munch psegsS _ m5 m6 MU56 WM56 a Ha).
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kit_cells_imgP a (or_intror (or_intror HC))) as (IMG & _).
            cbn in IMG. unfold outside. repeat constructor; cbn;
              first [ clear - IMG Q5 EPZ TPZ; lia
                    | assert (PLo : 65536 <= RDriver_iface.PRELRO_LO) by (apply Zle_bool_imp_le; vm_compute; reflexivity);
                      assert (IHi : AddrPS.img_hi <= 1667072) by (apply Zle_bool_imp_le; vm_compute; reflexivity);
                      clear - IMG Q5 EPZ TPZ PLo IHi; lia ]. }
          assert (HLOC12 : GzLocaleP.LOCALE_OK psegsS m12 (Z_to_bv 64 RATP)).
          { eapply LKP; [exact PR1112|]. eapply LKP; [exact PR1011|]. eapply LKP; [exact PR910|]. eapply LKP; [exact PR89|].
            eapply LKP; [exact PR78|]. eapply LKP; [exact PR67| exact HLOC6]. }
          assert (HTK12 : d_alloc_n D12 + GzCloseM.GZCLOSE_TICKS_S < 2^31).
          { pose proof (mf_alloc_n _ _ _ MF012) as MA. unfold GzCloseM.GZCLOSE_TICKS_S in *. clear - MA RM2. lia. }
          eapply implMD_bind.
          { assert (KD : (keep_siteOS.KEEP_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in KD.
            eapply (KEEPC KILL_S HPUT_S KFILE LR_FRAME F (ac_sp F - 336) [] D12 st12 m12 c12 LAk LBLk K_RAW (zr_output zr) (A2 + 16)
                      (p2k, A2k, 16400) slot (zr_strm zr) ist' hnv pv).
            - exact AOK.
            - exact NLk.
            - exact LRk.
            - apply rw_cells_nil20S. clear - AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
            - exact SPD16.
            - unfold S_DS_FRAME; lia.
            - clear - KD AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - exact DI12.
            - exact (DinvKeepD.dinv_pc _ DI12).
            - left; reflexivity.
            - exact OUTB.
            - clear - OUTL OCB ZOL0. lia.
            - exact OUT12.
            - exact IN2k.
            - cbn [blk_addr fst snd]. clear - EA2. lia.
            - cbn [blk_addr blk_size fst snd]. clear - EA2 OUTL OCB ZOL0. lia.
            - unfold S_A20_RET_KEEP. vm_compute. reflexivity.
            - exact FRM12.
            - exact SLT.
            - exact NTH12.
            - exact PWS12.
            - exact HLOC12.
            - exact HTK12. }
          cbv beta. intros [] d13 st13 ms13 PO13.
          destruct PO13 as (ra13 & t0x & t1x & t2x & b0x & b1x & b2x & b3x & b4x & b5x & b6x & b7x & t3x & t4x & t5x & t6x & FR13 & fc13
                            & m13 & c13 & -> & FRM13 & MC13 & FC13 & PR1213 & DI13 & MF1213 & (ni3 & ai3 & no3 & ao3 & ZC13) & CLR13).
          cbn [snd] in MC13, DI13, MF1213, CLR13.
          rewrite (ret_pc_even S_A20_RET_KEEP) by (unfold S_A20_RET_KEEP; cbn; lia).
          apply implMD_ret.
           
          assert (WVW : forall a, winVS F a -> S_A15_lib.W15S F a) by exact (S_A15_lib.winVS_W15S F).
          assert (PR56 : presS F (S_A15_lib.W15S F) m5 m6).
          { apply (presS_munch20 F _ [(pv, pv + 12); (pv + 24, pv + 36)] m5 m6 MU56 WM56).
            intros a Ha HC.
            pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as NDA.
            assert (OUTZ : a < Az + 16 \/ Az + tz <= a -> outside [(pv, pv + 12); (pv + 24, pv + 36)] a)
              by (intros X; cbn; clear - X EPZ TPZ; split; [lia| split; [lia| exact I]]).
            apply OUTZ. unfold pclientS in HC.
            destruct HC as [[H1 _]|[H2|[H3 _]]].
            - clear - H1 EPZ TPZ Q4 AL ALO ARS. unfold S_DS_FRAME, ARM_STACK_S in *. lia.
            - destruct H2 as (bb & Hbb & Hrr).
              assert (INZ2 : In (pz, Az, tz) (LA2 ++ LBL2)) by (apply in_or_app; left; apply PA_fr_lib.In_lib_arena; exact INZ).
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.ids_apart_parts [] (ac_lb F) (LA2 ++ LBL2) bb (pz, Az, tz)
                            NDA Hbb INZ2) as NE.
              pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ bb (pz, Az, tz) HP2 (in_or_app _ _ _ (or_introl Hbb)) INZL NE)
                as D.
              cbn [blk_addr blk_size fst snd] in D. clear - D Hrr. lia.
            - assert (IG : AddrPS.img_lo <= PRELRO_LO /\ GLOBALS_TOP <= AddrPS.img_hi)
                by (split; apply Zle_bool_imp_le; vm_compute; reflexivity).
              clear - H3 IG Q5 Q4. lia. }
          assert (PR0_12 : presS F (S_A15_lib.W15S F) m m12).
          { assert (VWN : forall a, ac_sp F + S_V_OFF + 16 <= a < ac_sp F + S_V_OFF + 24 -> S_A15_lib.W15S F a)
              by (intros a Ha; apply WVW; unfold winVS; clear - Ha; lia).
            eapply PA_fr_lib.presS_trans; [exact PR02|].
            eapply PA_fr_lib.presS_trans; [exact (presS_mono20 _ _ _ _ _ WVW PR23)|].
            eapply PA_fr_lib.presS_trans; [exact (presS_mono20 _ _ _ _ _ VWN PR34)|].
            eapply PA_fr_lib.presS_trans; [exact (presS_mono20 _ _ _ _ _ VWN PR45)|].
            eapply PA_fr_lib.presS_trans; [exact PR56|].
            eapply PA_fr_lib.presS_trans; [exact (presS_mono20 _ _ _ _ _ WVW PR67)|].
            eapply PA_fr_lib.presS_trans; [exact (presS_mono20 _ _ _ _ _ WVW PR78)|].
            eapply PA_fr_lib.presS_trans; [exact (presS_mono20 _ _ _ _ _ WVW PR89)|].
            eapply PA_fr_lib.presS_trans; [exact (presS_mono20 _ _ _ _ _ WVW PR910)|].
            eapply PA_fr_lib.presS_trans; [exact (presS_mono20 _ _ _ _ _ WVW PR1011)|].
            exact (presS_mono20 _ _ _ _ _ WVW PR1112). }
           
          assert (MF013 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 2 + 1 + 1 + 1 + 1 + 4 + GzCloseM.GZCLOSE_TICKS_S) d d13).
          { eapply mf_trans; [exact MF012| exact MF1213| gzt; lia| gzt; lia]. }
          assert (KEEP1213 : forall A cs, rw_cells psegsS m12 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                               rw_cells psegsS m13 A cs).
          { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR1213| | |].
            - clear - HA. unfold S_DS_FRAME. lia.
            - clear - HB EVO AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *. lia.
            - intros a Ha X. unfold winVS in X. clear - Ha X HB. lia. }
          pose proof (KEEP1213 _ _ N12 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as N13.
          pose proof (KEEP1213 _ _ LC012 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC013.
          pose proof (KEEP1213 _ _ LC212 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC213.
          pose proof (KEEP1213 _ _ SV12 ltac:(unfold S_DS_SAVES_OFF; clear; lia)
                        ltac:(rewrite cells_size_map_C8_20S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; clear; lia)) as SV13.
           
          pose proof MC13 as (LA13 & LBL13 & V13 & REL13 & WF13 & CH13 & SCR13 & HP13 & CB13 & LR13 & AEF13 & SO13 & PAY13 & CFG13 & IB113
                              & IB213 & IB313 & ERR13 & UP13 & UR13 & SYS13 & SB13 & MEMI13 & ST13 & AUX13 & GZ13).
          unfold LibRepCurDef_r2.zs_curwR in ZC13. destruct ZC13 as (ZN13 & ZA13 & ZO13 & ZV13). rewrite Z.add_0_r in ZN13.
          eapply (s20_s11 _ pv (zr_rc zr) (Z_to_bv 64 ni3) (Z_to_bv 64 ai3) (Z_to_bv 64 no3) (Z_to_bv 64 ao3) m13 FR13 fc13);
            [lia| clear - PVTOP AH; lia| clear - RCL RCH; lia| exact MEMI13| exact ZN13| exact ZA13| exact ZO13| exact ZV13|].
          intros m14 z10 MU1314 WM1314 MI14 K1 K2 K3 K4.
          destruct (CLR13 m14) as [MC14 PR1214].
          { apply (munch_widen20 [(pv, pv + 12); (pv + 24, pv + 36)]); [| exact MU1314].
            intros a X. cbn in X |- *. clear - X. intuition lia. }
          { exact WM1314. }
          { exact MI14. }
          { unfold LibRepCurDef_r2.zs_curwR. rewrite Z.add_0_r. split; [exact K1|]. split; [exact K2|]. split; [exact K3| exact K4]. }
           
          assert (KEEP1314 : forall A cs, rw_cells psegsS m13 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                               rw_cells psegsS m14 A cs).
          { intros A cs H HA HB. eapply rw_cells_transport; [exact H| exact MU1314| exact WM1314|]. cbn.
            clear - HA HB EVO EPZ TPZ Q4 AL ALO ARS. unfold ARM_STACK_S in *. lia. }
          pose proof (KEEP1314 _ _ N13 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as N14.
          pose proof (KEEP1314 _ _ LC013 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC014.
          pose proof (KEEP1314 _ _ LC213 ltac:(clear; lia) ltac:(cbn; unfold S_V_OFF; clear; lia)) as LC214.
          pose proof (KEEP1314 _ _ SV13 ltac:(unfold S_DS_SAVES_OFF; clear; lia)
                        ltac:(rewrite cells_size_map_C8_20S, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; clear; lia)) as SV14.
          destruct (S_A15_lib.locals_closeS m14 (ac_sp F - 336) l0 (Z_to_bv 64 hnv) l2) as (loc14 & LOC14).
          { exact LC014. }
          { exact N14. }
          { exact LC214. }
          apply evt_done. unfold arm_postS.
          do 31 eexists. split; [reflexivity|].
          split; [exact FRM13|].
          split; [unfold ZArmsD.rc_okZ, Z_OK, Z_STREAM_END, DSL_OK, DSL_LIBERR;
                  destruct ((zr_rc zr =? 0) || (zr_rc zr =? 1))%bool; cbn; lia|].
          split; [eexists; exact MC14|].
          split; [exact SV14|].
          split; [exact LOC14|].
          split.
          { eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR0_12]|].
            eapply P_fr_lib.presS_mono; [| exact PR1214]. intros a X. left. exact X. }
          eapply mf_arm_frame; [exact MF013| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

   
  Theorem infpush_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 20%N.
  Proof using CUR_CELLS CUR_CNT CUR_FRAME HPUT_S INFL KEEPC KFILE KILL_S LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_INF_MSG LR_KINDS LR_RIH LR_SLOT_INF LR_VM LR_ZSTRM LR_ZTINV MSG NOTE REPORT RIH STAGE TW WANT Z20S.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GROOM EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
     
    pose proof (proj2 (proj2 EXK)) as HLOC0.
    assert (LOCW : forall W a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.locale_tlsP a -> pclientS F W a).
    { intros W a Ha. right. right.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kit_cells_imgP a (or_intror (or_intror Ha))) as (I1 & I2 & I3 & I4 & I5).
      split; [exact I1|]. intros [X|[X|[X|X]]]; [exact (I2 X)| exact (I3 X)| exact (I4 X)| exact (I5 X)]. }
    assert (LKP : forall W mA mB, presS F W mA mB -> GzLocaleP.LOCALE_OK psegsS mA (Z_to_bv 64 RATP) ->
                    GzLocaleP.LOCALE_OK psegsS mB (Z_to_bv 64 RATP)).
    { intros W mA mB PRx Hx. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.LOCALE_OK_magreeP (pclientS F W) mA mB PRx (LOCW W) Hx). }
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 20%N d) with (zstepS 20%N d).
    rewrite Z20S. unfold ZArmsGen.op_inf_push.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_site_stmtOS.want_inf_mPS.
    rewrite <- S_A20_ENTRY_arm. unfold wz in *.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    assert (WD : (want_inf_site_stmtOS.WI_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in WD.
    assert (SPD16 : al16S (ac_sp F - 336)) by (unfold al16S; rewrite Zminus_mod, A16; reflexivity).
    assert (HN8 : al8S (ac_sp F - 336 + 112)) by (unfold al8S; clear - A16; Z.div_mod_to_equations; lia).
    clear A16.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof (rw_cells_split_CB psegsS m (ac_sp F - 336) [] 232 loc [] [112; 8; 112]%nat LOC eq_refl) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 112 ?a :: CB 8 ?b :: CB 112 ?e :: _) =>
      set (l0 := a) in LS; set (lh := b) in LS; set (l2 := e) in LS end.
    pose proof (rw_cells_cb_wordsS m (ac_sp F - 336) [CB 112 l0] 1 lh [CB 112 l2] LS) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w112 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 112 l0] _) LW) as [LC0 LW1]. cbn [cells_size csize Nat.add] in LW1.
    change (Z.of_nat 112) with 112 in LW1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [C8 (Z_to_bv 64 w112)] _) LW1) as [N0 LC2]. cbn [cells_size csize Nat.add] in LC2.
    change (Z.of_nat 8) with 8 in LC2.
    clear LS LW LW1.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s20_s0 _ (ac_sp F - 336) (Z_to_bv 64 w112) m FR fc); [lia| lia| exact MEMI| exact N0|].
    intros m1 N1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (S_A15_lib.stk_store_cellS m m1 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 0)]
                [(ac_sp F - 336 + 112, ac_sp F - 336 + 120)]);
        [exact ST| lia| cbn; lia| exact MU1| exact WM1| cbn; split; [lia| exact I]| cbn; split; [lia| exact I]| exact N1]. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V0| exact MU1| exact WM1| rewrite vcells_size; cbn; split; [lia| exact I]]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d d st m m1 c c (ac_sp F - 336 + 112) (ac_sp F - 336 + 120)
                AOK MC MU1 WM1 MI1 ST1 ltac:(unfold S_DS_FRAME; lia) ltac:(lia) V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC1 PR01].
    assert (LC01 : rw_cells psegsS m1 (ac_sp F - 336) [CB 112 l0]).
    { eapply rw_cells_transport; [exact LC0| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (LC21 : rw_cells psegsS m1 (ac_sp F - 336 + 112 + 8) [CB 112 l2]).
    { eapply rw_cells_transport; [exact LC2| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (SV1 : rw_cells psegsS m1 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SV| exact MU1| exact WM1| rewrite cells_size_map_C8_20S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; cbn; split; [lia| exact I]]. }
     
    eapply implMD_bind.
    { eapply (WANT LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL_S HPUT_S F (ac_sp F - 336) [] d st m1 c (ac_sp F - 336 + 112)).
      - exact AOK.
      - exact MC1.
      - apply rw_cells_nil20S; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - lia.
      - exact DI.
      - lia.
      - unfold want_inf_site_stmtOS.ZI_TICKS_S; lia.
      - lia.
      - right. unfold S_DS_FRAME, S_DS_SAVES_OFF. cbn [cells_size Z.of_nat].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HN8|]. eexists; exact N1.
      - exact FRM.
      - exact (LKP _ m m1 PR01 HLOC0).
      - unfold GzCloseM.GZCLOSE_TICKS_S. clear - RM2. lia. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even S_A20_RET_WI) by (unfold S_A20_RET_WI; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    pose proof (bv_unsigned_in_range 64 w') as W'R. unfold bv_modulus in W'R. change (2 ^ Z.of_N 64) with (2^64) in W'R.
    assert (N2' : rw_cells psegsS m2 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (bv_unsigned w'))]) by (rewrite MState.Z_to_bv_bv_unsigned; exact N2).
    assert (KEEP2 : forall A cs, rw_cells psegsS m1 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ want_inf_site_stmtOS.hnWinOS_i F (ac_sp F - 336 + 112) a) ->
                      rw_cells psegsS m2 A cs).
    { intros A cs H HA HB HW. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR2| unfold S_DS_FRAME; lia| exact HB| exact HW]. }
    assert (LC02 : rw_cells psegsS m2 (ac_sp F - 336) [CB 112 l0]).
    { apply KEEP2; [exact LC01| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (LC22 : rw_cells psegsS m2 (ac_sp F - 336 + 112 + 8) [CB 112 l2]).
    { apply KEEP2; [exact LC21| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { apply KEEP2; [exact SV1| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_20S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; lia|].
      intros a Ha [X|[_ X]]; rewrite cells_size_map_C8_20S, LSV in Ha; unfold S_DS_FRAME, S_DS_SAVES_OFF in Ha; unfold winVS in X; lia. }
    assert (PR02 : presS F (S_A15_lib.W15S F) m m2).
    { eapply PA_fr_lib.presS_trans.
      - eapply P_fr_lib.presS_mono; [| exact PR01]. intros a Ha. right. unfold S_DS_FRAME. cbv beta in Ha. lia.
      - eapply P_fr_lib.presS_mono; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold S_DS_FRAME; lia]. }
     
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_; _] _) SCC) as [SC01 _].
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2L) as (C1 & C2 & C3 & C4 & C5). cbn in C1, C2, C3, C4, C5.
     
    unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s20_s1 _ pv (A1 + 16) (A2 + 16) m2 FR2 fc2); [exact PVR| clear - B1 B4 AH; lia| clear - C1 C4 AH; lia| exact SC01| |].
    -  
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      destruct (S_A15_lib.locals_closeS m2 (ac_sp F - 336) l0 (Z_to_bv 64 (bv_unsigned w')) l2) as (loc2 & LOC2).
      { exact LC02. }
      { exact N2'. }
      { exact LC22. }
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM2|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|].
      split; [exact LOC2|].
      split; [eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR02]|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    - intros PNZ.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      rewrite T1, T2. cbn [andb negb].
      apply evt_done.
       
      eapply implMD_bind.
      { eapply (STAGE F d2 st2 m2 c2 (ac_sp F - 336) (A1 + 16) 0%nat K_ZBUF FR2 fc2).
        - exact AOK.
        - exact MC2.
        - exact DI2.
        - lia.
        - replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia.
          exact (proj1 (proj1 (rw_cells_app psegsS _ _ [_] _) SC01)).
        - clear - B1 B4 AH. lia.
        - right. reflexivity.
        - unfold stage_consts_S.STAGE_DEPTHP in *. lia.
        - unfold S_DS_FRAME in *; lia.
        - clear - SPD16. unfold al16S in SPD16. Z.div_mod_to_equations. lia. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stage_siteS_stmt.stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m3 & c3 & -> & -> & MC3
                       & EH3 & EA3 & K23 & MF23 & DI3 & ILEN & IBY & INB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even S_A20_RET_STAGE) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
      change (Z.of_N (stage_consts_S.scr_cap 0)) with 8192 in ILEN, MU3.
      assert (EDF : S_DS_FRAME = 336) by reflexivity.
      assert (STDP : stage_consts_S.STAGE_DEPTHP <= 65536) by (vm_compute; discriminate).
      assert (LC03 : rw_cells psegsS m3 (ac_sp F - 336) [CB 112 l0]).
      { eapply rw_cells_transport; [exact LC02| exact MU3| exact WM3|]. cbn.
        clear - EVO B1 B4 AH AL ALO ARS STDP. unfold ARM_STACK_S in *. lia. }
      assert (N3 : rw_cells psegsS m3 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (bv_unsigned w'))]).
      { eapply rw_cells_transport; [exact N2'| exact MU3| exact WM3|]. cbn.
        clear - EVO B1 B4 AH AL ALO ARS STDP. unfold ARM_STACK_S in *. lia. }
      assert (LC23 : rw_cells psegsS m3 (ac_sp F - 336 + 112 + 8) [CB 112 l2]).
      { eapply rw_cells_transport; [exact LC22| exact MU3| exact WM3|]. cbn.
        clear - EVO B1 B4 AH AL ALO ARS STDP. unfold ARM_STACK_S in *. lia. }
      assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [exact SV2| exact MU3| exact WM3|]. rewrite cells_size_map_C8_20S, LSV. cbn. unfold S_DS_SAVES_OFF.
        clear - EVO B1 B4 AH AL ALO ARS STDP. unfold ARM_STACK_S in *. lia. }
      pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                         & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
       
      eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_bounded Lz SC_OUT) (A26D.boundedD SC_OUT));
        [intros st0; apply A26D.dsl_bounded_run|].
      pose proof (PA_stageS.bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT d3 c3 REL3 WF3) as (BB & REL4 & WF4 & K34).
      destruct (A26D.boundedD SC_OUT d3) as [oc d4] eqn:EBD. cbn [fst snd] in BB, REL4, WF4, K34 |- *.
       
      eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_choice 5) (A26D.choiceD 5)); [intros st0; apply A26D.dsl_choice_run|].
      set (P := to_bytes (d_prog d3)) in *.
      pose proof K34 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
      set (c4 := set_pc c3 (TakeModelS.u16_pc c3 P)) in *.
      pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (UB5 & REL5 & WF5 & K45).
      rewrite E4P in UB5. fold P in UB5. rewrite <- u8_val_aflag20 in UB5. rewrite <- u8_pc_aflag20 in REL5.
      unfold A26D.choiceD. destruct (A26D.u8D d4) as [b d5] eqn:EU5. cbn [fst snd N.eqb] in UB5, REL5, WF5, K45 |- *.
       
      assert (PB3 : u8ro psegsS m3 (mv_prog c3) P) by (pose proof REL3 as (E31 & _); rewrite E31; unfold u8ro; exact PAY3).
      pose proof (S_A15_lib.u8_pre_ofS hp F d3 st2 m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & PPOS3 & PTOP3).
      apply PA_fr_lib.implM_prefix'.
      eapply (s20_s2 _ (Z_to_bv 64 (zlength inb)) m3 FR2 fc2).
      eapply evt_cut; [eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c3 P); [exact V3| exact PB3| exact MEMI3| apply opnd_pre_of_u8_20; exact PRE3]|].
      intros ms4 (z11 & z12 & z13 & z14 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4).
      rewrite (ret_pc_even S_A20_RET_U16) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
      pose proof PRE3 as (_ & _ & _ & _ & _ & PLE3 & _).
      pose proof (P_u16_u64.u16_bounds (mv_frame_end c3) P (mv_pc c3) PLE3) as [UBR UPC].
       
      eapply (s20_s3 _ (ac_sp F + S_V_OFF) (TakeModelS.u16_val c3 P) c4 P m4 FR2 fc2);
        [exact UBR| exact V4| exact PB4| exact MI4| apply u8_pre_pc20; [exact PRE3| exact UPC]|].
      intros m5 x11' x12' x13' V5 PB5 MI5 MU45 WM45.
      set (c5 := set_pc c4 (u8_pc c4)) in *.
       
      pose proof (PA_stageS.boundedD_prstep SC_OUT d3) as PS4. rewrite EBD in PS4. cbn [snd] in PS4.
      pose proof (PA_model.u8D_prstep d4) as PS5. rewrite EU5 in PS5. cbn [snd] in PS5.
      pose proof (PA_mut.prstep_trans _ _ _ PS4 PS5) as PS35.
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
      pose proof (PA_model.prstep_mf _ _ PS35 PC3) as MF35.
      pose proof (PA_model.prstep_dinv _ _ PS35 PC3 DI3) as DI5.
      pose proof K45 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
       
      destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d3 d4 st2 m3 m4 c3 c4 (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24))
        as [MC4 PR34]; try assumption.
      { eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; split; [unfold S_V_OFF; lia| exact I]]. }
      { unfold S_DS_FRAME, S_V_OFF; lia. }
      { lia. }
      { reflexivity. }
      { reflexivity. }
      {  
        clear - PS4. destruct PS4 as (pq & rq & Eq & _). rewrite Eq. destruct d3; reflexivity. }
      assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; split; [unfold S_V_OFF; lia| exact I]]. }
      destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d4 d5 st2 m4 m5 c4 c5 (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24))
        as [MC5 PR45]; try assumption.
      { eapply stk_transport_disjoint; [exact ST4| exact MU45| exact WM45| cbn; split; [unfold S_V_OFF; lia| exact I]]. }
      { unfold S_DS_FRAME, S_V_OFF; lia. }
      { lia. }
      { reflexivity. }
      { reflexivity. }
      {  
        pose proof (S_A15_lib.u8D_stepsS d4) as X. rewrite EU5 in X. exact X. }
       
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      cbv beta iota in W'E. unfold wz in W'E. subst w'. rewrite (unsigned_lit hnv) in * by lia.
      pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
      assert (EH5 : d_h d5 = d_h d2) by congruence.
      assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
        by (rewrite EH5; exact NTH).
      assert (PWS5 : nthN slot (pws c5) 0 = pv).
      { unfold pws. change (mv_h c5) with (mv_h c3). rewrite EH3. exact PWSL. }
      destruct (CUR_CELLS F d5 st2 m5 c5 slot z ist AOK MC5 SLT ltac:(rewrite NTH5; reflexivity)) as (PVPOS & PVTOP & ni & ai & no & ao & ZC).
      rewrite PWS5 in PVPOS, PVTOP, ZC.
      unfold LibRepCurDef_r2.zs_curwR in ZC. destruct ZC as (ZNI & ZAI & ZNO & ZAO).
      rewrite Z.add_0_r in ZNI.
      pose proof MC5 as (LA5 & LBL5 & V5' & REL5' & WF5' & CH5 & SCR5 & HP5 & CB5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35
                         & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZ5).
       
      destruct (LR_ZSTRM m2 d2 (pws c2) LA2 LBL2 slot (ZO_inf z ist) LR2 SLT ltac:(rewrite NTH; reflexivity)
                  ltac:(right; eauto)) as (pz & Az & tz & INZ & EPZ & TPZ).
      rewrite PWSL in EPZ, TPZ.
      assert (INZL : In (pz, Az, tz) (ac_lb F ++ LA2 ++ LBL2)).
      { apply in_or_app; right; apply in_or_app; left. apply PA_fr_lib.In_lib_arena. exact INZ. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 INZL) as (Q1 & Q2 & Q3 & Q4 & Q5). cbn in Q1, Q2, Q3, Q4, Q5.
       
      assert (APZ : Az + tz <= A1 \/ A1 + 8208 <= Az).
      { rewrite ELA, lib_arena_scr in INZ.
        pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as NDI. rewrite ELA in NDI.
        replace (ac_lb F ++ (LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]) ++ LBL2)
          with (ac_lb F ++ (LA0 ++ [(p4, A4, 32784)]) ++ ([(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ++ LBL2)) in NDI
          by (rewrite <- !app_assoc; reflexivity).
        assert (IN1R : In (p1, A1, 8208) ([(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ++ LBL2))
          by (apply in_or_app; left; right; right; left; reflexivity).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.ids_apart_parts (ac_lb F) (LA0 ++ [(p4, A4, 32784)])
                      ([(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ++ LBL2) (pz, Az, tz) (p1, A1, 8208) NDI INZ IN1R) as NE.
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ (pz, Az, tz) (p1, A1, 8208) HP2 INZL IN1L NE) as D.
        cbn [blk_addr blk_size fst snd] in D. exact D. }
       
      assert (PSL : PDSL_STATICS + 24 <= 140735332483072) by (apply Zle_bool_imp_le; vm_compute; reflexivity).
      assert (PSI : AddrPS.img_lo <= PDSL_STATICS /\ PDSL_STATICS + 24 <= AddrPS.img_hi).
      { split; apply Zle_bool_imp_le; vm_compute; reflexivity. }
      assert (SC05 : rw_cells psegsS m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [| exact MU45| exact WM45| cbn; clear - PSL EVO AL ALO ARS; unfold ARM_STACK_S in *; lia].
        eapply rw_cells_transport; [| exact MU4| exact WM4| cbn; clear - PSL EVO AL ALO ARS; unfold ARM_STACK_S in *; lia].
        eapply rw_cells_transport; [exact SC01| exact MU3| exact WM3|]. cbn.
        clear - PSL PSI EVO B1 B2 B3 B4 B5 AH AL ALO ARS STDP. unfold ARM_STACK_S in *.
        lia. }
      pose proof (u8_val_range c4 P) as UR4. pose proof (Z.mod_pos_bound (u8_val c4 P) 5 ltac:(lia)) as FLR.
      pose proof (Z.mod_pos_bound (TakeModelS.u16_val c3 P) 16385 ltac:(lia)) as OCR.
      assert (INL0 : 0 <= zlength inb) by (unfold zlength; lia).
       
      eapply (s20_s4 _ pv (A1 + 16) (A2 + 16) (zlength inb) (TakeModelS.u16_val c3 P mod 16385) (u8_val c4 P mod 5)
                ni ai no ao m5 FR2 fc2).
      + lia.
      + clear - Q5 EPZ TPZ Q1 Q4. lia.
      + clear - PVTOP AH. lia.
      + clear - B1 B4 AH. lia.
      + clear - C1 C4 AH. lia.
      + clear - ILEN INL0. lia.
      + clear - OCR. lia.
      + exact FLR.
      + exact MI5.
      + exact SC05.
      + exact ZNI.
      + exact ZAI.
      + exact ZNO.
      + exact ZAO.
      + intros m6 MU56 WM56 MI6 NI6 AI6 NO6 AO6.
        apply evt_done.
         
        assert (MC6 : MemInvSc librep hp F d5 st2 m6 c5).
        { eapply (CUR_FRAME F d5 st2 m5 m6 c5 slot z ist (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (A2 + 16))
                    (Z_to_bv 64 (TakeModelS.u16_val c3 P mod 16385)) AOK MC5 SLT ltac:(rewrite NTH5; reflexivity)).
          - rewrite PWS5. unfold LibRepCurDef_r2.cur_ivlsR. rewrite Z.add_0_r.
            first [exact MU56| replace (pv + 8 + 4) with (pv + 12) by lia; replace (pv + 32 + 4) with (pv + 36) by lia; exact MU56].
          - exact WM56.
          - exact MI6.
          - rewrite PWS5. unfold LibRepCurDef_r2.zs_curwR. rewrite Z.add_0_r.
            split; [exact NI6|]. split; [exact AI6|]. split; [exact NO6| exact AO6]. }
         
        eapply (S_A15_lib.implMD_run_bindS (ZArmsGen.hd_get (is_head ist))
                  (fun d0 => (hd_lookup (zt_heads (d_t d0)) (is_head ist), d0)));
          [intros st0; first [reflexivity]|].
        cbn [fst snd].
        assert (EW : (Z.to_N b mod 5)%N = Z.to_N (u8_val c4 P mod 5)) by (rewrite UB5, Z2N.inj_mod by lia; reflexivity).
        assert (EFL : s20_flush (u8_val c4 P mod 5) = ZArmsGen.inf_flushes (Z.to_N b mod 5)).
        { rewrite EW. apply s20_flush_inf. exact FLR. }
        assert (OCE : Z.of_N oc = TakeModelS.u16_val c3 P mod 16385).
        { rewrite BB. unfold PA_stageS.bounded_val, PA_stageS.cap_clamp, PA_stageS.DSL_BUF_MAX.
          change (Z.of_N SC_OUT) with 16384. reflexivity. }
        rewrite EFL. rewrite <- OCE in AO6 |- *.
         
        assert (SC06 : rw_cells psegsS m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16))]).
        { eapply rw_cells_transport; [exact SC05| exact MU56| exact WM56|]. cbn.
          clear - PSL PSI Q1 Q2 Q3 Q4 Q5 EPZ TPZ AH. lia. }
        pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SC06) as [SCI6 SCO6].
        change (Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1 + 16))])) with 8 in SCO6.
        assert (INB6 : bytes_at psegsS m6 (A1 + 16) (to_bytes inb)).
        { assert (LENb : Z.of_nat (length (to_bytes inb)) = zlength inb)
            by (unfold zlength; rewrite PA_fr_lib.to_bytes_length; reflexivity).
          eapply bytes_at_transport; [| exact MU56|]; [| cbn [disjoint_from]; rewrite LENb;
            clear - LENb ILEN INL0 APZ EPZ TPZ; first [lia]].
          eapply bytes_at_transport; [| exact MU45|]; [| cbn [disjoint_from]; rewrite LENb;
            clear - LENb ILEN INL0 B1 B4 EVO AL ALO ARS AH; unfold ARM_STACK_S in *; first [lia]].
          eapply bytes_at_transport; [exact INB3| exact MU4|]. cbn [disjoint_from]. rewrite LENb.
          clear - LENb ILEN INL0 B1 B4 EVO AL ALO ARS AH; unfold ARM_STACK_S in *; first [lia]. }
        assert (EN5 : d_alloc_n d5 = d_alloc_n d2) by congruence.
        assert (AN5 : d_alloc_n d5 + inflate_sitePS.ZIF_TICKS_S < 2^31).
        { rewrite EN5. pose proof (mf_alloc_n _ _ _ MF2) as ANX. unfold inflate_sitePS.ZIF_TICKS_S. gzt. clear - ANX RM2. lia. }
        replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws c5) 0)) by (rewrite PWS5; reflexivity).
         
        eapply implMD_bind.
        { eapply (INFL F (ac_sp F - 336) d5 st2 m6 c5 slot hnv z ist (A1 + 16) (A2 + 16) (Z.of_N oc)
                    (ZArmsGen.inf_flushes (Z.to_N b mod 5)) inb []).
          + exact LR_SLOT_INF.
          + exact LR_BLKS.
          + exact LR_ZTINV.
          + exact LR_HP_SOME.
          + exact LR_HP_NZ.
          + exact LR_ZSTRM.
          + exact AOK.
          + exact MC6.
          + exact DI5.
          + apply rw_cells_nil20S. clear - AL ALO ARS ATR AB47 INB AH. unfold ARM_STACK_S in *.
            first [lia].
          + unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          + exact SPD16.
          + unfold S_DS_FRAME; lia.
          + unfold inflate_sitePS.INFL_DEPTH_S; lia.
          + exact SLT.
          + exact NTH5.
          + exact SCI6.
          + exact INB6.
          + exact IBY.
          + exact ILEN.
          + exact SCO6.
          + clear - C1 C4 AH. lia.
          + rewrite OCE. clear - OCR. lia.
          + rewrite PWS5. first [exact NI6| rewrite Z.add_0_r; exact NI6].
          + rewrite PWS5. exact AI6.
          + rewrite PWS5. exact NO6.
          + rewrite PWS5. exact AO6.
          + rewrite EW. apply inf_flushes_range. exact FLR.
          + exact AN5.
          + unfold S_A20_RET_INF. vm_compute. reflexivity.
          + exact FRM2. }
        cbv beta. intros r d6 st6 ms6 PO6.
        destruct r as [[ist' zr] hd']. cbv beta iota in PO6.
        destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR6 & fc6 & m7 & nb & junk'
                         & -> & FRM6 & [RCL RCH] & ED6 & [AN6L AN6H] & NBR & NDN & MC7 & FRC7 & PR67 & SCO7 & [CNL CNH] & OUTL & OUTB
                         & NI7 & AI7 & NO7 & AO7 & OUTC).
        rewrite (ret_pc_even S_A20_RET_INF) by (vm_compute; first [reflexivity| split; [discriminate| reflexivity]]).
        exact (infpush_S_tail F d s3 s5 s8 s9 s10 s11 sv m AOK LSV ALO ARS ATR AB47 INB AL AH RM3 EVO SPD16 LA LBL l0 l2 slot hnv z ist d2 st2 m2 pv MF2 SLT HNR NTH LA2 LBL2 HP2 PVR PR02 A2 C1 C2 C3 C4 C5 inb d3 m3 c3 MF23 ILEN PR23 LC03 N3 LC23 SV3 P oc c4 b d5 c5 m4 MU4 WM4 m5 MU45 WM45 MF35 DI5 PR34 PR45 EH5 PWS5 PVPOS PVTOP pz Az tz INZ EPZ TPZ INZL Q4 Q5 PSL PSI FLR OCR INL0 m6 MU56 WM56 EW OCE AN5 ist' zr hd' d6 st6 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR6 fc6 m7 nb junk' FRM6 RCL RCH ED6 AN6L AN6H NBR NDN MC7 PR67 SCO7 CNL CNH OUTL OUTB AI7 AO7 OUTC HLOC0 RM2).
  Qed.

   
  Theorem S_A20_proof : S_A20.S_A20_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK20S BKK20S CUR_CELLS CUR_CNT CUR_FRAME HPUT_S INFL KEEPC KFILE KILL_S LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_INF_MSG LR_KINDS LR_RIH LR_SLOT_INF LR_VM LR_ZSTRM LR_ZTINV MSG NOTE REPORT RIH STAGE TW WANT Z20S.
    unfold S_A20.S_A20_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 20%N
             infpush_S_core
             BK20S BKK20S).
  Qed.
End Arm20S.
