(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateCarDef InflateCarrier InflateSync InflateCarReq InflateCarrier14 InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem CellBridge MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKeepSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKeepSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_rkKitAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_pureA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwPureA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiResetU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiReset2Rep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiReset2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1WS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA2S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA5S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA).
Local Notation ZF0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA).

Lemma isl_reqbitsW : forall (m : mem) S p s,
  ISLayout.isl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A m S p s ->
  MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (S + 64) 4 (is_reqbits s).
Proof. intros m S p s H. exact (MemRel.fields_nth OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m S _ _ 33 64 4%nat _ H eq_refl eq_refl). Qed.

Lemma rqp_ir2W : forall sa sb wr w,
  ZiSeqR.rqp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post sa wr w) = ZiSeqR.rqp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post sb wr w).
Proof.
  intros sa sb wr w. unfold ZiSeqR.rqp.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post_rq sa wr w) as (E1 & E2). destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post_rq sb wr w) as (E3 & E4).
  rewrite E1, E2, E3, E4. reflexivity.
Qed.

Lemma zrk_ir2W : forall s wr w z,
  zs_total_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiResetU.zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set s wr w) z) = 0
  /\ zs_total_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiResetU.zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set s wr w) z) = 0
  /\ zs_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiResetU.zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set s wr w) z) = MSG_NULL
  /\ zs_data_type (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiResetU.zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set s wr w) z) = 0
  /\ zs_adler (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiResetU.zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set s wr w) z) = (if wr =? 0 then zs_adler z else Z.land wr 1).
Proof.
  intros s wr w z. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiResetU.zrk. cbv zeta.
  change (is_wrap (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set s wr w)) with wr.
  destruct (wr =? 0); cbn [negb ZIface.zs_set_total_in ZIface.zs_set_total_out ZIface.zs_set_msg ZIface.zs_set_data_type
                           ZIface.zs_set_adler zs_total_in zs_total_out zs_msg zs_data_type zs_adler];
    repeat split; reflexivity.
Qed.

Lemma blk_outsideR : forall L ids a, ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L ids a -> outside (A_irwStmt.blk_ivlsIA L ids) a.
Proof.
  intros L ids a NB. induction ids as [|b ids IH]; [exact I|].
  unfold A_irwStmt.blk_ivlsIA in *. cbn [flat_map]. destruct (L b) as [blk|] eqn:E.
  - cbn [app outside]. split.
    + intros R. apply NB. exists b, blk. split; [left; reflexivity| split; [exact E| exact R]].
    + apply IH. intros (b' & blk' & I & E' & R). apply NB. exists b', blk'. split; [right; exact I| split; [exact E'| exact R]].
  - cbn [app]. apply IH. intros (b' & blk' & I & E' & R). apply NB. exists b', blk'. split; [right; exact I| split; [exact E'| exact R]].
Qed.

Lemma ivl_blkR : forall L ids A B, In (A, B) (A_irwStmt.blk_ivlsIA L ids) ->
  exists b blk, In b ids /\ L b = Some blk /\ A = ab3_addr blk /\ B = ab3_addr blk + ab3_size blk.
Proof.
  intros L ids A B H. unfold A_irwStmt.blk_ivlsIA in H. apply in_flat_map in H. destruct H as (b & Ib & H).
  destruct (L b) as [blk|] eqn:E; [| destruct H].
  destruct H as [H|[]]. injection H as <- <-. exists b, blk. auto.
Qed.

Lemma isk_invA_ir2R : forall s wr w S W pv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_invA s S W pv -> 0 <= w <= 15 -> (W <> 0 -> is_wbits s = w) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_invA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post s wr w) S W pv.
Proof.
  intros s wr w S W pv (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & _) WR KW. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_invA.
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|]. split; [exact I6|].
  split; [exact I7|].
  split; [intros NW; rewrite <- (KW NW); exact (I8 NW)|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

Lemma isk_invA_ir2fR : forall s wr w S W pv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_invA s S W pv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_invA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_free_st s) wr w) S 0 pv.
Proof.
  intros s wr w S W pv (I1 & I2 & I3 & I4 & I5 & I6 & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_invA.
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|]. split; [exact I6|].
  split; [split; reflexivity|].
  split; [intros H; exfalso; apply H; reflexivity|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

Lemma carq_ir2W : forall s wr w, wr = is_reqwrap s -> w = is_reqbits s -> InflateCarReq.CARq s ->
  InflateCarReq.CARq (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post s wr w).
Proof.
  intros s wr w -> -> CQ. unfold InflateCarReq.CARq in *.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post_rq s (is_reqwrap s) (is_reqbits s)) as (E1 & E2). rewrite E1, E2. exact CQ.
Qed.

Lemma carq_ir2fW : forall s wr w, wr = is_reqwrap s -> w = is_reqbits s -> InflateCarReq.CARq s ->
  InflateCarReq.CARq (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_free_st s) wr w).
Proof.
  intros s wr w -> -> CQ. unfold InflateCarReq.CARq in *.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post_rq (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_free_st s) (is_reqwrap s) (is_reqbits s)) as (E1 & E2).
  rewrite E1, E2. exact CQ.
Qed.

Lemma srep_infA_at_dropA : forall (m m' : mem) L L' HA pv z z' s s2 S W h h',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s S W h ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.agree_on m m' (S + 168) (S + 7160) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.zsrepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.zmsg_infA ZA0 ZF0 m' pv S z' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.gzh_addrA HA (is_head s2) h' ->
  ISLayout.isl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A m' S (ISLayout.ISP pv 0) (iset_head s2 h') ->
  is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s ->
  is_self_blk s2 = is_self_blk s -> is_window_blk s2 = None -> L' (is_self_blk s) = L (is_self_blk s) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_rangesA s2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_invA s2 S 0 pv ->
  Mem.wr_at psegsAUS m' S 7176 -> Mem.wr_at psegsAUS m' pv 112 -> shz0 psegsAUS m' pv 112 -> shz0 psegsAUS m' S 7176 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m' L' HA pv z' s2 S 0 h'.
Proof.
  intros m m' L L' HA pv z z' s s2 S W h h' SAt AS ZS' GZ SC2 ELN EWK ECD ESB EWB EL RG2 IV2 WS2 WP2 SP2 SS2.
  destruct SAt as (ZS & _ & SC & LE & WK & CO & WI & RG & BL & WR & AP & IV & SH).
  pose proof IV as (S16 & SH0 & SH1 & SAM & PH0 & PAM & WEQ & WIV & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH1.
  refine (conj ZS' (conj GZ (conj SC2 (conj _ (conj _ (conj _ (conj _ (conj RG2 (conj _ (conj _ (conj _
            (conj IV2 _)))))))))))).
  - rewrite ELN. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.agree_on_sub; [exact AS| lia| lia]
                                                | exact LE].
  - rewrite EWK. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.agree_on_sub; [exact AS| lia| lia]
                                                | exact WK].
  - rewrite ECD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.agree_on_sub; [exact AS| lia| lia]
                                                | exact CO].
  - intros NW. exfalso. apply NW. reflexivity.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_blocksA in *. destruct BL as (GS & _). rewrite ESB, EWB. split; [| reflexivity].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.grant_atA in *. rewrite EL. exact GS.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_wrA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. split; [exact WS2|]. split; [| exact WP2].
    intros NW. exfalso. apply NW. reflexivity.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_apartA in *. destruct AP as (AP1 & _). split; [exact AP1|]. intros NW. exfalso. apply NW. reflexivity.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_shA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. split; [exact SP2|]. split; [exact SS2|].
    intros NW. exfalso. apply NW. reflexivity.
Qed.

Section IrwA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z). Hypothesis FISHZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFreeIshzSAU.AFREE_ISHZ AI.

  Lemma strm_belowR : forall L RNG st LB LBL FK (m : mem) (d : DS) pv ist a,
    AHEAPa L RNG st (map to_ablock (LB ++ LBL) ++ FK) m ->
    (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) a ->
    0 <= a < ATOP.
  Proof.
    intros L RNG st LB LBL FK m d pv ist a HP PVB [H|(b & blk & _ & E & R)].
    - destruct PVB as (b0 & Hb0 & B1 & B2).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl Hb0))))))
        as (X1 & X2 & X3).
      destruct b0 as [[p0 A0] n0]. cbn in X1, X2, X3, B1, B2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in H.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in X1. lia.
    - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ E) as I.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_intror I))))))
        as (X1 & X2 & X3).
      destruct blk as [[p0 A0] n0]. cbn in X1, X2, X3, R.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in X1. lia.
  Qed.

  Lemma blk_rangeR : forall LBk SP (blk : ablk3) A n, In (to_ablock blk) LBk -> ab3_addr blk <= A ->
    A + n <= ab3_addr blk + ab3_size blk ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range CI LBk SP A n.
  Proof.
    intros LBk SP blk A n I B1 B2. right; left. exists (to_ablock blk). split; [exact I|].
    destruct blk as [[p A0] n0]. cbn in *. lia.
  Qed.

  Lemma shwin_rangeR : forall LBk SP n, n mod 16 = 0 -> 0 <= n -> SP mod 16 = 0 -> ATOP + 4096 <= SP - n - 4096 ->
    SP <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range CI LBk (ATOP + 4096) (shadow_of (SP - n - 4096))
      (shadow_of (SP - n) - shadow_of (SP - n - 4096)).
  Proof.
    intros LBk SP n N16 N0 S16 L1 L2. right; right. left.
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  Lemma shz0_blkR : forall L RNG st LBk (m : mem) (b : ablk3) P len,
    AHEAPa L RNG st LBk m -> In (to_ablock b) LBk -> ab3_addr b <= P -> P + len <= ab3_addr b + ab3_size b ->
    P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> shz0 psegsAUS m P len.
  Proof.
    intros L RNG st LBk m b P len HA IN B1 B2 P8 L8 L0.
    destruct (ZdEndA2S.ablk3_factsA AI _ _ _ _ _ b HA IN) as (BK & BN & BT & BM & _ & _ & SB).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
    pose proof (@ATOP_hi rc) as AH.
    eapply (ZdEndA2S.shz0_of_ablockA m (ab3_addr b) (ab3_size b));
      [exact SB| lia| lia| Z.div_mod_to_equations; lia| lia| lia| exact P8| exact L8| exact L0].
  Qed.

  Lemma asan_win_blkR : forall L RNG st LBk (m : mem) (b : ablk3) P n,
    AHEAPa L RNG st LBk m -> In (to_ablock b) LBk -> ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b -> 0 < n ->
    amem_rng P (n + 8) -> n <= 2 ^ 40 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n.
  Proof.
    intros L RNG st LBk m [[p A] k] P n HA IN B1 B2 N0 AM N40.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HA IN)
      as (_ & _ & _ & _ & _ & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRNG & RWR)).
    unfold ab3_addr, ab3_size in B1, B2. cbn [fst snd] in B1, B2.
    assert (P0 : 0 <= P /\ P + n <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in AM; lia).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. split; [exact AM|]. split; [exact N40|].
    exists (64 * (P / 64)), (64 * ((P + n + 63) / 64)).
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
    destruct RWR as (W0 & W1 & W).
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by (Z.div_mod_to_equations; lia).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in W0, W1, W.
    rewrite !Z.shiftr_div_pow2 in W0, W1, W by lia.
    unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    intros i Hi.
    match goal with |- context [Mem.wa (?x + i)] =>
      replace (x + i) with (2147450880 + Z.shiftr RLO 3 + (x - (2147450880 + Z.shiftr RLO 3) + i)) by ring end.
    apply W. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  Qed.

  Theorem irw_cur_A : A_irwStmt.inflateReset_stmtA_cur AI RESV.
  Proof.
    unfold A_irwStmt.inflateReset_stmtA_cur.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv z ist s' S W h0 PRE UF SQR SAt CQ CW PVB APT FPS.
    pose proof PRE as PRE0.
    destruct PRE as (HP & RV & HCI & LREL & AEF & SCH & AN0 & AN1 & CFG & IDS & MI & RT & ST & LOA & LOH & LOS & SPT & SP16
                     & SZ0 & TP & RA2 & FRM & FSTK & FSTKS & FIMG & FIMGS).
    set (Lm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold A_irwStmt.IR_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS, SZ0.

    assert (SZ144 : stk_shz0 psegsAUS m (bv_unsigned sp) (144 + AM_STK)).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in LOH.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (bv_unsigned sp - (144 + 8192)) (144 + 8192)); [| | | | | exact SZ0]; lia. }

    assert (PREP : A_irwStmt.zi_preA m lo sp ra fc (144 + AM_STK)).
    { unfold A_irwStmt.zi_preA. unfold HIGHMEM_LO in LOH.
      refine (conj MI (conj RT (conj ST (conj _ (conj _ (conj _ (conj _ (conj SP16 (conj SZ144 (conj RA2 FRM)))))))))).
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK. lia.
      - lia.
      - unfold HIGHMEM_LO. lia.
      - lia. }
    assert (FPP : A_irwStmt.zi_fpA RNG m Lm pv ist sp (144 + AM_STK)).
    { unfold A_irwStmt.zi_fpA. refine (conj FIMG (conj FIMGS (conj _ FPS))).
      eapply rng_sub; [exact FSTK| |]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia. }
    destruct (A_irwPureA.rk_open_atA RNG m Lm HA pv z ist lo sp ra fc 144 s' S W h0 ltac:(lia) ltac:(reflexivity) SQR SAt
                PREP APT FPP)
      as (AS & nS & mw & GEO & FPA & WAP & INS & AS1 & AS2 & SZW & ZO & MWR & AWN & WSR & ST0 & W60).
    clear PREP FPP.
    pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.
    pose proof (ZiSeqR.seqr_reqwrap _ _ SQR) as ERQ. pose proof (ZiSeqR.seqr_reqbits _ _ SQR) as ERB.
    pose proof SAt as (ZSR & GZ & SC & _ & _ & _ & _ & RG & BLK & WRb & APt & IV & SH).
    pose proof ZSR as (_ & _ & _ & ZOP & ZTI & _ & ZDT & ZAD & _ & (ni & ai & no & ao & rs & CNI & CAI & _ & _ & _)
                       & RTI & RTO & RAD & RDT & _).
    pose proof IV as (S16 & SI & SH47 & SMA & PVI & PVM & WEQ & WIV & _).
    pose proof SH as (SZP & SZS & SZWN). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SZS, SH47.
    pose proof WRb as (WS & _ & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WS.
    pose proof RG as RG0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_rangesA in RG0.
    assert (RMD : HEAD <= is_mode s' <= SYNC) by tauto.
    clear RG0. unfold HEAD, SYNC in RMD.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiUpdU.seq_core3 ist s' SQ) as (EMD & ESB & EWB).
    assert (EWBI : is_wbits s' = is_wbits ist)
      by (destruct SQ as (E & _); unfold InflateIeq.icoreq in E; injection E; intros; first [assumption| symmetry; assumption]).
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. rewrite <- EMD. unfold HEAD, SYNC. apply orb_false_iff.
      split; apply Z.ltb_ge; lia. }
    assert (RZA : 0 < ZA0 < 2 ^ 64) by (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZALLOC; lia).
    assert (RZF : 0 < ZF0 < 2 ^ 64) by (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZFREE; lia).
    assert (ZFE : ZF0 mod 2 = 0) by (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZFREE; reflexivity).
    assert (WD : InflateIeq.WDW ist)
      by (destruct SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WD & _); exact WD).

    assert (WRR : 0 <= is_reqwrap ist <= 7) by (pose proof (proj1 CW); lia).
    assert (WBR : 0 <= is_reqbits ist <= 15)
      by (destruct CQ as (QB & _ & Q15 & _); unfold InflateInvW.WBH in QB; lia).
    assert (WBI : 0 <= is_wbits s' <= 23) by (destruct WD as (W1 & _); rewrite EWBI; exact W1).
    set (rqw := is_reqwrap ist) in *. set (rqb := is_reqbits ist) in *.

    pose proof (ISLayout.isl_wbits _ _ _ _ _ _ _ SC) as C68. pose proof (ISLayout.isl_window _ _ _ _ _ _ _ SC) as C88.
    pose proof (A_pureA.isl_reqwrapP _ _ _ _ SC) as C20. pose proof (isl_reqbitsW _ _ _ _ SC) as C64.
    cbn [is_wbits is_reqwrap is_reqbits iset_head ISLayout.q_window] in C68, C88, C20, C64.
    rewrite ERQ in C20. rewrite ERB in C64.
    assert (RW0 : 0 <= W < 2 ^ 64).
    { destruct (Z.eq_dec W 0) as [->|NW]; [lia|]. destruct (WIV NW) as (WB & WL & _ & WH & WT & _).
      pose proof (Z.pow_pos_nonneg 2 (is_wbits s') ltac:(lia) ltac:(lia)). lia. }
    assert (CELLS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells m pv S (zs_total_in z) (zs_total_out z) mw ZA0 ZF0 0 (zs_data_type z) (zs_adler z)
                      (is_mode s') (is_last s') (is_wrap s' mod 2 ^ 32) (is_havedict s') (is_flags s') (is_dmax s')
                      (is_total s') h0 (is_hold s') (is_bits s')
                      (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_lencode s'))
                      (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_distcode s'))
                      (S + 1384 + 4 * is_next s') (is_sane s') (is_back s') rqw rqb (is_wbits s') (is_wsize s')
                      (is_whave s') (is_wnext s') W).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells.
      refine (conj ZTI (conj _ (conj ZAD (conj SZP (conj AWN (conj ST0 (conj _ (conj _ (conj _ SZS))))))))).
      - A_irwPureA.peelR ZO Z40 (pv + 48). A_irwPureA.peelR ZO Z48 (pv + 56). A_irwPureA.peelR ZO Z56 (pv + 64).
        A_irwPureA.peelR ZO Z64 (pv + 72).
        A_irwPureA.rwc (pv + 48); [exact Z40|]. A_irwPureA.rwc (pv + 56); [exact Z48|].
        A_irwPureA.rwc (pv + 64); [exact Z56|]. A_irwPureA.rwc (pv + 72); [exact Z64|].
        A_irwPureA.rwc (pv + 80); [exact ZO|]. A_irwPureA.rwc (pv + 88); [exact ZOP| exact ZDT].
      - eapply A_isyncKitA.cell_rw_C4I; [exact C20| exact WS| lia| lia].
      - A_irwPureA.rwc (S + 68); [eapply A_isyncKitA.cell_rw_C4I; [exact C64| exact WS| lia| lia]|].
        A_irwPureA.rwc (S + 72); [eapply A_isyncKitA.cell_rw_C4I; [exact C68| exact WS| lia| lia]| exact W60].
      - eapply A_isyncKitA.cell_rw_C8I; [exact C88| exact WS| lia| lia]. }
    assert (VALS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_vals (zs_total_in z) (zs_total_out z) mw ZA0 ZF0 0 (zs_adler z) (is_mode s') rqw rqb
                     (is_wbits s') W).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_vals. repeat split; lia. }

    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (SP := bv_unsigned sp) in *. clearbody SP. subst sp tp.
    pose proof GEO as (_ & _ & SPH & G4 & PV0 & PV8z & _).
    assert (PVB47 : pv + 112 <= 2 ^ 47) by (clear - PVM; unfold amem_rng, HIGHMEM_LO, SHB in PVM; lia).

    assert (PBLK : exists bP, In (to_ablock bP) (map to_ablock (LB ++ LBL) ++ FK) /\ ab3_addr bP <= pv
                              /\ pv + 112 <= ab3_addr bP + ab3_size bP).
    { destruct PVB as (b0 & Hb0 & B1 & B2). exists b0. split; [| lia].
      apply in_or_app; left. apply in_map. apply in_or_app; left; exact Hb0. }
    assert (SBLK : exists bS, In (to_ablock bS) (map to_ablock (LB ++ LBL) ++ FK) /\ ab3_addr bS <= S
                              /\ S + 7176 <= ab3_addr bS + ab3_size bS).
    { pose proof (in_inv INS) as [E|INS'].
      - injection E as E1 E2. lia.
      - destruct (ivl_blkR _ _ _ _ INS') as (b & blk & _ & E & -> & E2). exists blk. split; [| lia].
        apply in_or_app; left. apply in_map. apply in_or_app; right. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ E). }

    assert (PVT : pv + 112 <= ATOP).
    { pose proof (strm_belowR L RNG (psa_m s) LB LBL FK m d pv ist (pv + 111) HP PVB
                    ltac:(left; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA; lia)) as X. lia. }

    assert (DEC : (W = 0 \/ is_wbits s' = rqb) \/ (W <> 0 /\ is_wbits s' <> rqb)).
    { destruct (Z.eq_dec W 0) as [E|E]; [left; left; exact E|].
      destruct (Z.eq_dec (is_wbits s') rqb) as [E2|E2]; [left; right; exact E2| right; exact (conj E E2)]. }
    destruct DEC as [NF|(NW & NB)].
    -
      assert (KEEPW : match is_window_blk ist with Some _ => is_wbits ist = rqb | None => True end).
      { destruct (is_window_blk ist) eqn:E; [| exact I]. destruct NF as [W0|EQ].
        - exfalso. apply WEQ in W0. rewrite EWB in W0. try rewrite E in W0. discriminate W0.
        - rewrite <- EWBI. exact EQ. }
      assert (KEEPH : is_wbits ist = is_reqbits ist \/ is_window_blk ist = None).
      { destruct NF as [W0|EQ]; [right; apply WEQ in W0; rewrite EWB in W0; exact W0| left; rewrite <- EWBI; exact EQ]. }
      assert (DISJ : is_wbits s' = rqb \/ W = 0) by (destruct NF as [X|X]; [right; exact X| left; exact X]).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2U.irh_run_keep req_fa G0 ist z (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) CK KEEPH) as RUN.
      change (is_reqwrap ist) with rqw in RUN. change (is_reqbits ist) with rqb in RUN.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_reset_model ist z rqw rqb CK) in RUN.
      apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                      (fun hk => InflateSync.inflateResetH_m hk ist z) d _ _ RNG s _ _ RUN)).
      cbn [zg_log zg_tick rev].
      apply (A_i2wKitA.implMDA_nolog_retA RESV). cbv beta iota.
      replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
      eapply (A_irF.airA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok RNG FR fc SP lo pv S _ m (zs_total_in z)
                (zs_total_out z) mw ZA0 ZF0 0 (zs_data_type z) (zs_adler z)
                (is_mode s') (is_last s') (is_wrap s' mod 2 ^ 32) (is_havedict s') (is_flags s') (is_dmax s') (is_total s')
                h0 (is_hold s') (is_bits s')
                (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_lencode s'))
                (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_distcode s'))
                (S + 1384 + 4 * is_next s') (is_sane s') (is_back s') rqw rqb (is_wbits s') (is_wsize s') (is_whave s')
                (is_wnext s') W
                ra gp (wz RATP_A) t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                GEO FPA ST MI RT SZW WSR CELLS VALS DISJ).
      intros m1 b0 b1 b2 c1 c2 c3 c4 c5 c6 c7 b3 b4 b5 b6 MU WM MI1 RT1 ST1 SZ1 CELLS1.
      destruct CELLS1 as (TI1 & TOZ1 & AD1 & SZP1 & ST1' & RQ1 & WB1 & WIN1 & SZS1).
      set (Wst := [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 68, S + 84); (S + 96, S + 108);
                   (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168)]).
      destruct (A_irwPureA.rk_memA m m1 Lm HA pv z ist s' S W h0 AS nS lo SP 144 Wst SAt GEO ltac:(lia) ltac:(reflexivity)
                  WAP SZ144 INS AS1 AS2
                  ltac:(unfold Wst; repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil) MU SZ1)
        as (MUt & SZt & KS & KP & AW & SHW).
      unfold A_irwStmt.irw_post_curA. cbv beta iota zeta.
      assert (FRZ : A_irwStmt.ir2_frA ist (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post ist rqw rqb) = []).
      { unfold A_irwStmt.ir2_frA. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p. destruct (is_window_blk ist); reflexivity. }
      rewrite FRZ. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA app].
      replace (sd_blocks d (d_blocks d)) with d by (destruct d; reflexivity).
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
      exists b0, b1, b2, c1, c2, c3, c4, c5, c6, c7, b3, b4, b5, b6, FR, fc, m1.
      rewrite (MState.unsigned_lit SP) by lia.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split.
      {
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
        destruct PBLK as (bP & IP & BP1 & BP2). destruct SBLK as (bS & IS & BS1 & BS2).
        unfold HIGHMEM_LO in LOH.
        constructor; [left; left; cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia|].
        constructor; [cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
                      apply shwin_rangeR; [reflexivity| lia| exact SP16| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LOS; lia| lia]|].
        do 4 (constructor; [apply (blk_rangeR _ _ bP); [exact IP| cbn [fst snd]; lia| cbn [fst snd]; lia]|]).
        do 8 (constructor; [apply (blk_rangeR _ _ bS); [exact IS| cbn [fst snd]; lia| cbn [fst snd]; lia]|]).
        constructor. }
      split; [reflexivity|].
      split.
      { eapply A_i2wKitA.aef_cells_munchA; [exact AEF| exact MU| exact WM|].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_rkKitAS.shStkF 144 SP ltac:(lia) ltac:(reflexivity) SP16 ltac:(unfold HIGHMEM_LO in LOH; lia)
                      ltac:(lia)) as (_ & _ & SHA & _).
        clear - SHA PVI SI LOA AL LOS. intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
        cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|].
      split.
      {
        unfold stk_shz0, A_irwStmt.IR_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK.
        unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SZt, SZ0.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_rkKitAS.shStkF 144 SP ltac:(lia) ltac:(reflexivity) SP16 ltac:(unfold HIGHMEM_LO in LOH; lia)
                      ltac:(lia)) as (_ & _ & SHA & SHB2).
        assert (SZlo : shz0 psegsAUS m1 (SP - (144 + 8192)) 4096).
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| clear - SP16; Z.div_mod_to_equations; lia| lia
                                       | eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (SP - (144 + 8192)) (144 + 8192));
                                           [| | | | | exact SZ0]; lia|].
          intros a Ha. pose proof (A_irwPureA.sh_lowR a ltac:(lia)) as A1.
          pose proof (A_irwPureA.sh_ltR a (SP - 144 - 4096) ltac:(lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia))
            as A2.
          apply (A_pureA.munch_atP _ m m1 _ MU); [lia|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
          unfold amem_rng, HIGHMEM_LO, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in PVM, SMA.
          unfold HIGHMEM_LO in LOH. clear - Ha A1 A2 SHA SHB2 PVM SMA LOS LOH.
          cbn [outside]. repeat split; try exact I; lia. }
        replace (144 + 8192) with (4096 + (144 + 4096)) by reflexivity.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS m1 (SP - (4096 + (144 + 4096))) 4096 (144 + 4096));
          [lia| lia| lia| clear - SP16; Z.div_mod_to_equations; lia| clear - SP16; Z.div_mod_to_equations; lia| lia
          | exact SZlo|].
        replace (SP - (4096 + (144 + 4096)) + 4096) with (SP - (144 + 4096)) by lia. exact SZt. }
      split.
      { intros a Ha HC NX. pose proof (A_i2wKitA.aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPA.
        split; [| intros X; apply WM; exact X].
        apply (A_pureA.munch_atP _ m m1 _ MUt Ha). apply A_irwPureA.outside_appR.
        - unfold A_irwStmt.strm_ivlsIA. cbn [outside]. split; [intros R; apply NX; left; exact R|].
          apply blk_outsideR. intros R; apply NX; right; exact R.
        - cbn [outside]. split; [lia| exact I]. }
      split; [unfold Z_OK; lia|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p; apply Permutation_refl|].
      split.
      {
        exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post s' rqw rqb), W, 0.
        split; [exact (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_seq ist s' rqw rqb SQ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_wdw ist rqw rqb WD WBR KEEPW))
                            (rqp_ir2W _ _ _ _))|].
        split; [| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p; reflexivity].
        set (z' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiResetU.zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set ist rqw rqb) z).
        assert (EZ : zs_total_in z' = 0 /\ zs_total_out z' = 0 /\ zs_msg z' = MSG_NULL /\ zs_data_type z' = 0
                     /\ zs_adler z' = (if rqw =? 0 then zs_adler z else Z.land rqw 1))
          by exact (zrk_ir2W ist rqw rqb z).
        destruct EZ as (EZ1 & EZ2 & EZ3 & EZ4 & EZ5).

        A_irwPureA.peelR TOZ1 C40z (pv + 56). apply A_irwPureA.cb16_c8zR in C40z.
        A_irwPureA.peelR C40z TO0 (pv + 48). rename C40z into MS0.
        A_irwPureA.peelR TOZ1 X56 (pv + 64). A_irwPureA.peelR TOZ1 X64 (pv + 72). A_irwPureA.peelR TOZ1 X72 (pv + 80).
        A_irwPureA.peelR TOZ1 X80 (pv + 88). rename TOZ1 into DT1.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state0 in ST1'.
        destruct ST1' as (Q0 & Q24 & Q48 & Q96 & Q120 & Q160 & Q7160).
        A_irwPureA.peelR Q0 K0 (S + 8). A_irwPureA.peelR Q0 K8 (S + 12). A_irwPureA.peelR Q0 K12 (S + 16).
        rename Q0 into K16.
        A_irwPureA.peelR Q24 K24 (S + 28). A_irwPureA.peelR Q24 K28 (S + 32). rename Q24 into K32.
        A_irwPureA.peelR Q48 K48 (S + 56). rename Q48 into K56. A_irwPureA.peelR Q96 K96 (S + 104). rename Q96 into K104.
        A_irwPureA.peelR Q120 K120 (S + 128). rename Q120 into K128. rename Q160 into K160.
        A_irwPureA.peelR Q7160 K7160 (S + 7164). rename Q7160 into K7164.
        A_irwPureA.peelR WB1 K64 (S + 68). A_irwPureA.peelR WB1 K68 (S + 72). A_irwPureA.peelR WB1 K72 (S + 76).
        A_irwPureA.peelR WB1 K76 (S + 80). rename WB1 into K80.
        rename RQ1 into K20.
        apply A_isyncKitA.c4_cellA in K8; [| lia]. apply A_isyncKitA.c4_cellA in K12; [| lia].
        apply A_isyncKitA.c4_cellA in K16; [| lia]. apply A_isyncKitA.c4_cellA in K20; [| lia].
        apply A_isyncKitA.c4_cellA in K24; [| lia]. apply A_isyncKitA.c4_cellA in K28; [| lia].
        apply A_isyncKitA.c4_cellA in K32; [| lia].
        apply A_isyncKitA.c8_cellA in K48; [| lia]. apply A_isyncKitA.c8_cellA in K56; [| lia].
        apply A_isyncKitA.c4_cellA in K64; [| lia]. apply A_isyncKitA.c4_cellA in K68; [| lia].
        apply A_isyncKitA.c4_cellA in K72; [| lia]. apply A_isyncKitA.c4_cellA in K76; [| lia].
        apply A_isyncKitA.c4_cellA in K80; [| lia].
        apply A_isyncKitA.c8_cellA in K96; [| lia]. apply A_isyncKitA.c4_cellA in K104; [| lia].
        apply A_isyncKitA.c8_cellA in K120; [| lia]. apply A_isyncKitA.c8_cellA in K128; [| lia].
        apply A_isyncKitA.c8_cellA in K160; [| lia].
        apply A_isyncKitA.c4_cellA in K7160; [| lia]. apply A_isyncKitA.c4_cellA in K7164; [| lia].
        replace (S + 1384) with (S + 1384 + 4 * 0) in K120, K128, K160 by ring.
        apply (A_isyncKitA.srep_infA_at_updA m m1 Lm HA pv z z' s' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post s' rqw rqb) S W h0 0 SAt).
        - intros x Hx. apply KS; [lia| unfold Wst; cbn [outside]; repeat split; try exact I; lia].
        - exact AW.
        - exact WM.
        - eapply (A_irwPureA.zsrepA_upd_dtR _ _ _ m m1 pv S z _ ni ai ZSR).
          + intros x Hx. apply KP; lia.
          + rewrite Z.add_0_r in CNI. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.rw_cells_keepK; [exact CNI|]. intros x Hx. cbn in Hx. apply KP; lia.
          + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.rw_cells_keepK; [exact CAI|]. intros x Hx. cbn in Hx. apply KP; lia.
          + rewrite EZ1. exact TI1.
          + rewrite EZ2. exact TO0.
          + exists 0. rewrite EZ3. split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.zmsg_infA; left; split; reflexivity| exact MS0].
          + rewrite EZ4. exact DT1.
          + rewrite EZ5. exact AD1.
          + rewrite EZ4. lia.
          + rewrite EZ1. lia.
          + rewrite EZ2. lia.
          + rewrite EZ5. destruct (rqw =? 0); [exact RAD|]. change 1 with (Z.ones 1).
            rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound rqw (2 ^ 1) ltac:(lia)). lia.
        - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.gzh_addrA. cbn. reflexivity.
        - eapply (A_isyncKitA.isl_fupdWA m m1 Wst S _ (iset_head s' h0) _ SC); [lia| lia| exact KS|].
          clear - K8 K12 K16 K20 K24 K28 K32 K48 K56 K64 K68 K72 K76 K80 K96 K104 K120 K128 K160 K7160 K7164.
          unfold Wst, ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
          A_isyncKitA.fupdW_goA ltac:(first [exact K8| exact K12| exact K16| exact K20| exact K24| exact K28| exact K32
                                            | exact K48| exact K56| exact K64| exact K68| exact K72| exact K76| exact K80
                                            | exact K96| exact K104| exact K120| exact K128| exact K160| exact K7160
                                            | exact K7164]).
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_ranges s' rqw rqb RG WRR WBR).
        - apply isk_invA_ir2R; [exact IV| exact WBR|]. intros NW. destruct NF as [W0|EQ]; [contradiction| exact EQ].
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_shA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. split; [exact SZP1| split; [exact SZS1| exact SHW]]. }
      split; [intros CR; exact (InflateCarrier14.car_resetH _ _ _ _ _ _ _ _ _ RUN CR CQ CW)|].
      split; [intros _; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p; reflexivity|].
      split; [intros E; exfalso; apply E; reflexivity|].
      split; [exact (carq_ir2W ist rqw rqb eq_refl eq_refl CQ)|].

      intros x Hx. apply KP; clear - Hx; lia.
    -
      assert (WIN : exists bw kW, is_window_blk ist = Some bw /\ Lm bw = Some kW /\ W = ab3_addr kW + 32
                                  /\ W + arr_len (is_window s') <= ab3_addr kW + ab3_size kW).
      { pose proof BLK as (_ & GW). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.ogrant_atA in GW.
        destruct (is_window_blk s') as [bw|] eqn:EBWs.
        - destruct GW as (kW & LKW & EW1 & EW2). exists bw, kW.
          split; [destruct SQ as (E & _); unfold InflateIeq.icoreq in E; injection E; intros; congruence|].
          split; [exact LKW|]. unfold ab3_addr, ab3_size. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA] in EW1, EW2.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A in EW1, EW2. split; lia.
        - exfalso. apply NW. exact GW. }
      destruct WIN as (bw & kW & EBW & LKW & EWK & WLEN).
      pose proof BLK as (GS & _). destruct GS as (kS & LKS & ES1 & ES2). rewrite ESB in LKS.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA] in ES1, ES2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ES1, ES2.
      assert (DWS : bw <> is_self_blk ist).
      { intros E. rewrite <- E, LKW in LKS. injection LKS as <-.
        pose proof APt as (_ & APW). destruct (APW NW) as (_ & APW2). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in APW2.
        destruct (WIV NW) as (WB0 & WL & _). pose proof (Z.pow_pos_nonneg 2 (is_wbits s') ltac:(lia) ltac:(lia)).
        unfold ab3_addr in EWK. lia. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2U.irh_run_free req_fa G0 ist z bw (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) CK
                    (fun X => NB (eq_trans EWBI X)) EBW) as RUN.
      change (iset_window (iset_window_blk ist None) (arr_make 0 0)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_free_st ist) in RUN.
      change (is_reqwrap ist) with rqw in RUN. change (is_reqbits ist) with rqb in RUN.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_reset_model (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_free_st ist) z rqw rqb CK) in RUN.
      apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                      (fun hk => InflateSync.inflateResetH_m hk ist z) d _ _ RNG s _ _ RUN)).
      cbn [zg_log zg_tick zg_sched32 zg_cfg rev app].

      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ LKW) as INW.
      set (Lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA bw (d_blocks d) LBL).
      assert (LKS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (blk_remove bw (d_blocks d)) Lr (is_self_blk ist) = Some kS).
      { unfold Lr. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_rem; [exact LKS| exact (proj2 IDS)| intros E; apply DWS; symmetry; exact E
                                              | exact LREL]. }
      assert (IKS : In (to_ablock kS) (map to_ablock (LB ++ Lr) ++ FK))
        by exact (ZdEndA5S.In_LBL_heapA LB Lr FK kS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ LKS')).
      destruct PVB as (bP & IBP0 & BP1 & BP2).
      assert (IBP : In (to_ablock bP) (map to_ablock (LB ++ Lr) ++ FK)) by exact (ZdEndA5S.In_LO_heapA LB Lr FK bP IBP0).
      assert (SATOP : S + 7176 <= ATOP).
      { pose proof (ZdEndA2S.ablk3_factsA AI _ _ _ _ _ kS HP (ZdEndA5S.In_LBL_heapA LB LBL FK kS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ LKS)))
          as (_ & _ & KT & _). unfold ab3_addr, ab3_size in KT. lia. }

      assert (URZ : 4096 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR_RA_ZF < 2 ^ 63 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR_RA_ZF mod 2 = 0)
        by (clear; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR_RA_ZF; repeat split; lia).

      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_bindDS RNG _ _ d s
        (fun (pr : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
           snd pr = sd_blocks d (blk_remove bw (d_blocks d))
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk L RNG RNG' /\ psa_so st' = psa_so s /\

           exists (m1 m2 : mem) (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
             ms' = MS (mkR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR_RA_ZF) (wz (SP - 144)) gp (wz RATP_A) u5 u6 u7 (wz (-2)) (wz (pv + 64))
                           u10 u11 u12 u13 u14 u15 u16 u17
                           (wz (pv + 72)) (wz (pv + 56)) (wz (S + 68)) (wz (S + 64)) (wz (shadow_of (S + 64)))
                           (wz SHB) (wz (shadow_of (pv + 64))) (wz (shadow_of (pv + 72)))
                           (wz (shadow_of (pv + 56))) (wz S) u28 u29 u30 u31)
                      FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR_RA_ZF) fc None m2 (seg_rom psegsAUS)
             /\ munch [(SP - 144, SP)] m m1 /\ wmono psegsAUS m m1
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_frame SP m1 pv S ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells m1 pv S (zs_total_in z) (zs_total_out z) mw ZA0 ZF0 0 (zs_data_type z) (zs_adler z)
                  (is_mode s') (is_last s') (is_wrap s' mod 2 ^ 32) (is_havedict s') (is_flags s') (is_dmax s')
                  (is_total s') h0 (is_hold s') (is_bits s')
                  (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_lencode s'))
                  (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_distcode s'))
                  (S + 1384 + 4 * is_next s') (is_sane s') (is_back s') rqw rqb (is_wbits s') (is_wsize s')
                  (is_whave s') (is_wnext s') W
             /\ AHEAPa L RNG' (psa_m st') (map to_ablock (LB ++ Lr) ++ FK) m2
             /\ mem_inv psegsAUS m2 /\ stk psegsAUS m2 lo (SP - 144)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI (map to_ablock (LB ++ Lr) ++ FK)
                  (SP - 144) m1 m2)).
      +
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
        eapply (A_irF.airA_fr_ok RNG FR fc SP lo pv S _ m (zs_total_in z) (zs_total_out z) mw ZA0 ZF0 0 (zs_data_type z)
                  (zs_adler z)
                  (is_mode s') (is_last s') (is_wrap s' mod 2 ^ 32) (is_havedict s') (is_flags s') (is_dmax s')
                  (is_total s') h0 (is_hold s') (is_bits s')
                  (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_lencode s'))
                  (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_distcode s'))
                  (S + 1384 + 4 * is_next s') (is_sane s') (is_back s') rqw rqb (is_wbits s') (is_wsize s')
                  (is_whave s') (is_wnext s') W
                  ra gp (wz RATP_A) t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  GEO FPA ST MI RT CELLS VALS ZFE NB NW).
        intros m1 MU1 WM1 MI1 RT1 ST1 FR1 CELLS1.
        clear NB NW DWS.
        apply evtF_done.
        assert (HP1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1).
        { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU1| exact WM1|].
          constructor; [| constructor]. left; left. cbn [fst snd]. unfold HIGHMEM_LO in LOH. lia. }
        replace (Z_to_bv 64 W) with (Z_to_bv 64 (ab3_addr kW + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A))
          by (rewrite EWK; reflexivity).
        change (Z_to_bv 64 ZF0) with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZFREE).

        eapply (ZdEndA1WS.ade_hfreeA AI RESV FISHZ L RNG d s LB LBL FK m1 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR_RA_ZF) gp t0 t1 t2 (wz (-2))
                  (wz (pv + 64)) (wz 0) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZFREE) (wz (S + 88)) (wz (shadow_of (S + 68)))
                  (wz (shadow_of (S + 88))) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR_K) a7
                  (wz (pv + 72)) (wz (pv + 56)) (wz (S + 68)) (wz (S + 64)) (wz (shadow_of (S + 64)))
                  (wz SHB) (wz (shadow_of (pv + 64))) (wz (shadow_of (pv + 72)))
                  (wz (shadow_of (pv + 56))) (wz S) t3 t4 t5 t6 FR fc (SP - 144) lo bw kW []);
          [exact HP1| exact LREL| exact LKW| exact MI1| exact ST1| exact LOA
          | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK; clear - LOS; lia
          | clear - SP16; Z.div_mod_to_equations; lia| clear - SPT; lia
          | rewrite unsigned_lit by (clear - URZ; lia); exact UF
          |
            right; assert (E2 : bv_unsigned (Z_to_bv 64 (-2)) = 18446744073709551614) by reflexivity;
            rewrite E2; clear - TOP47; lia
          | rewrite unsigned_lit by (clear - URZ; lia); clear - URZ; lia
          | rewrite unsigned_lit by (clear - URZ; lia);
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR_RA_ZF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; clear; lia
          | exact FSTK| ].
        intros RNG' st' m2 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA2 SO2 MI2 ST2 KP2 IK2.
        rewrite ret_pc_even by (clear - URZ; lia).
        cbn [ZHooksD.replayD]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_retDS. apply evtF_done.
        cbn [snd]. split; [reflexivity|]. split; [exact LE|]. split; [exact SO2|].
        exists m1, m2, t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'.
        split; [reflexivity|]. split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|]. split; [exact CELLS1|].
        split; [exact HA2|]. split; [exact MI2|]. split; [exact ST2| exact KP2].
      +
        intros [] d5 st5 RNG5 ms5 (ED5 & LE5 & SO5 & m1 & m2 & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16
                                    & u17 & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & FR1 & CELLS1 & HA2 & MI2 & ST2 & KP2).
        cbn [snd] in ED5. subst d5 ms5.
        clear NB NW DWS.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_modify_retS. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.sd_alloc_n_selfAS.
        set (LBr := map to_ablock (LB ++ Lr) ++ FK) in *.
        unfold HIGHMEM_LO in LOH.
        assert (RT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HA2 RT).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_rkKitAS.shStkF 144 SP ltac:(clear; lia) ltac:(reflexivity) SP16 ltac:(clear - LOS LOH; lia)
                      ltac:(exact SPH)) as (NSH & ESH & SHA & SHB2).

        assert (FR2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_frame SP m2 pv S ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_frame in FR1 |- *.
          eapply (ZdEndA2S.rw_cells_pres_stkA AI _ (SP - 144));
            [exact KP2| exact FR1| clear - LOS LOH; lia| clear; lia| cbn; clear - SPH; lia]. }

        assert (SZ2 : stk_shz0 psegsAUS m2 (SP - 144) AM_STK).
        { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SZW |- *.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [clear - LOS LOH; lia| clear - SP16; Z.div_mod_to_equations; lia| clear; lia
                                        | exact SZW|].
          intros a Ha.
          pose proof (A_irwPureA.sh_lowR a ltac:(clear - Ha LOS LOH; lia)) as A1.
          pose proof (A_irwPureA.sh_highR a ltac:(clear - Ha LOS LOH SPH; lia)) as A2.
          assert (HCa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LBr (SP - 144) (shadow_of a))
            by (apply (A_i2wKitA.shadow_clientA AI); clear - Ha LOA LOS SPH; lia).
          destruct (KP2 (shadow_of a) ltac:(clear - A1 A2; lia) HCa) as [E2 _]. rewrite E2.
          apply (A_pureA.munch_atP _ m m1 _ MU1); [clear - A1 A2; lia|]. cbn [outside].
          split; [clear - A2 LOS LOH; lia| exact I]. }
        destruct CELLS1 as (TI1 & TOZS1 & AD1 & SZP1 & AW1 & S0C1 & RQ1 & WB1 & WIN1 & SZS1).
        assert (PZ : forall A cs, rw_cells psegsAUS m1 A cs -> pv <= A -> A + Z.of_nat (cells_size cs) <= pv + 112 ->
                       rw_cells psegsAUS m2 A cs).
        { intros A cs RC B1 B2. eapply (ZdEndA2S.rw_cells_pres_blkA AI _ _ m1 m2 A cs (to_ablock bP)); [exact KP2| exact RC
                                                                                                    | exact IBP| ..];
            unfold to_ablock; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size];
            unfold ab3_addr, ab3_size in BP1, BP2; clear - B1 B2 BP1 BP2 PV0 PVB47; lia. }
        assert (SZ : forall A cs, rw_cells psegsAUS m1 A cs -> S <= A -> A + Z.of_nat (cells_size cs) <= S + 7176 ->
                       rw_cells psegsAUS m2 A cs).
        { intros A cs RC B1 B2. eapply (ZdEndA2S.rw_cells_pres_blkA AI _ _ m1 m2 A cs (to_ablock kS)); [exact KP2| exact RC
                                                                                                    | exact IKS| ..];
            unfold to_ablock; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size];
            clear - B1 B2 ES1 ES2 SI SH47; lia. }
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state0 in S0C1. destruct S0C1 as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
        assert (CELLS2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells m2 pv S (zs_total_in z) (zs_total_out z) mw ZA0 ZF0 0 (zs_data_type z)
                  (zs_adler z)
                  (is_mode s') (is_last s') (is_wrap s' mod 2 ^ 32) (is_havedict s') (is_flags s') (is_dmax s')
                  (is_total s') h0 (is_hold s') (is_bits s')
                  (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_lencode s'))
                  (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_distcode s'))
                  (S + 1384 + 4 * is_next s') (is_sane s') (is_back s') rqw rqb (is_wbits s') (is_wsize s')
                  (is_whave s') (is_wnext s') W).
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state0.
          refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
          - apply PZ; [exact TI1| clear; lia| cbn; clear; lia].
          - apply PZ; [exact TOZS1| clear; lia| cbn; clear; lia].
          - apply PZ; [exact AD1| clear; lia| cbn; clear; lia].
          - apply (shz0_blkR L RNG5 (psa_m st5) LBr m2 bP);
              [exact HA2| exact IBP| exact BP1| exact BP2| exact PV8z| reflexivity| clear; lia].
          - apply (asan_win_blkR L RNG5 (psa_m st5) LBr m2 bP);
              [exact HA2| exact IBP| clear - BP1; lia| clear - BP2; lia| clear; lia| | clear; lia].
            clear - PVM. unfold amem_rng, HIGHMEM_LO, SHB in PVM |- *. lia.
          - refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))));
              (apply SZ; [eassumption| clear; lia| cbn; clear; lia]).
          - apply SZ; [exact RQ1| clear; lia| cbn; clear; lia].
          - apply SZ; [exact WB1| clear; lia| cbn; clear; lia].
          - apply SZ; [exact WIN1| clear; lia| cbn; clear; lia].
          - apply (shz0_blkR L RNG5 (psa_m st5) LBr m2 kS);
              [exact HA2| exact IKS| unfold ab3_addr; clear - ES1; lia| unfold ab3_addr, ab3_size; clear - ES1 ES2; lia
              | clear - S16; Z.div_mod_to_equations; lia| reflexivity| clear; lia]. }
        clear PZ SZ.

        assert (FP5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_fp RNG5 SP pv S).
        { destruct FPA as (F1 & F2 & _).
          destruct (ZdEndA2S.ablk3_rngA AI _ _ _ _ _ bP pv 112 14 HA2 IBP
                      ltac:(exact BP1) ltac:(exact BP2) ltac:(clear; lia) ltac:(clear; lia)
                      ltac:(clear - BP2; unfold ab3_addr, ab3_size in *; unfold shadow_of, SHB;
                            rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia))
            as (R3 & R4).
          destruct (ZdEndA2S.ablk3_rngA AI _ _ _ _ _ kS S 7176 897 HA2 IKS
                      ltac:(unfold ab3_addr; clear - ES1; lia) ltac:(unfold ab3_addr, ab3_size; clear - ES1 ES2; lia)
                      ltac:(clear; lia) ltac:(clear; lia)
                      ltac:(clear - ES1 ES2; unfold ab3_addr, ab3_size in *; unfold shadow_of, SHB;
                            rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia))
            as (R5 & R6).
          refine (conj _ (conj _ (conj R3 (conj R4 (conj R5 R6))))).
          - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact LE5| exact F1|].
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI. lia.
          - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact LE5| exact F2|].
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in G4. lia. }
        assert (WSR5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG5 (pv + 40) 16).
        { destruct bP as [[pP AP] nP]. unfold to_ablock in IBP. cbn [fst snd] in IBP.
          unfold ab3_addr, ab3_size in BP1, BP2. cbn [fst snd] in BP1, BP2.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 IBP)
            as (_ & (BK & _ & _ & B16) & _ & _ & _ & _ & _ & RLO & RHI & RL1 & RH1 & RL2 & RH2 & RW & _).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in RW |- *.
          rewrite !Z.shiftr_div_pow2 in RW by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8 in RW |- *.
          eapply rng_sub; [exact RW| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia]. }
        eapply (A_irF.airA_zf_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok RNG5 FR fc SP lo pv S _ m2 (zs_total_in z)
                  (zs_total_out z) mw ZA0 ZF0 0 (zs_data_type z) (zs_adler z)
                  (is_mode s') (is_last s') (is_wrap s' mod 2 ^ 32) (is_havedict s') (is_flags s')
                  (is_dmax s') (is_total s') h0 (is_hold s') (is_bits s')
                  (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_lencode s'))
                  (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_distcode s'))
                  (S + 1384 + 4 * is_next s') (is_sane s') (is_back s') rqw rqb (is_wbits s') (is_wsize s')
                  (is_whave s') (is_wnext s') W
                  ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR_RA_ZF) gp (wz RATP_A) u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31
                  GEO FP5 ST2 MI2 RT2 SZ2 WSR5 FR2 CELLS2 VALS).
        intros m4 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 MU4 WM4 MI4 RT4 ST4 SZ4 CELLS4.
        destruct CELLS4 as (TI4 & TOZ4 & AD4 & SZP4 & ST4' & RQ4 & WB4 & WIN4 & SZS4).

        assert (HA4 : AHEAPa L RNG5 (psa_m st5) LBr m4).
        { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HA2| exact MU4| exact WM4|].
          constructor; [left; left; cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia|].
          constructor; [cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
                        apply shwin_rangeR; [reflexivity| clear; lia| exact SP16| clear - LOA LOS; lia| exact SPH]|].
          do 4 (constructor; [apply (blk_rangeR _ _ bP); [exact IBP| cbn [fst snd]; clear - BP1 BP2; lia
                                                          | cbn [fst snd]; clear - BP1 BP2; lia]|]).
          do 8 (constructor; [apply (blk_rangeR _ _ kS); [exact IKS| unfold ab3_addr; cbn [fst snd]; clear - ES1 ES2; lia
                                                          | unfold ab3_addr, ab3_size; cbn [fst snd]; clear - ES1 ES2; lia]|]).
          constructor. }

        assert (CH : forall a, 0 <= a < 2 ^ 64 -> (SP <= a \/ a < ATOP) ->
                       ~ (shadow_of (SP - 144 - 4096) <= a < shadow_of (SP - 144)) -> ~ (pv <= a < pv + 112) ->
                       ~ (S <= a < S + 7176) ->
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LBr (SP - 144) a ->
                       m4 (Mem.wa a) = m (Mem.wa a)
                       /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m4 (Mem.wa a) <> None)).
        { intros a Ha SPA NW' NP NS HC.
          assert (E4 : m4 (Mem.wa a) = m2 (Mem.wa a)).
          { apply (A_pureA.munch_atP _ m2 m4 _ MU4 Ha). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
            clear - SPA NW' NP NS LOA LOS. cbn [outside]. repeat split; try exact I; lia. }
          destruct (KP2 a Ha HC) as [E2 W2].
          assert (E1 : m1 (Mem.wa a) = m (Mem.wa a)).
          { apply (A_pureA.munch_atP _ m m1 _ MU1 Ha). clear - SPA LOA LOS. cbn [outside]. split; [lia| exact I]. }
          split; [rewrite E4, E2, E1; reflexivity|].
          intros X. apply WM4, W2, WM1, X. }

        assert (SHK : forall a, (SP - (144 + 8192) <= a < SP - 144 - 4096 \/ SP - 144 <= a < SP) ->
                        m4 (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))).
        { intros a Ha.
          pose proof (A_irwPureA.sh_lowR a ltac:(clear - Ha LOS LOH; lia)) as A1.
          pose proof (A_irwPureA.sh_highR a ltac:(clear - Ha LOS LOH SPH; lia)) as A2.
          assert (A3 : shadow_of a < shadow_of (SP - 144 - 4096) \/ shadow_of (SP - 144) <= shadow_of a).
          { destruct Ha as [Ha|Ha]; [left; apply A_irwPureA.sh_ltR; [clear - Ha LOS LOH; lia
                                                                    | clear - SP16; Z.div_mod_to_equations; lia]
                                   | right; apply A_irwPureA.sh_monoR; clear - Ha LOS LOH; lia]. }
          refine (proj1 (CH (shadow_of a) ltac:(clear - A1 A2; lia) ltac:(clear - A2 AL; lia) ltac:(clear - A3; lia)
                           _ _ _)).
          - unfold amem_rng, HIGHMEM_LO, SHB in PVM. clear - A1 A2 PVM. lia.
          - unfold amem_rng, HIGHMEM_LO, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SMA. clear - A1 A2 SMA. lia.
          - apply (A_i2wKitA.shadow_clientA AI). clear - Ha LOA LOS SPH. lia. }

        assert (KPC : forall x, pv <= x < pv + 112 -> ~ (pv + 16 <= x < pv + 24) -> ~ (pv + 40 <= x < pv + 56) ->
                        ~ (pv + 88 <= x < pv + 92) -> ~ (pv + 96 <= x < pv + 104) -> m4 (Mem.wa x) = m (Mem.wa x)).
        { pose proof GEO as (_ & _ & _ & _ & _ & _ & _ & PLO & _ & _ & _ & _ & _ & _ & PSD & _).
          intros x Hx H1 H2 H2b H3.
          assert (Hx64 : 0 <= x < 2 ^ 64) by (clear - Hx PV0 PVB47; lia).
          assert (E4 : m4 (Mem.wa x) = m2 (Mem.wa x)).
          { apply (A_pureA.munch_atP _ m2 m4 _ MU4 Hx64). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
            unfold amem_rng, HIGHMEM_LO, SHB in PVM.
            clear - Hx H1 H2 H2b H3 PVM SHA SHB2 ESH PLO PSD LOS. cbn [outside]. repeat split; try exact I; lia. }
          assert (E2 : m2 (Mem.wa x) = m1 (Mem.wa x)).
          { refine (proj1 (KP2 x Hx64 _)). right; right; left. exists (to_ablock bP). split; [exact IBP|].
            unfold to_ablock; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
            unfold ab3_addr, ab3_size in BP1, BP2. clear - Hx BP1 BP2. lia. }
          assert (E1 : m1 (Mem.wa x) = m (Mem.wa x)).
          { apply (A_pureA.munch_atP _ m m1 _ MU1 Hx64). clear - Hx PLO LOS. cbn [outside]. split; [lia| exact I]. }
          rewrite E4, E2, E1. reflexivity. }
        unfold A_irwStmt.irw_post_curA. cbv beta iota zeta.
        assert (FRF : A_irwStmt.ir2_frA ist (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_free_st ist) rqw rqb) = [bw]).
        { unfold A_irwStmt.ir2_frA. rewrite EBW. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p. reflexivity. }
        rewrite FRF.
        assert (EB1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA [bw] (d_blocks d) = blk_remove bw (d_blocks d))
          by (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA]; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bremA_remove).
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA [bw] (d_blocks d) LBL) with Lr.
        split; [exact LE5|].
        exists v0, v1, v2, e1, e2, e3, e4, e5, e6, e7, v3, v4, v5, v6, FR, fc, m4.
        rewrite (MState.unsigned_lit SP) by (clear - LOS LOH SPH; lia).
        split; [reflexivity|]. split; [exact FRM|]. split; [rewrite EB1; reflexivity|].
        split; [exact HA4|].
        split; [exact SO5|].
        split.
        { eapply A_i2wKitA.aef_cells_munchA; [| exact MU4| exact WM4|].
          - eapply (A_i2wKitA.aef_cells_presA AI _ _ m1 m2); [| exact HCI| exact KP2].
            eapply A_i2wKitA.aef_cells_munchA; [exact AEF| exact MU1| exact WM1|].
            clear - LOA AL LOS. intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
            repeat split; try exact I; lia.
          - clear - SHA PVI SI LOA AL LOS. intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
            cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
        split; [exact MI4|]. split; [exact RT4|]. split; [exact ST4|].
        split.
        {
          unfold stk_shz0, A_irwStmt.IR_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK.
          unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SZ4, SZ0.
          assert (SZlo : shz0 psegsAUS m4 (SP - (144 + 8192)) 4096).
          { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [clear - LOS LOH; lia| clear - SP16; Z.div_mod_to_equations; lia| clear; lia
                                         | eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (SP - (144 + 8192)) (144 + 8192));
                                             [| | | | | exact SZ0]; clear - LOS LOH SPH; lia|].
            intros a Ha. apply SHK. clear - Ha. lia. }
          assert (SZhi : shz0 psegsAUS m4 (SP - 144) 144).
          { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [clear - LOS LOH; lia| clear - SP16; Z.div_mod_to_equations; lia| clear; lia
                                         | eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (SP - (144 + 8192)) (144 + 8192));
                                             [| | | | | exact SZ0]; clear - LOS LOH SPH; lia|].
            intros a Ha. apply SHK. clear - Ha. lia. }
          assert (SZmid : shz0 psegsAUS m4 (SP - (144 + 8192)) (4096 + 4096)).
          { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS m4 (SP - (144 + 8192)) 4096 4096);
              [clear - LOS LOH; lia| clear; lia| clear; lia| clear - SP16; Z.div_mod_to_equations; lia
              | clear - SP16; Z.div_mod_to_equations; lia| clear - SPH; lia| exact SZlo|].
            replace (SP - (144 + 8192) + 4096) with (SP - 144 - 4096) by (clear; lia). exact SZ4. }
          change (shz0 psegsAUS m4 (SP - (144 + 8192)) (4096 + 4096 + 144)).
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS m4 (SP - (144 + 8192)) (4096 + 4096) 144);
            [clear - LOS LOH; lia| clear; lia| clear; lia| clear - SP16; Z.div_mod_to_equations; lia
            | clear - SP16; Z.div_mod_to_equations; lia| clear - SPH; lia| exact SZmid|].
          replace (SP - (144 + 8192) + (4096 + 4096)) with (SP - 144) by (clear; lia). exact SZhi. }
        split.
        {
          intros a Ha HC NX. pose proof (A_i2wKitA.aclient_splitA AI _ _ _ _ _ _ _ HA4 HC) as SPA.
          pose proof (A_i2wKitA.aclient_lowerA AI _ SP (SP - 144) a ltac:(clear; lia) HC) as HC'.
          assert (NP : ~ (pv <= a < pv + 112)) by (intros R; apply NX; left; exact R).
          assert (NS : ~ (S <= a < S + 7176)).
          { intros R. apply NX. right. exists (is_self_blk ist), kS. split; [left; reflexivity|].
            split; [exact LKS| unfold ab3_addr, ab3_size; clear - R ES1 ES2; lia]. }
          destruct (Z_lt_le_dec a (shadow_of (SP - 144 - 4096))) as [X1|X1];
            [| destruct (Z_lt_le_dec a (shadow_of (SP - 144))) as [X2|X2]].
          - apply CH; [exact Ha| exact SPA| clear - X1; lia| exact NP| exact NS| exact HC'].
          -
            assert (SZm : shz0 psegsAUS m (SP - 144 - 4096) 4096)
              by (unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SZW; exact SZW).
            split.
            + apply (A_irwPureA.shz0_bothR m m4 (SP - 144 - 4096) 4096 a SZm);
                [unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SZ4; exact SZ4| clear - SHA; lia| clear - X1 X2 NSH ESH; lia].
            + destruct (KP2 a Ha HC') as [_ W2]. intros X. apply WM4, W2, WM1, X.
          - apply CH; [exact Ha| exact SPA| clear - X2; lia| exact NP| exact NS| exact HC']. }
        split; [unfold Z_OK; lia|].
        split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA; rewrite EBW; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p; cbn; apply perm_swap|].
        split.
        {
          exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_free_st s') rqw rqb), 0, 0.
          split; [exact (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_seq_f ist s' rqw rqb SQ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_wdw_f ist rqw rqb WBR))
                              (rqp_ir2W _ _ _ _))|].
          split; [| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p; reflexivity].
          set (z' :=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiResetU.zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_free_st ist) rqw rqb) z).
          assert (EZ : zs_total_in z' = 0 /\ zs_total_out z' = 0 /\ zs_msg z' = MSG_NULL /\ zs_data_type z' = 0
                       /\ zs_adler z' = (if rqw =? 0 then zs_adler z else Z.land rqw 1))
            by exact (zrk_ir2W (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_free_st ist) rqw rqb z).
          destruct EZ as (EZ1 & EZ2 & EZ3 & EZ4 & EZ5).
          set (Wr := [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 68, S + 84); (S + 88, S + 108);
                      (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168)]).
          pose proof GEO as (_ & _ & _ & _ & _ & _ & _ & PLO & _ & _ & _ & _ & _ & _ & PSD & _).

          assert (KS : forall x, S <= x < S + 7176 -> outside Wr x -> m4 (Mem.wa x) = m (Mem.wa x)).
          { intros x Hx HO. unfold Wr in HO. cbn [outside] in HO.
            assert (Hx64 : 0 <= x < 2 ^ 64) by (clear - Hx SI SH47; lia).
            assert (E4 : m4 (Mem.wa x) = m2 (Mem.wa x)).
            { apply (A_pureA.munch_atP _ m2 m4 _ MU4 Hx64). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
              unfold amem_rng, HIGHMEM_LO, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SMA.
              clear - Hx HO SMA SHA SHB2 ESH SATOP LOA LOS PSD. cbn [outside]. repeat split; try exact I; lia. }
            assert (E2 : m2 (Mem.wa x) = m1 (Mem.wa x)).
            { refine (proj1 (KP2 x Hx64 _)). right; right; left. exists (to_ablock kS). split; [exact IKS|].
              unfold to_ablock; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. clear - Hx ES1 ES2. lia. }
            assert (E1 : m1 (Mem.wa x) = m (Mem.wa x)).
            { apply (A_pureA.munch_atP _ m m1 _ MU1 Hx64). clear - Hx SATOP LOA LOS. cbn [outside].
              split; [lia| exact I]. }
            rewrite E4, E2, E1. reflexivity. }
          assert (KP : forall x, pv <= x < pv + 112 -> ~ (pv + 16 <= x < pv + 24) -> ~ (pv + 40 <= x < pv + 56) ->
                         ~ (pv + 88 <= x < pv + 92) -> ~ (pv + 96 <= x < pv + 104) -> m4 (Mem.wa x) = m (Mem.wa x)).
          { intros x Hx H1 H2 H2b H3.
            assert (Hx64 : 0 <= x < 2 ^ 64) by (clear - Hx PV0 PVB47; lia).
            assert (E4 : m4 (Mem.wa x) = m2 (Mem.wa x)).
            { apply (A_pureA.munch_atP _ m2 m4 _ MU4 Hx64). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
              unfold amem_rng, HIGHMEM_LO, SHB in PVM.
              clear - Hx H1 H2 H2b H3 PVM SHA SHB2 ESH PLO PSD LOS. cbn [outside]. repeat split; try exact I; lia. }
            assert (E2 : m2 (Mem.wa x) = m1 (Mem.wa x)).
            { refine (proj1 (KP2 x Hx64 _)). right; right; left. exists (to_ablock bP). split; [exact IBP|].
              unfold to_ablock; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
              unfold ab3_addr, ab3_size in BP1, BP2. clear - Hx BP1 BP2. lia. }
            assert (E1 : m1 (Mem.wa x) = m (Mem.wa x)).
            { apply (A_pureA.munch_atP _ m m1 _ MU1 Hx64). clear - Hx PLO LOS. cbn [outside]. split; [lia| exact I]. }
            rewrite E4, E2, E1. reflexivity. }

          assert (WRK : forall A n blk, Mem.wr_at psegsAUS m A n -> In (to_ablock blk) LBr -> ab3_addr blk <= A ->
                          A + n <= ab3_addr blk + ab3_size blk -> Mem.wr_at psegsAUS m4 A n).
          { intros A n blk (WA0 & WA1 & WAx) IN B1 B2. split; [exact WA0|]. split; [exact WA1|]. intros i Hi.
            assert (HCi : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LBr (SP - 144) (A + i)).
            { right; right; left. exists (to_ablock blk). split; [exact IN|].
              unfold to_ablock; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
              unfold ab3_addr, ab3_size in B1, B2. clear - Hi B1 B2. lia. }
            destruct (KP2 (A + i) ltac:(clear - Hi WA0 WA1; lia) HCi) as [_ W2].
            apply WM4, W2, WM1, WAx, Hi. }

          A_irwPureA.peelR TOZ4 C40z (pv + 56). apply A_irwPureA.cb16_c8zR in C40z.
          A_irwPureA.peelR C40z TO0 (pv + 48). rename C40z into MS0.
          A_irwPureA.peelR TOZ4 X56 (pv + 64). A_irwPureA.peelR TOZ4 X64 (pv + 72). A_irwPureA.peelR TOZ4 X72 (pv + 80).
          A_irwPureA.peelR TOZ4 X80 (pv + 88). rename TOZ4 into DT4.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state0 in ST4'.
          destruct ST4' as (Q0 & Q24 & Q48 & Q96 & Q120 & Q160 & Q7160).
          A_irwPureA.peelR Q0 K0 (S + 8). A_irwPureA.peelR Q0 K8 (S + 12). A_irwPureA.peelR Q0 K12 (S + 16).
          rename Q0 into K16.
          A_irwPureA.peelR Q24 K24 (S + 28). A_irwPureA.peelR Q24 K28 (S + 32). rename Q24 into K32.
          A_irwPureA.peelR Q48 K48 (S + 56). rename Q48 into K56. A_irwPureA.peelR Q96 K96 (S + 104). rename Q96 into K104.
          A_irwPureA.peelR Q120 K120 (S + 128). rename Q120 into K128. rename Q160 into K160.
          A_irwPureA.peelR Q7160 K7160 (S + 7164). rename Q7160 into K7164.
          A_irwPureA.peelR WB4 K64 (S + 68). A_irwPureA.peelR WB4 K68 (S + 72). A_irwPureA.peelR WB4 K72 (S + 76).
          A_irwPureA.peelR WB4 K76 (S + 80). rename WB4 into K80.
          rename RQ4 into K20. rename WIN4 into K88.
          apply A_isyncKitA.c4_cellA in K8; [| lia]. apply A_isyncKitA.c4_cellA in K12; [| lia].
          apply A_isyncKitA.c4_cellA in K16; [| lia]. apply A_isyncKitA.c4_cellA in K20; [| lia].
          apply A_isyncKitA.c4_cellA in K24; [| lia]. apply A_isyncKitA.c4_cellA in K28; [| lia].
          apply A_isyncKitA.c4_cellA in K32; [| lia].
          apply A_isyncKitA.c8_cellA in K48; [| lia]. apply A_isyncKitA.c8_cellA in K56; [| lia].
          apply A_isyncKitA.c4_cellA in K64; [| lia]. apply A_isyncKitA.c4_cellA in K68; [| lia].
          apply A_isyncKitA.c4_cellA in K72; [| lia]. apply A_isyncKitA.c4_cellA in K76; [| lia].
          apply A_isyncKitA.c4_cellA in K80; [| lia]. apply A_isyncKitA.c8_cellA in K88; [| lia].
          apply A_isyncKitA.c8_cellA in K96; [| lia]. apply A_isyncKitA.c4_cellA in K104; [| lia].
          apply A_isyncKitA.c8_cellA in K120; [| lia]. apply A_isyncKitA.c8_cellA in K128; [| lia].
          apply A_isyncKitA.c8_cellA in K160; [| lia].
          apply A_isyncKitA.c4_cellA in K7160; [| lia]. apply A_isyncKitA.c4_cellA in K7164; [| lia].
          replace (S + 1384) with (S + 1384 + 4 * 0) in K120, K128, K160 by ring.
          apply (srep_infA_at_dropA m m4 Lm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (blk_remove bw (d_blocks d)) Lr) HA pv z z' s'
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_free_st s') rqw rqb) S W h0 0 SAt).
          - intros x Hx. apply KS; [lia| unfold Wr; cbn [outside]; repeat split; try exact I; lia].
          - eapply (A_irwPureA.zsrepA_upd_dtR _ _ _ m m4 pv S z _ ni ai ZSR).
            + intros x Hx. apply KP; lia.
            + rewrite Z.add_0_r in CNI. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.rw_cells_keepK; [exact CNI|]. intros x Hx. cbn in Hx. apply KP; lia.
            + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.rw_cells_keepK; [exact CAI|]. intros x Hx. cbn in Hx. apply KP; lia.
            + rewrite EZ1. exact TI4.
            + rewrite EZ2. exact TO0.
            + exists 0. rewrite EZ3. split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.zmsg_infA; left; split; reflexivity| exact MS0].
            + rewrite EZ4. exact DT4.
            + rewrite EZ5. exact AD4.
            + rewrite EZ4. lia.
            + rewrite EZ1. lia.
            + rewrite EZ2. lia.
            + rewrite EZ5. destruct (rqw =? 0); [exact RAD|]. change 1 with (Z.ones 1).
              rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound rqw (2 ^ 1) ltac:(lia)). lia.
          - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.gzh_addrA. cbn. reflexivity.
          - unfold ISLayout.isl_scalars in SC |- *.
            eapply (A_isyncKitA.fields_fupdWA m m4 Wr S _ _ _ 7176 SC ISLayout.isl_layout_within); [exact KS| | lia| lia].
            clear - K8 K12 K16 K20 K24 K28 K32 K48 K56 K64 K68 K72 K76 K80 K88 K96 K104 K120 K128 K160 K7160 K7164.
            unfold Wr, ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
            A_isyncKitA.fupdW_goA ltac:(first [exact K8| exact K12| exact K16| exact K20| exact K24| exact K28| exact K32
                                              | exact K48| exact K56| exact K64| exact K68| exact K72| exact K76| exact K80
                                              | exact K88| exact K96| exact K104| exact K120| exact K128| exact K160
                                              | exact K7160| exact K7164]).
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p. reflexivity.
          - rewrite ESB, LKS', LKS. reflexivity.
          - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_ranges _ rqw rqb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_ranges_f s' RG) WRR WBR).
          - exact (isk_invA_ir2fR s' rqw rqb S W pv IV).
          - apply (WRK S 7176 kS); [exact WS| exact IKS| unfold ab3_addr; clear - ES1; lia
                                   | unfold ab3_addr, ab3_size; clear - ES1 ES2; lia].
          - pose proof WRb as (_ & _ & WPv). apply (WRK pv 112 bP); [exact WPv| exact IBP| exact BP1| exact BP2].
          - exact SZP4.
          - exact SZS4. }
        split; [intros CR; exact (InflateCarrier14.car_resetH _ _ _ _ _ _ _ _ _ RUN CR CQ CW)|].
        split; [intros _; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p; reflexivity|].
        split; [intros E; exfalso; apply E; reflexivity|].
        split; [exact (carq_ir2fW ist rqw rqb eq_refl eq_refl CQ)|].

        intros x Hx. apply KPC; clear - Hx; lia.
  Qed.

  Lemma irw_post_cur_weakA : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv
      ist z m sT S r s' RNG' ms',
    A_irwStmt.irw_post_curA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist z m sT S
      r s' RNG' ms' ->
    A_irwStmt.irw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist z m
      r s' RNG' ms'.
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist z m sT S r s' RNG' ms' H.
    unfold A_irwStmt.irw_post_curA in H. unfold A_irwStmt.irw_postA.
    destruct r as [[[ist' z'] rcv] d']. cbv beta iota zeta in H |- *.
    destruct H as (H1 & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & E & F0
                   & ED & HP & SO & AEF & MI & RT & ST & SZ & FRAME & RC & PERM & (st3 & W3 & h3 & SQ3 & SA3 & _) & CAR
                   & HD & NE & CQ & _).
    split; [exact H1|].
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    refine (conj E (conj F0 (conj ED (conj HP (conj SO (conj AEF (conj MI (conj RT (conj ST (conj SZ (conj FRAME
              (conj RC (conj PERM (conj _ (conj CAR (conj HD (conj NE CQ))))))))))))))))).
    exists st3. split; [exact SQ3|]. exists S, W3, h3. exact SA3.
  Qed.

  Theorem irw_A : A_irwStmt.inflateReset_stmtA AI RESV.
  Proof.
    unfold A_irwStmt.inflateReset_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv z ist PRE UF SR CQ CW PVB APT FPS.
    destruct SR as (sT & SQR & S & W & h0 & SAt).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - exact (irw_cur_A L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3 t4 t5 t6 FR fc lo pv z ist sT S W h0 PRE UF SQR SAt CQ CW PVB APT FPS).
    - intros r s' RNG' ms' H.
      exact (irw_post_cur_weakA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist z m sT S
               r s' RNG' ms' H).
  Qed.
End IrwA.
