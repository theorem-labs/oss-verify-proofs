(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require AdjustCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrImageAU DriverAstrSerializationFrameAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StdoutGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA BlkFactsKA LibRepAP KillKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflateTune_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflateTune_siteSA_proof_call deflateTune_siteSA_proof_agree deflateTune_siteSA_proof_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Lemma gz_run_def_slot_setDU : forall (d : DS) (i : N) (z : zstrm) (ds : deflate_state) (n : Z),
  (forall j g0, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz g0) ->
     GzBoundS.gz_runU (d_steps d) g0) ->
  forall j g0, (j < 16)%N -> h_p (nthN j (d_h (deflateReset_siteSA.def_slot_setSA d i z ds n)) h_empty) = Some (ZO_gz g0) ->
    GzBoundS.gz_runU (d_steps (deflateReset_siteSA.def_slot_setSA d i z ds n)) g0.
Proof.
  intros d i z ds n G j g0 J H. unfold deflateReset_siteSA.def_slot_setSA in H |- *. cbn [sd_h d_h d_steps] in H |- *.
  destruct (BudKeepD.nthN_set_nthN_cases (d_h d) i j
              {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} h_empty) as [E|E];
    rewrite E in H; [cbn in H; discriminate H| exact (G j g0 J H)].
Qed.
Section TuneSite.
  Context {rc : runConstT}.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Local Notation AI := AInstanceFSAU.AI_SA.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA srep_infA trepA tfpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA).
  #[local] Abbreviation LIBH := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAH OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA srep_infA trepA tfpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).

  Hypothesis REPL : rep_lawsA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA srep_infA trepA tfpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA.
  Hypothesis CI_ROWS : incl AciLocaleSAU.drv_img_rangesL CI.
  Local Lemma tune_cov : forall lo hi, GlobalShadowAU.covb AciLocaleSAU.drv_img_rangesL lo hi = true -> exists iv, In iv CI /\ fst iv <= lo /\ hi <= snd iv.
  Proof. intros lo hi H. destruct (GlobalShadowAU.covb_ok _ _ _ H) as (iv & Hin & Hlo & Hhi).
    exists iv. split; [apply CI_ROWS; exact Hin|split; assumption]. Qed.
    Local Lemma ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Proof. apply tune_cov; vm_compute; reflexivity. Qed.
  Local Lemma ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Proof. apply tune_cov; vm_compute; reflexivity. Qed.
  Local Lemma ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Proof. apply tune_cov; vm_compute; reflexivity. Qed.
  Local Lemma ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Proof. apply tune_cov; vm_compute; reflexivity. Qed.
  Local Lemma ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Proof. apply tune_cov; vm_compute; reflexivity. Qed.
  Local Lemma ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAUS.d___stack_chk_guard /\ AddrAUS.d___stack_chk_guard + 8 <= snd iv.
  Proof. apply tune_cov; vm_compute; reflexivity. Qed.
  Local Lemma ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAUS.d_ofl_lock /\ (AddrAUS.d_stdout__buf + 0x428) <= snd iv.
  Proof. apply tune_cov; vm_compute; reflexivity. Qed.
  Local Lemma ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAUS.img_lo /\ (AddrAUS.seg1_lo + 0x1000) <= snd iv.
  Proof. apply tune_cov; vm_compute; reflexivity. Qed.
  Local Lemma GS_ACI : forall m m', glob_shzSAU m ->
    (forall a, ABase.in_ranges CI a -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\
      (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) -> glob_shzSAU m'.
  Proof. intros m m' H K. apply (GlobalShadowAU.gs_frameL m m' H). intros a (iv & Hin & Hx).
    apply K. exists iv. split; [apply CI_ROWS; exact Hin|exact Hx]. Qed.
  Local Definition TUNE : ZdStmt2A.deflateTune_stmtA :=
    AdjustCombined.tune.
  Theorem deflateTune_siteSA_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateTune_siteSA.deflateTune_siteSA_stmt (DriverAstrSerializationFrameAU.with_string LIB) hpA AI.
  Proof.
    intros F RNG sp d s m c slot z ds hnv good lazy nice chain
      x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
      AOK FP MC SPS SP16 ROOM DI SLT NTH RGD RLZ RNC RCH BND RA FC.
    apply DriverAstrStreamLawsAU.closed in MC as [MC buffer].
    destruct (LibRepAP.MemInvAc_openA _ _ _ _ _ _ _ _ _ _ _ _ _ _ MC) as (HA & MH).
    destruct (proj1 (MemInvAc_iff (LIBH HA) hpA AI F RNG d s m c) MH) as (LA & LBL & errv & MO).
    unfold LIBH in MO.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LX & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0 & AUX & RT & SZS & SW & SZV & GS & VH & PEN & ERRV & SYS & SBUF & G23).
    fold (LBa F LA LBL) in HP. pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (pv := nthN slot (pws c) 0).
    assert (DSZ : 16 <= ZdStmt2A.TUNE_STACK_A <= DEFLATETUNE_DEPTH_SA) by (split; apply Z.leb_le; vm_compute; reflexivity).
    assert (SPL : ac_lo F <= sp) by lia.
    assert (SPR : 0 <= sp < 2^64) by lia.
    destruct (callpre5 srep_infA trepA tfpA AI F RNG d s m c LA LBL errv HA slot z ds hnv pv (ac_lo F) sp ZdStmt2A.TUNE_STACK_A x1 fc AOK FP MO LX SLT NTH eq_refl)
      as (SR & ZP & SA & ZF & ILA); [lia|lia|lia|lia|exact SPS|exact SP16|exact RA|exact FC|].
    destruct (DeflateApi2.deflateTune_m ds good lazy nice chain) as [ds' rcv] eqn:ETU.
    
    eapply ExecF.evtF_mono.
    { eapply (TUNE RNG (bmapA (d_blocks d) LBL) HA m FR fc) with (lo := ac_lo F) (pv := pv) (z := z)
        (ds := ds) (good := good) (lazy := lazy) (nice := nice) (chain := chain);
        [ exact SR | exact ZP | exact SA | exact ZF | exact RGD | exact RLZ | exact RNC | exact RCH | exact BND ]. }
    cbv beta. intros ms9 PO9. rewrite ETU in PO9. cbv beta iota in PO9.
    destruct PO9 as (t0p & t1p & t2p & a1p & a2p & a3p & a4p & a5p & a6p & a7p & t3p & t4p & t5p & t6p & fc9 & m9
                     & -> & FRM9 & RCR9 & MUK9 & WMK9 & MI9 & RT9 & ST9 & SZ9 & SREP9).
    rewrite (MState.unsigned_lit sp) in MUK9, ST9, SZ9
      by exact SPR.
    set (LK := bmapA (d_blocks d) LBL) in *.
    
    assert (BLKK : forall b blk, In b (def_blksA ds) -> LK b = Some blk -> In blk LBL)
      by (intros b blk _ E; exact (LibRepAP.bmapA_In _ _ _ _ E)).
    assert (FWP : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> strm_XA LK pv ds a)
                    (ZdDeflRepA.blk_ivlsA LK (def_blksA ds))).
    { apply blk_ivlsA5. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
      split; [exact Hb|]. split; [exact E| exact Ha]. }
    assert (FWBP : Forall (fun iv : Z * Z => exists b, In b (LA ++ LBL) /\ ab3_addr b <= fst iv
                                             /\ snd iv <= ab3_addr b + ab3_size b)
                     (ZdDeflRepA.blk_ivlsA LK (def_blksA ds))).
    { apply blk_ivlsA5. intros b blk Hb E. exists blk.
      split; [apply in_or_app; right; exact (BLKK b blk Hb E)| cbn [fst snd]; lia]. }
    assert (FWLP : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrAUS.img_hi <= fst iv)
                     (ZdDeflRepA.blk_ivlsA LK (def_blksA ds))).
    { apply blk_ivlsA5. intros b blk Hb E. cbn [fst snd].
      pose proof (blkA_range AI _ _ _ F LA LBL m blk HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLKK b blk Hb E))) as (X1 & _ & X2).
      unfold ABase.ablk, ABase.AIMG_HI,
        ABase.KLS in X1. clear - X1 X2. split; [exact X2| destruct X1 as [[A _]|[A _]]; first [exact A|lia]]. }
    pose proof (callframe5 AI F RNG s LA LBL m m9 _ _ (ac_lo F) sp AOK HP MUK9 WMK9 FWP
                  ltac:(lia) ltac:(lia)) as ZPC9.
    pose proof (callheap5 AI F RNG s LA LBL m m9 _ (ac_lo F) sp AOK HP MUK9 WMK9 FWBP
                  ltac:(lia) ltac:(lia)) as HP9.
    assert (AEF9 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m9 d).
    { eapply (wd_aef_cells_munch _ m m9 d AEF MUK9 WMK9).
      apply Forall_app. split; [eapply Forall_impl; [| exact FWLP]; intros iv X; exact (proj2 X)|].
      constructor; [cbn [fst snd]; lia| constructor]. }
    assert (EHP : h_p (nth (N.to_nat slot) (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite <- nthN_nth, NTH; reflexivity).
    assert (AG : keepsA m m9 (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a \/ exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fpA LK (nth j (pws c) 0) (nth j (d_h d) h_empty) a)).
    { pose proof REPL as (_ & _ & _ & _ & _ & TFP & _).
      eapply (refile_agreeA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA srep_infA trepA tfpA AI TFP ACI_DSLC F RNG s LA LBL sp m m9 d (pws c) HA _ _ _ _ (N.to_nat slot) pv z ds);
        [exact AOK|exact HP|exact SPL|exact ZPC9|exact HP9|apply incl_refl|exact LX|exact (proj2 (di_ids _ DI))|lia|exact EHP|unfold pv; rewrite nthN_nth; reflexivity]. }
    assert (EGZ : ds_gzhead ds' = ds_gzhead ds).
    { unfold DeflateApi2.deflateTune_m in ETU. destruct (Deflate.deflateStateCheck ds); injection ETU as <- _; [reflexivity|destruct ds; reflexivity]. }
    assert (DSTEP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok (d_t d) hnv ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok (d_t d) hnv ds').
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.A_deffU.dho_hpk. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdHdrpApiU.hpk_tune ds good lazy nice chain) as H. rewrite ETU in H. exact H. }
    set (dp := deflateReset_siteSA.def_slot_setSA d slot z ds' hnv).
    destruct (tune_slot_updateSA srep_infA trepA tfpA REPL d c m m9 LA LBL HA slot z ds ds' hnv pv F LX DI REL SLT NTH eq_refl (dtune_blks5 _ _ _ _ _ _ _ ETU) EGZ DSTEP SREP9 AG) as (LR9 & DI9 & REL9).
    destruct ILA as (bi & Hbi & Pbi & Hni).
    assert (XOK : ZdKillCloseAS.call_X_okLA LA LBL (strm_XA LK pv ds)).
    { intros a [HS|(b & blk & BI & BE & HR)].
      - left. exists bi. split; [apply LibRepAP.pay_arenaA_sub; exact Hbi|unfold fp_strmA in HS; lia].
      - right; right. exists blk. split; [exact (BLKK b blk BI BE)|exact HR]. }
    assert (XIN : forall a, strm_XA LK pv ds a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
    { intros a [HS|(b & blk & BI & BE & HR)].
      - exists bi. split; [apply in_or_app; left; apply pay_arena_InA5; exact Hbi|unfold fp_strmA in HS; lia].
      - exists blk. split; [apply in_or_app; right; exact (BLKK b blk BI BE)|exact HR]. }
    assert (DIMG : disjoint_from (ZdDeflRepA.blk_ivlsA LK (def_blksA ds) ++ [(ac_lo F, sp)]) AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
    { eapply (wd_disjoint_from_above _ _ _ AddrAUS.img_hi); [|lia]. apply Forall_app. split.
      - eapply Forall_impl; [|exact FWLP]. intros iv H. exact (proj2 H).
      - constructor; [cbn [fst]; lia|constructor]. }
    assert (MO9 : MemInvAo (LIBH HA) hpA AI F RNG dp s m9 c LA LBL errv).
    { eapply (ZdKillCloseAS.minvc_close_killA (LIBH HA) hpA AI GS_ACI ACI_DSLC ACI_ERRNO RelroCellsAS.got_std_lawA_ok RelroCellsAS.stdc_lawA_ok ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG (LIBH HA) F RNG RNG d dp s s m m9 c LA LBL LBL errv sp (strm_XA LK pv ds));
        [exact AOK|exact MO|exact SPL|lia|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|exact ZPC9|exact XOK|exact HP9|reflexivity|exact AEF9|exact MI9|exact RT9|exact ST9|exact REL9|exact (di_wf _ DI9)|reflexivity|reflexivity|reflexivity|reflexivity|exact LR9| | | |].
      - exact (ASpPresSAU.sys_cells_imgSAU _ _ _ _ SYS MUK9 DIMG).
      - exact (ASpPresSAU.sbufs_cellsA_img _ _ _ SBUF MUK9 DIMG).
      - apply gz_run_def_slot_setDU. exact G23.
      - apply StdoutGrantAU.from_image_shadow. intros a inside.
        assert (A47 : 0 <= a < 2^47).
        { destruct inside as (iv & hin & ar). pose proof (AMalloc_iface.AI_aci_img AI _ hin).
          pose proof (AMalloc_iface.AI_aci_lo AI _ hin). unfold ABase.AIMG_HI in *;lia. }
        apply ZPC9.
        + unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia.
        + right;right;right;exists a. split;[right;left;exact inside|symmetry;apply KillKitSA.shad_shadow_of].
        + eapply ZdKillCloseAS.x_not_shadow;first [exact AOK|exact HP9|exact XOK|exact A47]. }
    assert (MC9 : MemInvAc LIB hpA AI F RNG dp s m9 c).
    { eapply LibRepAP.MemInvAc_closeA with (HA := HA).
      apply (proj2 (MemInvAc_iff (LIBH HA) hpA AI F RNG dp s m9 c)). exists LA, LBL, errv. exact MO9. }
    unfold dtune_postSA. rewrite ETU. cbv beta iota zeta.
    exists t0p, t1p, t2p, a1p, a2p, a3p, a4p, a5p, a6p, a7p, t3p, t4p, t5p, t6p, fc9, m9.
    split; [reflexivity|]. split; [exact FRM9|]. split; [exact RCR9|]. split; [apply DriverAstrStreamLawsAU.closed; split; [exact MC9|exact (DriverAstrImageAU.preserved _ _ _ MUK9 WMK9 DIMG buffer)]|]. split; [exact DI9|].
    split; [exact (presFA_refileA AI F RNG s LA LBL sp m m9 _ _ _ _ AOK HP SPL ltac:(lia) ZPC9 HP9 XIN)|].
    split; [exact WMK9|]. intros a Ha. apply MUK9. rewrite Mem.wa_unsigned by lia. apply outside_app5.
    - change (outside (ZdDeflRepA.blk_ivlsA LK (def_blksA ds)) a).
      generalize (ZdDeflRepA.blk_ivlsA LK (def_blksA ds)) FWLP.
      intros W HW. induction HW as [|[l h] tl Hiv _ IH]; cbn [outside]; [exact I|].
      destruct Hiv as [E _]. cbn [snd] in E. split; [lia|exact IH].
    - cbn [outside]. split; [lia|exact I].
  Qed.
End TuneSite.
