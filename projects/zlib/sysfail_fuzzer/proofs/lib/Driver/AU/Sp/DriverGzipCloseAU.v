(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipCompDirectAU.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateS GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdEndZcAU A_deStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LayoutA GzWriteSAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzCloseFullSAU
  GzRepsCAU GzRepsCellsAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCloseRInstAU DriverCloseWInstAU DriverCloseDispatchAU DriverDeflateEndAU GzLocpinXsysTopAU GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseReaderAU GzRhinvCAU DriverCloseDepthA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma writer_cells : DriverDeflateEndAU.GZA_DEFREP_CELLS GzRepsCAU.gz_defrepCA.
Proof.
  intros m L pv z ds rep.
  destruct (GzRepsCellsAU.gz_defrepCA_cells m L pv z ds rep)
    as (iP & iH & iR & iW & kS & kP & kH & kR & kW & pB & hB & rB & wB &
      ls & lp & lh & lr & lw & ids & size & strm & head & pend & win & prev & hash & status & p8 & sh).
  destruct rep as (ha & ds' & eqs & (S & p & gh & body) & _).
  destruct body as (zs & ps & spos & s8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    ((ks & ls' & addr & _) & _) & _ & apart & limits & _).
  assert (id : DeflateState.ds_self_blk ds' = DeflateState.ds_self_blk ds)
    by (pose proof (ZdTwinU.DEQs_f _ _ eqs); tauto).
  rewrite id, ls in ls'. injection ls' as <-.
  change (S = LibBlkMapA.ab3_addr kS + 0) in addr. rewrite Z.add_0_r in addr.
  destruct limits as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & slo & _ & sr & rest).
  assert (pvlo : AddrAUS.img_hi <= pv /\ LayoutA.amem_rng pv 112)
    by (rewrite <- ps; repeat match type of rest with _ /\ _ => destruct rest as [? rest] end; now split).
  destruct pvlo as [plo pr]. split; [clear - plo; lia|].
  split; [exact p8|]. split; [exact pr|]. split; [exact plo|]. split; [exact sh|].
  exists 0, iP, iH, iR, iW, kS, kP, kH, kR, kW.
  do 11 (split; [assumption|]).
  unfold ZdRepA.dsk_apartA in apart. cbn [ZdRepA.all_apartA] in apart.
  destruct apart as (dis & _). apply Forall_cons_iff in dis as [dis _]. cbn [fst snd] in dis.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in sr, dis.
  split; [now rewrite <- addr|]. split; [rewrite <- addr; unfold LayoutA.amem_rng in *; lia|].
  split; [now rewrite <- addr|]. split; [rewrite <- addr; clear - dis; lia|].
  split; [split; [lia|vm_compute; reflexivity]|]. split; [exact (conj strm (conj head (conj pend (conj win (conj prev hash)))))|exact status].
Qed.

Section Close.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation spec f := (base f resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA
    DriverCloseDepthA.depth AciLocaleSAU.LOCP_SAU).
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac trace :=
    let L := fresh in let ok := fresh in intros L ok; repeat split;
    apply (ArmStmtSAU.atraces_inA L _ ok); unfold ArmStmtSAU.ATRACES_A; repeat first [left; reflexivity | right].
  Local Ltac law :=
    first [exact DriverCloseReaderAU.reader_buffers |exact GzRepsCellsAU.gz_infrepCA_zcells
      |exact GzRepsCKeepAU.gz_infrepCA_keepA |exact AInstanceIshzSAU.AI_SA_free_ishz
      |exact GlobalShadowAU.gs_frame_AI_SA |exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU
      |solve [region] |solve [split; region]
      |solve [trace] |solve [lazymatch goal with |- _ <= _ => idtac | |- _ /\ _ => split end; apply Z.leb_le; reflexivity]].
  #[local] Abbreviation write_spec f := (base f AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  Definition compress := @GzipCompDirectAU.remaining rc resv.
  Definition initialize := write_spec (@GzWriteSAU.gz_init_stmtAU rc)
    GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
    GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA.

  Lemma deflate_rows : DriverDeflateEndAU.GZA_DE_ROWS ArmStmtSAU.atraces_okA.
  Proof.
    intros L ok. cbn [A_deStmtS.ade_ras app]. repeat constructor;
      apply (ArmStmtSAU.atraces_inA L _ ok); unfold ArmStmtSAU.ATRACES_A; repeat first [left; reflexivity | right].
  Qed.

  Theorem writer : compress -> initialize -> spec (@GzCloseFullSAU.gzclose_w_spec_sAU_stmt rc).
  Proof.
    intros comp init. destruct (GzipCompDirectAU.complete resv comp) as [write buffered]. apply DriverCloseWInstAU.gzclose_w_instAU;
      first [exact write |exact buffered |exact init |exact deflate_rows |exact writer_cells |exact GzRepsCKeepAU.gz_defrepCA_keepA |law].
  Qed.

  Theorem close : compress -> initialize -> spec (@GzCloseFullSAU.gzclose_spec_sAU_stmt rc).
  Proof.
    intros comp init. apply DriverCloseDispatchAU.gzclose_of_r_wAU.
    - apply GzCallInstSAU.gzc_sys_pre_lawA.
    - apply GzCallInstSAU.gzc_aheap_below_lawA.
    - apply GzCallInstSAU.gzc_aheap_fp_lawA.
    - apply GzCallInstSAU.gzc_rt_shbase_lawA.
    - apply GzCallInstSAU.gzc_pre_frameA; law.
    - apply GzCallInstSAU.gzc_locpin_frameA; law.
    - apply GzCallInstSAU.gzc_apres_stk_lawA.
    - apply GzCallInstSAU.gzc_apres_transA.
    - apply GzLeafKeepAU.gz_defrep_frame_of_keepA. exact GzRepsCKeepAU.gz_defrepCA_keepA.
    - apply GzLeafKeepAU.gz_infrep_frame_of_keepA. exact GzRepsCKeepAU.gz_infrepCA_keepA.
    - intros. assumption.
    - apply Z.leb_le. reflexivity.
    - exact (DriverCloseReaderAU.reader resv).
    - exact (writer comp init).
  Qed.
End Close.
