(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipCompDirectA.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateS GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdEndZcA A_deStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LayoutA GzWriteSA GzStackDepthsSA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzCloseFullSA
  GzRepsCA GzRepsCellsA GzRepsCKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCloseRInstA DriverCloseWInstA GzCloseDispPfA GzDEndA GzVprintfTopLawsA GlobalShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA GzRhinvCA DriverCloseDepthA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma reader_buffers m L p g : GzRhinvCA.gz_rhinvCA m L p g -> GzStateS.gz_size g <> 0 ->
  (exists b v, GzStateS.gz_in g = Some (b,v)) /\ (exists b v, GzStateS.gz_out g = Some (b,v)) /\
  exists z s, GzStateS.gz_strm g = GzStateS.GzInf z s /\ Inflate.inflateStateCheck s = false.
Proof.
  intros (H & _) size. destruct (GzReadM.gz_rhinv_bufs g H size) as (hi & ho & z & st & stream).
  split; [exact hi|]. split; [exact ho|]. exists z, st. split; [exact stream|].
  apply GzCloseRunNoWf.car_check.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & car & _).
  exact (proj1 (car z st stream)).
Qed.

Lemma writer_cells : GzDEndA.GZA_DEFREP_CELLS GzRepsCA.gz_defrepCA.
Proof.
  intros m L pv z ds rep.
  destruct (GzRepsCellsA.gz_defrepCA_cells m L pv z ds rep)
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
  assert (pvlo : AddrAS.img_hi <= pv /\ LayoutA.amem_rng pv 112)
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
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation spec f := (base f resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA
    DriverCloseDepthA.depth AciLocaleSA.LOCP_SA).
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac trace :=
    let L := fresh in let ok := fresh in intros L ok; repeat split;
    apply (ArmStmtSA.atraces_inA L _ ok); unfold ArmStmtSA.ATRACES_A; repeat first [left; reflexivity | right].
  Local Ltac law :=
    first [exact reader_buffers |exact GzRepsCellsA.gz_infrepCA_zcells
      |exact GzRepsCKeepA.gz_infrepCA_keepA |exact AInstanceFSA.AI_SA_tp16
      |exact GlobalShadowA.gs_frame_AI_SA |exact GzVprintfTopLawsA.gzv_top_locpin_xsysA
      |solve [region] |solve [split; region]
      |solve [trace] |solve [vm_compute; repeat split; discriminate]].
  Theorem reader : spec (@GzCloseFullSA.gzclose_r_spec_sA_stmt rc).
  Proof. apply GzCloseRInstA.gzclose_r_instA; law. Qed.
  #[local] Abbreviation write_spec f := (base f AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  Definition compress := @GzipCompDirectA.remaining rc resv.
  Definition initialize := write_spec (@GzWriteSA.gz_init_stmtA rc)
    GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
    GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA.

  Lemma deflate_rows : GzDEndA.GZA_DE_ROWS ArmStmtSA.atraces_okA.
  Proof.
    intros L ok. cbn [A_deStmtS.ade_ras app]. repeat constructor;
      apply (ArmStmtSA.atraces_inA L _ ok); unfold ArmStmtSA.ATRACES_A; repeat first [left; reflexivity | right].
  Qed.

  Theorem writer : compress -> initialize -> spec (@GzCloseFullSA.gzclose_w_spec_sA_stmt rc).
  Proof.
    intros comp init. destruct (GzipCompDirectA.complete resv comp) as [write buffered]. apply DriverCloseWInstA.gzclose_w_instA;
      first [exact write |exact buffered |exact init |exact deflate_rows |exact writer_cells |exact GzRepsCKeepA.gz_defrepCA_keepA |law].
  Qed.

  Theorem close : compress -> initialize -> spec (@GzCloseFullSA.gzclose_spec_sA_stmt rc).
  Proof.
    intros comp init. apply GzCloseDispPfA.gzclose_of_r_wA.
    - apply GzCallInstSA.gzc_sys_pre_lawA.
    - apply GzCallInstSA.gzc_aheap_below_lawA.
    - apply GzCallInstSA.gzc_aheap_fp_lawA.
    - apply GzCallInstSA.gzc_rt_shbase_lawA.
    - apply GzCallInstSA.gzc_pre_frameA; law.
    - apply GzCallInstSA.gzc_locpin_frameA; law.
    - apply GzCallInstSA.gzc_apres_stk_lawA.
    - apply GzCallInstSA.gzc_apres_transA.
    - apply GzStateKeepA.gz_defrep_frame_of_keepA. exact GzRepsCKeepA.gz_defrepCA_keepA.
    - apply GzStateKeepA.gz_infrep_frame_of_keepA. exact GzRepsCKeepA.gz_infrepCA_keepA.
    - intros. assumption.
    - apply Z.leb_le. reflexivity.
    - exact reader.
    - exact (writer comp init).
  Qed.
End Close.
