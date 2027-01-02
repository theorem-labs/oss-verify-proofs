(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipCompress Require Spec Combined.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU
  GzLeafKeepAU GzWriteSAU GzWriteAtSAU TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzLocpinXsysTopAU GzipCompEntryAU GzipCompGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAU PinnedWriteAtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPositiveGuardAU GzipDirectSuccessAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedCompDirectAU.
Local Open Scope Z_scope.

Section Branch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => GzipDirectSuccessAU.NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation bind_depth f := (f GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation compression f := (write_spec f (GzCallInstSAU.gzc_aclientA AI) (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU)).
  Lemma initialized_case g ext d : GzStateS.gz_size g <> 0 -> ~ PinnedCompDirectAU.already_direct g ->
      GzStateS.gz_ranges g -> GzStateS.gz_direct g = 0 \/ exists ok, GzipDirectSuccessAU.accepts ok g ext d.
  Proof.
    intros size nonempty ranges. destruct (Z.eq_dec (GzStateS.gz_direct g) 0) as [off|direct]; [now left|right].
    assert (input : 0 < GzStateS.gz_avail_in g).
    { destruct ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [bound _] & _).
      destruct (Z.eq_dec (GzStateS.gz_avail_in g) 0) as [empty|positive]; [exfalso; apply nonempty; repeat split; assumption|lia]. }
    destruct (GzCompModelL.wr_direct_mret (S (Z.to_nat (GzStateS.gz_avail_in g))) g ext (ZHooksS.gs0 d))
      as (ok & result & rest & gh & model & _).
    exists ok. repeat split; try assumption. now exists result, rest, gh.
  Qed.

  Definition remaining :=
    compression (@GzipPositiveGuardAU.guarded rc) 8 (fun g _ d => GzStateS.gz_direct g = 0 /\
      (GzStateS.gz_size g = 0 -> GzipInitialResult.returned 0 g (ZHooksS.gs0 d))) /\
    compression (@GzipPositiveGuardAU.guarded rc) 7 (fun g _ _ => GzStateS.gz_size g <> 0 /\ GzStateS.gz_direct g = 0).

  Lemma remaining_direct : remaining -> PinnedCompDirectAU.remaining resv.
  Proof.
    intros [full buffered]. split.
    - intros until B. intros open_ args flush_word flush_ok handle bytes external allowed origin locale pre.
      destruct (Z.eq_dec (GzStateS.gz_size g) 0) as [zero|size].
      { destruct (Z.eq_dec (GzStateS.gz_direct g) 0) as [compressed|direct].
        - pose proof handle as (_ & _ & _ & ((relaxed & extra) & _) & _).
          pose proof (conj (GzCompRunSPf.wok_of_wokc0 g relaxed zero) extra) as valid.
          destruct (GzipInitialResult.initial_cases g (ZHooksS.gs0 d) valid zero) as [failed|success].
          + eapply (GzipDirectSuccessAU.first_exit resv); first [eassumption|split; [exact zero|now right]].
          + eapply full; first [eassumption|split; [exact compressed|intros _; exact success]].
        - eapply (GzipDirectSuccessAU.first_direct resv); first [eassumption|split; assumption]. }
      pose proof (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ (proj1 (proj2 handle))) as (_ & _ & _ & ranges & _).
      destruct (initialized_case g ext d size open_ ranges) as [compressed|[ok accepted]].
      + eapply full; first [eassumption|split; [exact compressed|contradiction]].
      + eapply (GzipDirectSuccessAU.execute resv 8 ok); first [eassumption|intros _; apply Z.leb_le; reflexivity].
    - intros until B. intros [size open_] args flush_word flush_ok handle bytes external allowed origin locale pre.
      pose proof (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ (proj1 (proj2 handle))) as (_ & _ & _ & ranges & _).
      destruct (initialized_case g ext d size open_ ranges) as [compressed|[ok accepted]].
      + eapply buffered; first [eassumption|split; assumption].
      + eapply (GzipDirectSuccessAU.execute resv 7 ok); first [eassumption|intros _; apply Z.leb_le; reflexivity].
  Qed.
  Local Lemma native_calls : remaining -> compression (@PinnedWriteAtAU.zcomp_atAU rc) 8 /\
                               compression (@PinnedWriteAtAU.zcomp_atAU_bufs rc) 7.
  Proof. intro other. exact (PinnedCompDirectAU.complete resv (remaining_direct other)). Qed.

  Lemma compress_link : remaining ->
    GzipCompress.Spec.contract (GzipCompress.Combined.image resv GzipCompress.Combined.Stream) /\
    GzipCompress.Spec.contract (GzipCompress.Combined.image resv GzipCompress.Combined.Buffered).
  Proof.
    intro C. destruct (native_calls C) as [Full Short].
    exact (conj (GzipCompress.Combined.lift resv GzipCompress.Combined.Stream Full)
                (GzipCompress.Combined.lift resv GzipCompress.Combined.Buffered Short)).
  Qed.

  Lemma complete : remaining -> compression (@PinnedWriteAtAU.zcomp_atAU rc) 8 /\
                               compression (@PinnedWriteAtAU.zcomp_atAU_bufs rc) 7.
  Proof.
    intro C. destruct (compress_link C) as [Full Short].
    exact (conj (GzipCompress.Combined.lower resv GzipCompress.Combined.Stream Full)
                (GzipCompress.Combined.lower resv GzipCompress.Combined.Buffered Short)).
  Qed.

  Lemma writer_link : remaining ->
    GzipCompress.Spec.contract (GzipCompress.Combined.image resv GzipCompress.Combined.Writer).
  Proof.
    intro other. apply (GzipCompress.Combined.lift resv GzipCompress.Combined.Writer).
    destruct (remaining_direct other) as [full _].
    intros until B. intros arg value flush_ok handle external_bytes empty request pin pre.
    destruct (PinnedCompDirectAU.direct_dec g) as [direct|elsewhere].
    - eapply (PinnedCompDirectAU.direct resv 8);eassumption.
    - eapply full;eassumption.
  Qed.

  Lemma writer_compression : remaining -> bind_depth (write_spec (@PinnedWriteAU.gz_comp_stmtAU rc) (GzCallInstSAU.gzc_aclientA AI)).
  Proof. intro H. exact (GzipCompress.Combined.lower resv GzipCompress.Combined.Writer (writer_link H)). Qed.
End Branch.
