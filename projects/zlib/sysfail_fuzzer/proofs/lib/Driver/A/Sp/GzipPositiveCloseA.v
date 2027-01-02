(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipCompress Require Spec Asan.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzWDepthBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzRepsCA PinnedWriteA PinnedWriteAtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDirectSuccessA GzipPositiveGuardA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PinnedCompDirectA.
Local Open Scope Z_scope.

Section Branch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => GzipDirectSuccessA.NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation compression f :=
    (write_spec f (GzCallInstSA.gzc_aclientA AI)
      GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).

  Lemma initialized_case g ext d : GzStateS.gz_size g <> 0 -> ~ PinnedCompDirectA.already_direct g ->
      GzStateS.gz_ranges g -> GzStateS.gz_direct g = 0 \/ exists ok, GzipDirectSuccessA.accepts ok g ext d.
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
    compression (@GzipPositiveGuardA.guarded rc) 8 (fun g _ d => GzStateS.gz_direct g = 0 /\
      (GzStateS.gz_size g = 0 -> GzipInitialResult.returned 0 g (ZHooksS.gs0 d))) /\
    compression (@GzipPositiveGuardA.guarded rc) 7 (fun g _ _ => GzStateS.gz_size g <> 0 /\ GzStateS.gz_direct g = 0).

  Local Lemma native_calls : remaining -> compression (@PinnedWriteA.gz_comp_stmtA rc) 8 /\
                               compression (@PinnedWriteAtA.gz_comp_bufs_stmtA rc) 7.
  Proof.
    intros [full buffered]. apply PinnedCompDirectA.complete. split.
    - intros until B. intros open_ args flush_word flush_ok handle bytes external allowed origin locale pre.
      destruct (Z.eq_dec (GzStateS.gz_size g) 0) as [zero|size].
      { destruct (Z.eq_dec (GzStateS.gz_direct g) 0) as [compressed|direct].
        - pose proof handle as (_ & _ & _ & ((relaxed & extra) & _) & _).
          pose proof (conj (GzCompRunSPf.wok_of_wokc0 g relaxed zero) extra) as valid.
          destruct (GzipInitialResult.initial_cases g (ZHooksS.gs0 d) valid zero) as [failed|success].
          + eapply (GzipDirectSuccessA.first_exit resv); first [eassumption|split; [exact zero|now right]].
          + eapply full; first [eassumption|split; [exact compressed|intros _; exact success]].
        - eapply (GzipDirectSuccessA.first_direct resv); first [eassumption|split; assumption]. }
      pose proof (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ (proj1 (proj2 handle))) as (_ & _ & _ & ranges & _).
      destruct (initialized_case g ext d size open_ ranges) as [compressed|[ok accepted]].
      + eapply full; first [eassumption|split; [exact compressed|contradiction]].
      + eapply (GzipDirectSuccessA.execute resv 8 ok); first [eassumption|intros _; apply Z.leb_le; reflexivity].
    - intros until B. intros [size open_] args flush_word flush_ok handle bytes external allowed origin locale pre.
      pose proof (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ (proj1 (proj2 handle))) as (_ & _ & _ & ranges & _).
      destruct (initialized_case g ext d size open_ ranges) as [compressed|[ok accepted]].
      + eapply buffered; first [eassumption|split; assumption].
      + eapply (GzipDirectSuccessA.execute resv 7 ok); first [eassumption|intros _; apply Z.leb_le; reflexivity].
  Qed.

  Lemma compress_link : remaining ->
    GzipCompress.Spec.contract (GzipCompress.Asan.image resv GzipCompress.Asan.Writer) /\
    GzipCompress.Spec.contract (GzipCompress.Asan.image resv GzipCompress.Asan.Buffered).
  Proof.
    intro C. destruct (native_calls C) as [Full Short].
    exact (conj (GzipCompress.Asan.lift resv GzipCompress.Asan.Writer Full)
                (GzipCompress.Asan.lift resv GzipCompress.Asan.Buffered Short)).
  Qed.

  Lemma complete : remaining -> compression (@PinnedWriteA.gz_comp_stmtA rc) 8 /\
                               compression (@PinnedWriteAtA.gz_comp_bufs_stmtA rc) 7.
  Proof.
    intro C. destruct (compress_link C) as [Full Short].
    exact (conj (GzipCompress.Asan.lower resv GzipCompress.Asan.Writer Full)
                (GzipCompress.Asan.lower resv GzipCompress.Asan.Buffered Short)).
  Qed.
End Branch.
