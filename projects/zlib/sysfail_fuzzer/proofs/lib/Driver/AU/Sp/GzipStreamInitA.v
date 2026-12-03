(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Arr Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallAU GzCallInstSAU GzDeflInitCallSAU GzRepsCAU RTlsA SchedRepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitializeAU GzipInitWalkA GzipInitWindowA GzipInitLiftA
  GzipInitResultA GzipInitFrameA.
Import ListNotations.
Local Open Scope Z_scope.

Section Init.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).

  Theorem call (native : ZcHkStmtAE.deflateInit2_zcA_e AI resv) : GzipInitializeAU.deflate_init resv.
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc L R m st d LB LBL FK
      pv level strategy ver lo B j0 j1 cells aligned positive inside level_ok strat_ok vi ve byte shadow cfg pre.
    pose proof (GzipInitWalkA.run resv native ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 fr fc L R m st d LB LBL FK pv level strategy ver lo B j0 j1 cells aligned positive inside
      level_ok strat_ok vi ve byte shadow cfg pre) as run.
    destruct pre as [p x]. destruct p as (heap & rel & nd & aux & below_sp & (sys & stk & room & _) & err & schedule &
      above_heap & inv & rt & global & sz & sw & _).
    destruct x as (tls & s16 & ra2 & flags & upper & _ & sched & alloc & budget & config & ids & top & traces & reserved).
    destruct inside as (k & member & low & high).
    assert (listed : In (ArmStmtSAU.to_ablock k) (GzCallAU.gz_blocksA LB LBL FK)).
    { apply in_or_app; left. now apply in_map. }
    destruct (GzipInitWindowA.window AI _ _ _ _ _ k _ heap listed low high positive aligned)
      as (image & ceiling & band & _).
    apply GzipInitLiftA.lift. eapply ImplAKit.implMDA_mono; [exact run|].
    intros [[os zr] raw] st' R' ms' post. cbn [fst snd].
    destruct post as (trace & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6
      & fc' & m' & nb & fresh & returned & mode & built & ticks & newids & unique & paired & heap' & out &
      aef & inv' & rt' & err' & stack' & _ & frame & writable & trees & cfg' & cks & rc32 & stream).
    set (log := GzipInitLiftA.log level strategy d) in *.
    set (done := ZHooksSFacts.zc_errno_fix log raw) in *.
    destruct (ZHooksSFacts.zc_errno_fix_rest log raw) as (count & blocks & sched' & cfg0 & _). fold done in count, blocks, sched', cfg0.
    assert (raw_data : d_t raw = d_t d) by (rewrite built at 1; reflexivity).
    assert (old_blocks : d_blocks done = nb ++ d_blocks d) by (rewrite blocks, built at 1; reflexivity).
    assert (sched_eq : d_sched32 done = d_sched32 d) by (rewrite sched', built at 1; reflexivity).
    assert (cfg_eq : d_cfg done = d_cfg d) by (rewrite cfg0, built at 1; reflexivity).
    assert (tick_bound : d_alloc_n d <= d_alloc_n done <= d_alloc_n d + 5) by (rewrite count; exact ticks).
    assert (bounded : forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n done) by (rewrite count; exact newids).
    destruct (GzipInitResultA.allocation d done nb old_blocks (proj1 tick_bound) bounded unique ids)
      as [new_ids kept].
    assert (sys_eq : DslZlibS.zt_sys (d_t done) = DslZlibS.zt_sys (d_t d)).
    { unfold done. rewrite ZHooksSFacts.zc_errno_fix_t, raw_data. reflexivity. }
    assert (errno_eq : Z_to_bv 64 (DslZlibS.zt_errno (d_t done)) =
      ZcHkStmtAE.d2z_errnoA level 31 8 strategy d (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))).
    { unfold done. rewrite ZHooksSFacts.zc_errno_fix_errno, raw_data.
      unfold ZHooksSFacts.errc_log, ZcHkStmtAE.d2z_errnoA. change
        (Z_to_bv 64 (if ZHooksS.has_deny log then DslZlibS.ENOMEM else DslZlibS.zt_errno (d_t d)) =
           (if ZHooksS.has_deny log then Z_to_bv 64 12 else Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))).
      destruct (ZHooksS.has_deny log); reflexivity. }
    assert (sched_rep : GzCallInstSAU.gzc_sched_repA m' done).
    { unfold done, ZHooksSFacts.zc_errno_fix. destruct (ZHooksS.has_deny log); exact aef. }
    exists u0,u1,u2,v1,v2,v3,v4,v5,v6,v7,u3,u4,u5,u6,fc',m',(fresh++LBL).
    split; [exact returned|]. split; [exact rc32|]. split.
    - split; [|exact (conj mode (conj (proj2 new_ids) new_ids))].
      split; [exact trace|]. split; [exact inv'|]. split; [exact stack'|].
      split; [eapply GzipInitFrameA.auxv; eassumption|].
      split; [exact heap'|]. split; [rewrite old_blocks; apply LibBlkMapA.lbl_relA_app; assumption|].
      split.
      { intros a range client kept_window. apply frame; [exact range|exact client|].
        intros [stream_write|[sched_write|errno_write]]; apply kept_window.
        - left. exact stream_write.
        - right; right; right; left. lia.
        - right; right; left. rewrite tls. exact errno_write. }
      split; [rewrite sys_eq; eapply GzipInitFrameA.system; eassumption|].
      split; [rewrite tls, errno_eq; exact err'|]. split; [exact sched_rep|].
      split; [intros b h; left; apply in_or_app; right; exact h|].
      split; [eapply GzipInitFrameA.runtime; eassumption|]. split; [eapply GzipInitFrameA.globals; eassumption|].
      eapply GzipInitFrameA.stack; try eassumption.
      all: change (lo <= bv_unsigned sp - 45056) in room;
        unfold GzCallAU.GZA_PAGE in above_heap; try change (0 < 45056); try change (ATOP <= bv_unsigned sp - 45056); try lia.
    - split; [intros b e h; left; exact (kept _ _ h)|]. split.
      { intros b e k' h h' bk. apply in_or_app; right. eapply LibBlkMapA.bmapA_In; exact bk. }
      split; [exact tick_bound|]. split; [exact sched_eq|]. split; [exact cfg_eq|].
      split; [exact kept|]. split; [exact cfg'|].
      eapply GzipInitResultA.stream; [exact old_blocks|exact paired|exact rel|exact bounded| |].
      + eapply GzipInitResultA.windows; eassumption.
      + destruct os as [stream_state|]; [|exact stream]. destruct stream as (success & order & rep & header).
        split; [exact success|]. split; [exact order|]. split; [exists (fun _ => None); apply rep|exact header].
  Qed.
End Init.
