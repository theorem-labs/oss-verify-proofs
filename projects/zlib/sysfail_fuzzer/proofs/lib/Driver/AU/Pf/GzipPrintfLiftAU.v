(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA ZliftSExitSoA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintf_m GzPrintfRunPf GzZeroModelL GzRunS GzRunFacts GzWrErrno GzipPrintfResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeExec := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module NativeKit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.

Definition format_call g k n str width := fun hk : ZHooksS.gzhooks ZHooksS.zgS =>
  GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k n str width).

Section Lift.
  Context {rc : runConstT}.
  Theorem lift resv g k n str width (d : ds44) slot s R Q ms :
    (k < 9)%N -> 0 <= n < 2^32 -> Forall (fun ch => 0 < ch < 256) str ->
    (length str <= 255)%nat -> 0 <= width <= GzPrintfArmS.ASTR_MAX ->
    (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g /\ GzStateS.gz_have g = 0) ->
    GzStateS.gz_s32 (GzStateS.gz_err g) -> GzBoundS.gz_runU (d_steps d-1) g ->
    dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) ->
    (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
    Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) -> d_alloc_n d+42 < 2^31 ->
    NativeExec.implMDA R (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (format_call g k n str width) d) s Q ms ->
    NativeExec.implMDA R (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (format_call g k n str width) d) s
      (fun res sx Rx mx => let '((rv,g'),dx) := res in Q res sx Rx mx
        /\ ZliftSRefileA.gz_refile_facts d dx slot g g' 16 /\ GzArmCallSAU.zlift_exitA d dx
        /\ psa_so sx = psa_so s /\ d_alloc_n d <= d_alloc_n dx <= d_alloc_n d+16
        /\ GzStateS.gz_s32 rv /\ GzStateS.gz_mode g' = GzStateS.gz_mode g
        /\ GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g+GzPrintfArmS.ASTR_MAX
        /\ GzStateS.gz_self g' = GzStateS.gz_self g
        /\ (forall id, In id (GzStateS.gz_blks g') -> In id (GzStateS.gz_blks g) \/ d_alloc_n d <= Z.of_N id)
        /\ ZtInvU.ZT_ERRNO_RANGE dx) ms.
  Proof.
    intros kr nr bytes len wr writable serr prev inv errno sys sl hand perm room ready.
    pose proof (di_wf _ inv) as wf. pose proof (vw_alloc_n _ wf) as alloc. destruct (di_ids _ inv) as [ids nodup].
    assert (bound : GzBoundS.gz_bndU g).
    { split; [exact (proj1 prev)|]. pose proof (SAU_A44_write_model.write_sum44 _ _ wf prev).
      unfold GzBoundS.GZ_BND;lia. }
    assert (byte_values : Forall (fun ch => 0 <= ch < 256) str).
    { rewrite Forall_forall in bytes |- *. intros x member. specialize (bytes x member). lia. }
    pose proof (GzPrintfRunPf.pr_runP g k n str width (fun w => proj1 (writable w)) byte_values) as run.
    pose proof (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ run) as runs.
    destruct (runs (ZHooksS.gs0 d) eq_refl sys) as ([rv g'] & gs & actual & _ & _ & events & tick & ticks & _ & _ & _ & post).
    change (format_call g k n str width (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((rv,g'),gs)) in actual.
    assert (unique : List.NoDup (GzStateS.gz_blks g)).
    { pose proof (Permutation_NoDup perm nodup) as slot_ids. unfold LibInvD.slots_blks in slot_ids.
      assert (member : In (nthN slot (d_h d) h_empty) (d_h d)).
      { rewrite KitFacts.nthN_nth; apply nth_In. rewrite (vw_h_len _ wf). lia. }
      pose proof (SU_A48_proof.nodup_flat_map_in48 _ _ _ slot_ids member) as blocks.
      cbv beta in blocks. rewrite hand in blocks. exact blocks. }
    pose proof (GzipPrintfResult.growth g k n str width (ZHooksS.gs0 d) rv g' gs _ kr nr bytes len wr unique bound writable sys actual post) as (low & sum).
    assert (mode_and_error : GzStateS.gz_mode g' = GzStateS.gz_mode g /\ GzStateS.gz_s32 (GzStateS.gz_err g')).
    { destruct post as (write & refused & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [mode|other].
      - destruct (write mode) as ([wok _] & _ & _ & err'). cbn [snd] in wok,err'.
        split; [rewrite mode;exact (proj1 wok)|exact (err' serr)].
      - destruct (refused other) as (result & _). injection result as _ same. now subst g'. }
    assert (owned : GzStateS.gz_self g' = GzStateS.gz_self g /\
      Permutation (GzStateS.gz_blks g') (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gs)))).
    { destruct post as (write & refused & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [mode0|other].
      - destruct (write mode0) as (_ & kept & self & _). exact (conj self kept).
      - destruct (refused other) as (result & kept). injection result as _ same. subst g'. exact (conj eq_refl kept). }
    destruct owned as (self & kept).
    assert (fresh : forall id, In id (GzStateS.gz_blks g') -> In id (GzStateS.gz_blks g) \/ d_alloc_n d <= Z.of_N id).
    { intros id member. eapply GzZeroModelL.kept_fresh; [lia| |exact events|exact (Permutation_in id kept member)].
      rewrite GzRunFacts.gz_ntick_rev. lia. }
    destruct mode_and_error as (mode & err').
    pose proof (GzipPrintfResult.signed_result _ _ _ _ _ _ _ _ _ _ kr nr bytes len wr actual err') as signed.
    change (ZHooksS.gs_tick gs = ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gs)) (d_alloc_n d)) in tick.
    rewrite SAU_A44_write_model.write_ticks44 in tick by lia.
    eapply NativeKit.implMDA_mono.
    - eapply (ArmBudLemSAU.implMDA_tall_and R _ s _
        (fun p : ((Z*GzStateS.gzst)*ds44)*PStateA => psa_so (snd p)=psa_so s) ms).
      2: exact (ZliftSExitSoA.zliftS_keeps psa_so (amallocD resv) afreeD
        (ZliftSExitSoA.amallocD_keeps_so resv) ZliftSExitSoA.afreeD_keeps_so _ ZHooksD.G0 (format_call g k n str width) d s).
      eapply (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (amallocD resv) afreeD R _ ZHooksD.G0 (format_call g k n str width) d (rv,g') gs s _ ms actual).
      eapply (ZliftSRefileA.zliftS_refile psegsAUS _ _ (amallocD resv) afreeD R _ ZHooksD.G0 (format_call g k n str width) snd _ 16 16 d slot g s Q ms run).
      + intros a kept0 (write & refused & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [mode0|other].
        * exact (proj1 (proj2 (write mode0))).
        * destruct (refused other) as [-> keep]. exact keep.
      + exact sys.
      + exact hand.
      + exact perm.
      + exact nodup.
      + exact ids.
      + lia.
      + lia.
      + exact ready.
    - intros [[r2 g2] dx] sx Rx mx (((post2 & refile) & result & exit & next & erreno) & output).
      cbn [fst snd] in result,exit,next,refile,erreno. injection result as -> ->.
      split; [exact post2|]. split; [exact refile|]. split; [exact exit|]. split; [exact output|].
      split; [lia|]. split; [exact signed|]. split; [exact mode|]. split; [exact low|]. split; [exact sum|].
      split; [exact self|]. split; [exact fresh|]. unfold ZtInvU.ZT_ERRNO_RANGE. rewrite erreno.
      exact (GzWrErrno.gzprintf_x_errno ZHooksD.G0 g _ _ (ZHooksS.gs0 d) _ gs errno actual).
  Qed.
End Lift.
