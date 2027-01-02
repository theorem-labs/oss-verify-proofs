(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzWriteRun GzWriteRunPf GzWritePf GzPutcAddr GzWriteGrowth GzWriteGrowthPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA ZliftSExitSoA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition ghwrite44 g bs len (hk : ZHooksS.gzhooks ZHooksS.zgS) :=
  GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g AddrAUS.d_sc_io bs len.

Lemma write_sum44 : forall (d : ds44) g, vm_wf d -> GzBoundS.gz_runU (d_steps d - 1) g -> GzBoundS.gz_sum g < 2^62.
Proof.
  intros d g W [_ SUM]. pose proof (vw_steps _ W) as ST. pose proof (vw_budget _ W) as BU. pose proof (vw_step_max _ W) as MX.
  unfold GzBoundS.GZ_STEP in SUM. destruct MX as [E|[E|[E|E]]]; rewrite E in BU; lia.
Qed.
Lemma write_ticks44 : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 -> ZLiftFacts.ticks k t = t + Z.of_nat k.
Proof.
  induction k as [|k IH]; intros t T K; cbn [ZLiftFacts.ticks]; [lia|].
  rewrite IH by (rewrite ?ZliftSRefileA.rf_m32_small by lia; lia).
  rewrite ZliftSRefileA.rf_m32_small by lia. lia.
Qed.
Lemma write_rc44 : forall g bs len (d : ds44) r g' gh', 0 <= r <= len ->
  ghwrite44 g bs len (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((r,g'),gh') -> GzStateS.gz_s32 r.
Proof.
  intros g bs len d r g' gh' RC H. unfold GzStateS.gz_s32. destruct (Z.leb_spec (2^31) len) as [LB|LB]; [|lia].
  unfold ghwrite44, GzWrite_m.gzwrite_m in H.
  match type of H with (if ?c then _ else _) _ = _ => destruct c end.
  - unfold ZIface.sret in H. injection H as <- _ _. lia.
  - apply GzPutcAddr.sbind_inv_pa in H as (g1 & gh1 & E1 & H). cbv beta in H.
    rewrite (proj2 (Z.leb_le 2147483648 len) LB) in H.
    apply GzPutcAddr.sbind_inv_pa in H as (g2 & gh2 & E2 & H). cbv beta in H.
    unfold ZIface.sret in H. injection H as <- _ _. lia.
Qed.

Section Lift.
  Context {rc : runConstT}.
  Lemma write_lift44 : forall RESV (g : g44) bs sent (d : ds44) slot s RNG Q ms,
    0 <= Z.of_nat (length bs) <= 32768 -> Forall (fun b => 0 <= b < 256) bs ->
    (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzStateS.gz_u32 (GzStateS.gz_have g) -> GzBoundS.gz_runU (d_steps d - 1) g ->
    dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
    Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) -> d_alloc_n d + 32 < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (write_model44 RESV g bs sent d) s Q ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (write_model44 RESV g bs sent d) s
      (fun res s5 R5 ms5 => let '((r,g'),d5) := res in Q res s5 R5 ms5
        /\ ZliftSRefileA.gz_refile_facts d d5 slot g g' 8 /\ GzArmCallSAU.zlift_exitA d d5 /\ psa_so s5 = psa_so s
        /\ d_alloc_n d <= d_alloc_n d5 <= d_alloc_n d + 8 /\ GzStateS.gz_s32 r /\ GzStateS.gz_mode g' = GzStateS.gz_mode g
        /\ GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP /\ ZtInvU.ZT_ERRNO_RANGE d5) ms.
  Proof.
    intros RESV g bs sent d slot s RNG Q ms N B W HAVE GR DI ER SW HG PERM T ROOM.
    pose proof (di_wf _ DI) as WF. pose proof (vw_alloc_n _ WF) as AN. destruct (di_ids _ DI) as [IDS ND].
    pose proof (write_sum44 d g WF GR) as SUM. set (len := write_len44 sent (Z.of_nat (length bs))).
    assert (LEN : 0 <= len < 2^32) by (unfold len, write_len44; destruct sent; [unfold GzWriteArmS.GZW_SENT_LEN|]; lia).
    assert (LS : len < 2^31 -> len <= GzWrite_m.zlen bs /\ GzWrite_m.byte_list bs).
    { unfold len, write_len44. destruct sent; [unfold GzWriteArmS.GZW_SENT_LEN; lia|]. intros _. split; [reflexivity|exact B]. }
    pose proof (GzWritePf.gzwrite_run g AddrAUS.d_sc_io bs len W LEN LS) as RUN.
    pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ RUN (GzWriteRunPf.lfr_gzwrite _ _ _ _ _)) as RUNL.
    destruct (RUN (ZHooksS.gs0 d) eq_refl SW) as ([r g'] & gh' & E & _ & _ & _ & TK & NT & _ & _ & _ & RR).
    change (ghwrite44 g bs len (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((r,g'),gh')) in E.
    pose proof (write_rc44 _ _ _ _ _ _ _ (proj2 (proj2 RR)) E) as RC.
    assert (INC : GzWriteGrowth.gzwrite_inc len <= 32768).
    { unfold GzWriteGrowth.gzwrite_inc, len, write_len44. destruct sent; [vm_compute; discriminate|].
      rewrite (proj2 (Z.ltb_lt (Z.of_nat (length bs)) (2^31))) by lia. exact (proj2 N). }
    destruct (GzWriteGrowthPf.gzwrite_growth g AddrAUS.d_sc_io bs len (ZHooksS.gs0 d) gh' r g' W ltac:(lia)
      (fun H => LS (proj2 H)) HAVE (proj1 GR) ltac:(unfold GzBoundS.GZ_OFF_MAX; lia) SW E) as (LOW & GROW & MODE).
    change (ZHooksS.gs_tick gh' = ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh')) (d_alloc_n d)) in TK.
    rewrite write_ticks44 in TK by lia.
    pose proof (ArmBudLemSAU.implMDA_tall_and RNG _ s Q (fun p : ((Z*g44)*ds44)*PStateA => psa_so (snd p)=psa_so s) ms ROOM
      (ZliftSExitSoA.zliftS_keeps psa_so (amallocD RESV) afreeD (ZliftSExitSoA.amallocD_keeps_so RESV) ZliftSExitSoA.afreeD_keeps_so _ ZHooksD.G0 (ghwrite44 g bs len) d s)) as H1.
    pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (amallocD RESV) afreeD RNG _ ZHooksD.G0 (ghwrite44 g bs len) d (r,g') gh' s _ ms E H1) as H2.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - eapply (ZliftSRefileA.zliftS_refile psegsAUS _ _ (amallocD RESV) afreeD RNG _ ZHooksD.G0 (ghwrite44 g bs len) snd _ 8 8 d slot g s _ ms RUNL).
      + intros a kept (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
        * exact (proj1 (proj2 (RW WM))).
        * destruct (RN WM) as [-> P]. exact P.
      + exact SW.
      + exact HG.
      + exact PERM.
      + exact ND.
      + exact IDS.
      + lia.
      + lia.
      + exact H2.
    - intros [[rv gv] dv] sx Rx msx (((H & SO) & EQ & EX & AL & ERR) & RF). cbn [fst snd] in EQ, EX, AL, RF. injection EQ as -> ->.
      split; [exact H|]. split; [exact RF|]. split; [exact EX|]. split; [exact SO|]. split; [lia|]. split; [exact RC|].
      split; [exact MODE|]. split; [exact LOW|]. split; [unfold GzBoundS.GZ_STEP;lia|].
      unfold ZtInvU.ZT_ERRNO_RANGE. cbn [snd] in ERR;rewrite ERR.
      exact (GzWrErrno.gzwrite_m_errno ZHooksD.G0 g AddrAUS.d_sc_io bs len (ZHooksS.gs0 d) (r,g') gh' ER E).
  Qed.
End Lift.
