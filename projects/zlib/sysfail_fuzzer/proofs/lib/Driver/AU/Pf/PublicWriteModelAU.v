(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS GzWriteRun GzWrite_m GzWriteRunPf GzWriteRunNoWf GzErrorS GzErrorRun GzRunS GzZeroModelL StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzWriteSAU ZliftDexitA ZliftTblA GzLiftSeqA GzKeepTransAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterDirectModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
Open Scope Z_scope.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation state := ModelA.PStateA.
Local Notation footprint := ExecF.footprint.
Local Notation clearing hk g := (GzErrorS.gz_error_h hk g ZIface.Z_OK None).
Local Notation cleared g := (gz_error_m g ZIface.Z_OK None None).
Local Notation write hk g buf src len := (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g buf src len).
Section Calls.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

  Lemma cleared_blocks (g:gzst) b :
    List.NoDup (gz_blks g) -> In b (gz_blks (cleared g)) ->
    In b (gz_blks g) /\ gz_msg_freed g <> Some b.
  Proof.
    intros ND NEW. pose proof (GzErrorRun.gz_blks_msg g) as O.
    pose proof (GzErrorRun.blks_errmsg ZIface.Z_OK GzNoMsg g) as C.
    assert (IN : In b (GzErrorRun.gz_blks_nomsg g)) by exact (Permutation_in b C NEW).
    split.
    - apply (Permutation_in b (Permutation_sym O)). apply in_or_app. right. exact IN.
    - unfold gz_msg_freed. destruct (gz_msg g) as [|bm sm] eqn:E;[discriminate|].
      destruct (gz_err g =? ZIface.Z_MEM_ERROR);[discriminate|].
      intros H. injection H as ->. apply (Permutation_NoDup O) in ND.
      apply List.NoDup_cons_iff in ND. exact ((proj1 ND) IN).
  Qed.
  Lemma after_clear R st (d:DS) ms g buf src len
      (Q1:gzst*DS->state->footprint->machine_state->Prop)
      (Q:(Z*gzst)*DS->state->footprint->machine_state->Prop):
    gz_mode g=GZ_WRITE -> (gz_err g=ZIface.Z_OK \/ gz_again g<>0) ->
    GzWriteRun.gz_wokw g -> 0<len<2^31 -> len<=GzWrite_m.zlen src -> GzWrite_m.byte_list src ->
    ImplA.implMDA R (lift (fun hk=>clearing hk g) d) st Q1 ms ->
    (forall d1 st1 R1 ms1, Q1 (cleared g,d1) st1 R1 ms1 ->
      DState.d_sched32 d1=DState.d_sched32 d -> DState.d_cfg d1=DState.d_cfg d ->
      DState.d_alloc_n d1=DState.d_alloc_n d ->
      ImplA.implMDA R1 (lift (fun hk=>write hk (cleared g) buf src len) d1) st1 Q ms1) ->
    ImplA.implMDA R (GzWriteSAU.gzwrite_zAU resv g buf src len d) st Q ms.
  Proof.
    intros MODE GO WW LEN SRC BS IMPLEMENT K.
    pose proof WW as (_ & EQ & _).
    pose proof (GzWriteRunNoWf.gz_error_none_runL_nowf ZHooksD.G0 g ZIface.Z_OK (gz_blks g) EQ (Permutation_refl _)) as C.
    destruct (C (ZHooksS.gs0 d)) as (r & gh & es & RUN & _).
    assert (OUT:r=cleared g /\ ZHooksS.gs_tick gh=DState.d_alloc_n d).
    { unfold GzErrorS.gz_error_h,ZIface.sbind,GzErrorS.gz_msg_free_h in RUN.
      destruct (gz_msg_freed g);cbn in RUN;injection RUN as <- <-;split;reflexivity. }
    destruct OUT as (-> & T).
    pose proof (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
       (fun hk=>clearing hk g) d _ gh st Q1 ms RUN IMPLEMENT) as CLEAR.
    eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (fun hk=>ZIface.sbind (clearing hk g) (fun x=>write hk x buf src len))).
    { cbv beta. unfold GzWrite_m.gzwrite_m. rewrite MODE,Z.eqb_refl. cbn [negb orb].
      destruct GO as [E|E];[rewrite E,Z.eqb_refl|rewrite (proj2 (Z.eqb_neq _ _) E),Bool.andb_false_r].
      all: rewrite (proj2 (Z.leb_gt 2147483648 len) ltac:(lia));reflexivity. }
    eapply (GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
      (fun hk=>clearing hk g) (fun x hk=>write hk x buf src len) d 0 0 8 8 (gz_blks g) _
      gz_blks (fun x r kept=>GzWriteRun.wrel x r kept /\ 0<=fst r<=len)).
    - exact C.
    - intros x kept [_ ->]. apply GzWriteRunNoWf.gz_write_runL_nowf;try assumption. now apply GzErrorRun.gz_error_m_wokw.
    - intros x. apply GzWriteRunPf.lfr_write.
    - exact CLEAR.
    - intros x d1 st1 R1 ms1 (POST & E & DS1 & DC1 & DT1).
      cbn [fst snd] in *. subst x. eapply K; eassumption || congruence.
  Qed.
  Lemma after_write R st (d0 d:DS) ms g buf src len
      (P Q:(Z*gzst)*DS->state->footprint->machine_state->Prop):
    GzWriteRun.gz_wokw g -> 0<len<2^31 -> len<=GzWrite_m.zlen src -> GzWrite_m.byte_list src ->
    GzCallAU.gz_ids_okA (DState.d_blocks d0) (DState.d_alloc_n d0) ->
    DState.d_alloc_n d0<=DState.d_alloc_n d -> 0<=DState.d_alloc_n d -> DState.d_alloc_n d+8<2^31 ->
    List.NoDup (map fst (DState.d_blocks d)) ->
    ImplA.implMDA R (lift (fun hk=>write hk g buf src len) d) st P ms ->
    (forall r gr d2 st2 R2 ms2, P ((r,gr),d2) st2 R2 ms2 -> 0<=r<=len ->
       (forall x e,ZHooksD.blk_lookup x (DState.d_blocks d0)=Some e ->
          ZHooksD.blk_lookup x (DState.d_blocks d2)=Some e -> ZHooksD.blk_lookup x (DState.d_blocks d)=Some e) ->
       ExecF.evtF DAUSImg.psegsAUS R2 (Q ((r,gr),d2) st2 R2) ms2) ->
    ImplA.implMDA R (lift (fun hk=>write hk g buf src len) d) st Q ms.
  Proof.
    intros W N LN SRC IDS LE AN UPPER ND RUN K.
    destruct (GzWriteRunNoWf.gz_write_runL_nowf g buf src len W N LN SRC (ZHooksS.gs0 d))
       as (rg & gh & es & E & LOG & _ & _ & EV & _ & NT & _ & _ & _ & BND).
    pose proof (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
       (fun hk=>write hk g buf src len) d rg gh st _ ms E RUN) as OUT.
    pose proof (ZliftTblA.zliftS_tblA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
       (fun hk=>write hk g buf src len) d rg gh st _ ms E OUT) as TBL.
    unfold ImplA.implMDA in TBL |- *. eapply SysStepF.implF_epost_evtF;[exact TBL|].
    intros [[[r gr] d2] st2] R2 ms2 ((POST & RG & _ ) & TB). cbn [fst snd] in RG,BND,TB. subst rg.
    eapply K;[exact POST|exact BND|].
    apply (GzKeepTransAU.gz_mid_lookupA d0 d d2 (ZHooksS.gs_log gh) (DState.d_alloc_n d0) (DState.d_alloc_n d)
        (DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)) IDS LE ND TB).
    intros x req A. rewrite LOG in A. cbn in A. rewrite app_nil_r in A. apply (proj2 (in_rev es _)) in A.
    pose proof (WriterDirectModelAU.gwdA_za_granted es x req A) as HG.
    pose proof (GzZeroModelL.granted_ge es (DState.d_alloc_n d) [] (gz_blks g) x AN ltac:(lia) EV HG).
    pose proof (WriterDirectModelAU.gwdA_granted_lt es (DState.d_alloc_n d) (gz_blks g) [] x EV AN ltac:(lia) HG).
    lia.
  Qed.
End Calls.
