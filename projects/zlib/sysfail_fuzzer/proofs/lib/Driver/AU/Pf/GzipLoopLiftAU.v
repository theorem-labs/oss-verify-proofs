(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzCompModelL GzErrorS GzWrite_m GzipLoopResult StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectLiftAU.
Import ListNotations.
Local Open Scope Z_scope.

Section LoopLift.
  Context {rc : runConstT} {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PStateA (option ptr).
  Variable dfree : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (DState.dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation lift := (zliftS dmalloc dfree ZHooksD.G0).

  Definition terminal RNG (d : DS) st (Q : (Z * gzst * list Z) * DS -> PStateA -> footprint -> machine_state -> Prop)
      flush co h tail post : machine_state -> Prop :=
    let d' := ZliftSKitP.zexit post d in
    let error := fun state code text next =>
      implMDA RNG (lift (fun hk => GzErrorS.gz_error_h hk state code (Some text)) d') st
        (fun r st' R ms' => Q ((-1,fst r,tail),snd r) st' R ms') next in
    match co with
    | GzWrite_m.CoOk => Q ((0,if flush =? GzWrite_m.ZW_FINISH then gz_set_reset 1 h else h,tail),d') st RNG
    | GzWrite_m.CoWrite ret =>
        error (GzCompModelL.comp_wrg flush ret (gs_errno post) h) GzWrite_m.ZW_ERRNO (StrError.strerror_m (gs_errno post))
    | GzWrite_m.CoCorrupt => error h GzWrite_m.ZW_STREAM_ERROR GzWrite_m.MSG_CORRUPT
    end.

  Lemma outcome RNG (d : DS) g ext flush co h tail post st Q ms :
    gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g = 0 -> gz_reset g = 0 ->
    GzWrite_m.dloop (hooksS ZHooksD.G0) (GzWrite_m.dfuel g) g ext flush 0 (gs0 d) = Prog.MRet ((co,h,tail),post) ->
    evtF psegsAUS RNG (terminal RNG d st Q flush co h tail post) ms ->
    implMDA RNG (lift (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) d)
      st Q ms.
  Proof.
    intros size direct finish reset loop native.
    pose proof (GzipLoopResult.outcome g ext flush (gs0 d) co h tail post size direct finish reset loop) as model.
    destruct (GzCompModelL.dloop_sc _ _ _ _ _ _ _ _ loop) as (sched & cfg & log).
    destruct post as [tick sched' cfg' sys errno events].
    cbn [gs_sched32 gs_cfg gs_log gs0] in sched,cfg,log. subst sched' cfg' events.
    destruct co; [eapply GzipDirectLiftAU.updated; [exact model|reflexivity|exact native]| |].
    all: eapply (GzipDirectLiftAU.failed_write dmalloc dfree RNG _ d tick sys errno _ _ _ (fun h' => (-1,h',tail)));
      [exact model|exact native].
  Qed.

   
  Lemma from_traversal RNG (d : DS) g ext flush st Q ms :
    gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g = 0 -> gz_reset g = 0 ->
    evtF psegsAUS RNG (fun next => exists co h tail post,
      GzWrite_m.dloop (hooksS ZHooksD.G0) (GzWrite_m.dfuel g) g ext flush 0 (gs0 d) = Prog.MRet ((co,h,tail),post) /\
      terminal RNG d st Q flush co h tail post next) ms ->
    implMDA RNG (lift (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) d)
      st Q ms.
  Proof.
    intros size direct finish reset traversal.
    destruct (GzCompModelL.dloop_mret (GzWrite_m.dfuel g) g ext flush 0 (gs0 d)) as ([[co h] tail] & post & run & _).
    eapply outcome; [exact size|exact direct|exact finish|exact reset|exact run|].
    eapply evtF_cut; [exact traversal|]. intros next (co' & h' & tail' & post' & actual & native).
    rewrite run in actual. injection actual as <- <- <- <-. now apply evtF_done.
  Qed.
End LoopLift.
