(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzCompModelL GzErrorS GzWrite_m StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectLiftAU GzipLoopLiftAU.
Import ListNotations.
Local Open Scope Z_scope.

Section Lift.
  Context {rc : runConstT} {ptr : Type}.
  Variable malloc : Z -> Monad.M PStateA (option ptr).
  Variable free : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (DState.dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation hk := (hooksS ZHooksD.G0).

  Lemma from_traversal R (d : DS) g ext flush st Q ms :
    let fresh := GzCompModelL.comp_g0 g in
    (gz_reset g=0 \/ gz_avail_in g<>0 \/ flush<>0) ->
    evtF psegsAUS R (fun next => exists co h tail post,
      GzWrite_m.dloop hk (GzWrite_m.dfuel fresh) fresh ext flush 0 (gs0 d) = Prog.MRet ((co,h,tail),post) /\
      GzipLoopLiftAU.terminal malloc free R d st Q flush co h tail post next) ms ->
    implMDA R (zliftS malloc free ZHooksD.G0 (fun hk => GzWrite_m.gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) d)
      st Q ms.
  Proof.
    intros fresh work native.
    destruct (GzCompModelL.dloop_mret (GzWrite_m.dfuel fresh) fresh ext flush 0 (gs0 d)) as ([[co h] tail] & post & run & _).
    assert (terminal : evtF psegsAUS R (GzipLoopLiftAU.terminal malloc free R d st Q flush co h tail post) ms).
    { eapply evtF_cut; [exact native|]. intros next (co' & h' & tail' & post' & observed & called).
      rewrite run in observed. injection observed as <- <- <- <-. now apply evtF_done. }
    assert (active : (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? GzWrite_m.ZW_NO_FLUSH))%bool=false).
    { unfold GzWrite_m.ZW_NO_FLUSH. destruct work as [zero|[nz|fl]].
      - now rewrite zero.
      - now rewrite (proj2 (Z.eqb_neq _ _) nz),Bool.andb_false_r.
      - now rewrite (proj2 (Z.eqb_neq _ _) fl),Bool.andb_false_r. }
    destruct (GzCompModelL.dloop_sc _ _ _ _ _ _ _ _ run) as (sched & cfg & log).
    destruct post as [tick sched' cfg' sys errno events].
    cbn [gs_sched32 gs_cfg gs_log gs0] in sched,cfg,log. subst sched' cfg' events.
    destruct co.
    1: eapply GzipDirectLiftAU.updated with (g:=mkGS tick (DState.d_sched32 d) (DState.d_cfg d) sys errno []);
       [|reflexivity|exact terminal].
    2,3: eapply (GzipDirectLiftAU.failed_write malloc free R _ d tick sys errno _ _ _ (fun h' => (-1,h',tail))); [|exact terminal].
    all: unfold GzWrite_m.gz_comp_tail; rewrite active; fold GzCompModelL.comp_g0; fold fresh;
      unfold ZIface.sbind at 1; cbv beta; now rewrite run.
  Qed.
End Lift.
