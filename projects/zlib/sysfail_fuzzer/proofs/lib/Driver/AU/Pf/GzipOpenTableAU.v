(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzRunS GzRunNoWf GzStateS GzOpenM GzDopenM GzOpenRunNoWf GzPathS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzopen_siteOSU_proof gzdopen_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations.
Local Open Scope Z_scope.
Module G := GzStateS.
Module ZR := ZliftSRefileA.
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition owned (r : option G.gzst) := match r with None => [] | Some g => G.gz_blks g end.
Definition shape (r : option G.gzst) := match r with None => True | Some g =>
  gzopen_siteOSU_proof.opened_shapeG g /\ GzOpenRunNoWf.gz_open_ok g end.
Definition grants (d dx : DS) (r : option G.gzst) ticks : Prop :=
  exists fresh, DState.d_blocks dx=fresh++DState.d_blocks d /\ DState.d_h dx=DState.d_h d /\
    Permutation (map fst fresh) (owned r) /\ List.NoDup (map fst fresh) /\
    (forall b, In b (map fst fresh) -> DState.d_alloc_n d<=Z.of_N b<DState.d_alloc_n d+ticks) /\ shape r.
Section Open.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation lift h := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 h).
Variable d : DS.
Variable ticks : Z.
Hypothesis unique : List.NoDup (map fst (DState.d_blocks d)).
Hypothesis below : Forall (fun x => Z.of_N (fst x)<DState.d_alloc_n d) (DState.d_blocks d).
Hypothesis floor : 0<=DState.d_alloc_n d.
Hypothesis limit : DState.d_alloc_n d+ticks<=2^32.
Variable R : footprint.
Variable s : ModelA.PStateA.
Variable Q : option G.gzst*DS -> ModelA.PStateA -> footprint -> machine_state -> Prop.
Variable ms : machine_state.
Lemma run model answer :
  GzRunNoWf.gz_runL_nowf ticks ticks ZHooksD.G0 model [] answer ->
  (forall r ids, answer r ids -> ids=owned r /\ match r with Some g=>GzOpenRunNoWf.gz_open_ok g|None=>True end) ->
  (forall gh g, model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (Some g,gh) -> gzopen_siteOSU_proof.opened_shapeG g) ->
  ImplA.implMDA R (lift model d) s Q ms ->
  ImplA.implMDA R (lift model d) s (fun r st ranges my=>Q r st ranges my /\ grants d (snd r) (fst r) ticks) ms.
Proof.
  intros total from_answer form native.
  destruct (total (ZHooksS.gs0 d)) as (r & gh & es & evaluated & log & _ & _ & events & _ & count & _ & _ & final).
  destruct (from_answer _ _ final) as [names ok].
  cbn [ZHooksS.gs_log ZHooksS.gs_tick ZHooksS.gs0] in log,events. rewrite app_nil_r in log.
  assert (leaves : ZcLift.mleaves
      (ZR.rf_post (DState.d_blocks d) [] (map fst (DState.d_blocks d)) (DState.d_alloc_n d) (DState.d_alloc_n d+ticks) [] es d)
      (ZHooksD.replayD (ModelA.amallocD resv) ModelA.afreeD es) d).
  { apply (ZR.rf_replay (ModelA.amallocD resv) ModelA.afreeD (DState.d_blocks d) [] (map fst (DState.d_blocks d))
      (DState.d_alloc_n d) (DState.d_alloc_n d+ticks) unique below floor limit ltac:(intros b []) ltac:(intros b [])
      es (DState.d_alloc_n d) 0%nat [] [] [] [] [] d).
    - apply Permutation_refl.
    - apply Permutation_refl.
    - constructor.
    - intros b [].
    - intros b [].
    - intros;lia.
    - lia.
    - reflexivity.
    - apply Permutation_refl.
    - exact events. }
  apply (proj1 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 model d r gh s Q ms evaluated)) in native.
  apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 model d r gh s _ ms evaluated)).
  rewrite log,rev_involutive in native |-*. eapply ZliftSKitF.implMF_bind_contP;[exact leaves|exact native|].
  intros u dx sx Rx mx [same (removed & new & rest & none & _ & nd & fresh & table & kept)] at_exit.
  apply Permutation_nil in none. apply app_eq_nil in none as [-> ->]. rewrite app_nil_r in kept.
  apply ZliftSKitF.implMF_modify_r in at_exit. apply ZliftSKitF.implMF_modify_l.
  apply (proj2 (ZliftSKitF.implMF_retD psegsAUS (at_nodeA psegsAUS) fstepS Rx r (ZliftSKitP.zexit gh dx) sx Q mx)) in at_exit.
  apply (proj1 (ZliftSKitF.implMF_retD psegsAUS (at_nodeA psegsAUS) fstepS Rx r (ZliftSKitP.zexit gh dx) sx _ mx)).
  eapply evtF_mono;[exact at_exit|]. intros my done;split;[exact done|].
  exists new;split;[exact table|]. split;[exact same|]. split;[rewrite <-names;now apply Permutation_sym|].
  split;[exact nd|]. split;[exact fresh|]. destruct r as [g|];[exact (conj (form _ _ evaluated) ok)|exact I].
Qed.

Lemma pathname path mode : ticks=2 -> Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path (-1) mode d) s Q ms ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path (-1) mode d) s (fun r st ranges my=>Q r st ranges my /\ grants d (snd r) (fst r) ticks) ms.
Proof.
  intros tick size native. eapply (run (fun hk=>GzOpenM.gzopen_m hk path mode) gzopen_siteOSU_proof.open_RKG);[rewrite tick;apply gzopen_siteOSU_proof.gzopen_runKG;exact size| | |exact native].
  - intros [g|] ids answer;[exact answer|exact (conj answer I)].
  - intros gh g eq;eapply gzopen_siteOSU_proof.gzopen_shapeG;exact eq.
Qed.
Lemma descriptor fd mode : ticks=3 ->
  ImplA.implMDA R (GzOpenSAU.gzdopen_zA resv fd mode d) s Q ms ->
  ImplA.implMDA R (GzOpenSAU.gzdopen_zA resv fd mode d) s (fun r st ranges my=>Q r st ranges my /\ grants d (snd r) (fst r) ticks) ms.
Proof.
  intros tick native. eapply (run (fun hk=>GzDopenM.gzdopen_m hk fd mode) gzdopen_siteOSU_proof.open_RKG);[rewrite tick;apply gzdopen_siteOSU_proof.gzdopen_runKG| | |exact native].
  - intros [g|] ids answer;[exact answer|exact (conj answer I)].
  - intros gh g eq;eapply gzdopen_siteOSU_proof.gzdopen_shapeG;exact eq.
Qed.
End Open.
