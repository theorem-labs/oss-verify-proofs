(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzRunS GzRunNoWf GzRunFacts GzDopenM GzOpenM GzPathS GzRdErrno GzWrErrno ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzdopen_siteOSU_proof gzopen_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_lib SU_A36_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA ZliftSExitSoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmBudLemSAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallSAU GzipOpenTableAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition slot_n mode := if ZArmsD.gz_rw mode =? 0 then DslZlibS.GZ_R else ZArmsD.gz_rw mode.
Definition result d dx (r:option GzStateS.gzst) ticks n s sx :=
  GzipOpenTableAU.grants d dx r ticks /\ GzArmCallSAU.zlift_exitA d dx /\ psa_so sx=psa_so s /\
  DState.d_alloc_n d<=DState.d_alloc_n dx<=DState.d_alloc_n d+ticks /\ ZtInvU.ZT_ERRNO_RANGE dx /\
  match r with Some g=>ZtInvGzU.gz_mode_n g n|None=>True end.
Section Effects.
Context {rc:runConstT} (resv:list (Z*Z)).
#[local] Abbreviation lift model := (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 model).
Variable d : DS.
Variable R : footprint.
Variable s : PStateA.
Variable Q : option GzStateS.gzst*DS -> PStateA -> footprint -> machine_state -> Prop.
Variable ms : machine_state.
Lemma run ticks n model answer :
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+ticks<2^32 -> ZtInvU.ZT_ERRNO_RANGE d ->
  GzRunNoWf.gz_runL_nowf ticks ticks ZHooksD.G0 model [] answer ->
  GzRdErrno.ekeep (model (ZHooksS.hooksS ZHooksD.G0)) ->
  (forall g gh, model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (Some g,gh) -> ZtInvGzU.gz_mode_n g n) ->
  ImplA.implMDA R (lift model d) s (fun v sx Rx my=>Q v sx Rx my /\ GzipOpenTableAU.grants d (snd v) (fst v) ticks) ms ->
  ImplA.implMDA R (lift model d) s (fun v sx Rx my=>Q v sx Rx my /\ result d (snd v) (fst v) ticks n s sx) ms.
Proof.
  intros floor limit er total errno mode native.
  destruct (total (ZHooksS.gs0 d)) as (r & gh & es & eq & _ & _ & _ & _ & tick & count & _).
  change (ZHooksS.gs_tick gh=ZLiftFacts.ticks (GzRunS.gz_ntick es) (DState.d_alloc_n d)) in tick.
  rewrite ZLiftFacts.ticks_eq in tick by lia.
  pose proof (ArmBudLemSAU.implMDA_tall_and R _ s _ (fun v:(option GzStateS.gzst*DS)*PStateA=>psa_so (snd v)=psa_so s) ms native
    (ZliftSExitSoA.zliftS_keeps psa_so (amallocD resv) afreeD (ZliftSExitSoA.amallocD_keeps_so resv) ZliftSExitSoA.afreeD_keeps_so _ ZHooksD.G0 model d s)) as kept.
  pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (amallocD resv) afreeD R _ ZHooksD.G0 model d r gh s _ ms eq kept) as modelled.
  eapply ImplAKit.implMDA_mono;[exact modelled|]. intros [v dx] sx Rx my (((done & blocks) & output) & value & frame & clock & err).
  cbn [fst snd] in *. subst v. split;[exact done|]. split;[exact blocks|]. split;[exact frame|]. split;[exact output|].
  split;[lia|]. split.
  - unfold ZtInvU.ZT_ERRNO_RANGE. rewrite err. exact (errno (ZHooksS.gs0 d) _ gh er eq).
  - destruct r as [g|];[exact (mode _ _ eq)|exact I].
Qed.
Lemma pathname path mode :
  List.NoDup (map fst (DState.d_blocks d)) -> Forall (fun x=>Z.of_N (fst x)<DState.d_alloc_n d) (DState.d_blocks d) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+2<2^32 -> ZtInvU.ZT_ERRNO_RANGE d -> Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path (-1) mode d) s Q ms ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path (-1) mode d) s (fun v sx Rx my=>Q v sx Rx my /\ result d (snd v) (fst v) 2 (slot_n mode) s sx) ms.
Proof.
  intros nd ids floor limit er size native. eapply (run 2 (slot_n mode) (fun hk=>GzOpenM.gzopen_m hk path mode) gzopen_siteOSU_proof.open_RKG);try eassumption.
  - now apply gzopen_siteOSU_proof.gzopen_runKG.
  - apply GzWrErrno.gzopen_m_errno.
  - intros g gh ev;eapply SU_A35_lib.gzopen_slot_n35;exact ev.
  - eapply GzipOpenTableAU.pathname;first [eassumption|lia|reflexivity].
Qed.
Lemma descriptor fd mode :
  List.NoDup (map fst (DState.d_blocks d)) -> Forall (fun x=>Z.of_N (fst x)<DState.d_alloc_n d) (DState.d_blocks d) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+3<2^32 -> ZtInvU.ZT_ERRNO_RANGE d ->
  ImplA.implMDA R (GzOpenSAU.gzdopen_zA resv fd mode d) s Q ms ->
  ImplA.implMDA R (GzOpenSAU.gzdopen_zA resv fd mode d) s (fun v sx Rx my=>Q v sx Rx my /\ result d (snd v) (fst v) 3 (slot_n mode) s sx) ms.
Proof.
  intros nd ids floor limit er native. eapply (run 3 (slot_n mode) (fun hk=>GzDopenM.gzdopen_m hk fd mode) gzdopen_siteOSU_proof.open_RKG);try eassumption.
  - apply gzdopen_siteOSU_proof.gzdopen_runKG.
  - apply GzWrErrno.gzdopen_m_errno.
  - intros g gh ev;eapply SU_A36_lib.gzdopen_slot_n36;exact ev.
  - eapply GzipOpenTableAU.descriptor;first [eassumption|lia|reflexivity].
Qed.
End Effects.
