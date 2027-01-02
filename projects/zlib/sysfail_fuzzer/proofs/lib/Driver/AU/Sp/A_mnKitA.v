(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
Local Open Scope Z_scope.

Section MnKit. Context {rc : runConstT}.

   
  Lemma implMDA_msysA : forall {A} RNG n (dec : resp -> option A) (s : PStateA)
      (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
    implA AImg.asegs RNG (enode n dec) (epostF (fun a RNG' ms' => Q a s RNG' ms')) ms ->
    implMDA RNG (msys n dec) s Q ms.
  Proof.
    intros A RNG n dec s Q ms H. unfold implMDA, msys. cbn [enode implF] in *.
    eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' HF. specialize (Hk rsp RNG' (fstepS_fstepA _ _ _ _ HF)).
    destruct (dec rsp) as [a|]; cbn [implF] in *; exact Hk.
  Qed.

   
  Lemma implMDA_afreeA : forall RNG (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (s : PStateA)
      (Q : unit -> PStateA -> footprint -> machine_state -> Prop) ms,
    implS psegsAUS RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.aembed ATOP
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.afree (psa_m s) (Some p)))
          (epostF (fun st' RNG' ms' => Q tt (set_ma st' s) RNG' ms')) ms ->
    implMDA RNG (afreeD p) s Q ms.
  Proof.
    intros RNG p s Q ms H. unfold afreeD.
    eapply (ImplAKit.implMDA_bind RNG mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    { apply ImplAKit.implMDA_get. apply evtF_done. repeat split; reflexivity. }
    cbv beta. intros s0 s1 RNG1 ms1 (-> & -> & -> & ->).
    eapply (ImplAKit.implMDA_bind RNG (amembed _) _ s (fun st' s' RNG' ms' => s' = s /\ Q tt (set_ma st' s) RNG' ms')).
    { unfold implMDA. apply ImplAKit.implS_amembed. eapply implF_epost_mono; [exact H|]. cbv beta. intros r RNG' ms' Hr.
      split; [reflexivity| exact Hr]. }
    cbv beta. intros st' s2 RNG2 ms2 [-> H2].
    apply ImplAKit.implMDA_upd. apply evtF_done. exact H2.
  Qed.
End MnKit.
