(*                           (             ,                   /       ,            1.c /    ): the r2 ASan
   (               ) edition of tree T's                        (                       , replay 0), by                 the
       rename map (D17b.AsanW -> D17b.DUA.Tr2.AsanW; D17b.D6A -> D17b.DUA.Tr2.D6A; D17b.DslSpec.{PenvA, ArmStmtA,
   SpineStmtA} -> D17b.DUA.Tr2; the image layer's D17b.DUA modules at their r2 D17b.DUA.Tr2 homes; tree T's D17b.DUA.Sp
   texts at D17b.DUA.Tr2.Sp; main's code constants from my r2 Sp/A_mnPcA). Statements and proofs otherwise word for word;
   image values by symbol plus offset (any change is named below). "Word for word" is a SOURCE fact only, not a compiled statement-SAME claim: tree T's
   world does not load beside r2's (            /        rule). The tree T header follows. *)
(*        (J2-W, main() on ASan, kit r0,           ): the bridges from the u2 kit's call contracts (LibA.SysStepF.implA
   over a kernel node, the kernel's answer a parameter) to the footprint form main is stated in (D6A/ImplA.implMDA over
   PStateA): one model syscall [msys n dec] is the kit's [enode n dec] with the program state carried. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
Local Open Scope Z_scope.

Section MnKit. Context {rc : runConstT}.

  (** a model syscall from the kit's contract of its node: the state is carried unchanged *)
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

  (** free at side 2 from the allocator's implS contract of afree (ImplAKit.implMDA_amalloc's twin) *)
  Lemma implMDA_afreeA : forall RNG (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr) (s : PStateA)
      (Q : unit -> PStateA -> footprint -> machine_state -> Prop) ms,
    implS psegs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.aembed ATOP
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.afree (psa_m s) (Some p)))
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
