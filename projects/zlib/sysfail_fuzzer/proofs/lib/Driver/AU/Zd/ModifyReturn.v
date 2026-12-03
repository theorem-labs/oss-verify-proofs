(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
Import -(notations) ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Lemma modify_then_return {rc : runConstT} : forall {B} RNG (f : DS -> DS) (b : B) (d : DS) s Q ms,
  evtF psegsAUS RNG (Q (b, f d) s RNG) ms ->
  implMDA RNG (bindD (DslPrimD.modify f) (fun _ => DslPrimD.ret b) d) s Q ms.
Proof.
  intros B RNG f b d s Q ms H. unfold bindD, DslPrimD.modify, modifyD, DslPrimD.ret, retD.
  eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
  - apply implMDA_ret. apply evtF_done. auto.
  - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. apply implMDA_ret. exact H.
Qed.
