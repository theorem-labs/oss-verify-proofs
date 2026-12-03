(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad ZHooksD ZLogFacts ArmSpecA ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

 
Lemma rev_dend_freesA ds : rev (dend_frees ds) = map ZF (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.def_blksA ds)).
Proof.
  unfold dend_frees, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.def_blksA. cbn [rev]. rewrite !rev_app_distr, !map_app. cbn.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.
Lemma rev_iend_freesA st : rev (iend_frees st) = map ZF (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.inf_blksA st)).
Proof. unfold iend_frees, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.inf_blksA. cbn [rev]. destruct (is_window_blk st); reflexivity. Qed.

Section BindInv.
  Context {rc : runConstT}.
   
  Lemma implS_bind_inv : forall {A B} RNG (t : itree node A) (k : A -> itree node B)
      (Q : B -> footprint -> machine_state -> Prop) ms,
    implS psegsAS RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind node t k) Q ms ->
    implS psegsAS RNG t (fun a RNG' ms' => implS psegsAS RNG' (k a) Q ms') ms.
  Proof.
    intros A B RNG t; revert RNG. induction t as [r|n k0 IH]; intros RNG k Q ms H.
    - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind] in H. apply implF_ret_intro. apply evtF_done. exact H.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. apply IH. exact (Hk rsp RNG' HF).
  Qed.

  Lemma implMDA_bind_inv : forall {A B} RNG (ma : Monad.M PStateA A) (f : A -> Monad.M PStateA B) (s : PStateA)
      (Q : B -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (mbind ma f) s Q ms ->
    implMDA RNG ma s (fun a s' RNG' ms' => implMDA RNG' (f a) s' Q ms') ms.
  Proof.
    intros A B RNG ma f s Q ms H. unfold implMDA, mbind, ebind in *.
    eapply implF_mono; [exact (implS_bind_inv RNG (ma s) _ _ ms H)|].
    intros [|[a s']] RNG' ms' H'; cbn in H' |- *; [exact I| exact H'].
  Qed.
End BindInv.
