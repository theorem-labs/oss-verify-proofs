(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpineTall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Lemma zalloc_push_t : forall L n p (d : DS), d_t (zalloc_push L n p d) = d_t d.
Proof. intros L n p d. destruct d; reflexivity. Qed.

Lemma dsl_zalloc_keep_t : forall L (d0 : DS) n,
  SpineTall.dspecT (SpineTall.atT d0) (dsl_zalloc raw_malloc L n) (SpineTall.stT (fun d => d_t d = d_t d0)).
Proof.
  intros L d0 n. eapply SpineTall.dspecT_post; [apply SpineTall.dsl_zalloc_T|].
  intros b d s [(_ & _ & ->)|(_ & _ & p & ->)]; [reflexivity| apply zalloc_push_t].
Qed.

Section RinitErrno.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zkill_gz : GzStateS.gzst -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  #[local] Abbreviation TGT := (zlib_targetSP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
  Theorem rinitD_errno_T : forall (d0 : DS) config payload repeats terse step_max,
    SpineTall.dspecT (SpineTall.atT d0) (rinitD TGT config payload repeats terse step_max)
                     (SpineTall.stT (fun d' => zt_errno (d_t d') = zt_errno (d_t d0))).
  Proof.
    intros d0 config payload repeats terse step_max. unfold rinitD.
    eapply SpineTall.bind_T; [apply SpineTall.getD_T|].
    eapply SpineTall.bind_T; [apply SpineTall.put_T|].
    match goal with |- SpineTall.dspecT (SpineTall.atT ?d1) _ _ =>
      assert (E1 : d_t d1 = d_t d0) by reflexivity; set (d1' := d1) in *; clearbody d1' end.
    cbn [dtD_begin zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_beginS.
    eapply SpineTall.bind_stT; [apply dsl_zalloc_keep_t|]. intros a d2 E2.
    eapply SpineTall.bind_stT; [apply dsl_zalloc_keep_t|]. intros b d3 E3.
    eapply SpineTall.bind_stT; [apply dsl_zalloc_keep_t|]. intros c d4 E4.
    eapply SpineTall.bind_stT; [apply dsl_zalloc_keep_t|]. intros w d5 E5.
    eapply SpineTall.bind_T; [unfold tget; apply SpineTall.pure_T|]. cbn [fst snd].
    unfold tput. eapply SpineTall.resT_stT; [apply SpineTall.modify_T|].
    cbn. congruence.
  Qed.
End RinitErrno.
