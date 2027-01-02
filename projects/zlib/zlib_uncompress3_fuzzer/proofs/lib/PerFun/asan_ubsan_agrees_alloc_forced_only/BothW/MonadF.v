(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 33
   section lemmas; 16 definitions and lemmas that only the ck/ copies used moved to ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/MonadF.v, SHA-256
   d42fccef760a84354644373349f97f48524074fa3701a030d315f5313f9b7b33; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/MonadF.v, SHA-256
   38577b7102b4368acfa6dd758c547d184ab00e206fa4f4c10dafe929cf3562fe; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More ITree Nodes Decode SysStepAndMonadX.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MemAnd3More.Exec
  ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
  SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  AProtoAnd2More.
Import BImg AProtoAnd2More.AProto.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
Import NodesAAndSysStepF.SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import KitCore_general.MonadF.
Section CANSEC1. Context {rc : runConstT}.
Section ImplFLaws.
  Context {node : Type}.
  Variable segs : list Segment.
  Variable atn : node -> footprint -> machine_state -> Prop.
  Variable fst_ : node -> resp -> footprint -> footprint -> Prop.
  Local Notation implF := (@ITreeA.implF node segs atn fst_ _).

  Lemma implF_bind_cong : forall {A B} RNG (t : itree node A) (k1 k2 : A -> itree node B) (Q : B -> footprint -> machine_state -> Prop) ms,
    (forall r RNG' ms', implF RNG' (k1 r) Q ms' -> implF RNG' (k2 r) Q ms') ->
    implF RNG (ITree.bind node t k1) Q ms -> implF RNG (ITree.bind node t k2) Q ms.
  Proof using node segs atn fst_. ltac2:(PinC.pin_clear [@node; @segs; @atn; @fst_]).
    intros A B RNG t; revert RNG. induction t as [r|n k IH]; intros RNG k1 k2 Q ms HK H; cbn [ITree.bind] in *.
    - apply HK. exact H.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. eapply IH; [exact HK| apply Hk; exact HF].
  Qed.

  Lemma implF_bind_assoc : forall {A B C} RNG (t : itree node A) (g : A -> itree node B) (f : B -> itree node C) Q ms,
    implF RNG (ITree.bind node t (fun x => ITree.bind node (g x) f)) Q ms -> implF RNG (ITree.bind node (ITree.bind node t g) f) Q ms.
  Proof using node segs atn fst_. ltac2:(PinC.pin_clear [@node; @segs; @atn; @fst_]).
    intros A B C RNG t; revert RNG. induction t as [r|n k IH]; intros RNG g f Q ms H; cbn [ITree.bind] in *.
    - exact H.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. apply IH. apply Hk. exact HF.
  Qed.





End ImplFLaws.

Definition rng0 (RNG : footprint) : Prop := forall b, 0 <= b <= 2^64 -> rng RNG b 0.


Lemma rng0_use : forall RNG b, rng0 RNG -> 0 <= b <= 2^64 -> rng RNG b 0.
Proof using . ltac2:(PinC.pin_clear []). intros RNG b H Hb. exact (H b Hb). Qed.


Section ImplAM.
  Context {St : Type}.
  Local Notation M := (StdioAnd5More.Monad.M St).
  Local Open Scope mspec_scope.

  Local Abbreviation postF := (KitCore_general.MonadF.postF (St:=St)).

  Definition implAM {A} (RNG : footprint) (c : M A) (s : St) (Q : A -> St -> machine_state -> Prop) (ms : machine_state) : Prop :=
    implS bsegs RNG (c s) (epostF (postF RNG Q)) ms.


  Lemma implAM_ret : forall {A} RNG (a : A) s Q ms, evtF bsegs RNG (Q a s) ms -> implAM RNG (mret a) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A RNG a s Q ms H. unfold implAM, mret. apply implF_ret_ok. cbn.
    eapply evtF_mono; [exact H|]. intros; split; auto. Qed.



  Lemma implAM_bind : forall {A B} RNG (m : M A) (f : A -> M B) s Q1 Q ms,
    implAM RNG m s Q1 ms ->
    (forall a s' ms', Q1 a s' ms' -> implAM RNG (f a) s' Q ms') ->
    implAM RNG (mbind m f) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A B RNG m f s Q1 Q ms Hm Hf. unfold implAM, mbind in *.
    eapply implF_ebind; [exact Hm|]. intros [a s'] RNG' ms' [-> H]. cbn in *. apply Hf. exact H.
  Qed.

  Lemma implAM_mono : forall {A} RNG (m : M A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
    implAM RNG m s Q ms -> (forall a s' ms', Q a s' ms' -> Q' a s' ms') -> implAM RNG m s Q' ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A RNG m s Q Q' ms H HQ. unfold implAM in *. eapply implF_epost_mono; [exact H|].
    intros [a s'] RNG' ms' [E H']; split; [exact E| apply HQ; exact H'].
  Qed.

  Lemma implAM_sys : forall {A} RNG n (dec : resp -> option A) s Q ms,
    match n with NMmap _ _ _ _ | NMunmap _ _ | NBrk _ | NMprotect _ _ _ => False | _ => True end ->
    evtF bsegs RNG (fun ms1 => at_nodeA bsegs n RNG ms1 /\
                            forall rsp a, dec rsp = Some a -> evtF bsegs RNG (Q a s) (nret ms1 rsp)) ms ->
    implAM RNG (msys n dec) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A RNG n dec s Q ms Hn H. unfold implAM, msys. apply implF_enode.
    eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' [a s'] HF E. cbn.
    assert (ER : RNG' = RNG).
    { destruct HF as [HF _]. destruct n; try destruct Hn; cbn in HF; exact HF. }
    subst RNG'. specialize (Hk rsp).
    destruct (dec rsp) as [a'|]; [|discriminate]. inversion E; subst. eapply evtF_mono; [apply Hk; reflexivity|]. intros; split; auto.
  Qed.

  Lemma implAM_upd : forall RNG f s Q ms, evtF bsegs RNG (Q tt (f s)) ms -> implAM RNG (mupd f) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. unfold implAM, mupd. apply implF_ret_ok. eapply evtF_mono;
    [exact H|]; intros; split; auto. Qed.

  Lemma implAM_evt : forall {A} RNG (c : M A) s Q P ms,
    evtF bsegs RNG P ms -> (forall ms', P ms' -> implAM RNG c s Q ms') -> implAM RNG c s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A RNG c s Q P ms H K. unfold implAM in *. eapply implF_evtF;
    eauto. Qed.

  Lemma implAM_from_evt : forall {A} RNG (c : M A) s Q ms,
    evtF bsegs RNG (fun ms' => implAM RNG c s Q ms') ms -> implAM RNG c s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A RNG c s Q ms H. eapply implAM_evt; [exact H|]. intros ms' H';
    exact H'. Qed.

  Lemma implAM_bind_assoc : forall {A B C} RNG (m : M A) (g : A -> M B) (f : B -> M C) s Q ms,
    implAM RNG (mbind m (fun a => mbind (g a) f)) s Q ms -> implAM RNG (mbind (mbind m g) f) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A B C RNG m g f s Q ms H. unfold implAM, mbind, ebind in *.
    apply implF_bind_assoc. eapply implF_bind_cong; [| exact H].
    intros [|[a s']] RNG' ms'; cbn [ITree.bind fst snd]; intros H'; exact H'.
  Qed.

  Lemma implAM_retb : forall {A B} RNG (a : A) (f : A -> M B) (s : St) Q ms,
    implAM RNG (f a) s Q ms -> implAM RNG (mbind (mret a) f) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A B RNG a f s Q ms H. exact H. Qed.


  Lemma implAM_sysk : forall {A B} RNG (n : node) (dec : resp -> option A) (k : A -> M B) (s : St) Q ms,
    match n with NMmap _ _ _ _ | NMunmap _ _ | NBrk _ | NMprotect _ _ _ => False | _ => True end ->
    evtF bsegs RNG (fun ms1 => at_nodeA bsegs n RNG ms1 /\
                            (forall rsp a, dec rsp = Some a -> implAM RNG (k a) s Q (nret ms1 rsp))) ms ->
    implAM RNG (mbind (msys n dec) k) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A B RNG n dec k s Q ms Hn H. unfold implAM, mbind, msys, ebind, enode in *. cbn [ITree.bind ITreeA.implF].
    eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' HF.
    assert (ER : RNG' = RNG).
    { destruct HF as [HF _]. destruct n; try destruct Hn; cbn in HF; exact HF. }
    subst RNG'. destruct (dec rsp) as [a|] eqn:E; cbn [ITree.bind fst snd].
    - exact (Hk rsp a E).
    - apply implF_ret_unr.
  Qed.


  Lemma implAM_post_evt : forall {A} RNG (c : M A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
    implAM RNG c s Q ms -> (forall a s' ms', Q a s' ms' -> evtF bsegs RNG (Q' a s') ms') -> implAM RNG c s Q' ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A RNG c s Q Q' ms H HQ. unfold implAM in *. eapply implF_epost_evtF; [exact H|].
    intros [a s'] RNG' ms' [-> H']; cbn. eapply evtF_mono; [apply HQ; exact H'|]. intros; split; auto.
  Qed.
  Lemma implAM_post_evt' : forall {A} RNG (c : M A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
    implAM RNG c s Q ms -> (forall a s' ms', Q a s' ms' -> evtF bsegs RNG (Q' a s') ms') -> implAM RNG c s Q' ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. eapply implAM_post_evt; eauto. Qed.

  Section So.
    Context (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
    Lemma implAM_rdso : forall {A} RNG (f : stdout_st -> M A) (s : St) Q ms,
      implAM RNG (f (get_so s)) s Q ms -> implAM RNG (mbind (rd_so get_so) f) s Q ms.
    Proof using St get_so. ltac2:(PinC.pin_clear [@St; @get_so]). intros A RNG f s Q ms H. exact H. Qed.
    Lemma implAM_updso : forall {A} RNG (g : stdout_st -> stdout_st) (f : unit -> M A) (s : St) Q ms,
      implAM RNG (f tt) (set_so (g (get_so s)) s) Q ms -> implAM RNG (mbind (upd_so get_so set_so g) f) s Q ms.
    Proof using St get_so set_so. ltac2:(PinC.pin_clear [@St; @get_so; @set_so]). intros A RNG g f s Q ms H. exact H.
      Qed.
  End So.
End ImplAM.

End CANSEC1.
Arguments implAM {St A} RNG c s Q ms.
Arguments postF {St A} RNG Q _ _ _ /.

