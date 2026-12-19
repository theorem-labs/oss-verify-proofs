(** * MgT.TdTop —         (minigzip S3's TD facts, 2026-11-03): what S3's top needs besides the callee facts.

    - [GR_start]: the hidden relation holds at the program's start with no block owned: lps's starting fd table
      ([GzM.MDriver.md_fds0], the three channels) and any valid file system (lps's [valid_fs] sorts it), given
      submission 5's allocator ownership [own_g []] (the driver's, GzM.MDriver);
    - [strerror_bound]: S3's SE at [gm_strerrorW] (at most 46 bytes). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW.
Import ListNotations.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.

(**        m24 (#2049): the image predicate is [Fs.wf_fs] (the old [Fs.valid_fs] is deleted; its first conjunct,
    the sorted tree, is the one read here). *)
Lemma GR_start : forall (s : GSt) mo, own_g [] s mo -> gs_fds s = md_fds0 -> Fs.wf_fs (gs_fs s) -> GR [] s mo.
Proof.
  intros s mo Ho Ef [Hs _]. split; [exact Ho|]. unfold gwf, chan012. rewrite Ef. split; [|split; [exact Hs|]].
  - unfold md_fds0. cbn [map fst].
    assert (D : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 -> a <> b -> Z_to_bv 64 a <> Z_to_bv 64 b).
    { intros a b Ha Hb Hab E. apply (f_equal (@bv_unsigned 64)) in E. rewrite !unsigned_lit in E by lia. lia. }
    constructor; [|constructor; [|constructor; [|constructor]]].
    + intros [E|[E|[]]]; [exact (D 1 0 ltac:(lia) ltac:(lia) ltac:(lia) E)| exact (D 2 0 ltac:(lia) ltac:(lia) ltac:(lia) E)].
    + intros [E|[]]. exact (D 2 1 ltac:(lia) ltac:(lia) ltac:(lia) E).
    + intros [].
  - vm_compute. repeat split; discriminate.
Qed.

End WithCeiling.

Lemma strerror_bound : forall e, zlen (gm_strerrorW e) < 2 ^ 62.
Proof. intros e. pose proof (gm_strerrorW_len e). lia. Qed.
