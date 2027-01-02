(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtOpenSafe — the model side of                      (        ,           ; A twin of                 ):
    the spec's one open is safe.

        puts the free-descriptor guard of the read-only open on the step ([ZL2.RtPairA.nstep_ok] at [NOpenR p] asks
    Lib/Nodes' [nsafe (NOpenR p) mo]).  This file shows that the driver's one open, [open(argv[1], O_RDONLY)], meets
    that guard where the spec issues it: lps's starting descriptors leave one free ([RtWireModel.fds0_free]) and the
    launch premise [RtWireTop.LC_RT_prop] (proved from the launch clauses by [RtLaunchRA.LC_RT_of_clauses] through
    [RtLaunchRA.ores_safe_plain]) gives the resolution.  [open_safe_at] is the fact at any model with the starting
    descriptors (the proof is RtWireModel.read_all_spec's own [Hns] block); [open_safe_moP] is it at the plain
    partner's starting model [RtPlainP1.moP]. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Nodes
  ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.OpenGuard.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.RelSpecF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtWireModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtWireTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtPlainP1.
Import ListNotations.

(** the read-only open of a name with no slash and not "..", at a model with lps's starting descriptors, whose
    resolution the launch premise makes safe, is [nsafe] *)
Lemma open_safe_at : forall (F : Fs) (C : list byte) (path : list Z) (mo : Model),
  path_okZ path -> m_fds mo = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtWireModel.fds0 ->
    m_fs mo = F -> m_cwd mo = C ->
  (map (Z_to_bv 8) path <> [] -> (length (map (Z_to_bv 8) path) < path_max)%nat ->
     ores_safe (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtWireModel.in_res F C path)) ->
  nsafe (NOpenR (map (Z_to_bv 8) path)) mo.
Proof.
  intros F C path mo Hok Hfd Hfs Hcwd Hres.
  assert (Hsafe : map (Z_to_bv 8) path <> [] -> (length (map (Z_to_bv 8) path) < path_max)%nat ->
                  ores_safe (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.RelSpecF.ores_of 0
                    mo (map (Z_to_bv 8) path))).
  { intros Hne Hl. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.RelSpecF.ores_of.
    rewrite Hfs, Hcwd. exact (Hres Hne Hl). }
  cbn [nsafe].
  destruct (Nat.lt_ge_cases (length (map (Z_to_bv 8) path)) path_max) as [Hl|Hl]; [|left; right; exact Hl].
  destruct path as [|z0 r0]; [left; left; reflexivity|].
  assert (Hne : map (Z_to_bv 8) (z0 :: r0) <> []) by discriminate.
  right. split; [exact Hne|]. split; [exact Hl|].
  split; [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.OpenGuard.no_slash_procfd _
    Hne);
          apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtWireModel.noslash_bytes; exact
            (proj1 Hok)|].
  split; [apply ores_safe_modeled; apply Hsafe; [exact Hne| exact Hl]|].
  unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.File.lowest_fd_none.
  rewrite Hfd, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtWireModel.fds0_free. reflexivity.
Qed.

Section Start.
Context {CE__ : Ceiling}.

(** the spec's one open at the plain partner's starting model: argv[1] when argc = 2 *)
Lemma open_safe_moP : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtWireTop.LC_RT_prop ->
  forall inp t, valid_input inp ->
  Z.of_nat (length (argv_Z (in_argv inp))) = 2 ->
  nsafe (NOpenR (map (Z_to_bv 8) (nth 1 (argv_Z (in_argv inp)) [])))
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtPlainP1.moP inp t).
Proof.
  intros HLC inp t VI E. pose proof VI as (VARGV & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtWireTop.argv_facts (in_argv inp)
    VARGV) as [Ha1 _].
  apply (open_safe_at (in_fs inp) (in_cwd inp)).
  - exact (proj2 (Ha1 E)).
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtPlainP1.moP. rewrite m_fds_with_tid,
    m_fds_init_model. reflexivity.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtPlainP1.moP. rewrite m_fs_with_tid,
    m_fs_init_model. reflexivity.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtPlainP1.moP. reflexivity.
  - exact (HLC inp VI).
Qed.

End Start.
