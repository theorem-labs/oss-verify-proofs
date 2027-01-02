(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtPlainG1 (unit-d,           ; step 1 of row 1's back half, G1: the refusal cover). NEW.
    [plain_g1]: from the plain entry model (ZL2W/RtPlainPair.moE: lps's initial model of the plain image at
    lim_source after set_tid t, any valid break, any mmap base, a stack top at the tree's ceiling), every complete
    nstep_rt trace of the plain whole program is an nstep_ok one. nstep_rt is the relation the machine follows
    (            / ITreeInv), and it keeps a forced refusal (an anonymous mmap placed above the break blocks a later
    brk grow); nstep_ok (A4's, Tdef's) keeps granted answers only.
    Proof: ZL2W/RtPairADrvNR.rt_pairA_tracesAPR with the plain allocator on both sides: the first side angelic at
    nstep_ok (RtPlainAngR.plain_laws_ang, HPa), the second demonic at nstep_rt (RtPlainLawsRt.plain_laws_rt, HRt),
    both from moE (RtPlainPair.heaps_entry, RtPlainLawsRt.HRt_entry). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim
  UbsanAgrees.ZL2.RtPairA Ubsan.ZL2.RtPairAN.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2.RtPairPlain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2.RtPairADrvN.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainAngR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainPair.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainLawsRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPairADrvNR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
Import ListNotations.
Local Open Scope Z_scope.


Local Notation psegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImage.rt_psegs.

(** PhiPl restricts nothing at nstep_rt either *)
Lemma tglob_rt_PhiPl : forall {R} (t : itree node R) mo, tglob nstep_rt
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo; cbn [tglob].
  - exact I.
  - split; [exact I|]. intros rsp mo' evs _. apply IH.
  - intros bs. apply IH.
Qed.

Theorem plain_g1 : forall (CE : Ceiling) (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool)
    (fuel : nat) v (inp : ProcInput) (t b mb sp : word) (full : list event),
  0 < bv_unsigned t < PID_MAX_ENVELOPE -> valid_brk psegs b -> bv_unsigned sp - stack_max_size = @alloc_ceiling CE ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  ttrace nstep_rt nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.wholeP CE cu
    u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.sP0)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.moEv v b mb sp inp t) full ->
  ttrace nstep_ok nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.wholeP CE cu
    u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.sP0)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.moEv v b mb sp inp t) full.
Proof.
  intros CE cu u2win fuel v inp t b mb sp full Ht Hb Hsp Hmb Hcr Hvi H.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.heaps_entry CE v inp t b mb
    sp Ht Hb Hsp Hmb Hcr Hvi) as (_ & HPa0).
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPairADrvNR.rt_pairA_tracesAPR
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.PhiPl
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.HPa CE)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainLawsRt.HRt CE) (@alP CE) (@alP CE)
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.plain_laws_ang CE)
             (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainLawsRt.plain_laws_rt CE) cu
             u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.pstage
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.pstage fuel
           (Prog.argv_Z (in_argv inp))
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.sP0
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.sP0
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.moEv v b mb sp inp t)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainPair.moEv v b mb sp inp t)
           HPa0 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainLawsRt.HRt_entry CE v inp t
             b mb sp Ht Hb Hsp Hmb Hcr Hvi) (conj eq_refl
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairADrvN.obs_eq_refl _))
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.tglob_PhiPl _ _)
             (tglob_rt_PhiPl _ _) full H).
Qed.
