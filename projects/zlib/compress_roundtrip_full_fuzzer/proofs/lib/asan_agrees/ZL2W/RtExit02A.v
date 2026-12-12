(** * ZL2W.RtExit02A (unit-d,           ;           H3; unit-d's fit check of       's tsem_good at       ). NEW.
    The ASan halts row is over ZlibCompressRoundtripFullFuzzerHaltsAsanExits.codes = [0; 2] (render-98kb-rw Proof.v
    l.185-189, l.577-582), so H3's Good(T) needs the plain partner's exit statuses in {0, 2}, a fact about the program,
    not the nodes.  The endgame's plain partner is [rt_whole_g RtPairA.alP cu u2win DR.pstage] (W5D/R1PInstA l.94);
    at alP its main IS the plain main_model (RtPairA.rt_main_g_P, by conversion), so RtExit02I's pieces give:
    - [mok_rt_whole_g]: its one exit node carries status 0 or 2 (P02), for every cu / u2win / fuel / argv;
    - [tsafe_rt_whole_g_P02]: the tsafe form at nstep_rt, which tsem's steps (nstep_ok = nstep_rt /\ ..) reach. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg asan_agrees.ZL2.RtMSpec asan_agrees.ZL2.RtPairSim asan_agrees.ZL2.RtPairA asan_agrees.ZL2.RtPairMem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2W.RtExit02 plain_halts.ZL2W.RtExit02G asan_agrees.ZL2W.RtExit02I.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtExit02M.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module TR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt expanded *)

(** tsem_good_P's side condition at P02 and the row's codes (render-98kb-rw's
    ZlibCompressRoundtripFullFuzzerHaltsAsanExits.codes, word for word) *)
Lemma P02_exits : forall c, P02 (NExit c) -> In (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) [Z_to_bv 64 0; Z_to_bv 64 2].
Proof.
  intros c [-> | ->].
  - rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtExit02M.mask0. left. reflexivity.
  - rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtExit02M.mask2. right. left. reflexivity.
Qed.

Section A.
Context {CE__ : Ceiling}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

(** the endgame's plain partner: its one exit node carries status 0 or 2 *)
Theorem mok_rt_whole_g : forall fuel argv,
  mok P02 (fun _ => True) (rt_whole_g RtPairA.alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage fuel argv).
Proof.
  intros fuel argv. unfold rt_whole_g.
  apply (mok_bind P02 _ _ (fun r => r = 0 \/ r = 2)).
  - apply (mok_monoP NOX P02); [exact NOX_P02|].
    change (rt_main_g RtPairA.alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage fuel argv)
      with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io Prog.raw_malloc Prog.raw_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage Prog.alloc_init
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_g (rt_prog_s cu u2win fuel)) Prog.alloc_count argv).
    apply mok_main.
    + exact mok_raw_malloc.
    + exact mok_raw_free.
    + intros b. unfold Prog.alloc_init. apply (mok_ret NOX). exact I.
    + intros c p. apply mok_run_g. intros d. apply mok_rt_prog_s.
    + unfold Prog.alloc_count. apply (mok_ret NOX). reflexivity.
  - intros code Hc. unfold Driver.exit_model. apply (mok_bindT P02).
    + apply (mok_monoP NOX P02); [exact NOX_P02|].
      cbn [Driver.io_exit Driver.io_S OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io_S]. apply mok_stdout_exit_flush.
    + intros _. apply (mok_sys P02); [exact Hc| intros; exact I].
Qed.

(** the tsafe form, at every state and model *)
Corollary tsafe_rt_whole_g_P02 : forall fuel argv s mo,
  tsafe nstep_rt (fun n _ => P02 n) (rt_whole_g RtPairA.alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage fuel argv s) mo.
Proof. intros fuel argv s mo. exact (tok_tsafe P02 _ _ nstep_rt mo (mok_rt_whole_g fuel argv s)). Qed.
End A.
