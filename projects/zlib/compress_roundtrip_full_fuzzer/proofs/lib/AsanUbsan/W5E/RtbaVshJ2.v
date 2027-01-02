(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/RtbaVshJ2.v from W5D/RtbaVshJ.v, stage md5                                  *)
(** * W5E.RtbaVshJ — AsmTopRtJ's HTOP slot [ART_vsh_resetJ] at RT := RTBA (      ,           ).  NEW.
    After each harness return the driver resets the virtual shadow (DrvTRunA4, L3 at J).  At RTBA the reset state is
    W5AB/RT_vshB's [vsh0] on the A component, with the class-5 component unchanged:
    - ART: RT_vshB.ART_A_vsh0, then the rest of ART_B as it was, then the layout link, which vsh0 keeps (it copies
      l_SB / l_PAB);
    - vsh = [], and live / frames / sp0 / allow / ARTM by conversion: vsh0 changes only l_vsh, and none of them
      reads it (rtA_allow reads aw / l_al0 / allow_main, which reads l_ACEIL; ARTM_A reads the maps, eager, sys).
    - r2 (                 , kfix-f1-r2, F3): and the credit, by conversion too (the driver's loop carries
      `k * FUZZ_COST <= rt_credit` across the reset).
    Closed given RT_vshB / RT_B / RtbArA (no Section hypothesis beyond the AsanRes instance). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_vshB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
Import ListNotations.
Open Scope Z_scope.
Local Notation asegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).

(** r3 (RtbArA r4): resetting the vsh of a layout whose vsh is already [] changes nothing *)
Lemma vsh0_lay_id : forall L, l_vsh L = [] -> vsh0_lay L = L.
Proof. intros [] H. cbn in H. subst. reflexivity. Qed.

Section VshJ.
(* r2 (RtbArA r3): RTBA is at a ceiling; r3 (RtbArA r4): and at the run's layout LAY *)
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).

Theorem ART_vsh_resetJ_RTBA : forall (B : rts RTBA) (m : mem), ART RTBA B m ->
  (forall a, rt_ceil RTBA B <= a -> a + 8 <= USTACK_TOP -> a mod 8 = 0 ->
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2W.RtKitA.zshR asegs m a 1) ->
  exists B', ART RTBA B' m /\ rt_vsh RTBA B' = [] /\ rt_live RTBA B' = rt_live RTBA B
             /\ rt_frames RTBA B' = rt_frames RTBA B /\ rt_sp0 RTBA B' = rt_sp0 RTBA B
             /\ rt_allow RTBA B' = rt_allow RTBA B /\ (forall mo, ARTM RTBA B mo -> ARTM RTBA B' mo)
             (* r2 (kfix-f1-r2, F3: the driver's loop carries the credit across the reset) *)
             /\ rt_credit RTBA B' = rt_credit RTBA B.
Proof.
  intros [S g] m ((HA & HR) & HL) HZ. exists (vsh0 S, g).
  assert (HA' : ART_A (vsh0 S) m).
  { apply (ART_A_vsh0 S m HA). intros a H1 H2 H3. exact (HZ a H1 H2 H3). }
  (* r3 (RtbArA r4): the reset layout IS LAY, because LAY's vsh is already [] *)
  destruct HL as ((E & H1 & H2 & H3 & H4) & HD).
  assert (EL : lay (vsh0 S) = LAY).
  { change (lay (vsh0 S)) with (vsh0_lay (lay S)). rewrite E. exact (vsh0_lay_id LAY H4). }
  split; [split; [exact (conj HA' HR)| exact (conj (conj EL (conj H1 (conj H2 (conj H3 H4)))) HD)]|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [intros mo H; exact H| reflexivity].
Qed.
End VshJ.
