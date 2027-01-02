(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_freeKdef.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                        , FREE of the RT frame: FREE's contract at its own class, for the FREE twin.
   - [free_postL]: RT_iface's free_post at RT := RTA, plus the tail lay Σ' = lay Σ (the twin reads the released chunks off
     ARTM_A at the end, rt_maps = secondary maps ++ l_maps0 (lay), so the initial entries must survive), and (      ,
     the RTB lift) the footprint fsb_run (lay Σ) m m' beside rt_pres: the fake-stack box is kept, and the gone set
     misses it (RT_fsbrun; the form             's rtb_carry_k reads).
   - [free_contractKA]: RT_iface's free_contract at RT := RTA, with FREE's per-entry class (RT_vmkeep.vmkeep_stable)
     for vmkeep_stable and free_postL for free_post.
   - [free_postL_post]: dropping the tail gives free_post back, so the old contract follows (RT_freeFin.rta_free). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmtK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbrun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Open Scope Z_scope.

Definition free_postL (Σ : rtsA) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (fc : bv 32) (p lo : Z) (m : mem) : config -> Prop :=
  fun c => exists (Σ' : rtsA) (v : word),
    ASTA RTA Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms
         /\ rt_after_f RTA Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RTA Σ') (rt_frames RTA Σ) (bv_unsigned sp) m m'
         /\ fsb_run (lay Σ) m m') c
    /\ rt_live RTA Σ' = live_remove p (rt_live RTA Σ) /\ rt_frames RTA Σ' = rt_frames RTA Σ /\ rt_sp0 RTA Σ' = rt_sp0 RTA Σ
    /\ rt_vsh RTA Σ' = rt_vsh RTA Σ
    /\ rt_credit RTA Σ' = rt_credit RTA Σ /\ lay Σ' = lay Σ.

Lemma free_postL_post : forall Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c,
  free_postL Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c ->
  free_post RTA Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c.
Proof.
  intros Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c (Σ' & v & H1 & H2 & H3 & H4 & H5 & H6 & _).
  exists Σ', v. split; [|exact (conj H2 (conj H3 (conj H4 (conj H5 H6))))].
  unfold ASTA in *. eapply AST_conseq; [exact H1| |intros mo H; exact H].
  intros ms (m' & HR & HA & HP & _). exists m'. exact (conj HR (conj HA HP)).
Qed.

Definition free_contractKA : Prop :=
  forall (Σ : rtsA) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (p n lo : Z),
  vmkeep_stable PMc -> mat_stable PMc ->
  In (p, n) (rt_live RTA Σ) -> a0 = Z_to_bv 64 p -> tp = Z_to_bv 64 0x5fd150 ->
  ART RTA Σ m -> mem_inv asegs m -> call_ok RTA Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RTA Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_free m)))
            (free_postL Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m).
