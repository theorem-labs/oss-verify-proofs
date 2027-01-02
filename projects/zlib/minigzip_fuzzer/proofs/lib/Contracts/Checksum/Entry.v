(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: split the input resource from the stack and call conditions. *)
(* Modified by Theorem Labs, 2026-12: share the call state and frame proof of the checksum event interfaces. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Checksum Require Export Event.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Framework Require Resource.
Local Open Scope Z_scope.
Local Abbreviation wz := (Z_to_bv 64).

Definition loaded := seg_rom.

Definition start {SP} (encode : SP -> word) (segs : list Segment) (pc : Z) (s : @call SP) :=
  let 'Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc := regs s in
  MS (mkR ra (encode (stack s)) gp tp t0 t1 t2 s0 s1
       (wz (initial s)) (wz (ptr s)) (wz (Z.of_nat (length (data s))))
       a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    F (wz pc) fc None (ram s) (seg_rom segs).

Ltac frame_post :=
  intros s v last H;
  destruct s as [[] sp lo m a p d];
  hnf in H;
  repeat match type of H with
  | ex _ => destruct H as [? H]; hnf in H
  end;
  destruct H as [-> [M _]]; intros addr away; exact (M addr (conj away I)).

Ltac shadow_post P :=
  exact (fun (s : @call Z) v =>
    let 'Regs ra gp tp _ _ _ s0 s1 _ _ _ _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ := regs s in
    P ra (stack s) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v (low s) (ram s)).

Ltac ordinary_post P :=
  exact (fun (s : @call word) v =>
    let 'Regs ra gp tp _ _ _ s0 s1 _ _ _ _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ F fc := regs s in
    P ra (stack s) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc v (low s) (ram s)).

Ltac ordinary_layout segs k pc trace stack_ok bytes_ok invariant P :=
  refine ({| height := fun sp : word => bv_unsigned sp;
             bottom := fun lo _ => lo;
             resources := fun m lo sp p d _ =>
               p + Z.of_nat (length d) < 2^63 /\ Z.of_nat (length d) < 2^32 /\
               bytes_ok segs m p d /\ invariant segs m /\ stack_ok segs m lo sp /\
               lo <= sp - k /\ sp < 2^63;
             setup := fun m lo sp p d _ =>
               p + Z.of_nat (length d) < 2^63 /\ Z.of_nat (length d) < 2^32 /\
               invariant segs m /\ stack_ok segs m lo sp /\
               lo <= sp - k /\ sp < 2^63;
             interpret := Resource.direct (seg_rom segs);
             split := _; below := _;
             execute := fun s => trace segs (start (fun w => w) segs pc s);
             post := _ |});
  [ intros m lo sp p d r; rewrite direct_view; intuition assumption
  | intros m lo sp p d r _ _ x H; contradiction
  | ordinary_post P ].
