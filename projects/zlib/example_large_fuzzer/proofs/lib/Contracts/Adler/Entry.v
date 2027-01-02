(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: split the input resource from the stack and call conditions. *)
(* Modified by Theorem Labs, 2026-12: share the call state and frame proof of the Adler-32 event interfaces. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Adler Require Import Event.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Framework Require Resource.
Local Open Scope Z_scope.
Local Abbreviation wz := (Z_to_bv 64).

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

Ltac shadow_layout segs k pc trace stack_ok bytes_ok allowed constants invariant P :=
  refine ({| height := fun z : Z => z;
             bottom := fun _ sp => sp - k;
             resources := fun m lo sp p d _ =>
               stack_ok segs m lo sp /\ 0x7fff7f800000 <= lo /\ sp < 2^63 /\
               p + Z.of_nat (length d) < 2^47 /\ Z.of_nat (length d) < 2^32 /\
               bytes_ok segs m p d /\ allowed segs m p (Z.of_nat (length d)) /\
               constants m /\ invariant segs m;
             setup := fun m lo sp p d _ =>
               stack_ok segs m lo sp /\ 0x7fff7f800000 <= lo /\ sp < 2^63 /\
               p + Z.of_nat (length d) < 2^47 /\ Z.of_nat (length d) < 2^32 /\
               constants m /\ invariant segs m;
             interpret := shadow (seg_rom segs) 0x7fff8000;
             split := _; below := _;
             execute := fun s => trace segs (start wz segs pc s);
             post := _ |});
  [ intros m lo sp p d r; rewrite shadow_view; intuition assumption
  | intros m lo sp p d r Pos H;
    apply shadow_below; [split; reflexivity || lia | exact Pos | | ];
    intuition assumption
  | shadow_post P ].

Ltac lift_shadow proof :=
  apply lift; [frame_post|];
  intros [[ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc] sp lo m a p d]
    (A & B & K & D & St & Low & High & End & Len & Bytes & Acc & C & Inv);
  exact (proof sp lo a p d ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m St K Low High A B End Len D Bytes Acc C Inv).

Ltac lower_shadow L verified :=
  intros sp lo a p d ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m St K Low High A B End Len D Bytes Acc C Inv;
  let args := constr:(@Build_call Z
    (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    sp lo m a p d) in
  exact (lower L verified args (conj A (conj B (conj K (conj D
    (conj St (conj Low (conj High (conj End (conj Len (conj Bytes (conj Acc (conj C Inv))))))))))))).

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

Ltac lift_ordinary proof :=
  apply lift; [frame_post|];
  intros [[ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc] sp lo m a p d]
    (A & B & _ & D & End & Len & Bytes & Inv & St & Low & High);
  exact (proof ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m a p lo d A B End Len Bytes Inv St Low High D).

Ltac lower_ordinary L verified :=
  intros ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m a p lo d A B End Len Bytes Inv St Low High D;
  let args := constr:(@Build_call word
    (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    sp lo m a p d) in
  exact (lower L verified args (conj A (conj B (conj (Z.le_refl lo) (conj D
    (conj End (conj Len (conj Bytes (conj Inv (conj St (conj Low High))))))))))).
