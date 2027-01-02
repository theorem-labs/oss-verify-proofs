(* SPDX-License-Identifier: MIT *)
                                                  
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface R_prim_defs R_m2s R_setshadow R_poison RT_state RT_rep RT_facts0 RT_icfacts TopA_iodefs X_xdefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import I_rtaGz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** two rows read as one *)
Lemma ro_cells_app' : forall (m : mem) A cs1 cs2, ro_cells bsegs m A cs1 ->
  ro_cells bsegs m (A + Z.of_nat (cells_size cs1)) cs2 -> ro_cells bsegs m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 (W1 & B1) (W2 & B2). unfold ro_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app. split; [split; assumption|]. split; [exact B1|].
  rewrite (cells_bytes_length cs1 W1). exact B2.
Qed.

Lemma stk_sub' : forall (m : mem) lo hi a b, stk bsegs m lo hi -> lo <= a -> a <= b -> b <= hi -> stk bsegs m a b.
Proof.
  intros m lo hi a b S H1 H2 H3.
  destruct (stk_split bsegs m lo a hi S ltac:(lia)) as (_ & S1).
  destruct (stk_split bsegs m a b hi S1 ltac:(lia)) as (S2 & _). exact S2.
Qed.

Local Ltac row := apply (ro_row _); [eassumption| cbv [io_ro]; cbn [In]; repeat (first [left; reflexivity | right])].

(** A/X_exit's AF_XIT at RTA *)
Lemma rta_xit : forall (Σ : rts RTA) (m : mem), ART RTA Σ m -> xit_rt m.
Proof.
  intros Σ m HA.
  destruct (rta_io Σ m HA) as (IRW & IRO).
  pose proof (ART_consts Σ m HA) as C. unfold consts_rep in C.
  destruct C as (_ & MMG & _ & M2S & PSC & _ & _ & ICR).
  destruct MMG as (G0 & G1 & _). destruct M2S as (M0 & M1 & _).
  destruct PSC as (P0 & _ & (S0 & _) & P3 & P4).
  pose proof (ART_shadow Σ m HA) as (_ & _ & STK & _).
  assert (HC8 : rw_cells bsegs m 0xc8a68 [C8 (Z_to_bv 64 0xcf578)])
    by (unfold icells_rep in ICR; repeat match goal with X : _ /\ _ |- _ => destruct X end; assumption).
  assert (HC58 : ro_cells bsegs m 0xca8e8 [C8 (Z_to_bv 64 0xc1f0c)])
    by (unfold icells_rep in ICR; repeat match goal with X : _ /\ _ |- _ => destruct X end; assumption).
  unfold xit_rt. split; [row|]. split; [row|]. split; [row|].
  split; [exists (Z_to_bv 64 0xca770); row|]. split; [row|].
  split; [exact (proj1 G0)|].
  split.
  { change [C8 (Z_to_bv 64 0x1638a8); C8 (Z_to_bv 64 0xcf578); C8 (Z_to_bv 64 0xd1d78); C8 (Z_to_bv 64 0xd2a68);
            C8 (Z_to_bv 64 0xd2a70); C8 (Z_to_bv 64 0xd2a60); C8 (Z_to_bv 64 0xca8e8)]
      with ([C8 (Z_to_bv 64 0x1638a8)] ++ [C8 (Z_to_bv 64 0xcf578)] ++
            [C8 (Z_to_bv 64 0xd1d78); C8 (Z_to_bv 64 0xd2a68); C8 (Z_to_bv 64 0xd2a70); C8 (Z_to_bv 64 0xd2a60)] ++
            [C8 (Z_to_bv 64 0xca8e8)]).
    apply ro_cells_app'; [exact (proj1 P0)|].
    apply ro_cells_app'; [exact (proj1 HC8)|].
    apply ro_cells_app'; [exact (proj1 M0)|].
    exact (proj1 S0). }
  split; [row|]. split; [apply (rw_row _); [eassumption| cbv [io_rw]; cbn [In]; repeat (first [left; reflexivity | right])]|].
  split; [exact (proj1 M1)|]. split; [exact (rta_inited Σ m HA)|]. split; [exact (proj1 P3)|]. split; [exact (proj1 P4)|].
  split; [exact HC58|]. split; [row|].
  assert (STK' : stk bsegs m 0x7fffa000 0x800bce00) by exact STK.
  split; [| split]; (eapply stk_sub'; [exact STK'| lia| lia| lia]).
Qed.

(** [sr_flag] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v (strrchr's flag byte, common_flags()->intercept_strchr): an io_ro row of ART. *)
Lemma rta_sr_flag : forall (Σ : rts RTA) (m : mem), ART RTA Σ m -> ro_cells bsegs m 0x1639a5 [C1 (Z_to_bv 8 1)].
Proof. intros Σ m HA. destruct (rta_io Σ m HA) as (_ & IRO). row. Qed.
