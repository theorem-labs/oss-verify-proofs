(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/B/D_trwalk.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 75 of its 125 lines of code are new or changed and 157 lines of the source are left out. *)
(** * GzBDrv.D_trwalkG — target_run's return walk after a harness call that returns any value

    A/D_trwalk's [tr_fuzz_ret_walk] and [tr_emit_ret_walk] with the harness's result a general word [w] in place of
    0: the driver stores it as printf's argument ("%d\n") and releases the frame over that cell. gzio's harness
    returns 0 or -1 (compress's always 0). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_trpro D_trwalk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Lemma tr_fuzz_ret_walk_w : forall (sp : Z) (gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (v : byte) (w : word) F (fc : fcsr0) (m : word -> option byte) (lo : Z),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  rw_cells bsegs m IN_CB [C1 v] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte) junk,
                 ms' = entry_st (Z_to_bv 64 RET_VPRINTF) (Z_to_bv 64 (sp - 80)) gp tp t0 t1 t2 s0 s1
                          (Z_to_bv 64 FMT_emit) (Z_to_bv 64 (sp - 80 + 24)) a2 a3 a4 a5 a6 a7 s2 w (Z_to_bv 64 TR_LATCH) s5
                          (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_vprintf m'
       /\ munch [(sp - 80, sp); (IN_CB, IN_CB + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
       /\ rw_cells bsegs m' (sp - 80) [C8 (Z_to_bv 64 (sp - 80 + 24)); C8 (Z_to_bv 64 RET_EMIT); CB 8 junk]
       /\ rw_cells bsegs m' (sp - 80 + 24) [C8 w]
       /\ rw_cells bsegs m' (sp - 80 + 32) [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]
       /\ stk bsegs m' lo (sp - 80) /\ rw_cells bsegs m' IN_CB [C1 (Z_to_bv 8 0)])
    (MS (mkR (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 w
             a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 TR_LATCH) s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 RET_FUZZ) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros ST SL LO U16 UT INCB MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  unfold TR_LATCH in *. unfold IN_CB in INCB.
  pose proof (munch_refl [(sp - 80, sp); (IN_CB, IN_CB + 1)] m) as MU. unfold IN_CB in MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
  step. step.
  change (le1 (Z_to_bv 64 0)) with (le1 (zxb (Z_to_bv 8 0))). mem_after_store.
  step. step.

  carve_frame 80%nat ST.
  step. step.
  change (Z_to_le_bytes 8 RET_EMIT) with (le8 (Z_to_bv 64 RET_EMIT)). mem_after_store.
  do 3 step.
  (* the result's store: [step] takes it at once, its bytes being [le8 w] *)
  step.
  do 3 step.
  step. step.
  do 4 step.
  apply evt_done. do 2 eexists. split.
  { unfold entry_st, FMT_emit. replace (sp - 80 + 24) with (sp + -56) by lia. reflexivity. }
  replace (sp - 80) with (sp + -80) by lia.
  unfold IN_CB. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  idtac.
  lazymatch goal with FR : rw_cells bsegs _ (sp + -80) ?cs |- _ =>
    lazymatch cs with [?c0; ?c1; ?c2; ?c3; ?c4; ?c5; ?c6; ?c7; ?c8; ?c9] =>
      change cs with ([c0; c1; c2] ++ [c3] ++ [c4; c5; c6; c7; c8; c9]) in FR end end.
  lazymatch goal with FR : rw_cells bsegs _ (sp + -80) (_ ++ _ ++ _) |- _ =>
    apply rw_cells_app' in FR; destruct FR as [FR1 FR2]; apply rw_cells_app' in FR2; destruct FR2 as [FR2 FR3];
    cbn [cells_size csize Nat.add] in FR2, FR3;
    replace (sp + -80 + Z.of_nat 24 + Z.of_nat 8) with (sp + -80 + 32) in FR3 by lia;
    replace (sp + -80 + Z.of_nat 24) with (sp + -80 + 24) in FR2 by lia;
    split; [eapply rw_cells_addr; [| reflexivity]; replace (sp + -80 + 24) with (sp + -56) by lia; exact FR1|];
    split; [eapply rw_cells_addr; [exact FR2| lia]|]; split; [eapply rw_cells_addr; [exact FR3| lia]|] end.
  split; assumption.
Qed.

Lemma tr_emit_ret_walk_w : forall (sp k : Z) (gp tp t0 t1 t2 s0 s1 v a1 a2' a3' a4' a5' a6' a7' s2 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (a2 a3 a4 a5 a6 a7 : word) (rc : Z) F (fc : fcsr0) (m : word -> option byte) (lo : Z) junk,
  stk bsegs m lo (sp - 80) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 -> 1 <= k <= 4 ->
  rc = 0 \/ rc = -1 ->
  rw_cells bsegs m (sp - 80) [C8 (Z_to_bv 64 (sp - 80 + 24)); C8 (Z_to_bv 64 RET_EMIT); CB 8 junk] ->
  rw_cells bsegs m (sp - 80 + 24) [C8 (Z_to_bv 64 rc)] ->
  rw_cells bsegs m (sp - 80 + 32) [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => (exists s3' : word,
                  (1 < k /\ ms' = MS (mkR (Z_to_bv 64 RET_EMIT) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 v a1 a2' a3' a4' a5' a6' a7'
                                           s2 s3' (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (k - 1)) (Z_to_bv 64 0) (Z_to_bv 64 W_M2)
                                           s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom bsegs))
                   \/ (k = 1 /\ ms' = entry_st (Z_to_bv 64 RET_FREE) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1
                          s2 a1 a2' a3' a4' a5' a6' a7' s2 s3' (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 W_M2)
                          s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m))
                 /\ stk bsegs m lo sp)
    (MS (mkR (Z_to_bv 64 RET_VPRINTF) (Z_to_bv 64 (sp - 80)) gp tp t0 t1 t2 s0 s1 v
             a1 a2' a3' a4' a5' a6' a7' s2 (Z_to_bv 64 rc) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 RET_VPRINTF) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST SL LO U16 UT Hk Hrc FR1 FR2 FR3 MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  unfold TR_LATCH in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp - 80)) = sp - 80) by (apply unsigned_lit; lia).
  assert (FR : rw_cells bsegs m (sp - 80) ([C8 (Z_to_bv 64 (sp - 80 + 24)); C8 (Z_to_bv 64 0x864dc); CB 8 junk]
                                            ++ [C8 (Z_to_bv 64 rc)]
                                            ++ [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7])).
  { apply rw_cells_app'. split; [exact FR1|]. apply rw_cells_app'.
    pose proof (rw_cells_bound bsegs m _ _ FR1) as B1. cbn [cells_size csize Nat.add] in B1.
    split; [eapply rw_cells_addr; [exact FR2| cbn; lia]| eapply rw_cells_addr; [exact FR3| cbn; lia]]. }
  clear FR1 FR2 FR3. cbn [app] in FR.
  pose proof (stk_release bsegs m lo (sp - 80) _ ST FR ltac:(lia)) as ST'. cbn [cells_size csize Nat.add] in ST'.
  replace (sp - 80 + Z.of_nat 80) with sp in ST' by lia.

  assert (EK : bv_swrap 32 (bv_unsigned (Z_to_bv 64 k) + -1) = k - 1).
  { rewrite unsigned_lit by lia. apply bv_swrap_small. change (bv_half_modulus 32) with (2^31). lia. }
  assert (EK1 : bv_unsigned (Z_to_bv 64 (k - 1)) = k - 1) by (apply unsigned_lit; lia).
  (* the adapter's check: rc - 1, unsigned, at least -2 (both results pass) *)
  destruct Hrc as [-> | ->].
  - assert (E19 : bv_swrap 32 (bv_unsigned (Z_to_bv 64 0) + -1) = -1).
    { rewrite unsigned_lit by lia. apply bv_swrap_small. change (bv_half_modulus 32) with (2^31). lia. }
    step. step. step. step. try rewrite E19. step. if_true.
    step. rewrite EK. replace (sp - 80 + 80) with sp by lia.
    destruct (Z.eq_dec k 1) as [K1|K1].
    + step. if_false. do 2 step.
      apply evt_done. split; [| exact ST']. eexists. right. split; [exact K1|].
      unfold entry_st. replace (k - 1) with 0 by lia. reflexivity.
    + step. if_true.
      apply evt_done. split; [| exact ST']. eexists. left. split; [lia|]. reflexivity.
  - assert (E19 : bv_swrap 32 (bv_unsigned (Z_to_bv 64 (-1)) + -1) = -2) by (vm_compute; reflexivity).
    step. step. step. step. try rewrite E19. step. if_true.
    step. rewrite EK. replace (sp - 80 + 80) with sp by lia.
    destruct (Z.eq_dec k 1) as [K1|K1].
    + step. if_false. do 2 step.
      apply evt_done. split; [| exact ST']. eexists. right. split; [exact K1|].
      unfold entry_st. replace (k - 1) with 0 by lia. reflexivity.
    + step. if_true.
      apply evt_done. split; [| exact ST']. eexists. left. split; [lia|]. reflexivity.
Qed.
