(** * MgH.MgProbe — minigzip S2 (       ): gz_uncompress's stack-clash probe loop.
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)

    At 0x1695c the loop [sub sp,sp,t2; sd zero,0(sp); bne sp,t1,0x1695c] (t2 = 4096, t1 = the target) walks the
    stack down a page at a time, storing a zero at each page, until sp reaches t1; it leaves at 0x16968. Every
    store lands in the free stack [lo, hi), so the loop keeps [stk], [mem_inv] and touches nothing outside
    [lo, hi). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** Free stack takes a store. *)
Lemma mg_stk_store_ok : forall m lo hi A, stk usegs m lo hi -> lo <= A -> A + 8 <= hi ->
  store_ok usegs m (wa A) 8 = true.
Proof.
  intros m lo hi A (H1 & H2 & H) HA HB.
  replace A with (lo + (A - lo)) by lia.
  apply (wr_at_store_ok usegs m lo (hi - lo) (A - lo) 8); [| lia | cbn; lia].
  split; [lia|]. split; [lia|]. intros i Hi. destruct (H (lo + i) ltac:(lia)) as [Hw _]. exact Hw.
Qed.

(** From sp = S0 = T + 4096 (n+1), the loop leaves at 0x16968 with sp = T. *)
Lemma mg_probe_loop : forall (n : nat) (P : machine_state -> Prop) (m0 m : mem) (lo hi T S0 : Z)
    (ra gp tp t0 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  S0 = T + 4096 * Z.of_nat (S n) ->
  0 <= lo -> lo <= T -> S0 - 4096 + 8 <= hi -> S0 < 2 ^ 64 ->
  stk usegs m lo hi -> mem_inv usegs m -> munch [(lo, hi)] m0 m -> wmono usegs m0 m ->
  (forall m' : mem, stk usegs m' lo hi -> mem_inv usegs m' -> munch [(lo, hi)] m0 m' -> wmono usegs m0 m' ->
     evt usegs P (MS (mkR ra (wz T) gp tp t0 (wz T) (wz 4096) s0v s1v a0 a1 a2 a3 a4 a5 a6 a7
                          s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x30)%Z)) fc None m' (seg_rom usegs))) ->
  evt usegs P (MS (mkR ra (wz S0) gp tp t0 (wz T) (wz 4096) s0v s1v a0 a1 a2 a3 a4 a5 a6 a7
                       s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x24)%Z)) fc None m (seg_rom usegs)).
Proof.
  induction n as [|n IH]; intros P m0 m lo hi T S0 ra gp tp t0 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v
    s7v s8v s9v s10v s11v t3 t4 t5 t6 F fc ES0 HLO HT HROOM HTOP ST MI MU WM K;
    (step;
     rewrite (unsigned_lit S0) by lia;
     rewrite ?(unsigned_lit 4096) by lia;
     remember (S0 - 4096) as A eqn:EA;
     assert (HA1 : lo <= A) by lia;
     assert (HA2 : A + 8 <= hi) by lia;
     pose proof (mg_stk_store_ok m lo hi A ST HA1 HA2) as SOK;
     step;
     lazymatch goal with |- context [Z_to_le_bytes 8 ?z] =>
       change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)) end;
     store_done;
     step;
     if_cases K2; zify_cond K2; rewrite ?(unsigned_lit A), ?(unsigned_lit T) in K2 by lia).
  (* the last page (n = 0): A = T, the loop leaves; the other arm is impossible *)
  all: first [ (exfalso; lia)
             | (assert (EAT : A = T) by lia; rewrite EAT in *; apply K; assumption)
             | (* another page *) (apply (IH P m0 _ lo hi T A); try assumption; lia) ].
Qed.

(** The loop from its entry: [k] pages (k >= 1) from sp = T + 4096 k. *)
Lemma mg_probe_loop0 : forall (k : nat) (P : machine_state -> Prop) (m : mem) (lo hi T S0 : Z)
    (ra gp tp t0 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  S0 = T + 4096 * Z.of_nat k -> (1 <= k)%nat -> 0 <= lo -> lo <= T -> S0 - 4096 + 8 <= hi -> S0 < 2 ^ 64 ->
  stk usegs m lo hi -> mem_inv usegs m ->
  (forall m' : mem, stk usegs m' lo hi -> mem_inv usegs m' -> munch [(lo, hi)] m m' -> wmono usegs m m' ->
     evt usegs P (MS (mkR ra (wz T) gp tp t0 (wz T) (wz 4096) s0v s1v a0 a1 a2 a3 a4 a5 a6 a7
                          s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x30)%Z)) fc None m' (seg_rom usegs))) ->
  evt usegs P (MS (mkR ra (wz S0) gp tp t0 (wz T) (wz 4096) s0v s1v a0 a1 a2 a3 a4 a5 a6 a7
                       s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz (symaddr (Symbols.Ubsan.s_gz_uncompress + 0x24)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros k. destruct k as [|n]; [intros; lia|].
  intros P m lo hi T S0 ra gp tp t0 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4
    t5 t6 F fc ES0 _ HLO HT HROOM HTOP ST MI K.
  apply (mg_probe_loop n P m m lo hi T S0); try assumption; try lia.
  - apply munch_refl.
  - apply wmono_refl.
Qed.
