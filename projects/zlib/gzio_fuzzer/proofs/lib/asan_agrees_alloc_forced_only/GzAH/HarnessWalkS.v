(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessWalkS — the machine stretches of the HWALK cases on gzio_fuzzer's PATCHED ASan harness
    (cases 0 5 6 7 12 13 14 15 18 20)

    Plain evt lemmas, no runtime state: each case's code from its target (jtP) to its gz callee's entry, and from
    the callee's return to the loop's join (or, for an operation that ends the call, its exit).  The cases
    themselves (the call by its A contract, the world at the join) build on these with the shared after-call kit.
    - The eight one-call cases (5 gztell, 6 gzgetc, 12 gzoffset, 13 gzrewind, 14 gzeof, 15 gzdirect, 18 gzclearerr,
      20 gzgetc_) are `mv a0,s10; jal F; j 0x86e38` ([pre_cs] / [tail_cs]; harness patch 05: the handle in s10).
    - Cases 0 (gzputc) and 7 (gzungetc) read the input's next byte (its inline shadow check first, the slow path
      for a partial granule) or take 99 with none left, call, and test the result: `bltz a0` to 0x87200
      (`li s9,-1`, the exit) or the join ([putc_pre_e] / [putc_pre_0] / [putc_tail] and the ungetc ones). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessProP HarnessDefsP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** The harness's frame cells at sp1 (hcellsP's first run; since harness patch 05 the handle is in s10). *)
Definition hframe (m : mem) (sp1 f : Z) (j0 j1 j2 : list byte) : Prop :=
  rw_cells asegs m sp1
    [CB 32 j0; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f); C8 (wz f); C8 (wz 2147450880);
     CB 8 j2; CB 32 j1; C8 (wz f)].

(** ** The eight one-call cases: `mv a0,s10; jal F` and, after the return, `j 0x86e38` *)

(** The callee's entry after `mv a0,s10; jal F` at [pcC]: a0 the handle (s10), ra the next instruction. *)
Definition pre_post (pcC pcF : Z) (sp1 usp : Z) (hd : word)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) :=
  eq (entry_st (wz (pcC + 8)) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd a1 a2 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc pcF m).

Definition case_st (pc : Z) (sp1 usp : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pc) fc None m (seg_rom asegs).

Section Simple.
Variables (sp1 f usp lo : Z) (hd : word) (j0 j1 j2 : list byte)
  (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
  (fc : bv 32) (m : mem).
Hypothesis HF : hframe m sp1 f j0 j1 j2.
Hypothesis LO : lo <= sp1 - 96.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp1 + 136 <= USTACK_TOP.

Local Ltac pre := unfold hframe in HF; unfold case_st, pre_post, entry_st; unfold USTACK_TOP in SPH;
  zstep; zstep; apply evt_done; reflexivity.

Lemma pre_5 : evt asegs (pre_post 0x86984 0x88c0c sp1 usp hd gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                           hd s11 t3 t4 t5 t6 F fc m)
  (case_st 0x86984 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 hd s11 t3 t4 t5 t6 F fc m).
Proof. pre. Qed.

Lemma pre_6 : evt asegs (pre_post 0x869ac 0xa32d0 sp1 usp hd gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                           hd s11 t3 t4 t5 t6 F fc m)
  (case_st 0x869ac sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 hd s11 t3 t4 t5 t6 F fc m).
Proof. pre. Qed.

Lemma pre_12 : evt asegs (pre_post 0x86834 0x88cf4 sp1 usp hd gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            hd s11 t3 t4 t5 t6 F fc m)
  (case_st 0x86834 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 hd s11 t3 t4 t5 t6 F fc m).
Proof. pre. Qed.

Lemma pre_13 : evt asegs (pre_post 0x869a0 0x88168 sp1 usp hd gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            hd s11 t3 t4 t5 t6 F fc m)
  (case_st 0x869a0 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 hd s11 t3 t4 t5 t6 F fc m).
Proof. pre. Qed.

Lemma pre_14 : evt asegs (pre_post 0x866c0 0x88e20 sp1 usp hd gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            hd s11 t3 t4 t5 t6 F fc m)
  (case_st 0x866c0 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 hd s11 t3 t4 t5 t6 F fc m).
Proof. pre. Qed.

Lemma pre_15 : evt asegs (pre_post 0x868d4 0xa5480 sp1 usp hd gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            hd s11 t3 t4 t5 t6 F fc m)
  (case_st 0x868d4 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 hd s11 t3 t4 t5 t6 F fc m).
Proof. pre. Qed.

Lemma pre_18 : evt asegs (pre_post 0x869b8 0x88ff0 sp1 usp hd gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            hd s11 t3 t4 t5 t6 F fc m)
  (case_st 0x869b8 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 hd s11 t3 t4 t5 t6 F fc m).
Proof. pre. Qed.

Lemma pre_20 : evt asegs (pre_post 0x86978 0xa3648 sp1 usp hd gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            hd s11 t3 t4 t5 t6 F fc m)
  (case_st 0x86978 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 hd s11 t3 t4 t5 t6 F fc m).
Proof. pre. Qed.

End Simple.

(** After the return at [pcC + 8]: `j 0x86e04`, nothing else changes. *)
Section Tail.
Variables (sp1 usp : Z)
  (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
  (fc : bv 32) (m : mem).

Local Ltac tail := unfold case_st, loopP_join; zstep; apply evt_done; reflexivity.

Definition join_st := case_st loopP_join sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6 F fc m.

Lemma tail_5 : evt asegs (eq join_st)
  (case_st 0x8698c sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof. unfold join_st. tail. Qed.
Lemma tail_6 : evt asegs (eq join_st)
  (case_st 0x869b4 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof. unfold join_st. tail. Qed.
Lemma tail_12 : evt asegs (eq join_st)
  (case_st 0x8683c sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof. unfold join_st. tail. Qed.
Lemma tail_13 : evt asegs (eq join_st)
  (case_st 0x869a8 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof. unfold join_st. tail. Qed.
Lemma tail_14 : evt asegs (eq join_st)
  (case_st 0x866c8 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof. unfold join_st. tail. Qed.
Lemma tail_15 : evt asegs (eq join_st)
  (case_st 0x868dc sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof. unfold join_st. tail. Qed.
Lemma tail_18 : evt asegs (eq join_st)
  (case_st 0x869c0 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof. unfold join_st. tail. Qed.
Lemma tail_20 : evt asegs (eq join_st)
  (case_st 0x86980 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof. unfold join_st. tail. Qed.

(** gzputc's and gzungetc's return: `bltz a0` to 0x87200 (`li s9,-1`, then the exit), else `j 0x86e04`. *)
Definition stop_or_join (r : Z) (ms : machine_state) : Prop :=
  if r <? 0
  then ms = case_st loopP_exit sp1 usp ra gp tp t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz (-1)) s10
              s11 t3 t4 t5 t6 F fc m
  else ms = case_st loopP_join sp1 usp ra gp tp t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
              t5 t6 F fc m.

Local Ltac bltz_tail :=
  intros r Hr; unfold stop_or_join, case_st, loopP_exit, loopP_join;
  zstep;
  let K := fresh "K" in
  if_cases K; zify_cond K; rewrite ?signed_wz in K by lia;
  first [ rewrite (proj2 (Z.ltb_lt r 0)) by lia; zstep; apply evt_done; reflexivity
        | rewrite (proj2 (Z.ltb_ge r 0)) by lia; zstep; apply evt_done; reflexivity ].

Lemma putc_tail : forall r, - 2 ^ 63 <= r < 2 ^ 63 ->
  evt asegs (stop_or_join r)
    (case_st 0x86b54 sp1 usp ra gp tp t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc m).
Proof. bltz_tail. Qed.

Lemma ungetc_tail : forall r, - 2 ^ 63 <= r < 2 ^ 63 ->
  evt asegs (stop_or_join r)
    (case_st 0x86b40 sp1 usp ra gp tp t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc m).
Proof. bltz_tail. Qed.

End Tail.

(** ** Cases 0 (gzputc) and 7 (gzungetc): the input's next byte, or 99 with none left *)

(** The case's registers at its target (case_stmtA's), with the input [d'] left after the operation byte. *)
Definition byte_case_st (pc : Z) (sp1 usp f dp k : Z) (b : Z) (d' : list Z) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem) :=
  case_st pc sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    (wz (zlen d')) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: d'))) (wz JT_P) (wz (dp + 1)) (wz dp) s9v
    hd (wz 2147450880) t3 t4 t5 t6 F fc m.

(** The callee's entry after the byte: [x0] / [x1] are a0 / a1 as the case sets them, [rest] the input still to
    decode at [dp + n]. *)
Definition byte_call_st (pcR pcF : Z) (sp1 usp f dp k n : Z) (b : Z) (bs rest : list Z) (x0 x1 hd : word)
    (gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem) :=
  entry_st (wz pcR) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) x0 x1 a2 a3 a4 a5 a6 a7
    (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: bs))) (wz JT_P) (wz (dp + n)) (wz dp) s9v
    hd (wz 2147450880) t3 t4 t5 t6 F fc pcF m.

Section Byte.
Variables (lo usp sp1 f dp b k : Z) (hd : word) (j0 j1 j2 : list byte)
  (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Hypothesis HF : hframe m sp1 f j0 j1 j2.
Hypothesis LO : lo <= sp1 - 96.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp1 + 136 <= USTACK_TOP.

(** No byte left: `beqz s3` to the 99. *)
Local Ltac pre0 := unfold hframe in HF; unfold byte_case_st, byte_call_st, case_st, entry_st; unfold USTACK_TOP in SPH;
  change (zlen (@nil Z)) with 0; zstep; if_true; zstep; zstep; zstep; apply evt_done; reflexivity.

Lemma putc_pre_0 :
  evt asegs (eq (byte_call_st 0x86b54 0x897a0 sp1 usp f dp k 1 b [] [] hd (wz 99) hd gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s9v
                   t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86674 sp1 usp f dp k b [] hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof. pre0. Qed.

Lemma ungetc_pre_0 :
  evt asegs (eq (byte_call_st 0x86b40 0xa39c0 sp1 usp f dp k 1 b [] [] (wz 99) hd hd gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s9v
                   t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86908 sp1 usp f dp k b [] hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof. pre0. Qed.

(** A byte [e] at [dp + 1]: its inline shadow check (shadow 0, or a partial granule whose count is above the byte's
    offset, which the slow path accepts), the byte, then the call. *)
Variables (e : Z) (d2 : list Z) (bsh : byte).
Hypothesis RE : 0 <= e < 256.
Hypothesis DP : 0 < dp.
Hypothesis DLO : dp + zlen (b :: e :: d2) <= lo.
Hypothesis BY : bytes_at asegs m (dp + 1) [Z_to_bv 8 e].
Hypothesis SHB0 : bytes_at asegs m (shad (dp + 1)) [bsh].
Hypothesis SHOK : sh_ok bsh (dp + 1).

Local Ltac pre_e :=
  unfold hframe in HF; unfold byte_case_st, byte_call_st, case_st, entry_st; unfold USTACK_TOP in SPH;
  assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia);
  assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia);
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia);
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity);
  unfold shad, SHB in SHB0;
  assert (SR : ro_cells asegs m ((dp + 1) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]);
  assert (DR : ro_cells asegs m (dp + 1) [C1 (Z_to_bv 8 e)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]);
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia);
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia);
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8;
  rewrite ZL1;
  zstep;
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K];
  zstep; rewrite E3; zstep; zstep; rewrite (sxb_small bsh) by lia; zstep;
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].

Lemma putc_pre_e :
  evt asegs (eq (byte_call_st 0x86b54 0x897a0 sp1 usp f dp k 2 b (e :: d2) d2 hd (wz e) hd gp tp t0 t1 t2 a2 a3 a4 a5 a6
                   a7 s9v t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86674 sp1 usp f dp k b (e :: d2) hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof.
  pre_e.
  all: zstep; zstep; zstep; zstep; zstep; zstep; rewrite ?EB.
  all: replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
  all: apply evt_done; reflexivity.
Qed.

Lemma ungetc_pre_e :
  evt asegs (eq (byte_call_st 0x86b40 0xa39c0 sp1 usp f dp k 2 b (e :: d2) d2 (wz e) hd hd gp tp t0 t1 t2 a2 a3 a4 a5 a6
                   a7 s9v t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86908 sp1 usp f dp k b (e :: d2) hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof.
  pre_e.
  all: zstep; zstep; zstep; zstep; zstep; zstep; rewrite ?EB.
  all: replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
  all: apply evt_done; reflexivity.
Qed.

End Byte.

(** ** Case 17 (gzerror): errnum's shadow made addressable around the call *)

(** The fake frame's shadow with errnum's granule (byte 8, shad (f + 64)) at 4: its 4 bytes addressable. *)
Definition hw_sh4 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13));
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

Section C17.
Variables (lo usp sp1 f : Z) (hd : word) (j0 j1 j2 : list byte)
  (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
  (fc : bv 32).
Hypothesis LO : lo <= sp1 - 96.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp1 + 136 <= USTACK_TOP.
Hypothesis F0 : 0 < f.
Hypothesis F47 : f + 128 < 2 ^ 47.

(** `li a0,4; sb a0,8(s3); mv a0,s10; ld a1,32(s1); jal gzerror` (g14a: the fake frame's shadow is in s3): errnum's
    shadow byte 4, a0 the handle, a1 errnum's address f + 64. *)
Lemma c17_pre : forall m : mem,
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (f ≫ 3 + 2147450880) hw_sh -> mem_inv asegs m ->
  evt asegs (fun ms => exists m1 : mem,
      ms = entry_st (wz 0x8696c) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz (f + 64)) a2 a3 a4 a5 a6 a7
             s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 hd s11 t3 t4 t5 t6 F fc 0x88eb4 m1
      /\ munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450889)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ rw_cells asegs m1 (f ≫ 3 + 2147450880) hw_sh4 /\ hframe m1 sp1 f j0 j1 j2)
    (case_st 0x86958 sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9
       hd s11 t3 t4 t5 t6 F fc m).
Proof.
  intros m HF HS MI. unfold hframe in HF |- *. unfold case_st, entry_st, hw_sh, hw_sh4 in *.
  unfold USTACK_TOP in SPH.
  pose proof (munch_refl [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450889)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  zstep. ls. zstep. lstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HS| exact HF].
Qed.

(** After gzerror's return: `li a0,-8; sb a0,8(s3); j join` (g14a: straight to the join, s2 still the input left),
    errnum's shadow poisoned again. *)
Lemma c17_post : forall m1 : mem,
  rw_cells asegs m1 (f ≫ 3 + 2147450880) hw_sh4 -> mem_inv asegs m1 ->
  evt asegs (fun ms => exists m2 : mem,
      ms = case_st loopP_join sp1 usp ra gp tp t0 t1 t2 (wz (-8)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (f ≫ 3 + 2147450880))
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2
      /\ munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450889)] m1 m2 /\ wmono asegs m1 m2 /\ mem_inv asegs m2
      /\ rw_cells asegs m2 (f ≫ 3 + 2147450880) hw_sh)
    (case_st 0x8696c sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9
       s10 s11 t3 t4 t5 t6 F fc m1).
Proof.
  intros m1 HS MI. unfold case_st, loopP_join, hw_sh, hw_sh4 in *.
  pose proof (munch_refl [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450889)] m1) as MU.
  pose proof (wmono_refl asegs m1) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  zstep. ls. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact HS].
Qed.

End C17.
