(** * MgS.Lock —         (minigzip S2, 2026-11-03): musl's __lockfile (0x279ac) and __unlockfile (0x27aa8) on a
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    FILE whose lock word is 0 (libc.threaded unknown to the proof, so __fdopen may leave 0), single thread.

    __lockfile: owner = lock & ~MAYBE_WAITERS is not the thread's tid (lock 0, tid > 0), so a_cas(&lock, 0, tid):
    lr.w.aqrl reads 0, sc.w.aqrl stores tid (deterministic in lps: the reservation is the lr's), return 1.
    __unlockfile: a_swap(&lock, 0) as an lr/sc loop on the old value tid, then no MAYBE_WAITERS bit (tid < 2^30),
    so no futex wake.  The fast stepper refuses a step that changes the reservation, so the two lr/sc steps use
    the old stepper's pieces with the alignment check and the reservation test rewritten ([lrsc_step]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes Decode SysStep MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac amo_fix :=
  repeat match goal with
  | |- context [amo_aligned ?wd ?a] =>
      replace (amo_aligned wd a) with true
        by (symmetry; unfold amo_aligned, amo_bytes; apply Z.eqb_eq; rewrite ?unsigned_lit by lia; lia)
  end;
  repeat match goal with
  | |- context [Z.eqb ?x ?x] => rewrite (Z.eqb_refl x)
  end;
  cbv beta iota delta [negb].

(** One lr.w / sc.w step: the old stepper's exec path, with [amo_aligned] and the reservation test decided. *)
Local Ltac lrsc_step :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) =>
    let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
    lazymatch fw with
    | Some ?w =>
      let d := eval vm_compute in (decode_any w) in
      lazymatch d with
      | Some (?i, ?sz) =>
        eapply evt_step;
        [ split; [reflexivity|];
          rewrite (step_gen segs R F (Z_to_bv 64 pc) fc rv m ro w i sz) by (vm_compute; reflexivity);
          exec_cbv; simp_is_x0; simp_regs; amo_fix; simp_regs; vnorm_for i;
          try solve_load; try solve_store;
          reflexivity
        | simp_regs; vnorm_for i; mem_after_store_opt ]
      end
    end
  end.

Local Ltac br_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ if_true | if_false
          | replace c with true by (timeout 5 (vm_compute; reflexivity)); cbv_concl_iota (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
          | replace c with false by (timeout 5 (vm_compute; reflexivity)); cbv_concl_iota ] (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
  | |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.

(** bne x, x: not taken. *)
Local Ltac bne_refl :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?x) then _ else _) _ _ _ _) =>
      replace (negb (bv_eqb x x)) with false by (unfold bv_eqb; rewrite Z.eqb_refl; reflexivity); cbv_concl_iota
  end.

(** A FILE's lock word as __fdopen leaves it: -1, or 0 with what __lockfile needs (the FILE word-aligned, the
    thread's tid at tp - 168, positive and without the MAYBE_WAITERS bit). *)
Definition lock_ok (m : mem) (tp : word) (Fp lk : Z) : Prop :=
  lk = -1 \/ (lk = 0 /\ Fp mod 8 = 0 /\
              exists tid, rw_cells usegs m (bv_unsigned tp + -168) [C4 (wz tid)] /\ 0 < tid < 2 ^ 30).

(** What __lockfile / __unlockfile leave: the lock word changed, nothing else in memory, the callee-saved registers
    kept; a0 = 1 from __lockfile. *)
Definition lock_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (flags : word) (rpos rend wend wpos wbase fd : Z) (mode : word) (lk' lbf : Z) (r0 : option Z)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ (match r0 with Some v => a0 = wz v | None => True end)
    /\ munch [(Fp + 140, Fp + 144)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' Fp (ffile_cells Fp flags rpos rend wend wpos wbase fd mode lk' lbf).

Section Lock.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
  Variables (m : mem) (Fp : Z) (flags : word) (rpos rend wend wpos wbase fd : Z) (mode : word) (lbf tid : Z).
  Hypothesis TID0 : rw_cells usegs m (bv_unsigned tp + -168) [C4 (wz tid)].
  Hypothesis TIDR : 0 < tid < 2 ^ 30.
  Hypothesis FPA : Fp mod 8 = 0.
  Hypothesis Fp0 : 0 < Fp.
  Hypothesis FPHI : Fp + 1264 <= 2 ^ 64.
  Hypothesis MI0 : mem_inv usegs m.

  (** __lockfile(f) with lock 0: the lock word becomes tid, 1. *)
  Lemma lockfile0_spec : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    rw_cells usegs m Fp (ffile_cells Fp flags rpos rend wend wpos wbase fd mode 0 lbf) ->
    evt usegs (lock_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags rpos rend wend wpos wbase fd
                 mode tid lbf (Some 1) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz Fp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s___lockfile)) fc None m (seg_rom usegs)).
  Proof.
    intros until t6. intros FC0.
    pose proof FC0 as FC. unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
    pose proof TID0 as TID. pose proof MI0 as MI.
    pose proof (munch_refl [(Fp + 140, Fp + 144)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    do 7 zstep.
    rewrite (sx32_small tid) by lia.
    if_cases KB; zify_cond KB;
      [| exfalso; rewrite ?unsigned_lit in KB by lia; vm_compute in KB; lia].
    do 2 zstep.
    lrsc_step.
    zstep. br_lit.
    lrsc_step.
    zstep. br_lit.
    do 3 zstep. br_lit. zstep.
    unfold lock_post; sys_finish.
    all: try reflexivity.
    all: try (unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; exact FC).
  Qed.

  (** __unlockfile(f) with lock tid: the lock word back to 0 (no MAYBE_WAITERS bit, so no futex wake). *)
  Lemma unlockfile_spec : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    rw_cells usegs m Fp (ffile_cells Fp flags rpos rend wend wpos wbase fd mode tid lbf) ->
    evt usegs (lock_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags rpos rend wend wpos wbase fd
                 mode 0 lbf None m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz Fp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s___unlockfile)) fc None m (seg_rom usegs)).
  Proof.
    intros until t6. intros FC0.
    pose proof FC0 as FC. unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
    pose proof MI0 as MI.
    pose proof (munch_refl [(Fp + 140, Fp + 144)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    do 3 zstep.
    lrsc_step.
    zstep. bne_refl.
    lrsc_step.
    zstep. br_lit.
    do 2 zstep. rewrite (sx32_small tid), (unsigned_lit tid), Z.add_0_r, swrap32_small by lia. bne_refl.
    do 2 zstep.
    if_cases KS; zify_cond KS;
      try (change 18446744073709551615 with (Z.ones 64) in KS;
           rewrite ?Z.land_ones, ?Z.mod_small in KS by lia);
      rewrite ?unsigned_lit in KS by lia.
    2:{ exfalso. rewrite Z.shiftl_mul_pow2 in KS by lia. rewrite Z.mod_small in KS by lia. lia. }
    zstep.
    unfold lock_post; sys_finish.
    all: try (unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; exact FC).
  Qed.

End Lock.
