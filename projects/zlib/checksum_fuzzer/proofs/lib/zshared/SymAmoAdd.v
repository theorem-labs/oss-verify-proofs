(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: amoadd.d stepped by one lemma at a symbolic address; the goal match, decode and
   cell lookup lines as in StepF, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 258-259, 604, 607, 623:
   mem_after_store_fast, amo_step, evtF_ecall), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it
   loads. *)
(* SymAmoAdd.v (shared walk): one lemma for amoadd.d at a symbolic address, as SymAmo.v for lr.w and
   sc.w.  The five AMOs other than lr/sc in the 93 shared functions (per build) are all amoadd.d with rd = x0: the
   allocator's statistics counters (QuarantineCache::Enqueue, CombinedAllocator::Allocate,
   LargeMmapAllocator::Allocate twice, SizeClassAllocator64::PopulateFreeArray).
   - sym_amoadd_d: [amoadd.d rd, rs2, (rs1)] where rs1 holds [s], [s] 8-aligned, no reservation, and the 8-byte cell
     at [s] is [C8 v]: memory at [s] gets [v + rs2], rd gets [v].  The store is in the form the library's store
     bookkeeping (mem_after_store_opt) reads, as in SymAmo.sym_sc_w. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import OffsetPair CodeAt SymStep SymAmo.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma rng_acc8x2 : forall RNG s, rng RNG s 8 ->
  Forall (acc_in RNG) [(Z_to_bv 64 s, 8%nat); (Z_to_bv 64 s, 8%nat)].
Proof.
  intros RNG s H. constructor; [|constructor; [|constructor]];
    eapply (rng_acc_lit RNG s 8 s 8%nat H); lia.
Qed.

Lemma cell_read8 : forall segs m A cs k c,
  rw_cells segs m A cs -> cell_at cs k = Some c -> csize c = 8%nat ->
  ov_read_bytes segs m (Z_to_bv 64 (A + Z.of_nat k)) 8 = Some (cbytes c).
Proof. intros segs m A cs k c H Hc Hs. eapply (rw_cells_read_at segs m A cs k c 8 _ H Hc); [rewrite Hs | ]; reflexivity. Qed.

Lemma cell_store8 : forall segs m A cs k c,
  rw_cells segs m A cs -> cell_at cs k = Some c -> csize c = 8%nat ->
  store_ok segs m (Z_to_bv 64 (A + Z.of_nat k)) 8 = true.
Proof. intros segs m A cs k c H Hc Hs. eapply (rw_cells_store_ok_at segs m A cs k c 8 _ H Hc); [rewrite Hs | ]; reflexivity. Qed.

Lemma sym_amoadd_d : forall segs RNG (Q : machine_state -> Prop) R F pc fc m ro w aq rl rd rs1 rs2 A cs k v s,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Amo AMO_ADD AD aq rl rd rs1 rs2, 4) ->
  is_x0 rs1 = false -> s = A + Z.of_nat k -> reg_get R rs1 = Z_to_bv 64 s -> s mod 8 = 0 ->
  rw_cells segs m A cs -> cell_at cs k = Some (C8 v) -> rng RNG s 8 ->
  evtF segs RNG Q (MS (if is_x0 rd then R else bvmap_set rd v R) F (Z_to_bv 64 (pc + 4)) fc None
                     (write_to_mem m (wa (A + Z.of_nat k))
                        (le8 (v + (if is_x0 rs2 then w0 else reg_get R rs2)))) ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc None m ro).
Proof.
  intros segs RNG Q R F pc fc m ro w aq rl rd rs1 rs2 A cs k v s HF HE HD H0 Es HR HA HC Hc HG K.
  pose proof (rng_bounds _ _ _ HG) as HB.
  eapply (evtF_step_acc segs RNG Q _ _ [(Z_to_bv 64 s, 8%nat); (Z_to_bv 64 s, 8%nat)]);
    [reflexivity | | apply rng_acc8x2, HG | exact K].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc None m ro w (Amo AMO_ADD AD aq rl rd rs1 rs2) 4 HF HE HD).
  cbv beta iota zeta delta [exec rget rset with_pc with_regs with_resv inval_resv c_regs c_fregs c_pc c_fcsr c_resv].
  rewrite H0, HR, (amo_aligned_lit AD s) by (cbn [amo_bytes]; lia). cbv beta iota delta [negb].
  cbv beta iota zeta delta [lift_resultF interp_eff_accesses width_bytes].
  rewrite Es, (cell_read8 segs m A cs k (C8 v) HC Hc eq_refl). cbv beta iota delta [cbytes].
  rewrite load_u64, (cell_store8 segs m A cs k (C8 v) HC Hc eq_refl). cbv beta iota delta [amo_val].
  rewrite store_bytes_8'. cbv beta iota delta [MS_of_core c_regs c_fregs c_pc c_fcsr c_resv]. rewrite add_lits.
  destruct (is_x0 rd); reflexivity.
Qed.

(** The cell of a literal address [s]: a fact [rw_cells segs m A cs] with [A] a literal at or below [s]; the cell
    offset is [s - A].  Tries each such fact until [k_ret] succeeds. *)
Ltac amo_cell_lit segs m s k_ret :=
  is_Zlit s;
  match goal with H : rw_cells segs m ?A ?cs |- _ =>
    is_Zlit A;
    let d := eval vm_compute in (s - A)%Z in
    lazymatch d with
    | Z0 => k_ret A cs O H (@eq_refl Z s)
    | Zpos _ => let kn := eval vm_compute in (Z.to_nat d) in k_ret A cs kn H (@eq_refl Z s)
    end
  end.
Ltac amo_cell_any segs m s k_ret := first [ amo_cell segs m s k_ret | amo_cell_lit segs m s k_ret ].

(** [s mod 8 = 0]: a hypothesis, a literal, or one hypothesis [_ mod _ = 0] alone, else lia. *)
Ltac amo_mod8 :=
  first [ assumption | vm_compute; reflexivity
        | match goal with H : (_ mod _ = 0)%Z |- _ => solve [clear - H; Z.div_mod_to_equations; lia] end
        | lia ].

(** The step: the cell of rs1's value from an rw_cells fact, then the store bookkeeping. *)
Ltac sstep_amoadd HF :=
  lazymatch type of HF with fetch_word ?segs (Z_to_bv 64 ?pc) = Some ?w =>
  lazymatch goal with |- evtF segs ?RNG ?Q (MS ?R ?F _ ?fc None ?m ?ro) =>
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with Some (Amo AMO_ADD AD ?aq ?rl ?rd ?rs1 ?rs2, _) =>
      let x := reg_of R rs1 in
      lazymatch x with Z_to_bv 64 ?s =>
        amo_cell_any segs m s ltac:(fun A cs kn H Es =>
          let c := eval_cell_at cs kn in
          lazymatch c with Some (C8 ?v) =>
            refine (sym_amoadd_d segs RNG Q R F pc fc m ro w aq rl rd rs1 rs2 A cs kn v s HF
                      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
                      Es eq_refl ltac:(amo_mod8) H eq_refl ltac:(amo_rng) _);
            clear HF; simp_is_x0; simp_regs; mem_after_store_opt
          end)
      end
    end
  end end.
