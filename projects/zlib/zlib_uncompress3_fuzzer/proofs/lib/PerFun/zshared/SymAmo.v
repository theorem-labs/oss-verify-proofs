(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lr.w and sc.w each stepped by one lemma at a symbolic address; the decode and cell
   lookup lines as in StepF, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v
   (lines 258, 607, 623: mem_after_store_fast, amo_step, evtF_ecall), at theorem-labs/oss-verify-proofs@07c9dc0b0c67;
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   comments that gave a merged file's path give its new place. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymAmo.v, SHA-256
   ac61742d83eda9b69f8ae7052ac7c6ff06b9593704cea20b5bc405d085cec396; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/SymAmo.v,
   SHA-256 80d32accb103e85cb7a91ac36d405d629558d78e63cdc820448af20c80ec3178; with the module paths of this target. *)
(* SymAmo.v (shared walk): one lemma each for lr.w and sc.w at a symbolic address, as SharedWalkSteps.SymLo's
   sym_fence for fence.  The library's step pipeline (SymStep.sstep_amo) runs on each its generic
   rewrite list (vnorm_rw_for, twice), the alignment and reservation decisions, and the generic read.
   - sym_lr_w: [lr.w rd, (rs)] where rs holds [s], [s] 4-aligned and the 4-byte cell at [s] is [C4 v]:
     rd gets [sx32 v] and the reservation is [Some s];
   - sym_sc_w: [sc.w rd, rs2, (rs)] with the reservation [Some s] taken by the lr: the store of rs2's low 32 bits
     at [s], in the form the library's store bookkeeping (mem_after_store_opt) reads, rd gets 0, no reservation.
   The cell is a cell of any rw_cells fact: [cell_at cs k = Some c] with [s = A + k]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma rng_acc4 : forall RNG s, rng RNG s 4 -> Forall (acc_in RNG) [(Z_to_bv 64 s, 4%nat)].
Proof.
  intros RNG s H. constructor; [|constructor].
  eapply (rng_acc_lit RNG s 4 s 4%nat H); lia.
Qed.

Lemma cell_read4 : forall segs m A cs k c,
  rw_cells segs m A cs -> cell_at cs k = Some c -> csize c = 4%nat ->
  ov_read_bytes segs m (Z_to_bv 64 (A + Z.of_nat k)) 4 = Some (cbytes c).
Proof. intros segs m A cs k c H Hc Hs. eapply (rw_cells_read_at segs m A cs k c 4 _ H Hc); [rewrite Hs | ]; reflexivity. Qed.

Lemma cell_store4 : forall segs m A cs k c,
  rw_cells segs m A cs -> cell_at cs k = Some c -> csize c = 4%nat ->
  store_ok segs m (Z_to_bv 64 (A + Z.of_nat k)) 4 = true.
Proof. intros segs m A cs k c H Hc Hs. eapply (rw_cells_store_ok_at segs m A cs k c 4 _ H Hc); [rewrite Hs | ]; reflexivity. Qed.

Lemma sym_lr_w : forall segs RNG (Q : machine_state -> Prop) R F pc fc rv m ro w aq rl rd rs A cs k v s,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (Lr AW aq rl rd rs, 4) ->
  is_x0 rs = false -> s = A + Z.of_nat k -> reg_get R rs = Z_to_bv 64 s -> s mod 4 = 0 ->
  rw_cells segs m A cs -> cell_at cs k = Some (C4 v) -> rng RNG s 4 ->
  evtF segs RNG Q (MS (if is_x0 rd then R else bvmap_set rd (sx32 v) R) F (Z_to_bv 64 (pc + 4)) fc
                     (Some (Z_to_bv 64 s)) m ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc rv m ro).
Proof.
  intros segs RNG Q R F pc fc rv m ro w aq rl rd rs A cs k v s HF HE HD H0 Es HR HA HC Hc HG K.
  pose proof (rng_bounds _ _ _ HG) as HB.
  eapply (evtF_step_acc segs RNG Q _ _ [(Z_to_bv 64 s, 4%nat)]); [reflexivity | | apply rng_acc4, HG | exact K].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro w (Lr AW aq rl rd rs) 4 HF HE HD).
  cbv beta iota zeta delta [exec rget rset with_pc with_regs with_resv c_regs c_fregs c_pc c_fcsr c_resv].
  rewrite H0, HR, (amo_aligned_lit AW s) by (cbn [amo_bytes]; lia). cbv beta iota delta [negb].
  cbv beta iota zeta delta [lift_resultF interp_eff_accesses width_bytes].
  rewrite Es, (cell_read4 segs m A cs k (C4 v) HC Hc eq_refl), <- Es. cbv beta iota delta [cbytes].
  rewrite sext_extract_le4. cbv beta iota delta [MS_of_core c_regs c_fregs c_pc c_fcsr c_resv]. rewrite add_lits.
  destruct (is_x0 rd); reflexivity.
Qed.

Lemma sym_sc_w : forall segs RNG (Q : machine_state -> Prop) R F pc fc m ro w aq rl rd rs1 rs2 A cs k c s,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (Sc AW aq rl rd rs1 rs2, 4) ->
  is_x0 rs1 = false -> s = A + Z.of_nat k -> reg_get R rs1 = Z_to_bv 64 s -> s mod 4 = 0 ->
  rw_cells segs m A cs -> cell_at cs k = Some c -> csize c = 4%nat -> rng RNG s 4 ->
  evtF segs RNG Q (MS (if is_x0 rd then R else bvmap_set rd w0 R) F (Z_to_bv 64 (pc + 4)) fc None
                     (write_to_mem m (wa (A + Z.of_nat k)) (le4 (if is_x0 rs2 then w0 else reg_get R rs2))) ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc (Some (Z_to_bv 64 s)) m ro).
Proof.
  intros segs RNG Q R F pc fc m ro w aq rl rd rs1 rs2 A cs k c s HF HE HD H0 Es HR HA HC Hc Hs HG K.
  pose proof (rng_bounds _ _ _ HG) as HB.
  eapply (evtF_step_acc segs RNG Q _ _ [(Z_to_bv 64 s, 4%nat)]); [reflexivity | | apply rng_acc4, HG | exact K].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc _ m ro w (Sc AW aq rl rd rs1 rs2) 4 HF HE HD).
  cbv beta iota zeta delta [exec rget rset with_pc with_regs with_resv c_regs c_fregs c_pc c_fcsr c_resv].
  rewrite H0, HR, (amo_aligned_lit AW s) by (cbn [amo_bytes]; lia). cbv beta iota delta [negb].
  rewrite Z.eqb_refl. cbv beta iota.
  cbv beta iota zeta delta [lift_resultF interp_eff_accesses width_bytes].
  rewrite Es, (cell_store4 segs m A cs k c HC Hc Hs). cbv beta iota.
  rewrite store_bytes_4'. cbv beta iota delta [MS_of_core c_regs c_fregs c_pc c_fcsr c_resv]. rewrite add_lits.
  destruct (is_x0 rd); reflexivity.
Qed.

(** The cell of the address [s]: a fact [rw_cells segs m A cs] with [s] equal to [A], or to [A + c] with c a
    literal; [k_ret A cs kn H Es] gets kn (c as a nat), the fact and a proof of [s = A + Z.of_nat kn]. *)
Ltac amo_cell segs m s k_ret :=
  first [ lazymatch goal with H : rw_cells segs m s ?cs |- _ =>
            k_ret s cs O H constr:(eq_sym (Z.add_0_r s)) end
        | lazymatch s with
          | (?A + ?c)%Z => is_Zlit c;
              lazymatch goal with H : rw_cells segs m A ?cs |- _ =>
                let kn := eval vm_compute in (Z.to_nat c) in
                k_ret A cs kn H constr:(@eq_refl Z s) end
          end ].

(** The register value of [rs] in the goal's register file. *)
Ltac reg_of R rs :=
  let p := eval vm_compute in (bv_key rs) in
  eval cbv beta iota delta [tget mkR] in (match tget p R with Some v => v | None => w0 end).

Ltac amo_rng :=
  first [ assumption | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | lia] end ].

Ltac sstep_lr HF :=
  lazymatch type of HF with fetch_word ?segs (Z_to_bv 64 ?pc) = Some ?w =>
  lazymatch goal with |- evtF segs ?RNG ?Q (MS ?R ?F _ ?fc ?rv ?m ?ro) =>
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with Some (Lr AW ?aq ?rl ?rd ?rs, _) =>
      let x := reg_of R rs in
      lazymatch x with Z_to_bv 64 ?s =>
        amo_cell segs m s ltac:(fun A cs kn H Es =>
          let c := eval_cell_at cs kn in
          lazymatch c with Some (C4 ?v) =>
            refine (sym_lr_w segs RNG Q R F pc fc rv m ro w aq rl rd rs A cs kn v s HF
                      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
                      Es eq_refl ltac:(first [assumption | lia]) H eq_refl ltac:(amo_rng) _);
            clear HF; simp_is_x0; simp_regs
          end)
      end
    end
  end end.

Ltac sstep_sc HF :=
  lazymatch type of HF with fetch_word ?segs (Z_to_bv 64 ?pc) = Some ?w =>
  lazymatch goal with |- evtF segs ?RNG ?Q (MS ?R ?F _ ?fc (Some (Z_to_bv 64 ?s0)) ?m ?ro) =>
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with Some (Sc AW ?aq ?rl ?rd ?rs1 ?rs2, _) =>
      let x := reg_of R rs1 in
      lazymatch x with Z_to_bv 64 ?s =>
        constr_eq s s0;
        amo_cell segs m s ltac:(fun A cs kn H Es =>
          let c := eval_cell_at cs kn in
          lazymatch c with Some ?c0 =>
            refine (sym_sc_w segs RNG Q R F pc fc m ro w aq rl rd rs1 rs2 A cs kn c0 s HF
                      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
                      Es eq_refl ltac:(first [assumption | lia]) H eq_refl eq_refl ltac:(amo_rng) _);
            clear HF; simp_is_x0; simp_regs; mem_after_store_opt
          end)
      end
    end
  end end.
