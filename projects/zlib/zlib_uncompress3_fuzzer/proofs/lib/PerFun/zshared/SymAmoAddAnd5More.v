(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_printf_iface.v (lines 24, 26-28, 30, 33-39, 41, 43-48, 50-51, 53, 55-64, 66-90, 197-204, 206-224: mem, OUT_DEPTH, PC_DEPTH, STATIC_SPLIT, SR and 7 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/StdioFiles.v (lines 20-21, 38, 59-60: GLOBALS_TOP, ssp_cells with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_syscalls.v (lines 18, 212-213: got_ssp, ssp_guard with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-31: rt_got, rt_got_ric, rt_shbase, rt_inited, rt_layout and 4 more); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/Stdio_kit.v (lines 19, 27-34, 62-63, 65-66, 124-127: ashenv, hull64, shclean, rclean, rrng and 1 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/MonadF.v (lines 17, 112-113, 116-117, 119-120: M, postF, implAM with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AProto.v (lines 19, 24-26, 44, 46-57, 83: fp_bw, MAP_NORESERVE, fstepS, implS with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/Strnlen_iface.v (lines 16-18, 20-21, 38-45, 47-59: strnlen_i_entry, STRNLEN_I_DEPTH, strnlen_rl, strnlen_a_post, strnlen_a_stmt with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_printf_core_common.v (lines 374, 493-537, 540-542, 544, 546, 588-589, 591-594, 596-602, 1843-1860: ctx_all, W, SPv, hi_cells, lo_cells and 2 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_pop_arg.v (lines 22, 25-26: va_area with its section's context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; its Require of SFModel dropped. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: StrwF.cur_mem_addr with the instruction word read from the code hypothesis instead of the image, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StrwF.v (lines 56-65: cur_mem_addr), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: StoreFast.transport_chunks_with's steps run after a new rule that moves cells at
   section-variable addresses past a stack store by their range facts, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/StoreFast.v (lines 253-258, 286-288:
   transport_chunks_with_sc, transport_chunks_with), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; a ZRG fact is found
   by its form, so that its lower end can be a section variable. *)
(* Modified by Theorem Labs, 2026-12: the tactics zrg_stack and zrg_transport are removed, and transport_chunks_with_sym
   calls transport_chunks_with_body of Lib/StoreFast.v in place of a copy of its text; comments are reworded, and those
   on the removed tactics are removed. *)
(* Modified by Theorem Labs, 2026-12: 2 comments are reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: amoadd.d stepped by one lemma at a symbolic address; the goal match, decode and
   cell lookup lines as in StepF, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 258-259, 604, 607, 623:
   mem_after_store_fast, amo_step, evtF_ecall), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it
   loads. *)
(* Modified by Theorem Labs, 2026-12: the shared walks' symbolic step taken one instruction at a time; the decode line as in StepF, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (line 607: amo_step), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: memcpy_spec of F_memcpy.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; no per-build address), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_memcpy.v (lines 17-471: its
   definitions, tactics and lemmas, memcpy_spec among them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof
   using lines that clear unused section variables on 1 section lemma; closing theorem memcpy_c_w (the contract over
   the family's symbol record); Local aliases for the tactics ld1, ld4, st4 and window, renamed in StrwF. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/printf_core_c.v, SHA-256
   a6d35c77aa216b84dd075b22dc8444824c830a742f6e0381db923431e9498231 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymPort.v, SHA-256
   5fe2611ae043ebb6ffd04eb3384a801808d20982238d7fb8cac86bce482a540b and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymStore.v, SHA-256
   e7eda15af165371002e142ee4701665e078e505436e3f20874e27a0040837cc4 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymAmoAdd.v, SHA-256
   b4d65498d6bca88e821d9c60d554d05a4e15256a406fb159fc0438f22f6fb7fb and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymStep1.v, SHA-256
   fb637a17fa109597d9372ebfe224e40b3dd292e4cadbfa6c85f08a36fd7983b1 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/MemcpyShared.v, SHA-256
   5a6f591063fa60a5490d98374992c9c3251dd8283a362809f78feb2e01e274bd; 6 files joined in one, each a module with its old
   name; items without data of A/Prog/printf_core_c.v; the target's name and the library's path; items without data of
   zshared/MemcpyShared.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: with text from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SharedWalkLemmas.v, SHA-256
   90767eb0113eb6fabfaaacb09afce9239602034837a73d6374739198855614c2; loads and names of other files brought up to date.
   *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/SymAmoAddAnd5More.v, SHA-256
   13d3e2e7d46eafede0afe8559811d8c6405e620718d62701c13bd235cfcc75d2; with the module paths of this target. *)
(* 6 modules, each named after the file that it was; other files name them SymAmoAddAnd5More.<module>: SymPort,
   SymStore, SymAmoAdd, SymStep1, MemcpyShared_general, printf_core_c_general. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool ZArith.ZArith NArith.NArith
  Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.Sys.Fs.Namei LinuxProcessSem.Specs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  StrwF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SharedWalkSteps
  SymStepAndSymAcc SymAmo.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals Arr RegsEquivAnd2More MemAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  STRW_memsetAndRunDraw.

Module SymPort.
(* module SymPort (shared walk): helpers for writing a walk of one build as a shared walk.
   Library tactics other than the stepper also read the instruction at the goal's pc, by vm_compute of fetch_word
   on the image; at a symbolic pc over a symbolic image that vm_compute does not terminate in useful time.  A
   shared walk redefines each one it uses (Local) with the word read from the code hypothesis instead:
   - sym_word CA: the word at the goal's pc [a + k] (or [a + k + d]) from [CA : code_at segs a (fill a l)];
   - sym_cur_mem_addr CA: StrwF.cur_mem_addr (the address of the load or store at the pc) with that word. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import StepFAndExecF.StepF StrwF.
Import OffsetPairAnd3More.CodeAt SharedWalkSteps.SymStep2.
Import ListNotations.
Open Scope Z_scope.

Ltac sym_word CA :=
  lazymatch goal with |- evtF ?segs _ _ (MS _ _ (Z_to_bv 64 ?e) _ _ _ _) =>
    lazymatch type of CA with code_at segs ?a (fill ?a ?l0) =>
      let l := eval hnf in l0 in
      let k := lazymatch e with
               | (a + ?k + ?d)%Z => eval vm_compute in (k + d)%Z
               | (a + ?k)%Z => k
               | a => constr:(0%Z)
               end in
      let i := eval vm_compute in (Z.to_nat (k / 4)) in
      let it := nth_item i l in
      let wz := eval cbv beta iota delta [item_word] in (item_word a k it) in
      constr:(Z_to_bv 32 wz)
    end
  end.

Ltac sym_cur_mem_addr CA :=
  let w := sym_word CA in
  let d := eval vm_compute in (decode_any w) in
  lazymatch d with
  | Some (Load _ _ _ ?rs ?imm, _) =>
      let rz := eval vm_compute in (bv_unsigned rs) in
      let immz := eval vm_compute in (bv_signed imm) in
      let REG := reg_val rz in anorm REG immz
  | Some (Store _ ?rs _ ?imm, _) =>
      let rz := eval vm_compute in (bv_unsigned rs) in
      let immz := eval vm_compute in (bv_signed imm) in
      let REG := reg_val rz in anorm REG immz
  end.
End SymPort.

Module SymStore.
(* module SymStore (shared walk): a store past the cells at section-variable addresses.
   In a walk of one build a store moves each cell fact (rw_cells, ro_cells) past it: a cell at a literal address by
   computation against the store's bounds (tr_lit, with a kept fact on the hull of the literal cells, for which lia
   runs once for each written chunk).  In a shared walk a GOT or runtime cell is at [Y + k], Y a section variable with
   a range fact (ZRG: [lo <= Y /\ Y + margin <= hi]).  The kept facts of Lib/Tac.v (chunk_apart) move such a cell too:
   lia proves once for the written chunk and the cell that they do not overlap.  So [transport_chunks_with_sym], the
   shared walks' name for the step that moves the chunks past a store, is StoreFast's own body. *)
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import StepFAndExecF.ExecF StepFAndExecF.StepF.
Open Scope Z_scope.

(* zrg_cell_hi m: the upper end [hi] of a range fact [lo <= Y /\ Y + n <= hi] of a cell of [m], with Y the leftmost
   term of the cell's address; it fails when no cell has such a fact.  The lower end [lo] is any term, so that it can
   be a section variable.  So a buffer's bounds match too: in a walk without ZRG cells they can cost a failing tlia,
   once for each base address (SymStore2's zrg_ims).  No [is_var Y; ..] stands before the inner lazymatch, since a
   tactic sequence returns no term. *)
Ltac zrg_cell_hi m :=
  match goal with
  | _ : rw_cells _ m ?A2 _ |- _ =>
      let Y := leftmost A2 in
      lazymatch goal with _ : (?L <= Y /\ Y + _ <= ?hi)%Z |- _ => constr:(hi) end
  | _ : ro_cells _ m ?A2 _ |- _ =>
      let Y := leftmost A2 in
      lazymatch goal with _ : (?L <= Y /\ Y + _ <= ?hi)%Z |- _ => constr:(hi) end
  end.

Ltac transport_chunks_with_sym segs m a bs n Hn Ha Hl := transport_chunks_with_body segs m a bs n Hn Ha Hl.
End SymStore.

Module SymAmoAdd.
(* module SymAmoAdd (shared walk): one lemma for amoadd.d at a symbolic address, as SymAmo.v for lr.w and
   sc.w.  The five AMOs other than lr/sc in the 93 shared functions (per build) are all amoadd.d with rd = x0: the
   allocator's statistics counters (QuarantineCache::Enqueue, CombinedAllocator::Allocate,
   LargeMmapAllocator::Allocate twice, SizeClassAllocator64::PopulateFreeArray).
   - sym_amoadd_d: [amoadd.d rd, rs2, (rs1)] where rs1 holds [s], [s] 8-aligned, no reservation, and the 8-byte cell
     at [s] is [C8 v]: memory at [s] gets [v + rs2], rd gets [v].  The store is in the form the library's store
     bookkeeping (mem_after_store_opt) reads, as in SymAmo.sym_sc_w. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepFAndExecF.StepF.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep SymAmo.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

Import ZArithSel.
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
End SymAmoAdd.

Module SymStep1.
(* module SymStep1 (shared walk): [sstep8_1 CA OK], SymStep2.sstep8 that steps one instruction only.
   sstep8 steps an auipc and the addi to the same register right after it together (SymStep.sstep_pair).  In a walk
   of one build, zstep and [step] (StepF.step) each step one instruction, and a script written for them counts the
   two.  A shared walk redefines StepF.step as this.  [sstep8c CA OK]: sstep8 (with the pairs), with the return
   address after a call written as one offset (ra_norm). *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import StepFAndExecF.StepF.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SymAmo SharedWalkSteps.SymLd.
Import SharedWalkSteps.SymStep2.
Import ListNotations.
Open Scope Z_scope.

(** After a call (an IJ item: jal with a symbol), the return address is [a + k + 4]; the post-conditions write
    [a + (k + 4)] as one literal offset. *)
Ltac ra_norm :=
  repeat match goal with |- context [(?a + ?k + 4)%Z] =>
    is_Zlit k; let k' := eval vm_compute in (k + 4)%Z in
    replace (a + k + 4)%Z with (a + k')%Z by (rewrite <- Z.add_assoc; reflexivity)
  end.

(** SymStep2.sstep8 with ra_norm after a call. *)
Ltac sstep8c CA OK :=
  let HF := fresh "HF" in
  sfetchq CA OK HF;
  lazymatch type of HF with
  | _ = Some (Z_to_bv 32 (jal_word _ _)) => sstep_j CA OK HF; zsimp; ra_norm
  | _ = Some (Z_to_bv 32 (auipc_word _ _)) => first [ sstep_pair CA OK HF | sstep_auipc CA OK HF ]; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (load_word _ _ _) _)) => sstep_lo_load2 HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (jalr_word _ _) _)) => sstep_lo_jalr HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (addi_word _ _) _)) => sstep_lo_addi2 HF; zsimp
  | _ = Some (Z_to_bv 32 ?wz) =>
      let d := eval vm_compute in (decode_any (Z_to_bv 32 wz)) in
      lazymatch d with
      | Some (Lr _ _ _ _ _, _) => first [ sstep_lr HF | sstep_amo HF ]; zsimp
      | Some (Sc _ _ _ _ _ _, _) => first [ sstep_sc HF | sstep_amo HF ]; zsimp
      | Some (Jal _ _, _) => first [ zsfast; clear HF | sstep_w HF; zsimp ]
      | Some (Jalr _ _ _, _) => first [ zsfast; clear HF | sstep_w HF; zsimp ]
      | Some (Fence _ _ _ _ _, _) => sstep_fence HF
      | _ => first [ zsfast; clear HF | idtac "FALLBACK" wz; sstep_w HF; zsimp ]
      end
  end;
  pcnorm.

Ltac sstep8_1 CA OK :=
  let HF := fresh "HF" in
  sfetchq CA OK HF;
  lazymatch type of HF with
  | _ = Some (Z_to_bv 32 (jal_word _ _)) => sstep_j CA OK HF; zsimp; ra_norm
  | _ = Some (Z_to_bv 32 (auipc_word _ _)) => sstep_auipc CA OK HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (load_word _ _ _) _)) => sstep_lo_load2 HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (jalr_word _ _) _)) => sstep_lo_jalr HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (addi_word _ _) _)) => sstep_lo_addi2 HF; zsimp
  | _ = Some (Z_to_bv 32 ?wz) =>
      let d := eval vm_compute in (decode_any (Z_to_bv 32 wz)) in
      lazymatch d with
      | Some (Lr _ _ _ _ _, _) => first [ sstep_lr HF | sstep_amo HF ]; zsimp
      | Some (Sc _ _ _ _ _ _, _) => first [ sstep_sc HF | sstep_amo HF ]; zsimp
      | Some (Jal _ _, _) => first [ zsfast; clear HF | sstep_w HF; zsimp ]
      | Some (Jalr _ _ _, _) => first [ zsfast; clear HF | sstep_w HF; zsimp ]
      | Some (Fence _ _ _ _ _, _) => sstep_fence HF
      | _ => first [ zsfast; clear HF | idtac "FALLBACK" wz; sstep_w HF; zsimp ]
      end
  end;
  pcnorm.
End SymStep1.

Module MemcpyShared_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from MemcpyShared (MemcpyShared). *)

Module MemcpyShared.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StepFAndExecF.StepF StrFun Arr RegsEquivAnd2More.Frame MemAnd3More.Mem
    STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Ltac open_inv H := destruct H as (SRC & DST & CP & MI & MU & WM).
Local Open Scope Z_scope.
Section Proofs.
Local Open Scope Z_scope.
Variable segs : list Segment.
Local Open Scope Z_scope.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (m :
  word -> option byte) (src : list byte).
Local Notation S := (bv_unsigned a1).
Local Notation D := (bv_unsigned a0).
Local Notation W := [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z.
Local Open Scope Z_scope.
Definition INV (m1 : word -> option byte) (bs : list byte) (P : Z) : Prop :=
    bytes_at segs m1 S src /\ u8arr segs m1 D bs /\ copied src bs (Z.to_nat P) /\
    mem_inv segs m1 /\ munch W m m1 /\ wmono segs m m1.
End Proofs.
Local Open Scope Z_scope.
Ltac inv_tac_with segs a0 a1 a2 m src :=
    lazymatch goal with
    | |- (INV segs a0 a1 a2 m src) _ _ _ => split; [eassumption | split; [eassumption | split; [ | repeat split;
      eassumption ]]];
        lazymatch goal with CP : copied _ _ (Z.to_nat ?P) |- copied _ _ (Z.to_nat ?P') =>
          first [ exact CP | replace (Z.to_nat P') with (Z.to_nat P) by lia; exact CP ] end
    end.
Local Open Scope Z_scope.
Ltac fin_with a2 src LEN :=
    lazymatch goal with
    | DST : u8arr _ ?m1 _ ?bs, CP : copied _ ?bs (Z.to_nat ?P) |- _ =>
        let E := fresh "E" in
        pose proof (copied_all _ _ _ CP ltac:(lia)) as E; rewrite E in DST; clear E CP;
        apply rw_cells_of_u8arr in DST; rewrite LEN in DST
    end;
    finish2.
End MemcpyShared.
End MemcpyShared_general.

Module printf_core_c_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from printf_core_c (S_PRO). *)

Module S_PRO.
Import Stdlib.ZArith.ZArith LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.MemImageType Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List
  Stdlib.micromega.Lia Stdlib.Bool.Bool LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei RegsEquivAnd2More.Frame LinuxProcessSemantics.LinuxProcessSem.Specs
  Stdlib.Lists.List.ListNotations.
Section B8.
Context (segs : list Segment).
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Context {St : Type}.
Variables (Fp B BS : Z).
Variable SINK : mem -> St -> Prop.
Definition sink_frame_stmt : Prop :=
    forall (W : list (Z * Z)) (m m' : mem) (st : St),
      SINK m st -> munch W m m' -> wmono segs m m' ->
      Forall (fun iv => snd iv <= Fp \/ Fp + 232 <= fst iv) W ->
      Forall (fun iv => snd iv <= B \/ B + BS <= fst iv) W ->
      SINK m' st.
End B8.
End S_PRO.
End printf_core_c_general.
