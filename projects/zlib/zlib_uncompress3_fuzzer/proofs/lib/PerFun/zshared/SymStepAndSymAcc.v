(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the library's Ltac1 step (decode, evtF_step_acc, execution and the load and store
   solvers) with the instruction taken from a code hypothesis at a symbolic address, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 349-361, 607-623:
   step_core, amo_step, evtF_ecall), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it
   loads. *)
(* Modified by Theorem Labs, 2026-12: StepF's access hint, solve_rng and post_call rewritten for addresses that are a
   section variable plus an offset: the bounds from the variable's range fact alone, and ret_norm before post_call's
   last step, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 148-149,
   173-194, 420-436: solve_acc1, solve_rng, post_call), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; acc_zrg and
   rng_zrg take the lower end of the image range from the range fact, so that it can be a section variable. *)
(* Modified by Theorem Labs, 2026-12: solve_rng_sym calls solve_rng_body of LibA/StepF.v in place of a copy of its text,
   which is removed; comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymStep.v, SHA-256
   605a601601ac5d1cae2cb285d3f6afc9bc82f2e14834651f31d53fd3d888bf76 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymAcc.v, SHA-256
   a699bbe75856e5e118de495b3f509461aeaa12b9c4bb69850a18cfbf9bdf537a; 2 files joined in one, each a module with its old
   name; the target's name and the library's path; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/SymStepAndSymAcc.v, SHA-256
   13be211b7554cb4443495e3da39f479d9b079a9001be5c08ce97f2a1fd3eb085; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them SymStepAndSymAcc.<module>: SymStep,
   SymAcc. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymRet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module SymStep.
(* module SymStep (shared walk): stepping a walk whose base address [a] and image [segs] are variables.
   The fetch at [a + k] comes from the code hypothesis ([code_ok], module CodeAt of OffsetPairAnd3More.v), not from the
   image; the rest of each step is the library's own stepper pipeline (module StepF of LibA/StepFAndExecF.v, the Ltac1
   path).  A [jal] to another symbol steps by [sym_jal], from OffsetPairAnd3More.OffsetPair's decode of the filled J
   field.  Built on one framework copy (asan_agrees_alloc_forced_only's Lib and LibA). *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepFAndExecF.StepF.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.CodeAt.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma sym_jal : forall segs RNG (Q : machine_state -> Prop) R F pc fc rv m ro rd t,
  fetch_word segs (Z_to_bv 64 pc) = Some (Z_to_bv 32 (jal_word rd (t - pc))) ->
  0 <= rd < 32 -> jal_fits (t - pc) = true ->
  evtF segs RNG Q (MS (if is_x0 (Z_to_bv 5 rd) then R else bvmap_set (Z_to_bv 5 rd) (Z_to_bv 64 (pc + 4)) R)
                     F (Z_to_bv 64 t) fc rv m ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc rv m ro).
Proof.
  intros segs RNG Q R F pc fc rv m ro rd t HF Hrd Hfit K.
  unfold jal_fits in Hfit. apply andb_true_iff in Hfit as [Hfit He]. apply andb_true_iff in Hfit as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  eapply (evtF_step_acc segs RNG Q _ _ []); [reflexivity | | constructor | exact K].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro _ (Jal (Z_to_bv 5 rd) (Z_to_bv 21 (t - pc))) 4 HF
             (jal_not_ecall rd (t - pc) Hrd) (jal_decode rd (t - pc) Hrd He)).
  cbv beta iota zeta delta [exec rset with_pc with_regs c_regs c_fregs c_pc c_fcsr c_resv lift_resultF
                       interp_eff_accesses MS_of_core].
  rewrite jal_target by lia. replace (pc + (t - pc)) with t by lia. rewrite add_lits.
  destruct (is_x0 (Z_to_bv 5 rd)); reflexivity.
Qed.

Lemma pc_assoc : forall a k d, a + k + d = a + (k + d).
Proof. intros. lia. Qed.

(** Put the pc back in the form [Z_to_bv 64 (a + k)] with [k] a literal. *)
Ltac pcnorm :=
  repeat lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 (?a + ?k + ?d)) _ _ _ _) =>
      rewrite (pc_assoc a k d); let k' := eval vm_compute in (k + d) in change (k + d) with k'
  end.

(** The code list of [OK : items_okb a 0 l = true] as a literal list.  A walk should name its list by a constant
    (a Definition), so that the code hypotheses in its context stay small: lia's zify scans every hypothesis for
    [_ mod _] and [_ / _], and with the literal list in CA and OK each lia is slower. *)
Ltac code_list OK :=
  lazymatch type of OK with items_okb _ _ ?l = true => eval hnf in l end.

(** The code list of [OK] as written there (the constant applied to its parameters), and its item [i] (a nat
    literal) by lazy with only nth and the list's constant unfolded.  The step tactics below put the folded list in
    their proof terms: with the literal list (code_list) each step rebuilt and walked the whole list, and each
    step's proof term held it, so the kernel retyped it at Qed.  Not vm_compute: it
    also computes the item's fields (IL (load_word 3 13 13) d 4 became IL 0x6b683 d 4, which no step matches, and
    the decode of the symbolic word did not finish).  Not hnf: it is slow on that list. *)
Ltac code_term OK :=
  lazymatch type of OK with items_okb _ _ ?l = true => l end.
Ltac head_of t := lazymatch t with ?f _ => head_of f | _ => t end.
Ltac code_item l i :=
  lazymatch l with
  | cons _ _ => eval lazy beta iota delta [nth] in (nth i l (IW 0))
  | _ => let h := head_of l in eval lazy beta iota delta [nth h] in (nth i l (IW 0))
  end.

(** One step of an instruction with no field: the fetch from [HF], then the library's Ltac1 step pipeline. *)
Ltac sstep_w HF :=
  lazymatch type of HF with fetch_word ?segs ?pc = Some (Z_to_bv 32 ?wz) =>
  lazymatch goal with |- evtF ?segs ?RNG ?Q (MS ?R ?F ?pc ?fc ?rv ?m ?ro) =>
    let w := constr:(Z_to_bv 32 wz) in
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with
    | Some (?i, ?sz) =>
      eapply (evtF_step_acc segs RNG);
      [ reflexivity
      | rewrite (stepF_gen segs R F pc fc rv m ro w i sz HF ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity));
        exec_pre i;
        exec_cbv; simp_is_x0; simp_regs; vnorm_for i;
        try solve_load; try solve_store;
        reflexivity
      | solve_accs
      | simp_regs; vnorm_for i; mem_after_store_opt; post_step i ];
      clear HF
    | None => fail "undecodable instruction at" pc
    end
  end end.

(** One step of a [jal] whose J field was filled from a symbol. *)
Ltac sstep_j CA OK HF :=
  lazymatch type of HF with
  | fetch_word ?segs (Z_to_bv 64 (?a + ?k)) = Some (Z_to_bv 32 (jal_word ?rd (?t - (?a + ?k)))) =>
    let J := fresh "J" in
    let l := code_term OK in
    let i := eval vm_compute in (Z.to_nat (k / 4)) in
    let it := code_item l i in
    pose proof (item_ok_at a l k OK (@eq_refl bool true) : item_okb a k it = true) as J;
    cbn [item_okb] in J;
    apply andb_true_iff in J as [_ J];
    eapply (sym_jal segs _ _ _ _ (a + k) _ _ _ _ rd t HF ltac:(lia) J);
    clear HF J; simp_is_x0; simp_regs
  end.

(** * auipc pairs *)

Lemma tset_tset : forall {A} p (x y : A) t, tset p x (tset p y t) = tset p x t.
Proof. intros A p. induction p as [p IH|p IH|]; intros x y [|l v r]; cbn; try rewrite IH; reflexivity. Qed.

Lemma reg_get_set_same : forall r v R, reg_get (bvmap_set r v R) r = v.
Proof. intros r v R. unfold reg_get. rewrite bvmap_get_set_same. reflexivity. Qed.

Lemma is_x0_lit : forall rd, 1 <= rd < 32 -> is_x0 (Z_to_bv 5 rd) = false.
Proof.
  intros rd H. unfold is_x0. rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia).
  apply Z.eqb_neq. lia.
Qed.

(** An [auipc rd] and the [addi rd, rd] after it, filled from the symbol address [t], set [rd] to [t]. *)
Lemma sym_auipc_addi : forall segs RNG (Q : machine_state -> Prop) R F pc pc' fc rv m ro rd t wm d2,
  fetch_word segs (Z_to_bv 64 pc) = Some (Z_to_bv 32 (auipc_word rd (t - pc))) ->
  fetch_word segs (Z_to_bv 64 pc') = Some (Z_to_bv 32 (ilo_word wm d2)) ->
  pc' = pc + 4 -> wm = addi_word rd rd -> d2 = t - pc ->
  1 <= rd < 32 -> pair_fits (t - pc) = true ->
  evtF segs RNG Q (MS (bvmap_set (Z_to_bv 5 rd) (Z_to_bv 64 t) R) F (Z_to_bv 64 (pc + 8)) fc rv m ro) ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 pc) fc rv m ro).
Proof.
  intros segs RNG Q R F pc pc' fc rv m ro rd t wm d2 HF1 HF2 E1 E2 E3 Hrd Hfit K. subst pc' wm d2.
  pose proof (hi20_range _ Hfit) as HR. pose proof (lo12_range (t - pc)) as LR.
  set (R1 := bvmap_set (Z_to_bv 5 rd) (Z_to_bv 64 (pc + hi20 (t - pc) * 2^12)) R).
  assert (K1 : evtF segs RNG Q (MS R1 F (Z_to_bv 64 (pc + 4)) fc rv m ro)).
  { eapply (evtF_step_acc segs RNG Q _ _ []); [reflexivity | | constructor | exact K].
    rewrite (stepF_gen segs R1 F (Z_to_bv 64 (pc + 4)) fc rv m ro _
               (OpImm ALU_ADD (Z_to_bv 5 rd) (Z_to_bv 5 rd) (Z_to_bv 12 (lo12 (t - pc)))) 4 HF2
               (addi_lo_not_ecall rd rd (t - pc) ltac:(lia) ltac:(lia)) (addi_lo_decode rd rd (t - pc) ltac:(lia) ltac:(lia))).
    cbv beta iota zeta delta [exec rset rget with_pc with_regs c_regs c_fregs c_pc c_fcsr c_resv lift_resultF
                         interp_eff_accesses MS_of_core alu64 alu].
    rewrite !(is_x0_lit rd Hrd). subst R1. rewrite reg_get_set_same, addi_lo_value by lia.
    rewrite add_lits. unfold bvmap_set. rewrite tset_tset. fold (bvmap_set (Z_to_bv 5 rd) (Z_to_bv 64 t) R).
    replace (pc + hi20 (t - pc) * 2 ^ 12 + lo12 (t - pc)) with t by (pose proof (pair_target pc t); lia).
    replace (pc + 4 + 4) with (pc + 8) by lia. reflexivity. }
  eapply (evtF_step_acc segs RNG Q _ _ []); [reflexivity | | constructor | exact K1].
  rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro _ (Auipc (Z_to_bv 5 rd) (Z_to_bv 20 (hi20 (t - pc)))) 4 HF1
             (auipc_not_ecall rd (t - pc) ltac:(lia)) (auipc_decode rd (t - pc) ltac:(lia))).
  cbv beta iota zeta delta [exec rset with_pc with_regs c_regs c_fregs c_pc c_fcsr c_resv lift_resultF
                       interp_eff_accesses MS_of_core].
  rewrite (is_x0_lit rd Hrd), auipc_target by exact HR. rewrite add_lits. reflexivity.
Qed.

(** Step an [auipc] item and the [IL] item after it (the pair's [addi]). *)
Ltac sstep_pair CA OK HF :=
  lazymatch type of HF with
  | fetch_word ?segs (Z_to_bv 64 (?a + ?k)) = Some (Z_to_bv 32 (auipc_word ?rd (?t - (?a + ?k)))) =>
    let J := fresh "J" in
    let l := code_term OK in
    let i := eval vm_compute in (Z.to_nat (k / 4)) in
    let it := code_item l i in
    pose proof (item_ok_at a l k OK (@eq_refl bool true) : item_okb a k it = true) as J;
    cbn [item_okb] in J;
    apply andb_true_iff in J as [_ J];
    let k4 := eval vm_compute in (k + 4) in
    let HF2 := fresh "HF" in
    lazymatch type of CA with code_at segs a (fill a _) =>
      let i2 := eval vm_compute in (Z.to_nat (k4 / 4)) in
      let it2 := code_item l i2 in
      let wz2 := eval cbv beta iota delta [item_word] in (item_word a k4 it2) in
      pose proof (fetch_item segs a l k4 CA OK (@eq_refl bool true)
                  : fetch_word segs (Z_to_bv 64 (a + k4)) = Some (Z_to_bv 32 wz2)) as HF2
    end;
    eapply (sym_auipc_addi segs _ _ _ _ (a + k) (a + k4) _ _ _ _ rd t _ _ HF HF2 ltac:(lia) ltac:(reflexivity) ltac:(lia)
              ltac:(lia) J);
    clear HF HF2 J; simp_is_x0; simp_regs
  end.

(** * lr / sc at a symbolic address *)

Lemma amo_aligned_lit : forall wd s, 0 <= s < 2^64 -> s mod amo_bytes wd = 0 -> amo_aligned wd (Z_to_bv 64 s) = true.
Proof.
  intros wd s Hs H. unfold amo_aligned. rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia).
  apply Z.eqb_eq. exact H.
Qed.

(** The two decisions of an lr/sc step that a symbolic address leaves open: alignment (from the symbol's
    alignment) and the reservation (the address lr reserved, compared with itself). *)
Ltac amo_decide_sym :=
  repeat match goal with
  | |- context [amo_aligned ?wd (Z_to_bv 64 ?s)] =>
      rewrite (amo_aligned_lit wd s) by (cbn [amo_bytes]; first [assumption | lia]); cbv beta iota delta [negb]
  | |- context [Z.eqb (bv_unsigned ?x) (bv_unsigned ?x)] => rewrite Z.eqb_refl; cbv iota
  end.

Ltac sstep_amo HF :=
  lazymatch type of HF with fetch_word ?segs ?pc = Some (Z_to_bv 32 ?wz) =>
  lazymatch goal with |- evtF ?segs ?RNG ?Q (MS ?R ?F ?pc ?fc ?rv ?m ?ro) =>
    let w := constr:(Z_to_bv 32 wz) in
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with
    | Some (?i, ?sz) =>
      eapply (evtF_step_acc segs RNG);
      [ reflexivity
      | rewrite (stepF_gen segs R F pc fc rv m ro w i sz HF ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity));
        exec_cbv; simp_is_x0; simp_regs; amo_decide_sym; exec_cbv; simp_is_x0; simp_regs; vnorm_for i;
        try solve_load; try solve_store; reflexivity
      | solve_accs
      | simp_regs; vnorm_for i; mem_after_store_opt ];
      clear HF
    | None => fail "undecodable instruction at" pc
    end
  end end.
End SymStep.

Module SymAcc.
(* module SymAcc (shared walk): side goals at section-variable addresses, without lia on the whole context.
   In a walk of one build a GOT load or a load of a runtime cell is at a literal address, and acc_hint_shadow proves it
   in the image range (rng RNG 0x10000 _) by computation.  In a shared walk the address is [X + k], X a section variable
   with a range fact (ZRG: [lo <= X /\ X + margin <= hi]); acc_hint_shadow fails there and solve_acc1 then tries the
   [rng] hypotheses one after another, each with lia on hypotheses chosen from the whole context.
   [acc_zrg] takes the image range and proves the bounds from the range fact alone; [rng_zrg] the same for a
   [rng] side goal (SymLd.ld_rng, solve_rng).  [post_call_sym]: StepF's post_call, whose last step proves
   [0 <= n < 2^64] by lia on the whole context before [n mod 2 = 0] by reflexivity fails on [base + k];
   here SymRet.ret_norm first. *)
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import StepFAndExecF.ExecF StepFAndExecF.StepF.
Import SymRet.
Open Scope Z_scope.

Ltac acc_zrg :=
  lazymatch goal with
  | |- acc_in ?RNG (Z_to_bv 64 ?E, ?n) =>
      let X := leftmost E in is_var X;
      match goal with ZR : (?L <= X /\ X + _ <= _)%Z |- _ =>
        let nz := eval cbv in (Z.of_nat n) in
        lazymatch goal with H : rng RNG L ?len |- _ =>
          apply (rng_acc_litZ' RNG L len E n nz H (@eq_refl Z nz) (@eq_refl bool true));
          clear - ZR; Stdlib.micromega.Lia.lia
        end
      end
  end.

(** The same for a [rng RNG t n] side goal (SymLd's load of a GOT entry or a cell by auipc + ld). *)
Ltac rng_zrg :=
  lazymatch goal with
  | |- rng ?RNG ?t ?n =>
      let X := leftmost t in is_var X;
      match goal with ZR : (?L <= X /\ X + _ <= _)%Z |- _ =>
        lazymatch goal with H : rng RNG L ?len |- _ =>
          apply (rng_sub' RNG L len t n H); clear - ZR; Stdlib.micromega.Lia.lia
        end
      end
  end.

(** StepF's solve_rng after [rng_zrg]. *)
Ltac solve_rng_sym := first [ rng_zrg | solve_rng_body ].

(** StepF's post_call, with SymRet.ret_norm tried first on the return pc. *)
Ltac post_call_sym segs m :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO] | rename PO into MIc ];
  subst ms';
  lazymatch type of MUc with
  | munch _ m ?m' =>
      transport_after_call segs m m' MUc WMc;
      clear MUc WMc;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end;
  try destruct_ands PO;
  try (lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      first [ ret_norm
            | replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) ]
  end).
End SymAcc.
