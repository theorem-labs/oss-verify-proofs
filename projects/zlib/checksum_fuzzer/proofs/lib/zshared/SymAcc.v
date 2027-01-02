(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: StepF's access hint, solve_rng and post_call rewritten for addresses that are a
   section variable plus an offset: the bounds from the variable's range fact alone, and ret_norm before post_call's
   last step, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 148-149,
   173-194, 420-436: solve_acc1, solve_rng, post_call), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; acc_zrg and
   rng_zrg take the lower end of the image range from the range fact, so that it can be a section variable. *)
(* Modified by Theorem Labs, 2026-12: solve_rng_sym calls solve_rng_body of LibA/StepF.v in place of a copy of its text,
   which is removed; comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* SymAcc.v (shared walk): side goals at section-variable addresses, without lia on the whole context.
   In a walk of one build a GOT load or a load of a runtime cell is at a literal address, and acc_hint_shadow proves it
   in the image range (rng RNG 0x10000 _) by computation.  In a shared walk the address is [X + k], X a section variable
   with a range fact (ZRG: [lo <= X /\ X + margin <= hi]); acc_hint_shadow fails there and solve_acc1 then tries the
   [rng] hypotheses one after another, each with lia on hypotheses chosen from the whole context.
   [acc_zrg] takes the image range and proves the bounds from the range fact alone; [rng_zrg] the same for a
   [rng] side goal (SymLd.ld_rng, solve_rng).  [post_call_sym]: StepF's post_call, whose last step proves
   [0 <= n < 2^64] by lia on the whole context before [n mod 2 = 0] by reflexivity fails on [base + k];
   here SymRet.ret_norm first. *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import SymRet.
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
