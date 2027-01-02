(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the lemmas it_lx_dists, lx_loop and it_lx_intro, which no proof uses, are taken
   out. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg ZIface InflateState Inftrees ModelRel ItDefs ItGen.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ItMath ItSort ItSimPre ItSim1 ItSim2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableModel.
Local Open Scope Z_scope.

Fixpoint it_lx (n : nat) (x : ItCtx) (st : ItSt) : Prop :=
  match n with
  | O => True
  | S n' => ((x_ty x = LENS -> arr_get (t_work st) (t_sym st) < 286) /\
             (x_ty x = CODES -> arr_get (t_work st) (t_sym st) < 19)) /\
            match it_step x st with ItCont st' => it_lx n' x st' | _ => True end
  end.

Lemma it_lx_S : forall n x st, it_lx (S n) x st =
  (((x_ty x = LENS -> arr_get (t_work st) (t_sym st) < 286) /\
    (x_ty x = CODES -> arr_get (t_work st) (t_sym st) < 19)) /\
   match it_step x st with ItCont st' => it_lx n x st' | _ => True end).
Proof. reflexivity. Qed.
