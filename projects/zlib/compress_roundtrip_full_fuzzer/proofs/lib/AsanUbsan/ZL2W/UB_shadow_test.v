(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_shadow_test — ASan's test of a four-byte access, crossed once for every value of the shadow byte

      Before it reads or writes four bytes at a, ASan's code loads the shadow byte b of a.  If b is 0 it goes on;
      otherwise a slow path compares b with (a & 7) + 3 and goes on or reports.  A walk that knows only that b lets the
      access pass ([okb]) need not go through the values of b:

        [load_sh]    the load of b, which stays a variable;
        [chk j pc]   both ways through the test, from the branch on b to pc, where they meet; the register with key j
                     (register number + 1) is lost. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation psegs := RtImageB.rtb_psegs.

Lemma byte_rng : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. change (2 ^ Z.of_N 8) with 256 in *.
  lia. Qed.

(** signed comparisons of small values *)
Lemma sg64 : forall x, 0 <= x < 2 ^ 63 -> bv_signed (wz x) = x.
Proof.
  intros x H. unfold bv_signed. rewrite (unsigned_lit x) by lia. apply bv_swrap_small.
  unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64 / 2) with (2 ^ 63). lia.
Qed.

(** the shadow byte b lets the four bytes at a pass *)
Definition okb (b : byte) (a : Z) : Prop := bv_unsigned b = 0 \/ a mod 8 + 3 < bv_unsigned b < 8.

Lemma sxb_small : forall b : byte, bv_unsigned b < 8 -> sxb b = wz (bv_unsigned b).
Proof.
  intros b H. pose proof (byte_rng b) as Hb. unfold sxb, sext. f_equal. unfold bv_signed.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 8 / 2) with 128. lia.
Qed.

Lemma chk_ok : forall a b, 0 <= a -> okb b a -> negb (bv_eqb (sxb b) (wz 0)) = true ->
  bv_lts (wz (Z.land a 7 + 3)) (sxb b) = true.
Proof.
  intros a b Ha OK K. pose proof (byte_rng b) as Hb. pose proof (Z.mod_pos_bound a 8 ltac:(lia)) as Hm.
  rewrite sxb_small in * by (destruct OK; lia). change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
  change (2 ^ 3) with 8.
  destruct OK as [E|OK]; [rewrite E in K; vm_compute in K; discriminate|].
  unfold bv_lts. rewrite !sg64 by lia. apply Z.ltb_lt. lia.
Qed.

Ltac chk j pc :=
  match goal with
  | OK : dfact (okb ?b ?a) |- evt ?sg ?Q (MS ?R ?F _ ?fc ?o ?m ?rom) =>
      lazymatch R with context [sxb b] => idtac end;
      apply (evt_cut sg (fun ms => exists x : word, ms = MS (tset j x R) F (wz pc) fc o m rom) Q);
      [ let K := fresh "K" in let K2 := fresh "K" in zstep; if_cases K;
        [ do 3 zstep; if_cases K2;
          [ apply evt_done; eexists; reflexivity
          | exfalso; rewrite (chk_ok a b ltac:(lia) OK K) in K2; discriminate K2 ]
        | apply evt_done; eexists; reflexivity ]
      | let x := fresh "x" in intros ? (x & ->); cbn [tset]; clear OK;
        try match goal with RB : ro_cells _ _ _ [C1 b] |- _ => clear RB end ]
  end.

Ltac load_sh :=
  match goal with
  | |- context [ov_read_bytes psegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      match goal with
      | H : ro_cells psegs m (Z.shiftr E 3 + SHB) [C1 ?b] |- _ => is_var b;
          rewrite (sh_rd1 psegs m E b (Z_to_bv 64 (Z.shiftr E 3 + SHB)) H eq_refl)
      end
  end; load_post.
