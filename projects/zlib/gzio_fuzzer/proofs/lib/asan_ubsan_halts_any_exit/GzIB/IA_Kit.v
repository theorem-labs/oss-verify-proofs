(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zl_dreset9.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 41 of its 50 lines of code are new or changed and 301 lines of the source are left out. *)
(* the B twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzIA/IA_Kit.v (with [ia_land7_mod8] / [ia_al8] for the
   both image's UBSan alignment checks). *)
(** * GzIB.IA_Kit: small shared pieces of the inflate side's ASan walks

    - [ia_shz_rd] / [ia_solve_load_shz]: A.ZA_kit's [shz_rd] / [solve_load_shz] for a live chunk of any size.  The
      stream lies in an owned block (gzio's gz_state, but a call's statement names no particular block), whose size
      need not be a multiple of 8: a granule wholly inside the chunk has shadow 0.
    - [ia_ret_fc]: a function's return with the caller's fcsr; the combined stage's RT_iface [ret_st], body for body.
    The init and end walks both use them (each has its own [ia_saved], so neither imports the other). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface Zh_kit ZA_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma ia_shz_rd : forall RT (AF : art_facts RT) Σ (m : mem) p n E (a : word), ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  p <= E / 8 * 8 -> E / 8 * 8 + 8 <= p + n -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros RT AF Σ m p n E a HA Hin G0 G ->. change (Z_to_bv 8 0) with z8.
  pose proof (af_live_range RT AF Σ m p n HA Hin) as (P0 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p n HA Hin)) as ACC.
  pose proof (acc_sub bsegs m p n (E / 8 * 8) 8 ACC G0 G) as A8.
  assert (SH : bytes_at bsegs m (shad E) [z8]).
  { replace (shad E) with (shad (E / 8 * 8)) by (unfold shad; Z.div_mod_to_equations; lia).
    destruct (A8 7 ltac:(lia)) as (b & HB & OK).
    replace (shad (E / 8 * 8 + 7)) with (shad (E / 8 * 8)) in HB by (unfold shad; Z.div_mod_to_equations; lia).
    assert (Eb : b = z8).
    { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H1 & H2)]; [exact H0|].
      replace ((E / 8 * 8 + 7) mod 8) with 7 in H2 by (Z.div_mod_to_equations; lia). lia. }
    subst b. exact HB. }
  apply (u8ro_read bsegs m (shad E) [z8] 0 z8); [exact SH| reflexivity| lia|].
  unfold wa, shad. rewrite Z.shiftr_div_pow2 by lia. f_equal. change (2 ^ 3) with 8. lia.
Qed.

Ltac ia_shz_sc := first [ reflexivity | lia | (Z.div_mod_to_equations; lia) ].
Ltac ia_solve_load_shz :=
  match goal with
  | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      match goal with
      | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono bsegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m,
        WM : wmono bsegs ?m0 m, IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
          rewrite (ia_shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) IN) by ia_shz_sc
      | AF : art_facts ?RT, HA : ART ?RT ?Σ m, IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
          rewrite (ia_shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA IN) by ia_shz_sc
      end
  end; fold_lit_load; load_post.

(** The both image's UBSan alignment checks ([and rX,rY,7; bnez rX]): an 8-aligned value's low bits. *)
Lemma ia_land7_mod8 : forall a, a mod 8 = 0 -> Z.land a 7 = 0.
Proof. intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.
Ltac ia_al8 X := rewrite (ia_land7_mod8 X) by (Z.div_mod_to_equations; lia).

(** A function's return with the caller's fcsr ([glA_ret_fc] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzA/PGzlookOkA.v); the gz contracts' post asks [frm0] of
    the returned fcsr. *)
Definition ia_ret_fc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (fc : bv 32) (m' : mem)
    (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) fc None m' (seg_rom bsegs).

