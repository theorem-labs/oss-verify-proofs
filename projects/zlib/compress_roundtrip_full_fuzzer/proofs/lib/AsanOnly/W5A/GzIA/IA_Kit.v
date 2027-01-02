(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): GzIA/IA_Kit.v, source md5                                  *)
(** * GzIA.IA_Kit: small shared pieces of the inflate side's ASan walks (gzio P2a)

    - [ia_shz_rd] / [ia_solve_load_shz]: A.ZA_kit's [shz_rd] / [solve_load_shz] for a live chunk of any size.  The
      stream lies in an owned block (gzio's gz_state, but a call's statement names no particular block), whose size
      need not be a multiple of 8: a granule wholly inside the chunk has shadow 0.
    - [ia_ret_fc]: a function's return with the caller's fcsr; the combined stage's RT_iface [ret_st], body for body.
    IA_Init and IA_End both use them (each has its own [ia_saved], so neither imports the other). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma ia_shz_rd : forall RT (AF : art_facts RT) Σ (m : mem) p n E (a : word), ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  p <= E / 8 * 8 -> E / 8 * 8 + 8 <= p + n -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros RT AF Σ m p n E a HA Hin G0 G ->. change (Z_to_bv 8 0) with z8.
  pose proof (af_live_range RT AF Σ m p n HA Hin) as (P0 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p n HA Hin)) as ACC.
  pose proof (acc_sub asegs m p n (E / 8 * 8) 8 ACC G0 G) as A8.
  assert (SH : bytes_at asegs m (shad E) [z8]).
  { replace (shad E) with (shad (E / 8 * 8)) by (unfold shad; Z.div_mod_to_equations; lia).
    destruct (A8 7 ltac:(lia)) as (b & HB & OK).
    replace (shad (E / 8 * 8 + 7)) with (shad (E / 8 * 8)) in HB by (unfold shad; Z.div_mod_to_equations; lia).
    assert (Eb : b = z8).
    { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H1 & H2)]; [exact H0|].
      replace ((E / 8 * 8 + 7) mod 8) with 7 in H2 by (Z.div_mod_to_equations; lia). lia. }
    subst b. exact HB. }
  apply (u8ro_read asegs m (shad E) [z8] 0 z8); [exact SH| reflexivity| lia|].
  unfold wa, shad. rewrite Z.shiftr_div_pow2 by lia. f_equal. change (2 ^ 3) with 8. lia.
Qed.

Ltac ia_shz_sc := first [ reflexivity | lia | (Z.div_mod_to_equations; lia) ].
Ltac ia_solve_load_shz :=
  match goal with
  | |- context [ov_read_bytes asegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      match goal with
      | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono asegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m,
        WM : wmono asegs ?m0 m, IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
          rewrite (ia_shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) IN) by ia_shz_sc
      | AF : art_facts ?RT, HA : ART ?RT ?Σ m, IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
          rewrite (ia_shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA IN) by ia_shz_sc
      end
  end; fold_lit_load; load_post.

(** A function's return with the caller's fcsr (PGzlookOkA's [glA_ret_fc]); the gz contracts' post asks [frm0] of
    the returned fcsr. *)
Definition ia_ret_fc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (fc : bv 32) (m' : mem)
    (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) fc None m' (seg_rom asegs).

Lemma ia_ret_fc_ret_st : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms,
  ia_ret_fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms ->
  ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms.
Proof. intros until ms. intros H. exact H. Qed.
