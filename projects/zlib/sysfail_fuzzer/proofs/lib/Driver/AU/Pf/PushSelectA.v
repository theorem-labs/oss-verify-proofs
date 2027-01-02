(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Definition input_page := AddrAUS.p_dsl_step__1df8.
Definition output_page := AddrAUS.p_dsl_step__1e0c.
Definition staged : Z := addr! (AddrAUS.f_dsl_step + 0x1e2c).

Section Select.
Context {rc : runConstT}.
Variables (R : footprint) (Q : machine_state -> Prop) (m : mem) (fr : bvmap 5 word) (fc : bv 32).
Variables (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17
           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word).
Let point ra a0 a1 a2 a3 s5 s6 s7 s8 s9 pc :=
  MS (mkR ra x2 x3 x4 x5 x6 x7 x8 x9 a0 a1 a2 a3 x14 x15 x16 x17
          x18 x19 x20 s5 s6 s7 s8 s9 x26 x27 x28 x29 x30 x31) fr (wz pc) fc None m (seg_rom psegsAUS).

Lemma scratch pv sin sout :
  0 <= pv < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz sin)] ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz sout)] ->
  ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (pv = 0 -> evtFA psegsAUS R Q
    (point x1 (wz pv) x11 x12 x13 (wz 2) x22 x23 x24 x25 SAU_DEPI)) ->
  (pv <> 0 -> sin = 0 -> evtFA psegsAUS R Q
    (point x1 (wz pv) (wz sin) x12 x13 (wz 2) x22 (wz input_page) x24 x25 SAU_DEPI)) ->
  (pv <> 0 -> sin <> 0 -> sout = 0 -> evtFA psegsAUS R Q
    (point x1 (wz sout) (wz sin) x12 x13 (wz 2) (wz pv) (wz input_page) x24 (wz output_page) SAU_DEPI)) ->
  (pv <> 0 -> sin <> 0 -> sout <> 0 -> evtFA psegsAUS R Q
    (point (wz staged) x27 (wz sin) (wz 8192) (wz 1) (wz 2) (wz pv) (wz input_page) x24 (wz output_page) AddrAUS.f_stage_bytes)) ->
  evtFA psegsAUS R Q (point x1 (wz pv) x11 x12 x13 x21 x22 x23 x24 x25 PushEntryA.returned).
Proof.
  intros ptr input output mi in_cell out_cell image missing no_input no_output stage.
  unfold point, input_page, output_page, staged, PushEntryA.returned, SAU_DEPI in *.
  zrun_brA. destruct (Z.eq_dec pv 0) as [null|live].
  - subst pv. brF_f B. zstep. exact (missing eq_refl).
  - brF_t B. clear B. zrun_brA. destruct (Z.eq_dec sin 0) as [null|has_input].
    + subst sin. brF_f B. zstep. exact (no_input live eq_refl).
    + brF_t B. clear B. zrun_brA. destruct (Z.eq_dec sout 0) as [null|has_output].
      * subst sout. brF_f B. zstep. exact (no_output live has_input eq_refl).
      * brF_t B. specialize (stage live has_input has_output). zrun_toA stage.
Qed.
End Select.
