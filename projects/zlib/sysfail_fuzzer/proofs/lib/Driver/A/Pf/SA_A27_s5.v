(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SA_A27_s5 to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/AsanW/F_rsrvshadow.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag A_u32 H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s2_stmt SA_A27_s4_stmt SA_A27_s5_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Section SA27S5Pf.
  Context {rc : runConstT}.

   
  Lemma sa27s5_evtF_eq : forall (RNG : footprint) (Q : machine_state -> Prop) (s s' : machine_state),
    evtF psegsAS RNG Q s -> s = s' -> evtF psegsAS RNG Q s'.
  Proof. intros RNG Q s s' H E. subst s'. exact H. Qed.

   
  Lemma sa27s5_remu_lit : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
    mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
  Proof.
    intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
    replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
    apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
  Qed.

  Lemma sa27_s5 : sa27_s5_stmt.
  Proof.
    unfold sa27_s5_stmt.
    intros Q RNG SP S1 vA n l16 cp pv nn m F fc w40 x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x26 x27 x28
      x29 x30 x31 NR LR CR PR NNR MI C40 HS1 S1T FS K0 K.
    pose proof (rw_cells_bound _ _ _ _ C40) as C40B. cbn [cells_size csize Nat.add] in C40B.
    pose proof (munch_refl [(S1 + 40, S1 + 56)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold SA27_RET_ZAL.
    zstep.
    destruct (Z.eq_dec cp 0) as [CZ|CNZ].
    - subst cp. if_true.
      eapply sa27s5_evtF_eq; [exact (K0 eq_refl)| reflexivity].
    - brF_f B0. clear B0.
      zstep. rewrite (sa27s5_remu_lit l16 n) by lia.
      zstep. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply sa27s5_evtF_eq; [eapply (K CNZ mm)| ] end.
      + exact C40.
      + exact MU.
      + exact WM.
      + exact MI.
      + reflexivity.
  Qed.
End SA27S5Pf.
