(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag A_u32 H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s6_stmt SA_A27_s6x_stmt SA_A27_s7_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Section SA27S7Pf.
  Context {rc : runConstT}.

   
  Lemma sa27s7_evtF_eq : forall (RNG : footprint) (Q : machine_state -> Prop) (s s' : machine_state),
    evtF psegsAS RNG Q s -> s = s' -> evtF psegsAS RNG Q s'.
  Proof. intros RNG Q s s' H E. subst s'. exact H. Qed.

  Lemma sa27s7_land_ones_l : forall x, 0 <= x < 2^64 -> Z.land 18446744073709551615 x = x.
  Proof. intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia. Qed.

   
  Ltac sa27_zfix :=
    unfold sa27_kstr, sa27_m5 in *;
    repeat match goal with |- context [?a mod 18446744073709551616] => rewrite (Z.mod_small a 18446744073709551616) by lia end;
    repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
    repeat match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b) end;
    cbv beta iota delta [Z.b2z];
    repeat match goal with |- context [Z.land ?k ?x] =>
      let k' := eval vm_compute in k in tryif constr_eq k k' then fail else change k with k' end;
    repeat match goal with |- context [?a mod 18446744073709551616] => rewrite (Z.mod_small a 18446744073709551616) by lia end;
    rewrite ?sa27s7_land_ones_l, ?Z.land_0_l by lia;
    lia.

   
  Ltac sa27_meq :=
    first [ reflexivity
          | f_equal; try reflexivity;
            try (cbv beta delta [mkR]);
            repeat (match goal with |- TNode _ _ _ = TNode _ _ _ => f_equal | |- Some _ = Some _ => f_equal end);
            try reflexivity;
            try (lazymatch goal with |- Z_to_bv 64 _ = Z_to_bv 64 _ => f_equal; sa27_zfix end) ].

  Lemma sa27_s7n : sa27_s7n_stmt.
  Proof.
    unfold sa27_s7n_stmt.
    intros Q RNG SP S1 fl m F fc x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 FLR MI C64 HS1 S1T FS K.
    pose proof (rw_cells_bound _ _ _ _ C64) as C64B. cbn [cells_size csize Nat.add] in C64B.
    unfold SA27_NOMUT.
    zstep.
    eapply sa27s7_evtF_eq; [exact K| reflexivity].
  Qed.

  Lemma sa27_s7 : sa27_s7_stmt.
  Proof.
    unfold sa27_s7_stmt.
    intros Q RNG SP S1 vA fl kind n md off len mk m F fc x1 x3 x4 x5 x6 x8 x10 x11 x12 x13 x14 x15 x16 x18 x19 x22 x23 x25 x27
      x28 x29 x30 x31 FLR KR NR MD OR LR MKR MI C72 C112 HS1 S1T FS K.
    pose proof (rw_cells_bound _ _ _ _ C72) as C72B. pose proof (rw_cells_bound _ _ _ _ C112) as C112B.
    cbn [cells_size csize Nat.add] in C72B, C112B.
    unfold SA27_JOIN.
    assert (MD3 : md = 0 \/ md = 1 \/ md = 2) by lia.
    zstep. zstep.
    destruct (Z.eq_dec fl 0) as [F0|FN].
    - subst fl. if_true.
      zstep. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      destruct MD3 as [->|[->| ->]]; eapply sa27s7_evtF_eq; (exact K || sa27_meq).
    - brF_f B0. clear B0.
      zstep. zstep. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      destruct MD3 as [->|[->| ->]]; eapply sa27s7_evtF_eq; (exact K || sa27_meq).
  Qed.
End SA27S7Pf.
