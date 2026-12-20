(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From stdpp.bitvector Require Import definitions.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatExec S8.CatSim S8.StoreOk S8.Hoare S8.ShapeAlg S8.SpinAlg S8.AsanAcct S8.HeapIface S8.HeapIfaceA S9.IcptIfaceAB0 S8.L5Defs S8.L5Core S8.L5CoreKit S8.L5KnA S8.L5LazyA S9.L5DefsAB0 S9.asan.L5CoreAB0S9 S9.asan.L5StepARB0S9.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PmLayout PmLayoutA.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PmModel S8.PmStatics S8.PmStaticsA S8.HeapIfaceAEx S9.PmSpecsA S9.PmSpecsAX S9.PeSpecsAb S8.PnStatics.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PeCLayoutB.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.S9 Require Import PeCModelA PeCSpecsA PeCSpecsAb PeSpecsBXJ PeStepAB0 PeBEmbKitJ PeBSlowMsE PeBSlowMsGStmts PeBSlowMsG1 PeBSlowMsG2.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module PMBSLMS.
Section WithHeap.
Context {SCFG_P : ScfgP}.
Variables (L : asan_layout) (ar : asan_run) (C : asan_statics_cells) (HI : asan_iface).
Hypothesis LY : PMB.layout L C.
Hypothesis HIok : HAJ.asan_iface_okR L ar C SCFG HI.
Hypothesis EXT : HAJ.asan_ext_ok L ar SCFG HI PMB.EXT.

Theorem slow_ms_ok : PMB.opnew_spec L ar HI -> PMB.opdel_spec L ar HI -> PMBX.slow_ms_spec L ar HI.
Proof.
  intros NEW DEL. unfold PMBX.slow_ms_spec, PMSBX.slow_spec_at.
  intros fx R M model K LBX FF LK Aw cr v b k stk own c sp r HH AM K0 ENT FRS A10 AOV V8 ACCV PRE FULL K10 CELLS CRED KONT.
  cbn [paa_esp_ms PMB.AAD PmLayoutA.AADDR_B] in *.
  destruct CELLS as (p1 & p2 & m & n & A11 & A12 & P14 & P24 & SP1 & SP2 & AG1 & AG2 & SB1 & SB2 & U1 & U2 & RM & RN & ->).
  rewrite L5K.rl10 in A10. rewrite L5K.rl11 in A11. rewrite L5K.rl12 in A12.
  destruct PRE as [(V0 & V8' & V16 & -> & -> & -> & ->) | (VEC & ->)].
  -
    cbn [app] in HH.
    apply (PMBSLMSE.empty L ar C HI LY HIok EXT NEW fx R M model K LBX FF LK Aw cr v sp r p1 p2 m n HH AM K0 ENT A10 AOV V8 ACCV V0 V8' V16
             A11 A12 P14 P24 SB1 SB2 AG1 AG2 U1 U2 RM RN CRED).
    intros fx' R' M' model' LK' Aw' b' RP A0 VEC' ACC' HP MRT INC IA AM' HH'.
    apply (KONT fx' R' M' model' LK' Aw' b' 0 (adebit L cr 32) RP VEC' ACC'); try assumption; try reflexivity.
    all: try (rewrite L5K.rl10; exact A0).
  -
    assert (BIN : In (b, 32 * 2 ^ k) (PM.vec_own b k ++ LBX)) by (left; reflexivity).
    destruct (PMBEK.blk_facts L ar C HI LY HIok _ FF LK cr Aw M _ b (32 * 2 ^ k) HH BIN) as (Bq0 & _).
    assert (Bnz : Z.eqb b 0 = false) by (apply Z.eqb_neq; lia).
    rewrite Bnz in CRED.
    assert (EQ : Z.of_nat (length stk) = 2 ^ k) by (destruct FULL as [X|X]; [unfold PM.vec_own in X; discriminate| exact X]).
    assert (Kr : 0 <= k <= 10) by (destruct VEC as (_ & _ & _ & X & _); lia).
    pose proof ENT as (_ & _ & _ & _ & _ & ASTK & _).
      assert (RP1 : 0 <= p1 < 2 ^ 47).
      { destruct (PMBEK.arg_facts L ar C HI LY HIok _ FF LK cr Aw M _ sp (PMSPA.pm_scr 0) v p1 4 HH
                    ASTK ltac:(unfold PMSPA.pm_scr; lia) AG1 ltac:(lia)) as (Pa0 & Pa1 & _). lia. }
      assert (RP2 : 0 <= p2 < 2 ^ 47).
      { destruct (PMBEK.arg_facts L ar C HI LY HIok _ FF LK cr Aw M _ sp (PMSPA.pm_scr 0) v p2 8 HH
                    ASTK ltac:(unfold PMSPA.pm_scr; lia) AG2 ltac:(lia)) as (Pb0 & Pb1 & _). lia. }
    apply (PMBSLSG1.grow1 L ar C HI LY HIok EXT NEW fx R M model K LBX FF LK Aw cr v b k stk sp r p1 p2 m n HH AM K0 ENT A10 AOV V8 ACCV VEC EQ K10
             A11 A12 P14 P24 SB1 SB2 AG1 AG2 U1 U2 RM RN CRED).
    intros fx6 R6 M6 model6 Aw6 B MID.
    apply (PMBSLSG2.grow2 L ar C HI LY HIok EXT DEL fx6 R M model K LBX FF LK Aw cr v b k stk sp r p1 p2 m n B R6 M6 model6 Aw6 HH K0 ENT AOV V8 EQ Kr
             RP1 RP2 MID).
    intros fx' R' M' model' LK' Aw' b' RP A0 VEC' ACC' HP MRT INC IA AM' HH'.
    apply (KONT fx' R' M' model' LK' Aw' b' (k + 1) (adebit L cr (32 * 2 ^ (k + 1))) RP VEC' ACC'); try assumption; try reflexivity.
    all: try (rewrite Bnz; reflexivity).
    all: try (rewrite L5K.rl10, A0; f_equal; rewrite length_app; cbn [length]; rewrite Nat2Z.inj_add, EQ; lia).
Qed.
End WithHeap.
End PMBSLMS.
