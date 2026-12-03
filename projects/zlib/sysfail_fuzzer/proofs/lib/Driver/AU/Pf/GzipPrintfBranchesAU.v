(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A48_walk.
Definition SA48_SW : Z := (addr! (AddrAUS.f_dsl_step + 0xcbc)).
Definition SA48_F0 : Z := (addr! (AddrAUS.f_dsl_step + 0xce8)).
Definition SA48_F1 : Z := (addr! (AddrAUS.f_dsl_step + 0x3ce0)).
Definition SA48_F2 : Z := (addr! (AddrAUS.f_dsl_step + 0x3ca4)).
Definition SA48_F3 : Z := (addr! (AddrAUS.f_dsl_step + 0x3cb4)).
Definition SA48_F4 : Z := (addr! (AddrAUS.f_dsl_step + 0x3c94)).
Definition SA48_F5 : Z := (addr! (AddrAUS.f_dsl_step + 0x3cf8)).
Definition SA48_F6 : Z := (addr! (AddrAUS.f_dsl_step + 0x3d1c)).
Definition SA48_F7 : Z := (addr! (AddrAUS.f_dsl_step + 0x3cc8)).
Definition SA48_F8 : Z := (addr! (AddrAUS.f_dsl_step + 0x3d38)).
Definition SA48_RET_PFA : Z := (addr! (AddrAUS.f_dsl_step + 0x3cf4)).
Definition SA48_RET_PFB : Z := (addr! (AddrAUS.f_dsl_step + 0x3d18)).
Definition SA48_RET_PF : Z := (addr! (AddrAUS.f_dsl_step + 0x3d50)).
Definition SA48_ASTR : Z := AddrAUS.d_sc_astr.
Definition JT48A : list byte :=
  Eval vm_compute in
    map (fun i => match seg_rom psegsAUS (wa (AddrAUS.a_dsl_step_8 + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
        (seq 0 32).
Lemma jt48A_bytes : forall m, mem_inv psegsAUS m -> bytes_at psegsAUS m AddrAUS.a_dsl_step_8 JT48A.
Proof.
  intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma jt48A_read : forall m (k : Z), mem_inv psegsAUS m -> 0 <= k < 8 ->
  ov_read_bytes psegsAUS m (wa (AddrAUS.a_dsl_step_8 + 4 * k)) 4 = Some (firstn 4 (skipn (Z.to_nat (4 * k)) JT48A)).
Proof.
  intros m k MI Hk.
  pose proof (bytes_at_ov_read psegsAUS m AddrAUS.a_dsl_step_8 JT48A (Z.to_nat (4 * k)) 4 (jt48A_bytes m MI)) as R.
  rewrite Z2Nat.id in R by lia. apply R. cbn [length JT48A]. lia.
Qed.

Section Dispatch.
  Context {rc : runConstT}.
  Ltac swk48A m MI k Kk :=
    let B := fresh "B" in brF_t B; try clear B;
    let RD := fresh "RD" in pose proof (jt48A_read m k MI ltac:(lia)) as RD; vm_compute in RD;
    do 7 zstep; apply Kk; reflexivity.

  Lemma sa48_sw : forall (Q : machine_state -> Prop) (RNG : footprint) (f FB : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= f < 9 -> 0 <= FB < 2^47 -> mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (f = 0 -> forall y10 y11 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz f) x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F0) fc None m (seg_rom psegsAUS))) ->
    (f = 1 -> forall y10 y11 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz f) x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F1) fc None m (seg_rom psegsAUS))) ->
    (f = 2 -> forall y10 y11 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz f) x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F2) fc None m (seg_rom psegsAUS))) ->
    (f = 3 -> forall y10 y11 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz f) x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F3) fc None m (seg_rom psegsAUS))) ->
    (f = 4 -> forall y10 y11 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz f) x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F4) fc None m (seg_rom psegsAUS))) ->
    (f = 5 -> forall y10 y11 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz f) x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F5) fc None m (seg_rom psegsAUS))) ->
    (f = 6 -> forall y10 y11 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz f) x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F6) fc None m (seg_rom psegsAUS))) ->
    (f = 7 -> forall y10 y11 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz f) x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F7) fc None m (seg_rom psegsAUS))) ->
    (f = 8 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 7) x11 x12 x13 x14 x15 x16 x17
                                        (wz FB) x19 x20 (wz f) x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31)
                                   FR (wz SA48_F8) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 (wz f) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_SW) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros FR9 FB0 MI RIMG K0 K1 K2 K3 K4 K5 K6 K7 K8.
    unfold SA48_SW, SA48_F0, SA48_F1, SA48_F2, SA48_F3, SA48_F4, SA48_F5, SA48_F6, SA48_F7, SA48_F8 in *.
    zstep. zstep. zstep.
    assert (FC : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5 \/ f = 6 \/ f = 7 \/ f = 8) by lia.
    destruct FC as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]].
    - swk48A m MI 0 K0.
    - swk48A m MI 1 K1.
    - swk48A m MI 2 K2.
    - swk48A m MI 3 K3.
    - swk48A m MI 4 K4.
    - swk48A m MI 5 K5.
    - swk48A m MI 6 K6.
    - swk48A m MI 7 K7.
    - brF_f B; try clear B. zstep. exact (K8 eq_refl).
  Qed.

  Lemma sa48_f0 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAUS.d___str__104) (wz (bv_swrap 32 n))
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F0) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F0, SA48_RET_PFA in *.
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F0GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_f1 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAUS.d___str__105) (wz (bv_swrap 32 n))
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F1) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F1, SA48_RET_PFA in *.
    do 5 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_f2 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAUS.d___str__106) (wz (bv_swrap 32 n))
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F2) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F2, SA48_RET_PFA in *.
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_f3 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAUS.d___str__107) x26
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F3) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F3, SA48_RET_PFA in *.
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F3GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_f4 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAUS.d___str__108) (wz (n mod 256))
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F4) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F4, SA48_RET_PFA in *.
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    rewrite (SA_A48_walk.land255A48 n) by lia.
    first [exact K | idtac "F4GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_f5 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_PFB) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAUS.d___str__109) (wz (bv_swrap 32 n))
                              (wz (Z.shiftr n 8 mod 256)) (wz (Z.shiftr n 16)) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n)
                              x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F5) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F5, SA48_RET_PFB in *.
    do 8 zstep.
    repeat rewrite Z.add_0_r.
    first [rewrite (SA_A48_walk.byte1_48B n NR) | rewrite (SA_A48_walk.byte1_48A n NR)
          | idtac "F5PRE"; match goal with |- ?G => idtac G end; fail 1].
    first [exact K | idtac "F5GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_f6 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_PF) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAUS.d___str__110) x23 (wz SA48_ASTR)
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F6) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F6, SA48_RET_PF, SA48_ASTR in *.
    do 8 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F6GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_f7 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_PF) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAUS.d___str__111) x26 x26
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F7) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F7, SA48_RET_PF in *.
    do 7 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F7GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_f8 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_PF) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAUS.d___str__112) (wz (bv_swrap 32 n))
                              (wz (bv_swrap 32 n)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F8) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F8, SA48_RET_PF in *.
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F8GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_j1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_PF) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_PFA) fc None m (seg_rom psegsAUS)).
  Proof. intros until x31. intros K. unfold SA48_RET_PFA, SA48_RET_PF in *. zstep. exact K. Qed.
  Lemma sa48_j2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_PF) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_PFB) fc None m (seg_rom psegsAUS)).
  Proof. intros until x31. intros K. unfold SA48_RET_PFB, SA48_RET_PF in *. zstep. exact K. Qed.

End Dispatch.
