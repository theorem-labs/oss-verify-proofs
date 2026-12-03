(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SA_A11_walk_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From Stdlib Require Import Strings.String.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma sa11_snez : forall r : Z, -2^31 <= r < 2^31 ->
  Z.b2z (0 <? r mod (2^64)) = if r =? 0 then 0 else 1.
Proof.
  intros r R. destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < r mod (2^64)).
  { pose proof (Z.mod_pos_bound r (2^64) ltac:(lia)).
    destruct (Z.eq_dec (r mod (2^64)) 0) as [E|E]; [|lia].
    apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
Qed.

Section SA11Walk2.
  Context {rc : runConstT}.

  Lemma sa11_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 hnv : Z) (rcw : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> 0 <= hnv < 2^64 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 112) [CB 8 (le8 (wz hnv))] -> rng RNG (S1 + 112) 8 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA11_RET_BOUND) x2 x3 x4 x5 x6 x7 x8 (wz S1) x23 x24 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 rcw (wz (hnv mod 256 - 64)) x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_deflateBound) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA11_RET_PEND) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 SB S8 HR MI HC RS K. unfold SA11_RET_PEND, SA11_RET_BOUND in *.

    do 6 zstep.
    rewrite ?lbu_le8_0A.
    try (replace (hnv mod 256 + -64) with (hnv mod 256 - 64) by lia).
    exact K.
  Qed.

  Lemma sa11_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA11_RET_CB) x2 x3 x4 x5 x6 x7 x8 x9 x24 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_compressBound) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA11_RET_BOUND) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA11_RET_BOUND, SA11_RET_CB in *.
    do 3 zstep.
    exact K.
  Qed.

  Lemma sa11_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 FB pend bits : Z) (s0w : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    16 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> 0 <= FB -> FB + 864 <= 2^64 -> FB mod 8 = 0 ->
    (FB + 864 <= S1 - 16 \/ S1 <= FB) ->
    0 <= pend < 2^32 -> -2^31 <= bits < 2^31 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (FB + 496) [C4 (wz pend)] -> rw_cells psegsAUS m (FB + 512) [C4 (wz bits)] ->
    rw_cells psegsAUS m (S1 - 16) [C8 s0w] ->
    rng RNG (FB + 496) 4 -> rng RNG (FB + 512) 4 -> rng RNG (S1 - 16) 8 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall m', munch [(S1 - 16, S1 - 8)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (S1 - 16) [C8 x25] ->
       rw_cells psegsAUS m' (FB + 496) [C4 (wz pend)] -> rw_cells psegsAUS m' (FB + 512) [C4 (wz bits)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA11_RET_NOTE) (wz (S1 - 16)) x3 x4 x5 x6 x7 x8 x9 x27 (wz SA11_FMT) x26 x24 x23 x10
                                 (sx32 (wz pend)) (sx32 (wz bits))
                                 x18 x19 x20 (wz (FB + 496)) (wz (FB + 512)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 496)) (wz (FB + 512)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA11_RET_CB) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 SH S8 FB0 FBH FB8 SEP PR BR MI CP CB' CS RP RB RS RIMG K.
    unfold SA11_RET_CB, SA11_RET_NOTE, SA11_FMT in *.
    pose proof (munch_refl [(S1 - 16, S1 - 8)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    do 4 zstep.
    try (replace (S1 + -16) with (S1 - 16) by lia).

    do 8 zstep.
    eapply K; eassumption.
  Qed.

  Lemma sa11_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 r : Z) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> 16 <= S1 -> S1 + 120 <= 2^64 ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if r =? 0 then 0 else 1)) x22 x23 x24 (wz r) x26 x27 x28 x29 x30 x31)
                         FR (wz SA11_TAIL) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz (S1 - 16)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz r) x26 x27 x28 x29 x30 x31)
                         FR (wz SA11_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros RR S0 SH K. unfold SA11_RET_NOTE, SA11_TAIL in *.

    do 2 zstep.
    try (replace (S1 - 16 + 16) with S1 by lia).
    rewrite <- (sa11_snez r RR) in K.

    do 1 zstep.
    exact K.
  Qed.
End SA11Walk2.
