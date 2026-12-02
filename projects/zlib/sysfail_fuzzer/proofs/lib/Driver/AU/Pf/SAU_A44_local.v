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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_pc.
Section SA44Local.
  Context {rc : runConstT}.
   
  Lemma sa44_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (SFB + 24) [C1 sb] -> rng RNG (SFB + 24) 1 ->
    (forall m', munch [(SFB + 24, SFB + 25)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 24) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31)
                            FR (wz SA44_ERR2) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA44_RET_GZW) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA44_RET_GZW, SA44_ERR2 in *.
    pose proof (munch_refl [(SFB + 24, SFB + 25)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 3 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma sa44_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 192) [C4 w] ->
    rng RNG (FB + 192) 4 ->
    (forall m', munch [(FB + 192, FB + 196)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (FB + 192) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA44_RET_GZERR) x2 x3 x4 x5 x6 x7 x8 x9 x23 (wz (FB + 192)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (FB + 192)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_gzerror) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 192)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA44_ERR2) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA44_ERR2, SA44_RET_GZERR in *.
    pose proof (munch_refl [(FB + 192, FB + 196)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 4 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma sa44_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 192) [C4 (wz e)] -> rw_cells psegsAUS m (SFB + 24) [C1 sb] ->
    rng RNG (FB + 192) 4 -> rng RNG (SFB + 24) 1 ->
    (forall m', munch [(SFB + 24, SFB + 25)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 24) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA44_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA44_FMT) x22 x24 x25 (wz e)
                                 x16 x17 x18 (wz SFB) x20 (wz (FB + 192)) x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                            FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 (wz (FB + 192)) x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA44_RET_GZERR) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA44_RET_GZERR, SA44_RET_NOTE, SA44_FMT in *.
    pose proof (munch_refl [(SFB + 24, SFB + 25)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 2 zstep.
     
    let u := eval cbv in (2^64 - 8) in
    try replace (wz (-8)) with (wz u) by (apply bv_eq; reflexivity).
     
    do 8 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    eapply K.
    - eassumption.
    - eassumption.
    - eassumption.
    - lazymatch goal with
      | |- rw_cells psegsAUS ?mx ?p [C1 ?want] =>
        first [ eassumption
              | match goal with
                | H : rw_cells psegsAUS mx ?q [C1 ?got] |- _ =>
                  replace p with q by first [reflexivity | lia];
                  replace want with got by (apply bv_eq; reflexivity); exact H
                end
              | match goal with |- ?G => fail 1 "sa44_note: missing stored shadow byte:" G end ]
      end.
  Qed.
End SA44Local.
