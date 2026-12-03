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

Definition SA48_RET_PF : Z := (addr! (AddrAUS.f_dsl_step + 0x3d50)).
Definition SA48_ERR2 : Z := (addr! (AddrAUS.f_dsl_step + 0x3d5c)).
Definition SA48_RET_GZERR : Z := (addr! (AddrAUS.f_dsl_step + 0x3d6c)).
Definition SA48_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0x3d94)).
Definition SA48_NFMT : Z := AddrAUS.d___str__113.

Ltac rn48A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section Walk.
  Context {rc : runConstT}.

   
  Lemma sa48_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (SFB + 16) [C1 sb] -> rng RNG (SFB + 16) 1 ->
    (forall m', munch [(SFB + 16, SFB + 17)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 16) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11
                x12 x13 x14 x15 x16 x17 x18 (wz SFB) x20 x21
                x22 x23 x24 x10 x26 x27 x28 x29 x30 x31) FR (wz SA48_ERR2) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                x12 x13 x14 x15 x16 x17 x18 (wz SFB) x20 x21
                x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA48_RET_PF) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA48_RET_PF, SA48_ERR2 in *.
    pose proof (munch_refl [(SFB + 16, SFB + 17)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    do 3 zstep.
    rn48A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 16) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "ERR1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x21 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 128) [C4 w] ->
    rng RNG (FB + 128) 4 ->
    (forall m', munch [(FB + 128, FB + 132)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (FB + 128) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_GZERR) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz (FB + 128))
                x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_gzerror) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                x22 x23 (wz (FB + 128)) x25 x26 x27 x28 x29 x30 x31) FR (wz SA48_ERR2) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA48_ERR2, SA48_RET_GZERR in *.
    pose proof (munch_refl [(FB + 128, FB + 132)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    do 4 zstep.
    rn48A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (FB + 128) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "ERR2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa48_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x21 x23 x25 x26 x20 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 128) [C4 (wz e)] -> rw_cells psegsAUS m (SFB + 16) [C1 sb] ->
    rng RNG (FB + 128) 4 -> rng RNG (SFB + 16) 1 ->
    (forall m', munch [(SFB + 16, SFB + 17)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 16) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA48_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA48_NFMT)
                x21 x23 x25 (wz e) x16 x17 x18 (wz SFB) x20 x21
                x22 x23 (wz (FB + 128)) x25 x26 (wz vA) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                x12 x13 x14 x15 x16 x17 x18 (wz SFB) x20 x21
                x22 x23 (wz (FB + 128)) x25 x26 (wz vA) x28 x29 x30 x31) FR (wz SA48_RET_GZERR) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA48_RET_GZERR, SA48_RET_NOTE, SA48_NFMT in *.
    pose proof (munch_refl [(SFB + 16, SFB + 17)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    do 2 zstep.

    replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity).
    do 8 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn48A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 16) _ |- _ => rename H into C1 end | idtac "noC"] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in C1 | rewrite E8b in C1 | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "NOTEGOAL"; match type of C1 with ?T => idtac "C1:" T end; fail 1].
  Qed.

End Walk.
