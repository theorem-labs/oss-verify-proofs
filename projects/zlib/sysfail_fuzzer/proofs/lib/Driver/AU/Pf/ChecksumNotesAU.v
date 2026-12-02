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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Ltac rnf26 m S1 :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac "noWM"];
    first [lazymatch goal with H : rw_cells psegsAUS mx (S1 + 16) _ |- _ => rename H into FR1 end | idtac "noFR"]
  end.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A26_walk.
Lemma checksum_agreement a az c cz ac cc cg :
  0 <= a -> 0 <= az -> 0 <= c -> 0 <= cz -> 0 <= ac -> 0 <= cc -> 0 <= cg ->
  Z.b2z (Z.lor (Z.lor (Z.lor (Z.lor (Z.lxor a az) (Z.lxor c cz)) (Z.lxor a ac)) (Z.lxor c cc))
                (Z.lxor c cg) <? 1)
  = if ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool then 1 else 0.
Proof. rewrite <- Z.lor_assoc. apply SA_A26_walk.agree26A_flag. Qed.

Section Notes.
  Context {rc : runConstT}.
  Lemma note_1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 a a1r ac az c cc cg cut cz n vA : Z) (w24 w32 w40 w48 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 (wz ac); C8 w24; C8 w32; C8 w40; C8 w48; C8 (wz cz); C8 (wz c); C8 (wz az); C8 (wz a); C8 (wz vA)] -> rng RNG (S1 + 16) 80 ->
    0 <= a < 2^64 -> 0 <= az < 2^64 -> 0 <= c < 2^64 -> 0 <= cz < 2^64 -> 0 <= ac < 2^64 -> 0 <= cc < 2^64 -> 0 <= cg < 2^64 ->
    (forall m', munch [(S1 + 16, S1 + 96)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (S1 + 16) [C8 (wz ac); C8 (wz a1r); C8 w32; C8 w40; C8 w48; C8 (wz cz); C8 (wz c); C8 (wz az); C8 (wz a); C8 (wz vA)] ->
     evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2d24))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
           (wz vA) (wz AddrAUS.d___str__75) (wz n) (wz cut) (wz a) (wz c) (wz (if ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool then 1 else 0)) x17 x18 x19
           x20 (wz vA) (wz az) (wz cz) (wz ac) (wz cg) x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
           (wz cg) x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 (wz cc) (wz cut) (wz a1r) x24 (wz n) x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2cc4))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF AR AZ CR CZ AC CC CG K.
    pose proof (munch_refl [(S1 + 16, S1 + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 19 zstep. rewrite (checksum_agreement a az c cz ac cc cg) by lia.
    do 5 zstep. rnf26 m S1. eapply K; [exact MU1|exact WM1|exact MI1|exact FR1].
  Qed.

  Lemma note_2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 a1r a2r ac az vA : Z) (w16 w32 w40 w56 w64 w72 w80 w88 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 w16; C8 (wz a1r); C8 w32; C8 w40; C8 (wz a2r); C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] -> rng RNG (S1 + 16) 80 ->
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2d44))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
           (wz vA) (wz AddrAUS.d___str__76) (wz az) (wz a1r) (wz a2r) (wz ac) x16 x17 x18 x19
           x20 (wz vA) (wz az) x23 (wz ac) x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 (wz vA) (wz az) x23 (wz ac) x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2d24))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF K.
    do 8 zstep. exact K.
  Qed.

  Lemma note_3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (S1 c1r c2r cc cg cz gen vA : Z) (w16 w24 w48 w56 w64 w72 w80 w88 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 16) [C8 w16; C8 w24; C8 (wz cc); C8 (wz gen); C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88] -> rng RNG (S1 + 16) 80 ->
    evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2d6c))) x2 x3 x4 x5 x6 x7 x8 (wz S1)
           (wz vA) (wz AddrAUS.d___str__77) (wz cz) (wz c1r) (wz c2r) (wz cc) (wz gen) (wz cg) x18 x19
           x20 (wz vA) x22 (wz cz) x24 (wz cg) (wz c1r) (wz c2r) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 (wz vA) x22 (wz cz) x24 (wz cg) (wz c1r) (wz c2r) x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step + 0x2d44))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SL SH SA MI FW RF K.
    do 10 zstep. exact K.
  Qed.
End Notes.
