(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.

Definition shadow_cells (tag : Z) : list cell :=
  map (fun z => C1 (Z_to_bv 8 z)) (repeat tag 14 ++ repeat (-14) 4 ++ repeat tag 6).

Lemma driver_shadow_slice :
  firstn 24 (skipn 68 sau_ds_shcells) = shadow_cells (-8).
Proof. reflexivity. Qed.

Definition complete_shadow (tag : Z) : list cell :=
  firstn 68 sau_ds_shcells ++ shadow_cells tag ++ skipn 92 sau_ds_shcells.

Lemma closed_shadow : complete_shadow (-8) = sau_ds_shcells.
Proof. reflexivity. Qed.

Lemma shadow_segments m sh tag :
  rw_cells psegsAUS m sh (complete_shadow tag) <->
  rw_cells psegsAUS m sh (firstn 68 sau_ds_shcells) /\
  rw_cells psegsAUS m (sh + 68) (shadow_cells tag) /\
  rw_cells psegsAUS m (sh + 92) (skipn 92 sau_ds_shcells).
Proof.
  unfold complete_shadow. rewrite !Startup_kit.rw_cells_app.
  change (Z.of_nat (cells_size (firstn 68 sau_ds_shcells))) with 68.
  change (Z.of_nat (cells_size (shadow_cells tag))) with 24.
  replace (sh + 68 + 24) with (sh + 92) by lia. reflexivity.
Qed.

Lemma change_shadow m mx sh before after :
  rw_cells psegsAUS m sh (complete_shadow before) ->
  munch [(sh + 68, sh + 92)] m mx -> wmono psegsAUS m mx ->
  rw_cells psegsAUS mx (sh + 68) (shadow_cells after) ->
  rw_cells psegsAUS mx sh (complete_shadow after).
Proof.
  rewrite !shadow_segments. intros (left & _ & right) kept mono edited.
  split.
  - eapply rw_cells_transport; [exact left | exact kept | exact mono |].
    change (disjoint_from [(sh+68, sh+92)] sh 68). cbn [disjoint_from fst snd]; intuition lia.
  - split; [exact edited |].
    eapply rw_cells_transport; [exact right | exact kept | exact mono |].
    change (disjoint_from [(sh+68, sh+92)] (sh+92) 16). cbn [disjoint_from fst snd]; intuition lia.
Qed.

Section Shadow.
  Context {rc : runConstT}.
  Variable sh : Z.
  Variables (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word).
  Variables (fr : bvmap 5 word) (fc : bv 32).
  Local Notation wz z := (Z_to_bv 64 z).
  Local Definition point (off : Z) (x10 : word) (m : word -> option byte) :=
    MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz sh)
            x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       fr (wz (AddrAUS.f_dsl_step + off)) fc None m (seg_rom psegsAUS).

  Lemma open_locals (R : footprint) (Q : machine_state -> Prop) m (x10 : word) :
    0 <= sh -> sh + 92 <= 2^47 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (sh + 68) (shadow_cells (-8)) -> rng R (sh + 68) 24 ->
    (forall m', munch [(sh+68,sh+92)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (sh + 68) (shadow_cells 0) ->
       evtF psegsAUS R Q (point 0x139c x10 m')) ->
    evtF psegsAUS R Q (point 0x134c x10 m).
  Proof.
    intros low high MI cells room K. unfold point in *.
    pose proof (munch_refl [(sh+68,sh+92)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    cbn [shadow_cells map repeat app] in cells.
    do 20 (zstep; try rewrite le1_Z; try mem_after_store).
    apply K; assumption.
  Qed.

  Lemma close_locals (R : footprint) (Q : machine_state -> Prop) m (x10 : word) :
    0 <= sh -> sh + 92 <= 2^47 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (sh + 68) (shadow_cells 0) -> rng R (sh + 68) 24 ->
    (forall m', munch [(sh+68,sh+92)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (sh + 68) (shadow_cells (-8)) ->
       evtF psegsAUS R Q (point 0x3c1c (wz (-8)) m')) ->
    evtF psegsAUS R Q (point 0x3e24 x10 m).
  Proof.
    intros low high MI cells room K. unfold point in *.
    pose proof (munch_refl [(sh+68,sh+92)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    cbn [shadow_cells map repeat app] in cells.
    zstep. do 20 (zstep; try rewrite le1_Z; try mem_after_store). zstep.
    apply K; assumption.
  Qed.
End Shadow.
