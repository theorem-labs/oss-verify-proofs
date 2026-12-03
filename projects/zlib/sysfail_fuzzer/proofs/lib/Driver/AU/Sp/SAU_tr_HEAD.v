(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a FrameA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NoteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameOcc4SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_keepWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TrHEADSAU.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameOcc4SAU.stack_malloc_occ4 AHEAPa.

  Lemma SAU_hd_shp0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (SB : Z)
      (y1 y2 y3 y4 y5 y6 y7 y8 y9 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    rng RNG SB 128 -> rw_cells psegsAUS m SB (repeat (C1 (Z_to_bv 8 0)) 32) -> mem_inv psegsAUS m ->
    (forall (m' : word -> option byte),
       munch [(SB, SB + 32)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' SB (firstn 32 sau_ds_shcells) ->
       evtF psegsAUS RNG Q (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14)) (Z_to_bv 64 (-13)) (Z_to_bv 64 28)
                  y14 y15 y16 y17 y18 (Z_to_bv 64 SB) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             FR (Z_to_bv 64 (addr! (AddrAUS.f_dsl_step + 0x168))) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14)) (Z_to_bv 64 (-13)) (Z_to_bv 64 (-15))
               y14 y15 y16 y17 y18 (Z_to_bv 64 SB) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          FR (Z_to_bv 64 (addr! (AddrAUS.f_dsl_step + 0xe4))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros Q RNG m SB y1 y2 y3 y4 y5 y6 y7 y8 y9 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc
      RS SHC MI K.
    cbn [repeat] in SHC.
    pose proof (munch_refl [(SB, SB + 32)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    replace (Z_to_bv 64 (-15)) with (Z_to_bv 64 18446744073709551601) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-14)) with (Z_to_bv 64 18446744073709551602) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm; reflexivity).
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    assert (E15 : Z_to_bv 8 18446744073709551601 = Z_to_bv 8 (-15)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E08 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E14 : Z_to_bv 8 18446744073709551602 = Z_to_bv 8 (-14)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite ?E15, ?E08, ?E14 in SHC.
    replace (Z_to_bv 64 18446744073709551608) with (Z_to_bv 64 (-8)) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 18446744073709551602) with (Z_to_bv 64 (-14)) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 18446744073709551603) with (Z_to_bv 64 (-13)) by (apply Z_to_bv_eqm; reflexivity).
    apply K; [exact MU| exact WM| exact MI| exact SHC].
  Qed.

  Lemma SAU_hd_shp1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (SB : Z)
      (y1 y2 y3 y4 y5 y6 y7 y8 y9 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    rng RNG SB 128 -> rw_cells psegsAUS m (SB + 32) (repeat (C1 (Z_to_bv 8 0)) 32) -> mem_inv psegsAUS m ->
    (forall (m' : word -> option byte),
       munch [(SB + 32, SB + 64)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SB + 32) (firstn 32 (skipn 32 sau_ds_shcells)) ->
       evtF psegsAUS RNG Q (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14)) (Z_to_bv 64 (-13)) (Z_to_bv 64 28)
                  y14 y15 y16 y17 y18 (Z_to_bv 64 SB) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             FR (Z_to_bv 64 (addr! (AddrAUS.f_dsl_step + 0x1e8))) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14)) (Z_to_bv 64 (-13)) (Z_to_bv 64 28)
               y14 y15 y16 y17 y18 (Z_to_bv 64 SB) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          FR (Z_to_bv 64 (addr! (AddrAUS.f_dsl_step + 0x168))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros Q RNG m SB y1 y2 y3 y4 y5 y6 y7 y8 y9 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc
      RS SHC MI K.
    cbn [repeat] in SHC.
    pose proof (munch_refl [(SB + 32, SB + 64)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-14)) with (Z_to_bv 64 18446744073709551602) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm; reflexivity).
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    assert (E08 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E14 : Z_to_bv 8 18446744073709551602 = Z_to_bv 8 (-14)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite ?E08, ?E14 in SHC.
    replace (Z_to_bv 64 18446744073709551608) with (Z_to_bv 64 (-8)) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 18446744073709551602) with (Z_to_bv 64 (-14)) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 18446744073709551603) with (Z_to_bv 64 (-13)) by (apply Z_to_bv_eqm; reflexivity).
    apply K; [exact MU| exact WM| exact MI| exact SHC].
  Qed.

  Lemma SAU_hd_shp2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (SB : Z)
      (y1 y2 y3 y4 y5 y6 y7 y8 y9 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    rng RNG SB 128 -> rw_cells psegsAUS m (SB + 64) (repeat (C1 (Z_to_bv 8 0)) 64) -> mem_inv psegsAUS m ->
    (forall (m' : word -> option byte),
       munch [(SB + 64, SB + 128)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SB + 64) (skipn 64 sau_ds_shcells ++ repeat (C1 (Z_to_bv 8 0)) 20) ->
       evtF psegsAUS RNG Q (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14)) (Z_to_bv 64 (-13)) (Z_to_bv 64 28)
                  y14 y15 y16 y17 y18 (Z_to_bv 64 SB) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             FR (Z_to_bv 64 (addr! (AddrAUS.f_dsl_step + 0x298))) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14)) (Z_to_bv 64 (-13)) (Z_to_bv 64 28)
               y14 y15 y16 y17 y18 (Z_to_bv 64 SB) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          FR (Z_to_bv 64 (addr! (AddrAUS.f_dsl_step + 0x1e8))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros Q RNG m SB y1 y2 y3 y4 y5 y6 y7 y8 y9 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc
      RS SHC MI K.
    cbn [repeat] in SHC.
    pose proof (munch_refl [(SB + 64, SB + 128)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-14)) with (Z_to_bv 64 18446744073709551602) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm; reflexivity).
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    assert (E08 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E14 : Z_to_bv 8 18446744073709551602 = Z_to_bv 8 (-14)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E13 : Z_to_bv 8 18446744073709551603 = Z_to_bv 8 (-13)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite ?E08, ?E14, ?E13 in SHC.
    replace (Z_to_bv 64 18446744073709551608) with (Z_to_bv 64 (-8)) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 18446744073709551602) with (Z_to_bv 64 (-14)) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 18446744073709551603) with (Z_to_bv 64 (-13)) by (apply Z_to_bv_eqm; reflexivity).
    apply K; [exact MU| exact WM| exact MI| exact SHC].
  Qed.

  Lemma SAU_tr_HEAD : forall (Q : machine_state -> Prop) (RNG : footprint) L st LB (m : word -> option byte) (SPE VA lo : Z)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (fr : list byte) (FR : bvmap 5 word) (fc : bv 32),
    SPE mod 32 = 0 -> SPE <= 2^47 -> SPE <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    AddrAUS.img_hi <= lo -> ATOP + 4096 <= lo -> lo + 8192 + 224 <= SPE ->
    rw_cells psegsAUS m (SPE - 224) [CB 224 fr] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo SPE -> uar_on psegsAUS m -> shbase_ok psegsAUS m ->
    rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
    stk_shz0 psegsAUS m SPE (SPE - lo) -> stk_shw psegsAUS m SPE (SPE - lo) ->
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 4 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    (forall (m' : word -> option byte) (FB : Z) (lo' mid hj : list byte)
            (y1 y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++ stk_out SPE 4320) m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m' ->
       (forall x, m x <> None -> m' x <> None) -> mem_inv psegsAUS m' -> stk psegsAUS m' lo SPE ->
       uar_on psegsAUS m' -> shbase_ok psegsAUS m' -> rw_cells psegsAUS m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
       stk_shz0 psegsAUS m' SPE (SPE - lo) -> stk_shw psegsAUS m' SPE (SPE - lo) ->
       0 < FB -> FB mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= FB ->
       FB + 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
       AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 4) FB
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 4) :: LB) m' ->
       rw_cells psegsAUS m' (SPE - 224)
         (CB 96 lo' :: C8 (Z_to_bv 64 FB) :: CB 16 mid
          :: [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) ->
       rw_cells psegsAUS m' FB [C8 (Z_to_bv 64 SAU_DS_MAGIC); C8 (Z_to_bv 64 SAU_DS_DESC); C8 (Z_to_bv 64 SAU_DSL_STEP)] ->
       rw_cells psegsAUS m' (FB + SAU_DS_LOC) [CB SAU_DS_LOCSZ hj] ->
       rw_cells psegsAUS m' (FB + 1016) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 4 FB))] ->
       rw_cells psegsAUS m' (shadow_of FB) sau_ds_shcells ->
       Q (MS (mkR y1 (Z_to_bv 64 (SPE - 224)) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SPE) (Z_to_bv 64 (SPE - 224))
                  y10 y11 y12 (Z_to_bv 64 28) y14 y15 y16 y17
                  (Z_to_bv 64 FB) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 FB) x11 x22 x23 x24 x25
                  (Z_to_bv 64 SHB) (Z_to_bv 64 VA) y28 y29 y30 y31)
             FR (Z_to_bv 64 SAU_DFCAP) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SPE) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 (Z_to_bv 64 VA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 SAU_DENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until fc. intros SP32 SPH STOP LOI LOA LOS FRM MI ST UAR0 SHB0 UGOT SZ SW HA LK SMF FKR RSTK RIMG RFK K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof SHB0 as [GOT SHV]. pose proof UAR0 as UAR.
    unfold uar_on in UAR. unfold A_SHGOT, A_SHVAR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT, A_UAR in GOT, SHV, UAR, UGOT.
    unfold SAU_DENTRY in *.
    pose proof (munch_refl [(SPE + -224, SPE)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    replace (SPE - 224) with (SPE + -224) in FRM by lia.
    pose proof (rw_cells_split_CB psegsAUS m (SPE + -224) [] 224 fr [] [8%nat; 80%nat; 8%nat; 8%nat; 16%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat; 8%nat] FRM eq_refl) as FR2.
    cbn [app mk_CB_cells] in FR2. clear FRM.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. if_false.
    zstep.
    assert (ULD : Z.land (SPE + -224) 18446744073709551584 = SPE + -224).
    { rewrite land_m32 by lia. clear - SP32. Z.div_mod_to_equations. lia. }
    rewrite ULD in *.
    assert (HA1 : AHEAPa L RNG st LB m1).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m1 [(SPE + -224, SPE)] HA MU WM _).
      constructor; [|constructor]. cbn [fst snd]. left. left. split; lia. }
    zstep.
    eapply evtF_cut.
    { eapply (HSM4 L RNG st LB m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc 864 lo);
        rewrite ?unsigned_lit by lia; try reflexivity.
      - exact HA1.
      - exact UAR.
      - split; [exact GOT| exact SHV].
      - exact MI.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK. lia.
      - lia.
      - unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK.
        assert (W1 : shz0 psegsAUS m (SPE + -224 - 4096) 4096).
        { apply (shz0_sub psegsAUS m (SPE - (SPE - lo)) (SPE - lo)); [lia|lia|lia|lia|lia|exact SZ]. }
        unfold shz0, u8ro in *. eapply bytes_at_munch; [exact W1| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (first [discriminate| Z.div_mod_to_equations; lia]).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in Hx.
        pose proof ST as (_ & _ & STa).
        destruct (STa (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
        unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
        rewrite ref_mrd_overlay in Hb by lia.
        rewrite Hb. discriminate.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK. lia.
      - exact RSTK.
      - exact RIMG.
      - exact RFK.
      - exact SMF. }
    intros ms' POST.
    destruct POST as (F0 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & EMS
                      & AGO & FKK & GR & SZ' & MI' & FP & F64 & ABK & FIN1 & FIN2 & HA' & SZF & SWF & (j0 & j1 & j2 & jk & FRC)).
    subst ms'.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs)
      with (seg_rom psegsAUS).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in AGO, SZ' by lia.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in MI', SZ', SZF, SWF, FRC.
    assert (DJ : forall x, (0 <= x < AddrAUS.img_hi \/ SPE + -224 <= x < SPE) ->
              ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++
                   stk_out (SPE + -224) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) x).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m1 HA1)
        as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
      intros x Hx.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AF1.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    eapply rw_cells_agree in FR2; [| exact AGO| intros x Hx; apply DJ; right; cbn in Hx; lia].
    eapply rw_cells_agree in GOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in SHV; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UAR; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UGOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m1 HA1)
      as (_ & _ & _ & _ & _ & _ & LAF1 & LAF2).
    pose proof (@ATOP_hi rc) as AH.
    assert (F0B : 0 < F0 < 2^47).
    { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 4) with 1024 in FIN2.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in FIN2. try unfold ATOP_MAX in AH. lia. }
    assert (NZ : bv_eqb (Z_to_bv 64 F0) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia. }
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 4) with 1024 in ABK, FIN2, HA', FRC, SZF, SWF.
    change (Z.to_nat (1024 - 32)) with 992%nat in FRC.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in FIN2.
    assert (FBS : F0 + 1024 <= SPE + -224 - 4096) by lia.
    assert (N128 : nshz F0 1024 = 128%nat).
    { unfold nshz. replace (Z.shiftr (F0 + 1024 - 1) 3 - Z.shiftr F0 3 + 1) with 128; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SHC : rw_cells psegsAUS m' (Z.shiftr F0 3 + SHB) [CB 128 (repeat (Z_to_bv 8 0) 128)]).
    { unfold shz0, u8ro in SZF. unfold shw in SWF. rewrite N128 in SZF, SWF. unfold shadow_of in SZF, SWF.
      split; [split|].
      - cbn. split; [try rewrite repeat_length; reflexivity| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact SZF.
      - cbn. exact SWF. }
    clear SZF SWF. change (id (rw_cells psegsAUS m' (Z.shiftr F0 3 + SHB) [CB 128 (repeat (Z_to_bv 8 0) 128)])) in SHC.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in LAF1.
    assert (F0I : AddrAUS.img_hi <= F0) by lia.
    pose proof RFK as RFK'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng in RFK'.
    destruct RFK' as (RFA & RFSA & _).
    assert (RFR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG F0 1024).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RFA| lia|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ. lia. }
    assert (RFS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (Z.shiftr F0 3 + SHB) 128).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RFSA| |];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    clear RFA RFSA.
    pose proof (munch_refl [(SPE + -224, SPE); (F0, F0 + 24); (Z.shiftr F0 3 + SHB, Z.shiftr F0 3 + SHB + 128)] m') as MUB.
    pose proof (wmono_refl psegsAUS m') as WMB.
    pose proof (munch_refl [(SPE + -224, SPE); (F0, F0 + 24)] m') as MU2. pose proof (wmono_refl psegsAUS m') as WM2.
    zstep. zstep. zstep. zstep. rewrite NZ. cbn [negb].
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep.
    assert (SBR : 2147450880 <= Z.shiftr F0 3 + SHB /\ Z.shiftr F0 3 + SHB + 128 <= SPE + -224 /\ (Z.shiftr F0 3 + SHB + 128 <= F0 \/ F0 + 1024 <= Z.shiftr F0 3 + SHB)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
      unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC2 : rw_cells psegsAUS mc (Z.shiftr F0 3 + SHB) [CB 128 (repeat (Z_to_bv 8 0) 128)]) end.
    { unfold id in SHC. eapply rw_cells_munch; [exact SHC| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
      split; [lia|]. split; [lia| exact I]. }
    clear SHC MU2 WM2. set (SBa := Z.shiftr F0 3 + SHB) in *.
    assert (ESB : id (SBa = Z.shiftr F0 3 + SHB)) by reflexivity.
    clearbody SBa.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC1 : rw_cells psegsAUS mc SBa (repeat (C1 (Z_to_bv 8 0)) 128)) end.
    { destruct SHC2 as ((WF & BA) & WR). split; [split|]; [cbn; repeat split| exact BA| exact WR]. }
    clear SHC2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_app psegsAUS _ SBa
                  (repeat (C1 (Z_to_bv 8 0)) 32) (repeat (C1 (Z_to_bv 8 0)) 96) SHC1) as (SHa & SHr).
    change (Z.of_nat (cells_size _)) with 32 in SHr.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_app psegsAUS _ (SBa + 32)
                  (repeat (C1 (Z_to_bv 8 0)) 32) (repeat (C1 (Z_to_bv 8 0)) 64) SHr) as (SHb & SHc).
    change (Z.of_nat (cells_size _)) with 32 in SHc. replace (SBa + 32 + 32) with (SBa + 64) in SHc by lia.
    clear SHC1 SHr.
    vnv_hide_cells_but SHa.
    eapply SAU_hd_shp0; [exact RFS| exact SHa| exact MI'|]. clear SHa MI'.
    intros mA MUa WMa MI' SHa.
    unfold sau_ds_shcells, SAU_DS_SHPAT in SHa. cbn [firstn skipn map app repeat] in SHa.
    vnv_unhide_cells MUa.
    assert (MUBa : munch [(SPE + -224, SPE); (F0, F0 + 24); (SBa, SBa + 128)] m' mA).
    { eapply munch_trans; [exact MUB|]. eapply munch_weaken; [|exact MUa].
      intros x Hx. cbn [outside] in Hx |- *. split; [lia| exact I]. }
    pose proof (wmono_trans psegsAUS _ _ _ WMB WMa) as WMBa. clear MUB WMB MUa WMa.
    rename MUBa into MUB. rename WMBa into WMB.
    vnv_hide_cells_but SHb.
    eapply SAU_hd_shp1; [exact RFS| exact SHb| exact MI'|]. clear SHb MI'.
    intros mB MUb WMb MI' SHb.
    unfold sau_ds_shcells, SAU_DS_SHPAT in SHb. cbn [firstn skipn map app repeat] in SHb.
    vnv_unhide_cells MUb.
    assert (MUBb : munch [(SPE + -224, SPE); (F0, F0 + 24); (SBa, SBa + 128)] m' mB).
    { eapply munch_trans; [exact MUB|]. eapply munch_weaken; [|exact MUb].
      intros x Hx. cbn [outside] in Hx |- *. split; [lia| exact I]. }
    pose proof (wmono_trans psegsAUS _ _ _ WMB WMb) as WMBb. clear MUB WMB MUb WMb.
    rename MUBb into MUB. rename WMBb into WMB.
    vnv_hide_cells_but SHc.
    eapply SAU_hd_shp2; [exact RFS| exact SHc| exact MI'|]. clear SHc MI'.
    intros mC MUc WMc MI' SHc.
    unfold sau_ds_shcells, SAU_DS_SHPAT in SHc. cbn [firstn skipn map app repeat] in SHc.
    vnv_unhide_cells MUc.
    assert (MUBc : munch [(SPE + -224, SPE); (F0, F0 + 24); (SBa, SBa + 128)] m' mC).
    { eapply munch_trans; [exact MUB|]. eapply munch_weaken; [|exact MUc].
      intros x Hx. cbn [outside] in Hx |- *. split; [lia| exact I]. }
    pose proof (wmono_trans psegsAUS _ _ _ WMB WMc) as WMBc. clear MUB WMB MUc WMc.
    rename MUBc into MUB. rename WMBc into WMB.
    rename mC into m0.
    apply evtF_done.
    lazymatch goal with |- Q (MS _ _ _ _ _ ?mc _) =>
      assert (SHC1 : rw_cells psegsAUS mc SBa (sau_ds_shcells ++ repeat (C1 (Z_to_bv 8 0)) 20)) end.
    { replace (sau_ds_shcells ++ repeat (C1 (Z_to_bv 8 0)) 20)
        with (firstn 32 sau_ds_shcells ++ (firstn 32 (skipn 32 sau_ds_shcells) ++
              (skipn 64 sau_ds_shcells ++ repeat (C1 (Z_to_bv 8 0)) 20))) by reflexivity.
      apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app psegsAUS _ _ _ _)). split; [exact SHa|].
      change (Z.of_nat (cells_size (firstn 32 sau_ds_shcells))) with 32.
      apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app psegsAUS _ _ _ _)). split; [exact SHb|].
      change (Z.of_nat (cells_size (firstn 32 (skipn 32 sau_ds_shcells)))) with 32.
      replace (SBa + 32 + 32) with (SBa + 64) by lia. exact SHc. }
    clear SHa SHb SHc.
    unfold id in ESB. subst SBa.
    assert (FIN2F : F0 + 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
                                 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ. lia. }
    assert (SHF : shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) <= Z.shiftr F0 3 + SHB /\
                  Z.shiftr F0 3 + SHB + 128 <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                    + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8).
    { unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SBK : Z.shiftr F0 3 + SHB + 128 <= 17594333495296).
    { unfold SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (NSH : Z.of_nat (nshz (SPE - 4320) 4096) <= Z.of_nat (nshz (SPE - 4320) 4320)).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
     
    assert (AGF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++ stk_out SPE 4320) m m0).
    { intros x Hx.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in Hx.
      rewrite (MUB x); [| cbn [outside]; split; [lia|]; split; [lia|]; split; [lia| exact I]].
      rewrite (AGO x).
      - apply MU. cbn [outside]. split; [lia| exact I].
      - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK.
        replace (SPE + -224 - 4096) with (SPE - 4320) by lia. lia. }
     
    assert (NOV : forall b, In b LB ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= F0 \/
              F0 + 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b).
    { intros b Hb.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA') as ND.
      apply NoDup_cons_iff in ND. destruct ND as [NI _].
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 4) F0 1024 <> b)
        by (intro E; subst b; exact (NI Hb)).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA'
                    (or_introl eq_refl) (or_intror Hb) NE) as D.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D. lia. }
    assert (FKF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m0).
    { intros a Ha HB.
      assert (AW : ~ (SPE + -224 <= a < SPE) /\ ~ (F0 <= a < F0 + 24) /\
                   ~ (Z.shiftr F0 3 + SHB <= a < Z.shiftr F0 3 + SHB + 128)).
      { destruct HB as [(b & Hb & Hr) | (a' & (cls & A & n & Hb & Hr) & ->)].
        - pose proof (NOV b Hb) as NV. pose proof (LK b Hb) as AB.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b HA1 Hb) as BB.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AB, BB.
          unfold SHB in *. lia.
        - pose proof (NOV _ Hb) as NV. pose proof (LK _ Hb) as AB.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in NV, AB.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in AB, ABK.
          clear - Hr NV AB ABK F64 F0B AH ALO LOS LOA SPH.
          unfold shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          Z.div_mod_to_equations. lia. }
      destruct AW as (AW1 & AW2 & AW3).
      rewrite (MUB (Z_to_bv 64 a));
        [| rewrite unsigned_lit by lia; cbn [outside]; split; [exact AW1|]; split; [exact AW2|]; split; [exact AW3| exact I]].
      rewrite (FKK a Ha HB).
      apply MU. rewrite unsigned_lit by lia. cbn [outside]. split; [exact AW1| exact I]. }
     
    assert (GR1F : forall x, m1 x <> None -> m0 x <> None).
    { intros x Hx.
      assert (DX : (~ (SPE + -224 <= bv_unsigned x < SPE) /\ ~ (F0 <= bv_unsigned x < F0 + 24) /\
                    ~ (Z.shiftr F0 3 + SHB <= bv_unsigned x < Z.shiftr F0 3 + SHB + 128))
                   \/ (SPE + -224 <= bv_unsigned x < SPE) \/ (F0 <= bv_unsigned x < F0 + 1024)
                   \/ (Z.shiftr F0 3 + SHB <= bv_unsigned x < Z.shiftr F0 3 + SHB + 128)) by lia.
      destruct DX as [(D1 & D2 & D3)|[DX|[DX|DX]]].
      - rewrite (MUB x); [| cbn [outside]; split; [exact D1|]; split; [exact D2|]; split; [exact D3| exact I]].
        apply GR. exact Hx.
      - pose proof (stk_of_rw_cells psegsAUS m0 _ _ FR2) as SF. change (Z.of_nat (cells_size _)) with 224 in SF.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_keepWA.stk_mappedK m0 _ _ SF ltac:(lia)). lia.
      - pose proof (stk_of_rw_cells psegsAUS m0 F0 _ FRC) as SF. change (Z.of_nat (cells_size _)) with 1024 in SF.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_keepWA.stk_mappedK m0 _ _ SF ltac:(lia)). lia.
      - pose proof (stk_of_rw_cells psegsAUS m0 _ _ SHC1) as SF. change (Z.of_nat (cells_size _)) with 128 in SF.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_keepWA.stk_mappedK m0 _ _ SF ltac:(lia)). lia. }
    assert (GRF : forall x, m x <> None -> m0 x <> None).
    { intros x Hx. destruct (Z_lt_le_dec (bv_unsigned x) (SPE + -224)) as [XL|XL].
      - apply GR1F. rewrite (MU x); [exact Hx| cbn [outside]; split; [lia| exact I]].
      - destruct (Z_lt_le_dec (bv_unsigned x) SPE) as [XH|XH].
        + pose proof (stk_of_rw_cells psegsAUS m0 _ _ FR2) as SF. change (Z.of_nat (cells_size _)) with 224 in SF.
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_keepWA.stk_mappedK m0 _ _ SF ltac:(lia)). lia.
        + apply GR1F. rewrite (MU x); [exact Hx| cbn [outside]; split; [lia| exact I]]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_keepWA.stk_growK m1 m0 lo SPE ST GR1F) as ST0.
     
    assert (GLU : forall P l1 l2, 0 <= P -> 0 < l1 -> 0 < l2 -> (P + l1) mod 8 = 0 -> P + l1 + l2 <= 2 ^ 60 ->
                   shz0 psegsAUS m0 P l1 -> shz0 psegsAUS m0 (P + l1) l2 -> shz0 psegsAUS m0 P (l1 + l2)).
    { intros P l1 l2 HP H1 H2 HAL HT GA GB. clear - HP H1 H2 HAL HT GA GB.
      unfold shz0, u8ro, bytes_at, shadow_of, nshz in *.
      rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      rewrite repeat_length in *.
      destruct GA as (A0 & A1 & A). destruct GB as (B0 & B1 & B).
      split; [lia|]. split; [Z.div_mod_to_equations; lia|].
      intros i Hi. rewrite nth_error_repeat by exact Hi.
      destruct (Nat.lt_ge_cases i (Z.to_nat ((P + l1 - 1) / 8 - P / 8 + 1))) as [L1|L1].
      - specialize (A i L1). rewrite nth_error_repeat in A by exact L1. exact A.
      - assert (Jl : (i - Z.to_nat ((P + l1 - 1) / 8 - P / 8 + 1) < Z.to_nat ((P + l1 + l2 - 1) / 8 - (P + l1) / 8 + 1))%nat)
          by (Z.div_mod_to_equations; lia).
        specialize (B _ Jl). rewrite nth_error_repeat in B by exact Jl.
        replace (P / 8 + SHB + Z.of_nat i)
          with ((P + l1) / 8 + SHB + Z.of_nat (i - Z.to_nat ((P + l1 - 1) / 8 - P / 8 + 1))) by (Z.div_mod_to_equations; lia).
        exact B. }
    assert (SZF0 : stk_shz0 psegsAUS m0 SPE (SPE - lo)).
    { unfold stk_shz0 in SZ, SZ' |- *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in SZ'.
      replace (SPE - (SPE - lo)) with lo in SZ |- * by lia.
      pose proof FKR as FKR'. pose proof ABK as ABK'.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKR', ABK'.
      assert (SLO : forall P len (i : nat), lo <= P -> P + len <= SPE -> 0 < len -> (i < nshz P len)%nat ->
                     (shadow_of lo <= shadow_of P + Z.of_nat i < shadow_of SPE) /\
                     ((P + len <= SPE - 4320 \/ SPE + -224 <= P) ->
                      shadow_of P + Z.of_nat i < shadow_of (SPE - 4320) \/
                      shadow_of (SPE - 4320) + 512 <= shadow_of P + Z.of_nat i)).
      { intros P len i P1 P2 L0 Hi. clear - P1 P2 L0 Hi SP32 SPH LOS LOI.
        unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z.shiftr_div_pow2 in Hi by lia. rewrite Z.shiftr_div_pow2 in Hi by lia. change (2 ^ 3) with 8 in Hi.
        Z.div_mod_to_equations. lia. }
      assert (GSF : shadow_of SPE <= SPE - 4320 /\ shadow_of SPE <= 17594333495296 /\ 2147450880 <= shadow_of lo /\
                    shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                      + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8 <= shadow_of lo /\
                    Z.shiftr F0 3 + SHB + 128 <= shadow_of lo /\
                    Z.of_nat (nshz (SPE - 4320) 4096) = 512).
      { clear - SPH SP32 LOS LOA LOI ALO AH LAF1 LAF2 FIN2 F0B.
        unfold shadow_of, nshz, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
        Z.div_mod_to_equations. lia. }
      assert (TRB : forall P len, lo <= P -> P + len <= SPE -> 0 < len ->
                     shz0 psegsAUS m' P len -> shz0 psegsAUS m0 P len).
      { intros P len P1 P2 L0 H. unfold shz0, u8ro in *.
        eapply bytes_at_munch; [exact H| exact MUB|].
        intros i Hi. rewrite repeat_length in Hi. destruct (SLO P len i P1 P2 L0 Hi) as [S1 _].
        cbn [outside]. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
      assert (TRA : forall P len, lo <= P -> P + len <= SPE -> 0 < len ->
                     (P + len <= SPE - 4320 \/ SPE + -224 <= P) ->
                     shz0 psegsAUS m P len -> shz0 psegsAUS m0 P len).
      { intros P len P1 P2 L0 PS H. apply TRB; [exact P1| exact P2| exact L0|].
        unfold shz0, u8ro in *.
        eapply bytes_at_agree; [eapply bytes_at_munch; [exact H| exact MU|] | exact AGO |].
        - intros i Hi. rewrite repeat_length in Hi. destruct (SLO P len i P1 P2 L0 Hi) as [S1 _].
          cbn [outside]. split; [lia| exact I].
        - intros i Hi. rewrite repeat_length in Hi. destruct (SLO P len i P1 P2 L0 Hi) as [S1 S2]. specialize (S2 PS).
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out stk_out app
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK.
          replace (SPE + -224 - 4096) with (SPE - 4320) by lia. lia. }
      assert (PA : shz0 psegsAUS m0 lo (SPE - 4320 - lo)).
      { apply TRA; try lia. apply (shz0_sub psegsAUS m lo (SPE - lo)); [lia|lia|lia|lia|lia| exact SZ]. }
      assert (PC : shz0 psegsAUS m0 (SPE + -224) 224).
      { apply TRA; try lia. apply (shz0_sub psegsAUS m lo (SPE - lo)); [lia|lia|lia|lia|lia| exact SZ]. }
      assert (PB : shz0 psegsAUS m0 (SPE - 4320) 4096).
      { apply TRB; try lia. replace (SPE - 4320) with (SPE + -224 - 4096) by lia. exact SZ'. }
      replace (SPE + -224) with (SPE - 4320 + 4096) in PC by lia.
      pose proof (shz0_app psegsAUS m0 (SPE - 4320) 4096 224 ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) PB PC) as PBC.
      replace (SPE - 4320) with (lo + (SPE - 4320 - lo)) in PBC by lia.
      pose proof (GLU lo (SPE - 4320 - lo) (4096 + 224) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(Z.div_mod_to_equations; lia) ltac:(lia) PA PBC) as PABC.
      replace (SPE - 4320 - lo + (4096 + 224)) with (SPE - lo) in PABC by lia. exact PABC. }
     
    assert (SWF0 : stk_shw psegsAUS m0 SPE (SPE - lo)).
    { unfold stk_shw, shw in SW |- *.
      eapply wr_at_transport; [eapply wr_at_transport; [eapply wr_at_transport; [exact SW| exact WM]|] | exact WMB].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.wmono_grow psegsAUS m1 m' GR). }
     
    assert (HAF : AHEAPa L RNG st
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 4) F0 1024 :: LB) m0).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HA'| exact MUB| exact WMB|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range.
      apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]]; cbn [fst snd].
      - left. left. lia.
      - right. left. eexists. split; [left; reflexivity|]. cbn. lia.
      - right. right. right. right. exists 4, F0, 1024. split; [left; reflexivity|].
        unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
     
    pose proof (rw_cells_merge psegsAUS m0 (SPE + -224) [] [C8 (Z_to_bv 64 0); CB 80 (firstn 80 (skipn 8 fr)); CB 8 (firstn 8 (skipn 80 (skipn 8 fr)))] _ FR2) as FR3.
    cbn [app] in FR3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_app psegsAUS m0 F0 [_; _; _] _ FRC) as (HDR & FRT).
    change (Z.of_nat (cells_size _)) with 24 in FRT.
    pose proof (rw_cells_split_CB psegsAUS m0 (F0 + 24) [] 992 jk _ [8%nat; 832%nat; 152%nat] FRT eq_refl) as FRT2.
    cbn [app mk_CB_cells] in FRT2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_app psegsAUS m0 (F0 + 24) [_] _ FRT2) as (_ & FRT3).
    change (Z.of_nat (cells_size _)) with 8 in FRT3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_app psegsAUS m0 (F0 + 24 + 8) [_] _ FRT3) as (LOC & FRT4).
    change (Z.of_nat (cells_size _)) with 832 in FRT4.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_app psegsAUS m0 (F0 + 24 + 8 + 832) [_] _ FRT4) as (_ & FLG).
    change (Z.of_nat (cells_size _)) with 152 in FLG.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.rw_cells_app psegsAUS m0 _ sau_ds_shcells
                  (repeat (C1 (Z_to_bv 8 0)) 20) SHC1) as (SH108 & _).
    replace (F0 + 24 + 8) with (F0 + SAU_DS_LOC) in LOC by (unfold SAU_DS_LOC; lia).
    replace (F0 + 24 + 8 + 832 + 152) with (F0 + 1016) in FLG by lia.
    eapply K; [exact AGF| exact FKF| exact GRF| exact MI'| exact ST0| exact UAR| split; [exact GOT| exact SHV]| exact UGOT|
               exact SZF0| exact SWF0| exact FP| exact F64| exact ABK| exact FIN1| exact FIN2F| exact HAF| exact FR3| exact HDR|
               exact LOC| exact FLG| exact SH108].
  Qed.
End TrHEADSAU.
