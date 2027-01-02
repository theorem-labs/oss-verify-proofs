(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T3_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SAU_T_00_RA : Z := (addr! (AddrAUS.f_target_run + 0x1f4)).
Definition SAU_T4_MID : Z := (addr! (AddrAUS.f_target_run + 0x17c)).
Definition SAU_SET_00 : Z := (addr! (AddrAUS.f___asan_set_shadow_00 + 0)).

 
Lemma byte_m14SAU : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))) = Z_to_bv 8 (-14).
Proof. apply bv_eq. reflexivity. Qed.
Lemma byte_m8SAU : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))) = Z_to_bv 8 (-8).
Proof. apply bv_eq. reflexivity. Qed.
Lemma byte_m13SAU : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-13))) = Z_to_bv 8 (-13).
Proof. apply bv_eq. reflexivity. Qed.

 
Local Ltac sb_at k v SH B A :=
  let SHn := fresh "SHn" in
  let HSt := fresh "HSt" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegsAUS _ _ _ k _
                (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 v)))) SH eq_refl eq_refl I) as SHn;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegsAUS _ _ _ k _ 1%nat SH eq_refl eq_refl) as HSt;
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 v))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 v)) in SHn;
  let z := eval compute in (Z.of_nat k) in
  (change (Z.of_nat k) with z in *; replace (B + z) with A in * by lia);
  clear SH; store_done; try clear HSt; cbn [cell_upd csize Nat.eqb Nat.sub] in SHn; rename SHn into SH.

Section TrT4.
Context {rc : runConstT}.



Lemma SAU_tr_T4a : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SF : Z)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54 : bv 8)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= SF -> SF + 140 <= 2^47 ->
  rw_cells psegsAUS m (SF + 85)
    [C1 c0; C1 c1; C1 c2; C1 c3; C1 c4; C1 c5; C1 c6; C1 c7; C1 c8; C1 c9; C1 c10; C1 c11; C1 c12; C1 c13; C1 c14; C1 c15; C1 c16; C1 c17; C1 c18; C1 c19; C1 c20; C1 c21; C1 c22; C1 c23; C1 c24; C1 c25; C1 c26; C1 c27; C1 c28; C1 c29; C1 c30; C1 c31; C1 c32; C1 c33; C1 c34; C1 c35; C1 c36; C1 c37; C1 c38; C1 c39; C1 c40; C1 c41; C1 c42; C1 c43; C1 c44; C1 c45; C1 c46; C1 c47; C1 c48; C1 c49; C1 c50; C1 c51; C1 c52; C1 c53; C1 c54] ->
  mem_inv psegsAUS m -> ExecF.rng RNG (SF + 85) 55 ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' (SF + 85)
       [C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 c24; C1 c25; C1 c26; C1 c27; C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 c32; C1 c33; C1 c34; C1 c35; C1 c36; C1 c37; C1 c38; C1 c39; C1 c40; C1 c41; C1 c42; C1 c43; C1 c44; C1 c45; C1 c46; C1 c47; C1 c48; C1 c49; C1 c50; C1 c51; C1 c52; C1 c53; C1 c54] ->
     munch [(SF + 85, SF + 140)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-13)) (Z_to_bv 64 (-14)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 SF) (Z_to_bv 64 (SF + 4)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_T4_MID) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 SF) (Z_to_bv 64 (SF + 4)) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_F8_RA) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros SF0 SFB SH MI RSH K.
  unfold SAU_T4_MID, SAU_T_F8_RA in *.
  pose proof (munch_refl [(SF + 85, SF + 140)] m) as MU2. pose proof (wmono_refl psegsAUS m) as WM2.
  zstep. zstep. zstep.
  zstep. sb_at 4%nat (-14) SH (SF + 85) (SF + 89).
  zstep. sb_at 5%nat (-14) SH (SF + 85) (SF + 90).
  zstep. sb_at 6%nat (-14) SH (SF + 85) (SF + 91).
  zstep. sb_at 7%nat (-14) SH (SF + 85) (SF + 92).
  zstep. sb_at 0%nat (-14) SH (SF + 85) (SF + 85).
  zstep. sb_at 1%nat (-14) SH (SF + 85) (SF + 86).
  zstep. sb_at 2%nat (-14) SH (SF + 85) (SF + 87).
  zstep. sb_at 3%nat (-14) SH (SF + 85) (SF + 88).
  zstep. sb_at 12%nat (-14) SH (SF + 85) (SF + 97).
  zstep. sb_at 13%nat (-14) SH (SF + 85) (SF + 98).
  zstep. sb_at 14%nat (-14) SH (SF + 85) (SF + 99).
  zstep. sb_at 15%nat (-14) SH (SF + 85) (SF + 100).
  zstep. sb_at 8%nat (-14) SH (SF + 85) (SF + 93).
  zstep. sb_at 9%nat (-14) SH (SF + 85) (SF + 94).
  zstep. sb_at 10%nat (-14) SH (SF + 85) (SF + 95).
  zstep. sb_at 11%nat (-14) SH (SF + 85) (SF + 96).
  zstep. sb_at 20%nat (-8) SH (SF + 85) (SF + 105).
  zstep. sb_at 21%nat (-8) SH (SF + 85) (SF + 106).
  zstep. sb_at 22%nat (-8) SH (SF + 85) (SF + 107).
  zstep. sb_at 23%nat (-8) SH (SF + 85) (SF + 108).
  zstep. sb_at 16%nat (-14) SH (SF + 85) (SF + 101).
  zstep. sb_at 17%nat (-8) SH (SF + 85) (SF + 102).
  zstep. sb_at 18%nat (-8) SH (SF + 85) (SF + 103).
  zstep. sb_at 19%nat (-8) SH (SF + 85) (SF + 104).
  zstep. sb_at 28%nat (-8) SH (SF + 85) (SF + 113).
  zstep. sb_at 29%nat (-8) SH (SF + 85) (SF + 114).
  zstep. sb_at 30%nat (-8) SH (SF + 85) (SF + 115).
  zstep. sb_at 31%nat (-8) SH (SF + 85) (SF + 116).
  eapply K; eassumption.
Qed.

 
Lemma SAU_tr_T4b : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SF : Z)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54 : bv 8)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= SF -> SF + 140 <= 2^47 ->
  rw_cells psegsAUS m (SF + 85)
    [C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 c24; C1 c25; C1 c26; C1 c27; C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 c32; C1 c33; C1 c34; C1 c35; C1 c36; C1 c37; C1 c38; C1 c39; C1 c40; C1 c41; C1 c42; C1 c43; C1 c44; C1 c45; C1 c46; C1 c47; C1 c48; C1 c49; C1 c50; C1 c51; C1 c52; C1 c53; C1 c54] ->
  mem_inv psegsAUS m -> ExecF.rng RNG (SF + 85) 55 ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' (SF + 85) (shcellsSAU SAU_TR_SH_TAIL) ->
     munch [(SF + 85, SF + 140)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_00_RA) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SF + 4)) (Z_to_bv 64 81) (Z_to_bv 64 (-14)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 SF) (Z_to_bv 64 (SF + 4)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_SET_00) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-13)) (Z_to_bv 64 (-14)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 SF) (Z_to_bv 64 (SF + 4)) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T4_MID) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros SF0 SFB SH MI RSH K.
  unfold SAU_T_00_RA, SAU_SET_00, SAU_T4_MID, shcellsSAU, SAU_TR_SH_TAIL in *. cbn [repeat map app] in K.
  rewrite <- byte_m14SAU, <- byte_m8SAU, <- byte_m13SAU in K.
  pose proof (munch_refl [(SF + 85, SF + 140)] m) as MU2. pose proof (wmono_refl psegsAUS m) as WM2.
  zstep. sb_at 24%nat (-8) SH (SF + 85) (SF + 109).
  zstep. sb_at 25%nat (-8) SH (SF + 85) (SF + 110).
  zstep. sb_at 26%nat (-8) SH (SF + 85) (SF + 111).
  zstep. sb_at 27%nat (-8) SH (SF + 85) (SF + 112).
  zstep. sb_at 36%nat (-8) SH (SF + 85) (SF + 121).
  zstep. sb_at 37%nat (-8) SH (SF + 85) (SF + 122).
  zstep. sb_at 38%nat (-8) SH (SF + 85) (SF + 123).
  zstep. sb_at 39%nat (-8) SH (SF + 85) (SF + 124).
  zstep. sb_at 32%nat (-8) SH (SF + 85) (SF + 117).
  zstep. sb_at 33%nat (-8) SH (SF + 85) (SF + 118).
  zstep. sb_at 34%nat (-8) SH (SF + 85) (SF + 119).
  zstep. sb_at 35%nat (-8) SH (SF + 85) (SF + 120).
  zstep. sb_at 44%nat (-8) SH (SF + 85) (SF + 129).
  zstep. sb_at 45%nat (-8) SH (SF + 85) (SF + 130).
  zstep. sb_at 46%nat (-8) SH (SF + 85) (SF + 131).
  zstep. sb_at 47%nat (-13) SH (SF + 85) (SF + 132).
  zstep. sb_at 40%nat (-8) SH (SF + 85) (SF + 125).
  zstep. sb_at 41%nat (-8) SH (SF + 85) (SF + 126).
  zstep. sb_at 42%nat (-8) SH (SF + 85) (SF + 127).
  zstep. sb_at 43%nat (-8) SH (SF + 85) (SF + 128).
  zstep. sb_at 48%nat (-13) SH (SF + 85) (SF + 133).
  zstep. sb_at 49%nat (-13) SH (SF + 85) (SF + 134).
  zstep. sb_at 50%nat (-13) SH (SF + 85) (SF + 135).
  zstep. sb_at 51%nat (-13) SH (SF + 85) (SF + 136).
  zstep. sb_at 52%nat (-13) SH (SF + 85) (SF + 137).
  zstep. sb_at 53%nat (-13) SH (SF + 85) (SF + 138).
  zstep. sb_at 54%nat (-13) SH (SF + 85) (SF + 139).
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.
End TrT4.
