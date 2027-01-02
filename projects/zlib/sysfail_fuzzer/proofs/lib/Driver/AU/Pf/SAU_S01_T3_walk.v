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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T2_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SAU_T_F8_RA : Z := (addr! (AddrAUS.f_target_run + 0x100)).
Definition SAU_SET_F8 : Z := (addr! (AddrAUS.f___asan_set_shadow_f8 + 0)).

 
Lemma byte_m15SAU : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15))) = Z_to_bv 8 (-15).
Proof. apply bv_eq. reflexivity. Qed.

 
Local Ltac sb_done k v SH :=
  let SHn := fresh "SHn" in
  let HSt := fresh "HSt" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegsAUS _ _ _ k _
                (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 v)))) SH eq_refl eq_refl I) as SHn;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegsAUS _ _ _ k _ 1%nat SH eq_refl eq_refl) as HSt;
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 v))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 v)) in SHn;
  let z := eval compute in (Z.of_nat k) in change (Z.of_nat k) with z in *;
  clear SH; store_done; try clear HSt; cbn [cell_upd csize Nat.eqb Nat.sub] in SHn; rename SHn into SH.

Section TrT3.
Context {rc : runConstT}.



Lemma SAU_tr_T3 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SF : Z)
    (b0 b1 b2 b3 : bv 8) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= SF -> SF + 4 <= 2^47 ->
  rw_cells psegsAUS m SF [C1 b0; C1 b1; C1 b2; C1 b3] ->
  mem_inv psegsAUS m -> ExecF.rng RNG SF 4 ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' SF (shcellsSAU SAU_TR_SH_LEFT) ->
     munch [(SF, SF + 4)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_F8_RA) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SF + 4)) (Z_to_bv 64 81) x12 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 (Z_to_bv 64 SF) (Z_to_bv 64 (SF + 4)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_SET_F8) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-15)) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 (Z_to_bv 64 SF) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_SHL) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros SF0 SFB SH MI RSH K.
  unfold SAU_T_F8_RA, SAU_SET_F8, SAU_T_SHL, shcellsSAU, SAU_TR_SH_LEFT in *. cbn [repeat map] in K.
  rewrite <- byte_m15SAU in K.
  pose proof (munch_refl [(SF, SF + 4)] m) as MU2. pose proof (wmono_refl psegsAUS m) as WM2.
   
  zstep. sb_done 0%nat (-15) SH.
  zstep. sb_done 1%nat (-15) SH.
  zstep. sb_done 2%nat (-15) SH.
  zstep. sb_done 3%nat (-15) SH.
   
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.
End TrT3.
