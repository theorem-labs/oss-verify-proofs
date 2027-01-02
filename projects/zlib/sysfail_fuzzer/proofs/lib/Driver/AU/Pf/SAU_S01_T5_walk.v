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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T4_walk SAU_S01_T5z_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Local Ltac brc_f := lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ (if ?c then ?x else ?y) _ _ _ _) =>
      replace (if c then x else y) with y by reflexivity end.

Section TrT5.
Context {rc : runConstT}.

Lemma SAU_tr_T5 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP cfgA Lc : Z)
    (j64 j160 : word) (c0 c1 : bv 8) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < cfgA -> cfgA + 2 <= 2^47 -> 0 <= Lc <= 2^26 ->
  (cfgA + 2 <= SP \/ SP + 184 <= cfgA) ->
  (shadow_of cfgA + 1 <= SP \/ SP + 184 <= shadow_of cfgA) ->
  (shadow_of (cfgA + 1) + 1 <= SP \/ SP + 184 <= shadow_of (cfgA + 1)) ->
  AddrAUS.img_hi <= SP -> SP + 184 <= 2^47 ->
  rw_cells psegsAUS m (SP + 64) [C8 j64] -> rw_cells psegsAUS m (SP + 160) [C8 j160] ->
  rw_cells psegsAUS m (SP + 176) [C8 (Z_to_bv 64 Lc)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAUS m cfgA [C1 c0; C1 c1] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAUS m (shadow_of cfgA) [C1 (Z_to_bv 8 0)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAUS m (shadow_of (cfgA + 1)) [C1 (Z_to_bv 8 0)] ->
  mem_inv psegsAUS m ->
  ExecF.rng RNG SP 184 -> ExecF.rng RNG cfgA 2 ->
  ExecF.rng RNG (shadow_of cfgA) 1 -> ExecF.rng RNG (shadow_of (cfgA + 1)) 1 ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (forall (m' : word -> option byte) (a2' v160 : word),
     rw_cells psegsAUS m' (SP + 64) [C8 x24] -> rw_cells psegsAUS m' (SP + 160) [C8 v160] ->
     rw_cells psegsAUS m' (SP + 176) [C8 (Z_to_bv 64 Lc)] ->
     v160 = Z_to_bv 64 (if Lc <? 2 then SAU_RNG_XOR else Z.lxor (bv_unsigned c1) SAU_RNG_XOR) ->
     munch (t5_wrSAU SP) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_AE_RA) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP)
                (Z_to_bv 64 (if Lc <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if Lc <? 3 then 0 else Lc - 2)) a2'
                x13 x14 x15 x16 x17
                (Z_to_bv 64 (if Lc =? 0 then 0 else bv_unsigned c0)) x19 x20 (Z_to_bv 64 SHB) (Z_to_bv 64 cfgA)
                x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_AE) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 (Z_to_bv 64 SHB) (Z_to_bv 64 cfgA) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_00_RA) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros C0 CB47 LC DCF DS0 DS1 S0 S1B SL64 SL160 SL176 CB SH0 SH1 MI RS RC RSH0 RSH1 RIMG K.
  pose proof sau_tr_words as (W0 & _).
  pose proof (munch_refl (t5_wrSAU SP) m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold t5_wrSAU, SAU_T_00_RA, SAU_RNG_XOR_A in *. unfold SAU_T_AE_RA, SAU_AE in K.
  unfold shadow_of in DS0, DS1, SH0, SH1, RSH0, RSH1.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec Lc 0) as [E0|N0].
  -  
    brF_t K0. clear K0. clear CB SH0 SH1 RC RSH0 RSH1 DCF DS0 DS1.
    zstep.
    zstep. zstep. zstep. zstep. brF_t K1. clear K1.
    zstep. zstep. zstep.
    subst Lc. eapply K; try eassumption. reflexivity.
  - brF_f K0. clear K0.
     
    zstep. brF_f K1. clear K1.
     
    zstep. zstep.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells_read psegsAUS _ _ _ 0%nat _ SH0 eq_refl) as RD0.
    cbn [csize cbytes Z.of_nat Pos.of_succ_nat] in RD0. rewrite Z.add_0_r in RD0.
    zstep. zstep. first [brF_f K2; clear K2 | brc_f].
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells_read psegsAUS _ _ _ 0%nat _ CB eq_refl) as RD1.
    cbn [csize cbytes Z.of_nat Pos.of_succ_nat] in RD1. rewrite Z.add_0_r in RD1.
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec Lc 1) as [E1|N1].
    + brF_t K3. clear K3. clear CB SH0 SH1 RC RSH0 RSH1 DCF DS0 DS1.
      zstep. zstep. zstep. zstep. brF_t K4. clear K4.
      zstep. zstep. zstep.
      subst Lc. eapply K; try eassumption. reflexivity.
    + brF_f K3. clear K3.
       
      zstep. zstep. brF_f K4. clear K4.
       
      zstep. zstep.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells_read psegsAUS _ _ _ 0%nat _ SH1 eq_refl) as RD2.
      cbn [csize cbytes Z.of_nat Pos.of_succ_nat] in RD2. rewrite Z.add_0_r in RD2.
      zstep. zstep. first [brF_f K5; clear K5 | brc_f].
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells_read psegsAUS _ _ _ 1%nat _ CB eq_refl) as RD3.
      cbn [csize cbytes Z.of_nat Pos.of_succ_nat] in RD3.
      zstep. clear CB SH0 SH1 RC RSH0 RSH1 DCF DS0 DS1.
      zstep. zstep. zstep. zstep.
       
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec Lc 2) as [E2|N2].
      * brF_t K6. clear K6.
        zstep. zstep. zstep.
        subst Lc. eapply K; try eassumption. reflexivity.
      * brF_f K6. clear K6.
         
        zstep. zstep. brF_f K7. clear K7.
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.eqb_neq Lc 0) N0), (proj2 (Z.ltb_ge Lc 3) ltac:(lia)), (proj2 (Z.ltb_ge Lc 2) ltac:(lia)) in K.
        eapply K; try eassumption. reflexivity.
Qed.
End TrT5.
