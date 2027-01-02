(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA RTlsA StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a Callee6a CalleeF6a FrameA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require SerializerFrameAllocationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_entryA A_armexitA A_minvA A_dnoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SerializerLayoutA.
Section Setup.
Context {rc:runConstT}.
  Lemma ser_cb24 : forall (m : word -> option byte) A (jr : list byte), rw_cells psegsAS m A [CB 24 jr] ->
    exists b0 b1 b2 : list byte, rw_cells psegsAS m A [CB 8 b0; CB 8 b1; CB 8 b2].
  Proof.
    intros m A jr H. apply (rw_cells_split_CB psegsAS m A [] 24 jr [] [8; 8; 8]%nat) in H; [| reflexivity].
    cbn [mk_CB_cells app] in H. do 3 eexists. exact H.
  Qed.

   
  Lemma ser_setupA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (SP0 SPF L0 F k sp0 : Z)
      (jr jq : list byte)
      (y1 x3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x19 x20 x21 x24 x25 x26 y28 y29 y30 y31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    0 < L0 -> L0 mod 32 = 0 -> (sp0 = SPF \/ sp0 = L0) -> SP0 <= 2^47 -> SPF mod 32 = 0 -> SP0 - 176 <= SPF <= SP0 - 160 ->
    ATOP + 4096 <= SPF ->
    ((ATOP + 4096 <= L0 /\ L0 + 192 <= SPF)
     \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk L0
          (L0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 2)) ->
    rw_cells psegsAS m L0 [CB 24 jr] -> rw_cells psegsAS m (SPF + 48) [CB 8 jq] ->
    rw_cells psegsAS m (shadow_of L0) [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
    mem_inv psegsAS m -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG L0 24 -> rng RNG (shadow_of L0) 24 -> rng RNG (SPF + 48) 8 ->
    (forall (m' : word -> option byte) (z10 z11 z13 z14 z15 z16 : word),
       munch [(SPF + 48, SPF + 56); (L0, L0 + 24); (shadow_of L0, shadow_of L0 + 24)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       rw_cells psegsAS m' L0 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrAS.a_dsl_serialize_3); C8 (Z_to_bv 64 A_SER)] ->
       rw_cells psegsAS m' (shadow_of L0) ser_shpatA ->
       rw_cells psegsAS m' (SPF + 48) [C8 (Z_to_bv 64 L0)] ->
       Q (MS (mkR y1 (Z_to_bv 64 sp0) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF)
                  z10 z11 (Z_to_bv 64 5) z13 z14 z15 z16 y17
                  (Z_to_bv 64 F) x19 x20 x21 (Z_to_bv 64 (k + -1)) (Z_to_bv 64 SHB) x24 x25 (Z_to_bv 64 (shadow_of L0)) (Z_to_bv 64 L0)
                  y28 y29 y30 y31)
             FRG (Z_to_bv 64 A_SER_DISP) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 sp0) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 F) x19 x20 x21 (Z_to_bv 64 k) (Z_to_bv 64 SHB) x24 x25 x26 (Z_to_bv 64 L0) y28 y29 y30 y31)
          FRG (Z_to_bv 64 A_SER_JOIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros L0P L32 SPE SPH SF32 SFB SPA L0B JR JQ SHC MI RIMG RL0 RSH RJQ K.
    unfold A_SER_JOIN, A_SER_DISP, A_SER in *.
     
    assert (SBR : AddrAS.img_hi <= Z.shiftr L0 3 + SHB /\ Z.shiftr L0 3 + SHB + 24 <= SPF /\
                  (Z.shiftr L0 3 + SHB + 24 <= L0 \/ L0 + 24 <= Z.shiftr L0 3 + SHB) /\ L0 + 24 <= SPF + 48).
    { pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize in L0B.
      change (2 ^ (6 + 2)) with 256 in L0B.
      unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - L0B L0P SPA SFB SPH AL AH. Z.div_mod_to_equations. lia. }
    destruct (ser_cb24 m L0 jr JR) as (b0 & b1 & b2 & JR3). clear JR.
    change (shadow_of L0) with (Z.shiftr L0 3 + SHB) in SHC, RSH.
    change (id (rw_cells psegsAS m (Z.shiftr L0 3 + SHB) [CB 24 (repeat (Z_to_bv 8 0) 24)])) in SHC.
    pose proof (munch_refl [(SPF + 48, SPF + 56); (L0, L0 + 24)] m) as MU2. pose proof (wmono_refl psegsAS m) as WM2.
    pose proof (munch_refl [(SPF + 48, SPF + 56); (L0, L0 + 24); (Z.shiftr L0 3 + SHB, Z.shiftr L0 3 + SHB + 24)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
     
    zstep.
    do 9 zstep.
    do 3 zstep.
    do 2 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC2 : rw_cells psegsAS mc (Z.shiftr L0 3 + SHB) [CB 24 (repeat (Z_to_bv 8 0) 24)]) end.
    { unfold id in SHC. eapply rw_cells_munch; [exact SHC| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
      split; [lia|]. split; [lia| exact I]. }
    clear SHC MU2 WM2. set (SBa := Z.shiftr L0 3 + SHB) in *.
    assert (ESB : id (SBa = Z.shiftr L0 3 + SHB)) by reflexivity.
    clearbody SBa.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC1 : rw_cells psegsAS mc SBa (repeat (C1 (Z_to_bv 8 0)) 24)) end.
    { destruct SHC2 as ((WF & BA) & WR). split; [split|]; [cbn; repeat split| exact BA| exact WR]. }
    clear SHC2. cbn [repeat] in SHC1.
    vnv_hide_cells_but SHC1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (munch_refl [(SBa, SBa + 24)] mc) as MU3; pose proof (wmono_refl psegsAS mc) as WM3 end.
     
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-14)) with (Z_to_bv 64 18446744073709551602) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-15)) with (Z_to_bv 64 18446744073709551601) by (apply Z_to_bv_eqm; reflexivity).
    do 4 (zstep;try rewrite le1_Z;try mem_after_store).
    do 2 zstep.
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm;reflexivity).
    do 4 (zstep;try rewrite le1_Z;try mem_after_store).
    zstep.
    do 16 (zstep;try rewrite le1_Z;try mem_after_store).
    vnv_unhide_cells MU3. clear MU3 WM3.
    assert (E15 : Z_to_bv 8 18446744073709551601 = Z_to_bv 8 (-15)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E13 : Z_to_bv 8 18446744073709551603 = Z_to_bv 8 (-13)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E14 : Z_to_bv 8 18446744073709551602 = Z_to_bv 8 (-14)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E8 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite ?E15, ?E13, ?E14, ?E8 in SHC1.
    apply evtF_done.
    unfold id in ESB. subst SBa. change (Z.shiftr L0 3 + SHB) with (shadow_of L0) in SHC1, MU.
    eapply K; [exact MU| exact WM| exact MI| exact JR3| | exact JQ].
    unfold ser_shpatA. cbn [map]. exact SHC1.
  Qed.

End Setup.
