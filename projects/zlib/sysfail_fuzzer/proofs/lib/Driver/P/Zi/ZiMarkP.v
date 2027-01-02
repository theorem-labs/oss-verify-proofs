(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ZRepP ZRepLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiEndWalkP ZiEndWalkPProof ZiLawsP ZiUpdP ZiApiP ZiApiKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyWalkPLem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma is6_wasPm : forall (m : mem) S p s, IS6P.is6_scalars m S p s -> MemRel.cell DPSImg.psegsS m (S + 7168) 4 (is_was s).
Proof. intros m S p s H. exact (MemRel.fields_nth DPSImg.psegsS m S _ _ 31 7168 4%nat _ H eq_refl eq_refl). Qed.

 
Lemma sx32_mod32Pm : forall x, bv_unsigned (sx32 (Z_to_bv 64 x)) mod 2^32 = x mod 2^32.
Proof.
  intros x. unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_swrap, bv_half_modulus, bv_modulus, bv_wrap.
  change (2 ^ Z.of_N 64) with (2^64). change (2 ^ Z.of_N 32) with (2^32). change (2^32 `div` 2) with (2^31).
  rewrite Z.mod_mod_divide by (exists (2^32); reflexivity).
  rewrite Zminus_mod_idemp_l. replace (x mod 2 ^ 64 + 2 ^ 31 - 2 ^ 31) with (x mod 2^64) by ring.
  apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

 
Lemma mark_bvPm : forall back r, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 back) ≪ 16 + r) = Z_to_bv 64 (back * 65536 + r).
Proof.
  intros back r. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 16) with 65536.
  rewrite Zplus_mod, Zmult_mod_idemp_l, <- Zplus_mod. reflexivity.
Qed.

Section MarkP.
  Context {rc : runConstT}.

  Theorem mark_P : inflateMark_stmtP ZiRepP.srep_inf.
  Proof.
    unfold inflateMark_stmtP. intros until ist. intros PRE.
    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (ZiApiKitP.srep_inf_openP _ _ _ _ _ _ SR) as (st' & S & W & hh & SQ & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    destruct (ZiUpdP.seq_core3Pu ist st' SQ) as (EMD & _ & _).
    assert (EBK : is_back st' = is_back ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & SC & _ & _ & RG & _).
    pose proof (IS6P.is6_back _ _ _ _ SC) as CBK. pose proof (IS6P.is6_length _ _ _ _ SC) as CLN. pose proof (is6_wasPm _ _ _ _ SC) as CWS. cbn [is_back is_length is_was iset_head] in CBK, CLN, CWS.
    assert (BKC : rw_cells psegsS m (S + 7164) [C4 (Z_to_bv 64 (is_back st'))]) by (eapply ZiUpdP.cell_rw_C4Pu; [exact CBK| exact WRS| lia| lia]).
    assert (LNC : rw_cells psegsS m (S + 108) [C4 (Z_to_bv 64 (is_length st'))]) by (eapply ZiUpdP.cell_rw_C4Pu; [exact CLN| exact WRS| lia| lia]).
    assert (WSC : rw_cells psegsS m (S + 7168) [C4 (Z_to_bv 64 (is_was st'))]) by (eapply ZiUpdP.cell_rw_C4Pu; [exact CWS| exact WRS| lia| lia]).
    unfold ZiRepP.isk_ranges in RG.
    assert (RBK : -2^31 <= is_back st' < 2^31) by (decompose [and] RG; lia).
    assert (RLN : 0 <= is_length st' < 2^32) by (decompose [and] RG; lia).
    assert (RWS : 0 <= is_was st' < 2^32) by (decompose [and] RG; lia).
    clear RG.
    apply ZiEndWalkPProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkPProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR.
     
    zstep. zstep. zstep. bf B0.
     
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    zstep. zstep. bf B4.
     
    zstep. zstep. bt B6.
     
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkPProof.swrap_mode_e (is_mode ist)) by lia. rewrite (ZiEndWalkPProof.mode_ltu_e (is_mode ist)) by lia. bf B7.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
    destruct SQ as (_ & _ & LL & _ & LW & _).
    assert (RB : -2^31 <= is_back ist < 2^31) by (rewrite <- EBK; exact RBK).
    destruct (Z.eq_dec (is_mode ist) 16204) as [EM|EM].
    -  
      br_t_by B8 ltac:(lia).
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
      assert (ELN : is_length st' = is_length ist) by (apply LL; left; unfold InflateIeq.live_length; rewrite EM; reflexivity).
      assert (EWS : is_was st' = is_was ist) by (apply LW; unfold InflateIeq.live_was; rewrite EM; reflexivity).
      assert (EV : InflateApi2.inflateMark_m ist = is_back ist * 65536 + (is_was ist - is_length ist) mod 2^32).
      { unfold InflateApi2.inflateMark_m. rewrite CK, EM. reflexivity. }
      match goal with |- context [Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (is_back st'))) ≪ 16 + ?R)] =>
        replace (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (is_back st'))) ≪ 16 + R)) with (Z_to_bv 64 (InflateApi2.inflateMark_m ist))
      end.
      2:{ rewrite EV. rewrite (Stdio_pure.sx32_small (is_back st')) by lia. rewrite mark_bvPm, EBK, ZiApiP.zext_swrap32Pa.
          f_equal. f_equal.
          rewrite (Zminus_mod (bv_unsigned (sx32 (Z_to_bv 64 (is_was st'))))), !sx32_mod32Pm, <- Zminus_mod, ELN, EWS.
          reflexivity. }
      split; [rewrite EV; pose proof (Z.mod_pos_bound (is_was ist - is_length ist) (2^32) ltac:(lia)); lia|].
      eapply ZiApiP.pure_post_samePa; eassumption.
    - br_f_by B8 ltac:(lia).
       
      zstep. zstep.
      destruct (Z.eq_dec (is_mode ist) 16195) as [EC|EC].
      +  
        br_f_by B9 ltac:(lia).
        zstep. zstep. zstep. zstep. zstep. apply evt_done.
        assert (ELN : is_length st' = is_length ist) by (apply LL; left; unfold InflateIeq.live_length; rewrite EC; reflexivity).
        assert (EV : InflateApi2.inflateMark_m ist = is_back ist * 65536 + is_length ist).
        { unfold InflateApi2.inflateMark_m. rewrite CK, EC. reflexivity. }
        assert (RL : 0 <= is_length ist < 2^32) by (rewrite <- ELN; exact RLN).
        match goal with |- context [Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (is_back st'))) ≪ 16 + ?R)] =>
          replace (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (is_back st'))) ≪ 16 + R)) with (Z_to_bv 64 (InflateApi2.inflateMark_m ist))
        end.
        2:{ rewrite EV. rewrite (Stdio_pure.sx32_small (is_back st')) by lia. rewrite mark_bvPm, EBK.
            f_equal. f_equal. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
            rewrite (sx32_mod32Pm (is_length st')), ELN, Z.mod_small by exact RL. reflexivity. }
        split; [rewrite EV; lia|].
        eapply ZiApiP.pure_post_samePa; eassumption.
      +  
        br_t_by B9 ltac:(lia).
        zstep. zstep. zstep. zstep. apply evt_done.
        assert (EV : InflateApi2.inflateMark_m ist = is_back ist * 65536 + 0).
        { unfold InflateApi2.inflateMark_m. rewrite CK. unfold COPY, MATCH.
          rewrite (proj2 (Z.eqb_neq _ _) EC), (proj2 (Z.eqb_neq _ _) EM). reflexivity. }
        replace (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (is_back st'))) ≪ 16)) with (Z_to_bv 64 (InflateApi2.inflateMark_m ist)).
        2:{ rewrite EV. rewrite (Stdio_pure.sx32_small (is_back st')) by lia.
            rewrite <- (Z.add_0_r (bv_unsigned (Z_to_bv 64 (is_back st')) ≪ 16)), mark_bvPm, EBK. reflexivity. }
        split; [rewrite EV; lia|].
        eapply ZiApiP.pure_post_samePa; eassumption.
  Qed.
End MarkP.
