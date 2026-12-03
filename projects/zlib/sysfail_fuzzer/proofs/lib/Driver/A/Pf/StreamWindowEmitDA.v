(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem RunConst Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes H_seru32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SerializerCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import StreamWindowDefsA StreamWindowLoopDA.
Section SerWinA.
  Context {rc : runConstT}.

  
  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.

  
  Lemma ser_winDA : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS sp lo dp lp rcv SPF : Z) (d : list Z) (jl : word)
      (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    win_preA RNG S QS sp lo dp lp rcv d jl s m ->
    sp <= SPF + 16 -> SPF + 24 <= 2^47 -> (SPF + 24 <= S \/ S + 20 <= SPF + 16) ->
    rw_cells psegsAS m (SPF + 16) [C8 (wz (QS + 1))] -> rng RNG (SPF + 16) 8 ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y28 : word),
       munch [(sp - 16, sp); (S, S + 20)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       A_serU32A.scellsA m' S (s ++ DslZlib.ser_window (rcv, d)) ->
       rw_cells psegsAS m' (SPF + 16) [C8 (wz (QS + 1))] ->
       evtF psegsAS RNG Q (MS (mkR y1 (wz sp) x3 x4 y5 y6 y7 x8 (wz SPF) y10 y11 y12 y13 y14 y15 y16 y17 x18 (wz S) y20 y22 (wz (S + 8)) (wz SHB) x24 x25 x26 x27 y28 x29 x30 x31)
                            F (wz A_WIN_JOIN_D) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 (wz SPF) (wz rcv) x11 x12 x13 x14 x15 x16 x17 x18 (wz S) (wz lp) (wz dp) (wz (S + 8)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WIN_D) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PRE SPS SP24 SLA SLOT RSL K.
    destruct PRE as (S8 & SH & S47 & EQS & QS3 & SP16 & LOH & LO & SP47 & APART & MI & ST & SHB0 & SZS & SC
                     & RCR & DL & DB & LPC & DPB & DPL & DPH & DSZ & RS & RQS & RF & RIMG & RLP & RDS).
    unfold A_WIN_D, A_WIN_JOIN_D in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    assert (DL0 : 0 <= zlength d) by (unfold zlength; lia).
    assert (QSB : SHB <= QS /\ QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    unfold SHB, HIGHMEM_LO in QSB.
    
    assert (SLOTW : forall W mm mm', munch W mm mm' -> rw_cells psegsAS mm (SPF + 16) [C8 (wz (QS + 1))] ->
                    (forall x, SPF + 16 <= x < SPF + 24 -> outside W x) -> rw_cells psegsAS mm' (SPF + 16) [C8 (wz (QS + 1))]).
    { intros W mm mm' M C O. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.rw_cells_munch; [exact C| exact M|].
      intros x Hx. apply O. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia. }
    
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|RN].
    - subst rcv. brF_f Br. clear Br.
      change (0 =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_OK) with true in LPC. cbv iota in LPC.
      
      zstep. rewrite (sx32_small (zlength d)) by lia. zstep. zstep.
      brF_f Br. clear Br.
      
      zstep. zstep. zstep.
      eapply (A_serU32A.ser_u32A Q RNG S QS (zlength d) sp lo s); try eassumption; try reflexivity; try lia.
      intros m1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU1 WM1 MI1 ST1 SC1.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      assert (SLOT1 : rw_cells psegsAS m1 (SPF + 16) [C8 (wz (QS + 1))])
        by (apply (SLOTW _ m m1 MU1 SLOT); intros x Hx; cbn [outside]; repeat split; try exact I; lia).
      
      zstep. zstep.
      destruct (Z.eq_dec (zlength d) 0) as [D0|DP].
      + brF_t Br. clear Br.
        assert (DN : d = []) by (destruct d; [reflexivity| unfold zlength in D0; cbn [length] in D0; lia]). subst d.
        eapply K; [exact MU1| exact WM1| exact MI1| exact ST1| | exact SLOT1].
        unfold DslZlib.ser_window. cbn [zlength length Z.of_nat Z.eqb Z.leb andb app].
        rewrite app_nil_r. exact SC1.
      + brF_f Br. clear Br.
        set (s1 := s ++ DslState.ser_u32 (zlength d)) in *.
        assert (SZS1 : bytes_at psegsAS m1 QS (repeat (Z_to_bv 8 0) 3)).
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch; [exact SZS| exact MU1|].
          intros j Hj; rewrite repeat_length in Hj; cbn [outside]. repeat split; try exact I; lia. }
        
        srd SZS1 1 (wa (QS + 1)).
        zstep. zstep. if_false.
        unfold A_serU32A.scellsA in SC1.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        assert (CL : 0 <= zlength (firstn (Z.to_nat 4194304) s1) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
        replace (Z.land (zlength (firstn (Z.to_nat 4194304) s1)) 18446744073709551615)
          with (zlength (firstn (Z.to_nat 4194304) s1))
          by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
        rewrite (Z.mod_small (zlength (firstn (Z.to_nat 4194304) s1)) 18446744073709551616) by lia. rewrite (H_serbytes.cap_ctr_bv (zlength (firstn (Z.to_nat 4194304) s1))) by lia.
        rewrite <- EQS.
        set (bs := Stdio.to_bytes d) in *.
        assert (LBS : Z.of_nat (length bs) = zlength d) by (subst bs; unfold Stdio.to_bytes, zlength; rewrite length_map; reflexivity).
        assert (BZ : map bv_unsigned bs = d).
        { subst bs. unfold Stdio.to_bytes. rewrite map_map. rewrite <- (map_id d) at 2. apply map_ext_in.
          intros b Hb. rewrite Forall_forall in DB. specialize (DB b Hb). rewrite Z_to_bv_unsigned.
          apply bv_wrap_small. change (bv_modulus 8) with 256. lia. }
        pose proof (ser_win_loopDA (Z.to_nat (zlength d)) Q RNG S QS dp (zlength d) 0 (firstn (Z.to_nat 4194304) s1)
                      (if zlength s1 <=? 4194304 then 0 else 1) bs m1) as L0.
        rewrite !Z.add_0_r, Z.sub_0_r in L0.
        change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L0. rewrite app_nil_r in L0.
        eapply L0; try eassumption; try lia.
        * eapply A_u32.shz_munch; [lia| lia| lia| | exact (DSZ ltac:(lia))| exact MU1].
          intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia.
        * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch; [exact DPB| exact MU1|].
          intros j Hj. unfold bs, Stdio.to_bytes in Hj. rewrite length_map in Hj. cbn [outside].
          unfold zlength in *. repeat split; try exact I; lia.
        * eapply rng_sub; [exact RIMG| lia| lia].
        * exact (RDS ltac:(lia)).
        * intros m2 z10 z11 z12 z13 z15 z16 z20 z22 MU2 WM2 MI2 SC2.
          rewrite BZ in SC2.
          eapply K; [eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MU2]]
                    | eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| | | ].
          -- intros x Hx. cbn [outside] in Hx |- *. tauto.
          -- eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2|].
             cbn [disjoint_from]. split; [lia| exact I].
          -- unfold A_serU32A.scellsA. unfold DslZlib.ser_window. change (ZIface.zlength d) with (zlength d).
             replace ((0 =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_OK) && (zlength d <=? 32768))%bool with true
               by (symmetry; apply andb_true_iff; split; [reflexivity| apply Z.leb_le; lia]).
             rewrite app_assoc. fold s1.
             exact (A_serU32A.ser_cells_convA_K (Z.to_nat 4194304) m2 S s1 d (zlength d) (Z2Nat.id 4194304 ltac:(lia))
                      ltac:(unfold zlength in *; lia) ltac:(lia) SC2).
          -- apply (SLOTW _ m1 m2 MU2 SLOT1). intros x Hx. cbn [outside]. repeat split; try exact I; lia.
    - 
      brF_t_by Br ltac:(change 18446744073709551615 with (Z.ones 64) in Br; try rewrite Z.land_ones in Br by lia;
                        Z.div_mod_to_equations; lia). clear Br.
      zstep. zstep. zstep.
      eapply (A_serU32A.ser_u32A Q RNG S QS (-1) sp lo s); try eassumption; try reflexivity; try lia.
      intros m1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU1 WM1 MI1 ST1 SC1.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      eapply K; [exact MU1| exact WM1| exact MI1| exact ST1| |].
      + unfold DslZlib.ser_window. change (ZIface.zlength d) with (zlength d).
        replace ((rcv =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_OK) && (zlength d <=? 32768))%bool with false
          by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_OK; lia).
        replace (DslState.ser_u32 4294967295) with (DslState.ser_u32 (-1)) by (vm_compute; reflexivity).
        exact SC1.
      + apply (SLOTW _ m m1 MU1 SLOT). intros x Hx. cbn [outside]. repeat split; try exact I; lia.
  Qed.
End SerWinA.
