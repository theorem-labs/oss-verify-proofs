(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import tr_hget_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require tr_hget_S_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import hget0_siteS hgetN_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require hget0_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section HgetNPf.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).

   
  Lemma presS_Arm_of_munch : forall F st L (Wl : list (Z * Z)) m m',
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - S_DS_FRAME ->
    munch Wl m m' -> wmono psegsS m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winArmS F a) Wl ->
    presS F (winArmS F) m m'.
  Proof using.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winArmS F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclientS, PRELRO_LO, GLOBALS_TOP in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      unfold winArmS, winVS, winDS, S_V_OFF, S_DS_FRAME in *. lia.
    - unfold winArmS, winVS, winDS, S_V_OFF, S_DS_FRAME in *. lia.
  Qed.

  Theorem hgetN_siteS_proof : hgetN_siteS_stmt.
  Proof using.
    intros gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LRF LRV LRK LRNZ. unfold hgetN_siteS_body.
    intros F d st m c kind sA sold x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
           x29 x30 x31 FR fc AOK MC KIN SA1 SA2 CELL.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                       & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof WF as WF0. destruct WF0 as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL _ _ _ _ _].
    pose proof ATOP_lo as AL.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME, S_DS_SAVES_OFF in *.
    assert (KR : 0 <= kind < 2^31) by (cbn in KIN; unfold K_RAW, K_ZBUF, K_DEF, K_INF, K_GZ, K_FD in KIN; lia).
     
    set (b0 := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
    set (d1 := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1)).
    assert (D1 : d1 = sd_pc d (hget0_pcS d)).
    { unfold d1, hget0_pcS. destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia;
        [rewrite hget0_siteS_proof.sd_pc_same; reflexivity| reflexivity]. }
    assert (B0R : 0 <= b0 < 256).
    { unfold b0. destruct (d_fe d <=? d_pc d); [lia|]. unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
      - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
      - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
    unfold dsl_hget.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 16)%N, d1) /\ s' = st /\ ms' =
      MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) (wz kind) (wz sA) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz S_DSL_HGET0) fc None m (seg_rom psegsS)).
    { unfold dsl_choice.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d1) /\ s' = st /\ ms' =
        MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) (wz kind) (wz sA) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz S_DSL_HGET0) fc None m (seg_rom psegsS)).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold b0, d1. destruct (d_fe d <=? d_pc d); reflexivity.
      - intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
    apply implMD_pure.
     
    assert (DH1 : d_h d1 = d_h d) by (rewrite D1; destruct d; reflexivity).
    assert (WFC : vmc_wf c).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      - pose proof (PA_fr_lib.arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V)). }
    assert (HSC : hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N kind (d_h d1)
                  = match mscan 16 0 (chb c (to_bytes (d_prog d))) kind (mv_h c) with None => None | Some s => Some (Z.to_N s) end).
    { rewrite DH1. rewrite (hget0_siteS_proof.chb_model d c E3 E5 WP ltac:(lia)). fold b0.
      change (N.to_nat (DSL_HANDLES Lz)) with 16%nat. change 0%N with (Z.to_N 0).
      apply (hget0_siteS_proof.hscan_mscanS hp); [exact HSR| exact WHL| exact B0R| lia]. }
    rewrite HSC.
     
    assert (PCB : d_op_off d <= hget0_pcS d <= d_fe d).
    { unfold hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    set (WIN := [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (sA, sA + 8)]).
    assert (WBW : PA_fr_lib.wbelow WIN (ac_lo F) (ac_sp F + S_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow, WIN. repeat constructor; cbn; unfold S_V_OFF; lia. }
    assert (MINV : forall m' w, VAT psegsS m' (ac_sp F + S_V_OFF) (set_pc c (chpc c)) -> rw_cells psegsS m' sA [C8 w] ->
                     munch WIN m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
                     MemInvSc librep hp F (sd_pc d (hget0_pcS d)) st m' (set_pc c (hget0_pcS d))).
    { intros m' w V' C' MU WM MI'. rewrite (hget0_siteS_proof.hget0_pcS_mv d c E3 E5) in V'.
      eapply (PA_fr_lib.minvc_step librep hp LRF LRV F d (sd_pc d (hget0_pcS d)) st m m' _ c (set_pc c (hget0_pcS d)));
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact V'
              | (apply hget0_siteS_proof.vm_rel_sd_pc; exact REL)
              | (apply hget0_siteS_proof.vm_wf_sd_pc; [exact WF| exact PCB])
              | reflexivity | (destruct d; reflexivity) | apply Z.le_refl | (destruct d; apply Z.le_refl) | idtac ].
       
      destruct (stk_split psegsS m (ac_lo F) sA (ac_sp F) ST ltac:(unfold S_V_OFF in *; lia)) as [SL SH].
      destruct (stk_split psegsS m sA (sA + 8) (ac_sp F) SH ltac:(unfold S_V_OFF in *; lia)) as [_ SH2].
      pose proof (stk_of_rw_cells psegsS m' _ _ C') as SC.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SC.
      eapply (stk_merge psegsS m' _ sA); [| | unfold S_V_OFF in *; lia].
      - eapply stk_transport_disjoint; [exact SL| exact MU| exact WM|].
        unfold WIN. cbn [disjoint_from]. split; [left; unfold S_V_OFF in *; lia| split; [left; lia| exact I]].
      - eapply (stk_merge psegsS m' _ (sA + 8)); [exact SC| | unfold S_V_OFF in *; lia].
        eapply stk_transport_disjoint; [exact SH2| exact MU| exact WM|].
        unfold WIN. cbn [disjoint_from].
        split; [first [left; unfold S_V_OFF in *; lia | right; unfold S_V_OFF in *; lia]| split; [right; lia| exact I]]. }
    assert (PRES : forall m', munch WIN m m' -> wmono psegsS m m' -> presS F (winArmS F) m m').
    { intros m' MU WM. eapply presS_Arm_of_munch; [exact HP| unfold S_DS_FRAME; lia| exact MU| exact WM|].
      unfold WIN. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn; intros q Hq.
      - left. unfold winVS, S_V_OFF in *. lia.
      - right. unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF in *. lia. }
    unfold wz, S_DSL_HGET0.
    eapply (tr_hget_S_proof.tr_hget_S_proof _ (ac_sp F + S_V_OFF) sA kind c (to_bytes (d_prog d)) sold m FR fc
              x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
      first [ exact V| exact WFC| exact MEMI| exact KR| exact CELL
            | (unfold u8ro; rewrite E1; exact PAY)
            | (rewrite PA_fr_lib.to_bytes_length, E2; reflexivity)
            | (rewrite E3, E5; lia) | (rewrite E5, E2; unfold zlength in *; lia)
            | (unfold S_V_OFF in *; rewrite ?E1, ?E2; unfold zlength in *; lia)
            | (unfold S_V_OFF in *; lia)
            | idtac ].
    -  
      intros m' y13 y14 y15 y16 NF V' C' MU WM MI'.
      rewrite NF. cbn iota.
      apply evt_done. unfold hgetN_postS. cbn [fst snd].
      exists y13, y14, y15, y16, m'.
      split; [unfold hget0_a0S, wz; reflexivity|].
      split; [reflexivity|]. split; [exact D1|].
      split; [rewrite D1; exact (MINV m' sold V' C' MU WM MI')|].
      split; [unfold hget0_a0S; lia|].
      split; [exact C'|].
      split; [exact MU|]. split; [exact WM|]. exact (PRES m' MU WM).
    -  
      intros slot m' y13 y14 y15 y16 FD. cbv zeta. intros V' C' MU WM MI'.
      rewrite FD. cbn iota.
      pose proof (mscan_range _ _ _ _ _ _ FD) as (SR & SK).
      apply evt_done. unfold hgetN_postS. cbn [fst snd].
      exists y13, y14, y15, y16, m'.
      assert (A0 : hget0_a0S c (Some (Z.to_N slot, nthN (Z.to_N slot) (d_h d1) h_empty)) = hpp (nth (Z.to_nat slot) (mv_h c) hzero)).
      { unfold hget0_a0S. apply hget0_siteS_proof.pws_nthN_hpp; [lia|]. rewrite (wf_h_len c WFC). unfold NHANDLES. lia. }
      rewrite A0.
      split; [unfold wz; reflexivity|].
      split; [reflexivity|]. split; [exact D1|].
      split; [rewrite D1; exact (MINV m' _ V' C' MU WM MI')|].
      pose proof (hs_rel_nth hp (d_h d) (mv_h c) (Z.to_nat slot) h_empty hzero HSR ltac:(rewrite WHL; lia)) as HR.
      destruct (nth (Z.to_nat slot) (mv_h c) hzero) as [[k p] n] eqn:EC. cbn in HR. destruct HR as (HK & HPP & PR & HN).
      try rewrite EC in SK. unfold hkd in SK. cbn in SK. unfold hpp. cbn [fst snd].
      assert (EE : nthN (Z.to_N slot) (d_h d1) h_empty = nth (Z.to_nat slot) (d_h d) h_empty).
      { rewrite DH1, nthN_nth. f_equal. lia. }
      rewrite EE.
      set (e := nth (Z.to_nat slot) (d_h d) h_empty) in *.
      assert (HKE : h_kind e = kind) by (rewrite <- SK, HK; reflexivity).
      assert (HPE : h_p e <> None).
      { destruct (LRK m d (pws c) LA LBL LR) as (KE & _ & _).
        pose proof (KE e ltac:(unfold e; apply nth_In; rewrite WHL; lia)) as (KD & KI & K0 & KHP & KRW & KZB & KGZ & KFD).
        cbn in KIN. destruct KIN as [X|[X|[X|[X|[X|[X|[]]]]]]]; rewrite <- X in HKE.
        - destruct (proj1 KRW HKE) as (bs & ->). discriminate.
        - destruct (proj1 KZB HKE) as (bs & ->). discriminate.
        - destruct (proj1 KD HKE) as (z & ds & ->). discriminate.
        - destruct (proj1 KI HKE) as (z & s0 & ->). discriminate.
        - destruct (proj1 KGZ HKE) as (g & ->). discriminate.
        - destruct (proj1 KFD HKE) as (fd & ->). discriminate. }
      assert (P0 : 0 < p).
      { destruct (h_p e) as [o|] eqn:HPO; [| contradiction]. apply (LRNZ o p). exact HPP. }
      split; [lia|].
      split.
      { split; [lia|]. split; [unfold e; rewrite nthN_nth; f_equal; lia|]. split; [exact HKE|]. split; [exact HPE|].
        split; [exact HPP|]. split; [exact P0|].
        try rewrite EC in C'. unfold hnn in C'. cbn in C'.
        first [ (rewrite HN in C'; exact C') | (rewrite <- HN in C'; exact C') | (unfold wz; rewrite HN; exact C')
              | (unfold wz; rewrite <- HN; exact C') ]. }
      split; [exact MU|]. split; [exact WM|]. exact (PRES m' MU WM).
  Qed.
End HgetNPf.
