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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Section ScanS.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Lemma hs_rel_kindS : forall (dh : list (handle DslZlibS.zobj)) mh i, hs_rel hp dh mh -> (i < length dh)%nat ->
    hkd (nth i mh hzero) = h_kind (nth i dh h_empty).
  Proof.
    intros dh mh i R L. pose proof (hs_rel_nth hp dh mh i h_empty hzero R L) as HR.
    destruct (nth i mh hzero) as [[k p] n]. cbn in HR |- *. unfold hkd. cbn. destruct HR as (E & _). exact E.
  Qed.
  Lemma hscan_mscanS : forall k i b kind (dh : list (handle DslZlibS.zobj)) mh,
    hs_rel hp dh mh -> length dh = 16%nat -> 0 <= b < 256 -> 0 <= i ->
    hscan Lz k (Z.to_N i) (Z.to_N b mod 16)%N kind dh
    = match mscan k i b kind mh with None => None | Some s => Some (Z.to_N s) end.
  Proof.
    induction k as [|k IH]; intros i b kind dh mh R L B I0; cbn [hscan mscan]; [reflexivity|].
    change (DSL_HANDLES Lz) with 16%N.
    assert (ES : ((Z.to_N b mod 16 + Z.to_N i) mod 16)%N = Z.to_N ((b + i) mod 16)).
    { pose proof (Z.mod_pos_bound b 16 ltac:(lia)). pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)).
      apply N2Z.inj. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, !Z2N.id by lia. change (Z.of_N 16) with 16.
      rewrite Z.add_mod_idemp_l by lia. reflexivity. }
    rewrite ES. rewrite nthN_nth. replace (N.to_nat (Z.to_N ((b + i) mod 16))) with (Z.to_nat ((b + i) mod 16)) by lia.
    rewrite <- (hs_rel_kindS dh mh) by (try exact R; rewrite L; pose proof (Z.mod_pos_bound (b + i) 16); lia).
    destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((b + i) mod 16)) mh hzero)) kind) as [E|NE]; [reflexivity|].
    replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia. apply IH; auto. lia.
  Qed.
End ScanS.

 
Lemma pws_nthN_hpp : forall c i, 0 <= i -> (Z.to_nat i < length (mv_h c))%nat ->
  nthN (Z.to_N i) (pws c) 0 = hpp (nth (Z.to_nat i) (mv_h c) hzero).
Proof.
  intros c i H0 HL. rewrite nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
  unfold pws, hpp. rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) hzero (Z.to_nat i)).
  apply nth_indep. rewrite length_map. exact HL.
Qed.

 
Lemma sd_pc_same : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.

 
Lemma hget0_pcS_mv : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d -> chpc c = hget0_pcS d.
Proof. intros d c E1 E2. unfold chpc, hget0_pcS. rewrite E1, E2. reflexivity. Qed.
Lemma chb_model : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  chb c (to_bytes (d_prog d)) = (if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
Proof.
  intros d c E1 E2 FB PC. unfold chb. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)); destruct (Z.leb_spec (d_fe d) (d_pc d)); try lia; try reflexivity.
  apply PA_fr_lib.zbyte_at_to_bytes; assumption.
Qed.

Section Hget0Pf.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).

   
  Lemma presS_V_of_munch : forall F st L (Wl : list (Z * Z)) m m',
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - S_DS_FRAME ->
    munch Wl m m' -> wmono psegsS m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winVS F a) Wl ->
    presS F (winVS F) m m'.
  Proof.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winVS F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclientS, winVS, PRELRO_LO, GLOBALS_TOP, S_V_OFF, S_DS_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.

  Theorem hget0_siteS_proof : hget0_siteS_stmt.
  Proof.
    intros gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LRF LRV LRK LRNZ. unfold hget0_siteS_body.
    intros F d st m c kind x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FR fc AOK MC KIN.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                       & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof WF as WF0. destruct WF0 as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL _ _ _ _ _].
    pose proof ATOP_lo as AL.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    assert (KR : 0 <= kind < 2^31) by (cbn in KIN; unfold K_RAW, K_ZBUF, K_DEF, K_INF, K_GZ, K_FD in KIN; lia).
     
    set (b0 := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
    set (d1 := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1)).
    assert (D1 : d1 = sd_pc d (hget0_pcS d)).
    { unfold d1, hget0_pcS. destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia;
        [rewrite sd_pc_same; reflexivity| reflexivity]. }
    assert (B0R : 0 <= b0 < 256).
    { unfold b0. destruct (d_fe d <=? d_pc d); [lia|]. unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
      - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
      - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
    unfold dsl_hget.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 16)%N, d1) /\ s' = st /\ ms' =
      MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) (wz kind) (wz 0) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz S_DSL_HGET0) fc None m (seg_rom psegsS)).
    { unfold dsl_choice.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d1) /\ s' = st /\ ms' =
        MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) (wz kind) (wz 0) x13 x14 x15 x16 x17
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
    { rewrite DH1. rewrite (chb_model d c E3 E5 WP ltac:(lia)). fold b0.
      change (N.to_nat (DSL_HANDLES Lz)) with 16%nat. change 0%N with (Z.to_N 0).
      apply (hscan_mscanS hp); [exact HSR| exact WHL| exact B0R| lia]. }
    rewrite HSC.
     
    assert (PCB : d_op_off d <= hget0_pcS d <= d_fe d).
    { unfold hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (WBW : PA_fr_lib.wbelow [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] (ac_lo F) (ac_sp F + S_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow. repeat constructor; cbn; unfold S_V_OFF; lia. }
    assert (MINV : forall m', VAT psegsS m' (ac_sp F + S_V_OFF) (set_pc c (chpc c)) ->
                     munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
                     MemInvSc librep hp F (sd_pc d (hget0_pcS d)) st m' (set_pc c (hget0_pcS d))).
    { intros m' V' MU WM MI'. rewrite (hget0_pcS_mv d c E3 E5) in V'.
      eapply (PA_fr_lib.minvc_step librep hp LRF LRV F d (sd_pc d (hget0_pcS d)) st m m' _ c (set_pc c (hget0_pcS d)));
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact V'
              | (apply vm_rel_sd_pc; exact REL) | (apply vm_wf_sd_pc; [exact WF| exact PCB])
              | reflexivity | (destruct d; reflexivity) | apply Z.le_refl | (destruct d; apply Z.le_refl) | idtac ].
      eapply (stk_transport_disjoint psegsS); [exact ST| exact MU| exact WM|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| unfold S_V_OFF; lia]. }
    assert (PRES : forall m', munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m m' -> wmono psegsS m m' ->
                     presS F (winVS F) m m').
    { intros m' MU WM. eapply presS_V_of_munch; [exact HP| unfold S_DS_FRAME; lia| exact MU| exact WM|].
      apply Forall_cons; [| apply Forall_nil]. cbn. intros q Hq. unfold winVS, S_V_OFF in *. lia. }
    unfold wz, S_DSL_HGET0.
    eapply (tr_hget_S_proof.tr_hget0_S_proof _ (ac_sp F + S_V_OFF) kind c (to_bytes (d_prog d)) m FR fc
              x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
      first [ exact V| exact WFC| exact MEMI| exact KR
            | (unfold u8ro; rewrite E1; exact PAY)
            | (rewrite PA_fr_lib.to_bytes_length, E2; reflexivity)
            | (rewrite E3, E5; lia) | (rewrite E5, E2; unfold zlength in *; lia)
            | (unfold S_V_OFF in *; rewrite ?E1, ?E2; unfold zlength in *; lia)
            | idtac ].
    -  
      intros m' y13 y14 y15 y16 NF V' MU WM MI'.
      rewrite NF. cbn iota.
      apply evt_done. unfold hget0_postS. cbn [fst snd].
      exists y13, y14, y15, y16, m'.
      split; [unfold hget0_a0S, wz; reflexivity|].
      split; [reflexivity|]. split; [exact D1|].
      split; [rewrite D1; exact (MINV m' V' MU WM MI')|].
      split; [unfold hget0_a0S; lia|].
      split; [exact I|].
      split; [exact MU|]. split; [exact WM|]. exact (PRES m' MU WM).
    -  
      intros slot m' y13 y14 y15 y16 FD. cbv zeta. intros V' MU WM MI'.
      rewrite FD. cbn iota.
      pose proof (mscan_range _ _ _ _ _ _ FD) as (SR & SK).
      apply evt_done. unfold hget0_postS. cbn [fst snd].
      exists y13, y14, y15, y16, m'.
      assert (A0 : hget0_a0S c (Some (Z.to_N slot, nthN (Z.to_N slot) (d_h d1) h_empty)) = hpp (nth (Z.to_nat slot) (mv_h c) hzero)).
      { unfold hget0_a0S. apply pws_nthN_hpp; [lia|]. rewrite (wf_h_len c WFC). unfold NHANDLES. lia. }
      rewrite A0.
      split; [unfold wz; reflexivity|].
      split; [reflexivity|]. split; [exact D1|].
      split; [rewrite D1; exact (MINV m' V' MU WM MI')|].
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
      { split; [lia|]. split; [unfold e; rewrite nthN_nth; f_equal; lia|]. split; [exact HKE|]. split; [exact HPE|]. split; [exact HPP| exact P0]. }
      split; [exact MU|]. split; [exact WM|]. exact (PRES m' MU WM).
  Qed.
End Hget0Pf.
