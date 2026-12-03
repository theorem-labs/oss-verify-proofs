(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles SSpFrame ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres PA_fr_lib PA_lib PA_minv PA_sites PA_model P_aflag P_mut_lib A_sitesHP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import minvc_reframe_hS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hdrop_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require hdrop_raw_S P_dsl_hclear_seg_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Local Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.

 
Local Ltac arith_only :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with
      | Prop =>
          lazymatch T with
          | @eq Z _ _ => fail | Z.le _ _ => fail | Z.lt _ _ => fail | Z.ge _ _ => fail | Z.gt _ _ => fail
          | _ /\ _ => fail | ~ _ => fail | @eq nat _ _ => fail | lt _ _ => fail | le _ _ => fail
          | _ => clear H
          end
      end
  end.

Section HdropGenS.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawS hp.
  Hypothesis MINVC_RE : minvc_reframe_hS_stmt librep hp.

   
  Local Lemma hs_rel_kindS : forall dh mh i, hs_rel hp dh mh -> (i < length dh)%nat -> hkd (nth i mh hzero) = h_kind (nth i dh h_empty).
  Proof.
    intros dh mh i R L. pose proof (hs_rel_nth hp dh mh i h_empty hzero R L) as HR.
    destruct (nth i mh hzero) as [[k p] n]. cbn in HR |- *. unfold hkd. cbn. destruct HR as (E & _). exact E.
  Qed.

  Local Lemma hscan_mscanS : forall k i b kind dh mh,
    hs_rel hp dh mh -> length dh = 16%nat -> 0 <= b < 256 -> 0 <= i ->
    hscan DslZlib.Lz k (Z.to_N i) (Z.to_N b mod 16)%N kind dh
    = match mscan k i b kind mh with None => None | Some s => Some (Z.to_N s) end.
  Proof.
    induction k as [|k IH]; intros i b kind dh mh R L B I0; cbn [hscan mscan]; [reflexivity|].
    change (DSL_HANDLES DslZlib.Lz) with 16%N.
    assert (ES : ((Z.to_N b mod 16 + Z.to_N i) mod 16)%N = Z.to_N ((b + i) mod 16)).
    { pose proof (Z.mod_pos_bound b 16 ltac:(lia)). pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)).
      apply N2Z.inj. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, !Z2N.id by lia. change (Z.of_N 16) with 16.
      rewrite Z.add_mod_idemp_l by lia. reflexivity. }
    rewrite ES. rewrite nthN_nth. replace (N.to_nat (Z.to_N ((b + i) mod 16))) with (Z.to_nat ((b + i) mod 16)) by lia.
    rewrite <- (hs_rel_kindS dh mh) by (try exact R; rewrite L; pose proof (Z.mod_pos_bound (b + i) 16); lia).
    destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((b + i) mod 16)) mh hzero)) kind) as [E|NE]; [reflexivity|].
    replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia. apply IH; auto. lia.
  Qed.

   
  Local Lemma kinds_api_ofD : forall Pv : mem -> DS -> list Z -> list block -> list block -> Prop,
    LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv Pv hp ->
    forall m d ps LA LBL e, Pv m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Proof.
    intros Pv LK m d ps LA LBL e LR IN. destruct (LK m d ps LA LBL LR) as (H & _ & _).
    destruct (H e IN) as (A & B & C & D & E & G & _ & _). exact (conj A (conj B (conj C (conj D (conj E G))))).
  Qed.

   
  Local Lemma presS_V_of_armD : forall F m m' W, presS F (winArmS F) m m' -> munch W m m' -> wmono psegsS m m' ->
    (forall a, winDS F a -> outside W a) -> presS F (winVS F) m m'.
  Proof.
    intros F m m' W PA MU WM HDS a Ha HC.
    destruct (Z_lt_le_dec a (ac_sp F - S_DS_FRAME)) as [L1|L1];
      [| destruct (Z_lt_le_dec a (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF)) as [L2|L2]].
    - apply PA; [exact Ha|]. unfold pclientS in HC |- *. destruct HC as [[H1 H2]|HC]; [lia| right; exact HC].
    - split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. apply HDS. unfold winDS. lia.
    - apply PA; [exact Ha|]. unfold pclientS in HC |- *. destruct HC as [[H1 H2]|HC]; [| right; exact HC].
      left. split; [exact H1|]. unfold winArmS, winDS. intros [X|X]; [exact (H2 X)| lia].
  Qed.

  Theorem hdrop_siteS_gen : hdrop_siteS_stmt zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Proof.
    unfold hdrop_siteS_stmt. intros F d st m c kind sp frame
      x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc.
    intros LK KILL LRF LRV AOK MI DINV FRM FSZ SP16 SPD SPLO KK RA2 FRM0 HLOC HTCK.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LRP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & PRL
                      & SYS & SB & MEMI & ST & AUX & GZ).
    lazymatch type of GZ with _ /\ _ => pose proof (proj1 GZ) as GZB0; pose proof (proj2 GZ) as ASTRm | _ => pose proof GZ as GZB0 end.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    unfold HDROP_DEPTH_S, KILL_STACK_S, S_DS_FRAME, S_DSL_HDROP in *. unfold wz in *.
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    pose proof PAY as PAY0.
     
    unfold DslPrimD.dsl_hdrop. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 16) (choiceD 16)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1.
    unfold choiceD. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS0 & _).
    pose proof (hs_rel_length _ _ _ HS0) as HSL. pose proof (vw_h_len _ WF) as DHL.
    assert (HL16 : length (mv_h c) = 16%nat) by (rewrite <- HSL; exact DHL).
    assert (DINV1 : dinv d1).
    { rewrite <- (f_equal snd EU : snd (u8D d) = d1). eapply prstep_dinv; [apply u8D_prstep| destruct (vw_cur _ WF) as (_ & X & _); exact X| exact DINV]. }
    assert (MS1 : d_steps d1 = d_steps d)
      by (rewrite <- (f_equal snd EU : snd (u8D d) = d1); unfold u8D; destruct (d_fe d <=? d_pc d); reflexivity).
     
    assert (EH : hscan DslZlib.Lz (N.to_nat 16) 0 (Z.to_N b mod 16) kind (d_h d1)
                 = match mscan 16 0 b kind (mv_h c) with None => None | Some s => Some (Z.to_N s) end).
    { rewrite KH. change (N.to_nat 16) with 16%nat. change 0%N with (Z.to_N 0). apply hscan_mscanS; [exact HS0| exact DHL| lia| lia]. }
    assert (HSLOT : hdrop_slotS kind d = match mscan 16 0 b kind (mv_h c) with None => None | Some s => Some (Z.to_N s) end).
    { unfold hdrop_slotS. change (u8DS d) with (u8D d). rewrite EU. cbn [fst snd]. rewrite Z2N.inj_mod by lia.
      change (Z.to_N 16) with 16%N. change (DSL_HANDLES DslZlib.Lz) with 16%N. exact EH. }
    apply implMD_getD. rewrite EH.
     
    pose proof AOK as (A16 & ALO & ASTK & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof PRE as (WFp & ALp & VPp & VBp & PLp & PCFE & FEPL & PPp & SEPp). unfold VSIZE in *.
    assert (ARF : AddrPS.img_hi <= ac_lo F /\ 0 <= ac_lo F /\ ac_sp F + S_V_OFF + 648 <= 2^64)
      by (unfold S_V_OFF in *; arith_only; lia).
    assert (KK' : kind = 3 \/ kind = 4) by (destruct KK as [-> | ->]; [left| right]; reflexivity).
    assert (CHB : HgetModelS.chb c (to_bytes (d_prog d)) = b) by (rewrite UB; reflexivity).
    apply implM_prefix'.
    rewrite <- E1 in PAY.
    eapply (hdrop_raw_S.tr_hdrop_raw _ sp (ac_sp F + S_V_OFF) (ac_lo F) kind c (to_bytes (d_prog d)) m FR fc
              x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              x28 x29 x30 x31);
      try first [exact V| exact WFC| exact MEMI| exact PAY| exact STlo| exact PCFE| exact FEPL| exact PLp| exact KK'].
    all: try (clear - ARF SPLO SPD FSZ SP16 E1 E2 E3 E4 E5 ALp VPp VBp PLp PCFE FEPL PPp SEPp PPOS PTOP IB1 IB2 IB3 A16 ALO ASTK ATR AB47 AL AH;
              unfold S_V_OFF, zlength in *; lia).
     
    1: { intros NF m' y12 y13 y14 y15 y16 y17 V' ST' MU WM MI'. apply evt_done.
         rewrite CHB in NF. change (HgetModelS.chpc c) with (u8_pc c) in V'.
         rewrite NF. apply implMD_ret. apply evt_done.
         set (c' := set_pc c (u8_pc c)) in *.
         assert (FRM' : rw_cells psegsS m' sp frame)
           by (eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; unfold S_V_OFF in *; clear - ARF SPLO SPD FSZ; lia]).
         assert (STF : stk psegsS m' (ac_lo F) (ac_sp F)).
         { pose proof (stk_release psegsS m' (ac_lo F) sp frame ST' FRM' ltac:(lia)) as X.
           destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ SThi ltac:(lia)) as [_ Y].
           assert (Y' : stk psegsS m' (sp + Z.of_nat (cells_size frame)) (ac_sp F))
             by (eapply stk_transport_disjoint; [exact Y| exact MU| exact WM| cbn; unfold S_V_OFF in *; clear - ARF SPLO SPD FSZ; lia]).
           eapply stk_merge; [exact X| exact Y'| clear - FSZ SPLO SPD; lia]. }
         assert (WB : Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + S_V_OFF + 648)
                        [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (sp - 16, sp)])
           by (repeat constructor; cbn; unfold S_V_OFF in *; clear - ARF SPLO SPD; lia).
         assert (LR1 : librep m d1 (pws c') LA LBL) by (eapply LRV; [exact LRP| exact KH| exact KT| exact KB| exact KA]).
         assert (MC' : MemInvSc librep hp F d1 st m' c').
         { eapply (MINVC_RE LRF LRV F d d1 st m m' _ c c' LA LBL);
             try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact BRK| exact LR1| exact AEF| exact SO| exact PAY0
                       | exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact PRL| exact SYS| exact SB| exact AUX
                       | exact GZ| exact AOK| exact MU| exact WM| exact WB| exact MI'| exact STF| exact V'| exact REL1| exact WF1].
           all: subst c'; vmcbn; try reflexivity; try assumption; try lia.
           all: lazymatch goal with |- _ /\ _ => split; [| exact ASTRm] | _ => idtac end.
           all: intros i g Hi Eg; rewrite MS1; apply (GZB0 i g Hi); rewrite <- KH; exact Eg. }
         unfold hdrop_postS. unfold wz.
         exists x1, x5, x6, x7, (Z_to_bv 64 kind), y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m', c'.
         split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC'|]. split; [exact FRM'|].
         split.
         { eapply presS_V_of_armD; [| exact MU| exact WM| ].
           - eapply (presS_arm F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
             apply wpres_cons_V; [unfold S_V_OFF in *; clear - ARF; lia| unfold S_V_OFF in *; clear - ARF; lia|].
             apply wpres_cons_stk; [unfold S_DS_FRAME, S_DS_SAVES_OFF in *; clear - SPLO; lia| unfold S_DS_FRAME, S_DS_SAVES_OFF in *; clear - SPD; lia|].
             apply wpres_nil.
           - intros a Ha. unfold winDS in Ha. cbn. unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in *. clear - Ha ARF SPLO SPD. repeat split; lia. }
         split; [exact DINV1|].
         left. split; [rewrite HSLOT, NF; reflexivity|]. split; [reflexivity|].
         change (u8DS d) with (u8D d). rewrite EU. reflexivity. }
     
    intros slot D jk m' y11 y12 y13 y14 y15 y16 y17 FD HD V' FRh ST' MU WM MI'. apply evt_done.
     
    assert (HLOCk : GzLocaleP.LOCALE_OK psegsS m' (Z_to_bv 64 RATP)).
    { eapply (ExitKitP.LOCALE_OK_magreeP ExitKitP.locale_tlsP m m'); [| intros a Ha; exact Ha | exact HLOC].
      intros a Ha HC. apply (DrvAgree.magree_of_munch psegsS _ m m' MU WM a Ha).
      pose proof (ExitKitP.exit_kit_cells_imgP a (or_intror (or_intror HC))) as (IMG & _).
      pose proof (mscan_range _ _ _ _ _ _ FD) as [SR0 _].
      unfold outside. repeat constructor; cbn; unfold S_V_OFF in *; clear - IMG ARF SPLO SPD SR0; lia. }
    rewrite CHB in FD. change (HgetModelS.chpc c) with (u8_pc c) in V'.
    pose proof (mscan_range _ _ _ _ _ _ FD) as [SR HKD].
    rewrite FD. cbn iota beta.
    destruct (slot_factsA librep hp (kinds_api_ofD librep LK) F d c m (pws c) LA LBL slot REL WF LRP SR)
      as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & K0 & KDR & KRW & KZB & EP0).
    set (e0 := nthN (Z.to_N slot) (d_h d) h_empty) in *.
    assert (KDK : kd = kind) by (rewrite (nth_error_nth _ _ hzero NTH) in HKD; exact HKD).
    rewrite (nth_error_nth _ _ hzero NTH). unfold hpp. cbn [fst snd].
    assert (SL16 : (Z.to_N slot < 16)%N) by (change 16%N with (Z.to_N 16); apply Z2N.inj_lt; lia).
    assert (DHL1 : (N.to_nat (Z.to_N slot) < length (d_h d1))%nat) by (rewrite KH, DHL, Z_nat_N by lia; lia).
     
    apply implMD_bind_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.
    assert (KNZ : kd <> 0) by (rewrite KDK; destruct KK' as [-> | ->]; lia).
    rewrite (proj2 (Z.eqb_neq kd 0) KNZ). apply implMD_modify_bind.
    change (sd_h d1 (set_nthN (Z.to_N slot) (d_h d1) h_empty)) with (hclr (Z.to_N slot) d1).
     
    rewrite <- hclear_list_set_nth in V' by (rewrite HL16; lia).
    set (cK := set_h (set_pc c (u8_pc c)) (HclearListS.hclear_list (mv_h c) (Z.to_nat slot))) in *.
    assert (FRM' : rw_cells psegsS m' sp frame)
      by (eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; unfold S_V_OFF in *; clear - ARF SPLO SPD FSZ SR; lia]).
    assert (STF : stk psegsS m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegsS m' (ac_lo F) (sp - 16) _ ST' FRh ltac:(unfold hdrop_raw_S.hdrop_frame; cbn [cells_size csize Nat.add]; lia)) as X.
      unfold hdrop_raw_S.hdrop_frame in X. cbn [cells_size csize Nat.add] in X.
      replace (sp - 16 + Z.of_nat 16) with sp in X by lia.
      pose proof (stk_release psegsS m' (ac_lo F) sp frame X FRM' ltac:(lia)) as Y.
      destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ SThi ltac:(lia)) as [_ Z1].
      assert (Z1' : stk psegsS m' (sp + Z.of_nat (cells_size frame)) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact Z1| exact MU| exact WM| cbn; unfold S_V_OFF in *; clear - ARF SPLO SPD FSZ SR; lia]).
      eapply stk_merge; [exact Y| exact Z1'| clear - FSZ SPLO SPD; lia]. }
    assert (WB : wbelow [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (sp - 16, sp);
                         (ac_sp F + S_V_OFF + 192 + 24 * slot, ac_sp F + S_V_OFF + 192 + 24 * slot + 24)] (ac_lo F) (ac_sp F + S_V_OFF + 648))
      by (unfold wbelow; repeat constructor; cbn; unfold S_V_OFF in *; clear - ARF SPLO SPD SR; lia).
    assert (RELK1 : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slot) d1) cK).
    { subst cK. unfold hclr. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
      repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
      rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clearA hp LR_HP_NONE); [assumption| rewrite HL16; lia]. }
    assert (PWSK : set_nthN (Z.to_N slot) (pws cK) p0 = pws c).
    { subst cK. rewrite pws_set_h. rewrite <- (pws_set_h c). apply (pws_hclear_restore c slot kd p0 n0 NTH). lia. }
    assert (MKc : MemInvSKc librep hp F (Z.to_N slot) p0 d1 st m' cK LA LBL).
    { eapply (minvKc_reframeA librep hp LRF LRV F d d1 (Z.to_N slot) p0 st m m' _ c cK LA LBL);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact BRK| exact LRP| exact AEF| exact SO| exact PAY0
                  | exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact PRL| exact SYS| exact SB| exact AUX| exact GZ| exact AOK
                  | exact MU| exact WM| exact WB| exact MI'| exact STF| exact V'| exact RELK1| exact WF1| exact PWSK
                  | exact KH| exact KT| exact KB| exact KA| exact KP| exact KC| exact KS| exact KN| exact MS1| exact (eq_sym MS1)].
      all: try reflexivity. all: try lia.
      all: try (intros i g Hi Eg; rewrite MS1; apply (GZ i g Hi); rewrite <- KH; exact Eg).
      all: subst cK; vmcbn; reflexivity. }
    assert (RPC : ret_pc (Z_to_bv 64 hdrop_raw_S.S_HDROP_RET) = Z_to_bv 64 hdrop_raw_S.S_HDROP_RET)
      by (apply ret_pc_even; unfold hdrop_raw_S.S_HDROP_RET; vm_compute; [split; congruence| reflexivity]).
     
    assert (POSTK : forall (dk0 : DS) (st2 : PState) (ms2 : machine_state),
        kill_postPS librep hp kill_frame F LA p0 cK (hclr (Z.to_N slot) d1) m' (Z_to_bv 64 hdrop_raw_S.S_HDROP_RET) (Z_to_bv 64 (sp - 16))
          (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (tt, dk0) st2 ms2 ->
        implM psegsS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret true dk0) st2
          (hdrop_postS librep hp F d m sp frame kind x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ms2).
    { intros dk0 st2 ms2 PO.
      unfold kill_postPS in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2
                      & STK2 & DINV2 & KF2 & WMk).
      rewrite (unsigned_lit (sp - 16)) in STK2, PR2 by (clear - ARF SPLO SPD; unfold S_V_OFF in *; lia).
      rewrite RPC.
      pose proof MIc2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3'
                          & ERR2 & UP2 & PRL2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
      destruct (stk_split _ _ _ (sp - 16) _ ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegsS m2 (sp - 16) (hdrop_raw_S.hdrop_frame jk x1)).
      { eapply (rw_cells_restore m' m2); [exact FRh| intros a Ha; apply STK2; unfold hdrop_raw_S.hdrop_frame in Ha;
          cbn [cells_size csize length Nat.add] in Ha; clear - Ha ARF SPD; unfold S_V_OFF in *; lia| ].
        unfold hdrop_raw_S.hdrop_frame. cbn [cells_size csize Nat.add].
        destruct (stk_split _ _ _ (sp - 16 + Z.of_nat 16) _ ST2hi ltac:(cbn; lia)) as [X _]. exact X. }
      assert (FRM2' : rw_cells psegsS m2 sp frame).
      { eapply (rw_cells_restore m' m2); [exact FRM'| intros a Ha; apply STK2; clear - Ha ARF SPD FSZ; unfold S_V_OFF in *; lia| ].
        destruct (stk_split _ _ _ sp _ ST2hi ltac:(lia)) as [_ X].
        destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ X ltac:(lia)) as [Y _]. exact Y. }
      apply implM_prefix'.
      eapply (hdrop_raw_S.tr_hdrop_tail _ (sp - 16) (ac_lo F) jk m2 FR2 fc2 x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 x8 x9
                a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 FRh2 ST2lo);
        try (clear - ARF SPLO SPD; unfold S_V_OFF in *; lia); try exact MEMI2.
      intros STR. replace (sp - 16 + 16) with sp by lia.
      apply evt_done. apply implMD_ret. apply evt_done.
      unfold hdrop_postS. unfold wz.
      exists x1, t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR2, fc2, m2, cK.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exact MIc2|]. split; [exact FRM2'|].
      split.
      { eapply presS_trans.
        - eapply presS_V_of_armD; [| exact MU| exact WM| ].
          + eapply (presS_arm F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
            apply wpres_cons_V; [unfold S_V_OFF in *; clear - ARF; lia| unfold S_V_OFF in *; clear - ARF; lia|].
            apply wpres_cons_stk; [unfold S_DS_FRAME, S_DS_SAVES_OFF in *; clear - SPLO; lia| unfold S_DS_FRAME, S_DS_SAVES_OFF in *; clear - SPD; lia|].
            apply wpres_cons_V; [unfold S_V_OFF in *; clear - ARF SR; lia| unfold S_V_OFF in *; clear - ARF SR; lia|]. apply wpres_nil.
          + intros a Ha. unfold winDS in Ha. cbn. unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in *. clear - Ha ARF SPLO SPD SR. repeat split; lia.
        - intros a Ha HCl. apply PR2; [exact Ha|]. unfold pclientS in HCl |- *.
          destruct HCl as [[H1 H2]|[HB|HCl]]; [left; split; [exact H1| unfold S_DS_FRAME in *; clear - H1 SPD; lia]
                                              | right; left; exact HB| right; right; exact HCl]. }
      split; [exact DINV2|].
      right. exists (Z.to_N slot). split; [rewrite HSLOT, FD; reflexivity|]. split; [exact SL16|]. split; [reflexivity|].
      change (u8DS d) with (u8D d). rewrite EU. cbn [snd]. exact KF2. }
     
    pose proof (KILL F d1 (Z.to_N slot) p0) as KSt. unfold kill_stmtS in KSt. rewrite KH in KSt. fold e0 in KSt.
    unfold DslZlibDS.z_killS.
    destruct HD as [[EK ->]|[EK ->]].
    - destruct (proj1 KD ltac:(rewrite KDK, EK; reflexivity)) as (z & ds & EP). rewrite EP in KSt |- *. cbv beta iota.
      unfold P_dsl_hclear_seg_S.S_HCLR_DEFLATE_END, S_DEFLATE_END in *. unfold wz in KSt.
      eapply implMD_mono.
      { eapply (KSt st); [exact AOK| exact MKc| exact DINV1
                         | rewrite unsigned_lit by (clear - ARF SPLO SPD; unfold S_V_OFF in *; lia); unfold KILL_STACK_S; clear - ARF SPLO SPD; unfold S_V_OFF in *; lia
                         | rewrite unsigned_lit by (clear - ARF SPLO SPD; unfold S_V_OFF in *; lia); clear -SP16; Z.div_mod_to_equations; lia
                         | reflexivity| reflexivity| unfold hdrop_raw_S.S_HDROP_RET; vm_compute; reflexivity| reflexivity| exact FRM0
                         | exact HLOCk| rewrite KN; exact HTCK]. }
      cbv beta. intros [[] dk0] st2 ms2 PO. exact (POSTK dk0 st2 ms2 PO).
    - destruct (proj1 KI ltac:(rewrite KDK, EK; reflexivity)) as (z & s0 & EP). rewrite EP in KSt |- *. cbv beta iota.
      unfold P_dsl_hclear_seg_S.S_HCLR_INFLATE_END, S_INFLATE_END in *. unfold wz in KSt.
      eapply implMD_mono.
      { eapply (KSt st); [exact AOK| exact MKc| exact DINV1
                         | rewrite unsigned_lit by (clear - ARF SPLO SPD; unfold S_V_OFF in *; lia); unfold KILL_STACK_S; clear - ARF SPLO SPD; unfold S_V_OFF in *; lia
                         | rewrite unsigned_lit by (clear - ARF SPLO SPD; unfold S_V_OFF in *; lia); clear -SP16; Z.div_mod_to_equations; lia
                         | reflexivity| reflexivity| unfold hdrop_raw_S.S_HDROP_RET; vm_compute; reflexivity| reflexivity| exact FRM0
                         | exact HLOCk| rewrite KN; exact HTCK]. }
      cbv beta. intros [[] dk0] st2 ms2 PO. exact (POSTK dk0 st2 ms2 PO).
  Qed.
End HdropGenS.
