(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import tr_hget_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require tr_hget_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import hget0_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma hscan_hget_scanSU : forall (hp : option DslZlibS.zobj -> Z -> Prop) k i b kind (dh : list (handle DslZlibS.zobj)) mh,
  hs_rel hp dh mh -> length dh = 16%nat -> 0 <= b < 256 -> 0 <= i ->
  match hscan Lz k (Z.to_N i) (Z.to_N b mod 16)%N kind dh with
  | None => H_hget.hget_scan mh (b + i) k kind = None
  | Some s => (s < 16)%N /\ H_hget.hget_scan mh (b + i) k kind = Some (nth (N.to_nat s) mh hzero)
              /\ h_kind (nthN s dh h_empty) = kind
  end.
Proof.
  intros hp. induction k as [|k IH]; intros i b kind dh mh R L B I0; cbn [hscan H_hget.hget_scan]; [reflexivity|].
  change (DSL_HANDLES Lz) with 16%N.
  assert (ES : ((Z.to_N b mod 16 + Z.to_N i) mod 16)%N = Z.to_N ((b + i) mod 16)).
  { pose proof (Z.mod_pos_bound b 16 ltac:(lia)). pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)).
    apply N2Z.inj. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, !Z2N.id by lia. change (Z.of_N 16) with 16.
    rewrite Z.add_mod_idemp_l by lia. reflexivity. }
  rewrite ES.
  pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)) as MB.
  pose proof (hs_rel_length hp dh mh R) as LM.
  set (j := Z.to_nat ((b + i) mod 16)).
  assert (JL : (j < 16)%nat) by (unfold j; lia).
  assert (JN : N.to_nat (Z.to_N ((b + i) mod 16)) = j) by (unfold j; lia).
  rewrite (nth_error_nth' mh hzero) by (rewrite <- LM, L; exact JL).
  pose proof (hs_rel_nth hp dh mh j h_empty hzero R ltac:(rewrite L; exact JL)) as HR.
  rewrite nthN_nth, JN.
  destruct (nth j mh hzero) as [[k0 p0] n0] eqn:EJ. cbn in HR. destruct HR as (HK & _ & _ & _).
  rewrite <- HK.
  destruct (Z.eqb_spec k0 kind) as [E|NE].
  - cbv iota. split; [lia|]. split.
    + rewrite JN, EJ. reflexivity.
    + rewrite nthN_nth, JN, <- HK. exact E.
  - replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia. replace (b + i + 1) with (b + (i + 1)) by lia.
    apply IH; [exact R| exact L| exact B| lia].
Qed.

 
Lemma pws_nthN_hppU : forall c (s : N), (N.to_nat s < length (mv_h c))%nat ->
  nthN s (pws c) 0 = snd (fst (nth (N.to_nat s) (mv_h c) hzero)).
Proof.
  intros c s HL. rewrite nthN_nth. unfold pws.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) hzero (N.to_nat s)).
  apply nth_indep. rewrite length_map. exact HL.
Qed.

 
Lemma vm_rel_sd_pcU : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pcU : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.

Section Hget0PfSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).

   
  Lemma presSU_of_hget_munch : forall F st L sp (m m' : mem),
    RHEAP st (ac_lb F ++ L) m -> ATOP <= sp - 32 -> sp <= ac_sp F - SU_DS_FRAME ->
    munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (sp - 32, sp)] m m' -> wmono psegsUS m m' ->
    presSU F (winVSU F) m m'.
  Proof.
    intros F st L sp m m' HP SPA SPB MU WM a Ha HC. pose proof ATOP_lo as AL.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn [outside].
    unfold pclientSU, winVSU, PRELRO_LO, GLOBALS_TOP, SU_V_OFF, SU_DS_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - split; [intros R; apply H2; lia| split; [lia| exact I]].
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.

  Theorem hget0_siteSU_proof : hget0_siteSU_stmt.
  Proof.
    intros gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LRF LRV LRK LRNZ. unfold hget0_siteSU_body.
    intros F d st m c kind sp x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FR fc AOK MC KIN SPL SPH.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                       & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof WF as WF0.
    destruct WF0 as [WP W2 WPL W4 WCUR W6 W7 W8 W9 W10 W11 W12 W13 W14 W15 W16 W17 W18 W19 W20 W21 WHL W23 W24 W25 W26 W27].
    pose proof ATOP_lo as AL.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    assert (KR : 0 <= kind < 2^31) by (cbn in KIN; unfold K_RAW, K_ZBUF, K_DEF, K_INF, K_GZ, K_FD in KIN; lia).
    assert (PC0 : 0 <= d_pc d) by lia.
     
    set (b0 := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
    set (d1 := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1)).
    assert (D1 : d1 = sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)).
    { unfold d1. destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia;
        [destruct d; reflexivity| reflexivity]. }
    assert (B0R : 0 <= b0 < 256).
    { unfold b0. destruct (d_fe d <=? d_pc d); [lia|]. unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
      - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
      - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
    unfold dsl_hget.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 16)%N, d1) /\ s' = st /\ ms' =
      MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz kind) (wz 0) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SU_DSL_HGET0) fc None m (seg_rom psegsUS)).
    { unfold dsl_choice.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d1) /\ s' = st /\ ms' =
        MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz kind) (wz 0) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SU_DSL_HGET0) fc None m (seg_rom psegsUS)).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold b0, d1. destruct (d_fe d <=? d_pc d); reflexivity.
      - intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
    apply implMD_pure.
     
    assert (DH1 : d_h d1 = d_h d) by (rewrite D1; destruct d; reflexivity).
    assert (WFC : vmc_wf c).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      - pose proof (PA_fr_lib.arena_head_range st _ m _ _ _ CH HP
                      ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V)). }
    set (pl := to_bytes (d_prog d)).
    assert (U8V : u8_val c pl = b0).
    { unfold u8_val, b0, pl. rewrite E3, E5.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); destruct (Z.leb_spec (d_fe d) (d_pc d)); try lia; try reflexivity.
      apply PA_fr_lib.zbyte_at_to_bytes; [exact WP| exact PC0]. }
    assert (U8PC : u8_pc c = (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) by (unfold u8_pc; rewrite E3, E5; reflexivity).
    assert (BRG : match hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N kind (d_h d1) with
                  | None => H_hget.hget_scan (mv_h c) b0 16 kind = None
                  | Some s => (s < 16)%N /\ H_hget.hget_scan (mv_h c) b0 16 kind = Some (nth (N.to_nat s) (mv_h c) hzero)
                              /\ h_kind (nthN s (d_h d) h_empty) = kind
                  end).
    { rewrite DH1. change (N.to_nat (DSL_HANDLES Lz)) with 16%nat. change 0%N with (Z.to_N 0).
      pose proof (hscan_hget_scanSU hp 16 0 b0 kind (d_h d) (mv_h c) HSR WHL B0R ltac:(lia)) as X.
      rewrite Z.add_0_r in X. exact X. }
    assert (VA8 : (ac_sp F + SU_V_OFF) mod 8 = 0) by (unfold SU_V_OFF; clear - A16; Z.div_mod_to_equations; lia).
    assert (SPV : sp <= ac_sp F + SU_V_OFF) by (unfold SU_V_OFF; lia).
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL STH].
    assert (U8RO : u8ro psegsUS m (mv_prog c) pl) by (unfold u8ro, pl; rewrite E1; exact PAY).
    assert (PLL : Z.of_nat (length pl) = mv_prog_len c) by (unfold pl; rewrite PA_fr_lib.to_bytes_length, E2; reflexivity).
    assert (U8P : u8_pre (ac_sp F + SU_V_OFF) c pl).
    { unfold u8_pre. split; [exact WFC|]. split; [exact VA8|]. rewrite PLL, E1, E2, E3, E5.
      unfold SU_V_OFF, VSIZE in *. unfold zlength in *. repeat split; lia. }
    assert (PLO : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; lia).
    assert (WBW : PA_fr_lib.wbelow [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (sp - 32, sp)]
                    (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia. }
    assert (PCB : d_op_off d <= (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) <= d_fe d).
    { destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
     
    unfold wz, SU_DSL_HGET0.
    eapply evt_mono.
    { exact (tr_hget_SU_proof.tr_hget0_SU_proof sp (ac_sp F + SU_V_OFF) c pl kind (ac_lo F) m FR fc
               x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
               V U8RO MEMI U8P KR STL SPL SPV PLO). }
    intros ms' (y1 & y11 & y12 & y13 & y14 & y15 & m' & -> & MU & WM & MI' & V' & _ & STK').
    rewrite U8PC in V'.
     
    assert (STH' : stk psegsUS m' sp (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact STH| exact MU| exact WM|].
       
      cbn [disjoint_from]. unfold SU_V_OFF. split; [lia| split; [lia| exact I]]. }
    assert (ST' : stk psegsUS m' (ac_lo F) (ac_sp F)) by exact (stk_merge psegsUS m' (ac_lo F) sp (ac_sp F) STK' STH' ltac:(lia)).
    assert (MINV : MemInvSUc librep hp F (sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) st m'
                     (set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))).
    { eapply (PA_fr_lib.minvc_step librep hp LRF LRV F d _ st m m' _ c _);
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact ST'| exact V'
              | (apply vm_rel_sd_pcU; exact REL) | (apply vm_wf_sd_pcU; [exact WF| exact PCB])
              | reflexivity | (destruct d; reflexivity) | (destruct d; apply Z.le_refl) ]. }
    assert (PRES : presSU F (winVSU F) m m').
    { eapply (presSU_of_hget_munch F st (LA ++ LBL) sp m m'); [exact HP| lia| unfold SU_DS_FRAME; lia| exact MU| exact WM]. }
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N kind (d_h d1)) as [slot|] eqn:HS.
    -  
      destruct BRG as (SL & SC & HKE0).
      unfold hget0_postSU. cbn [fst snd].
      exists y1, y11, y12, y13, y14, y15, m'.
      assert (SLL : (N.to_nat slot < length (mv_h c))%nat) by (rewrite (wf_h_len c WFC); unfold NHANDLES; lia).
      assert (A0 : H_hget.hget_p (H_hget.hget_res c pl kind) = nthN slot (pws c) 0).
      { unfold H_hget.hget_res. rewrite U8V, SC. rewrite (pws_nthN_hppU c slot SLL).
        destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n]. reflexivity. }
      rewrite A0.
      pose proof (hs_rel_nth hp (d_h d) (mv_h c) (N.to_nat slot) h_empty hzero HSR ltac:(rewrite WHL; lia)) as HR.
      rewrite (pws_nthN_hppU c slot SLL).
      destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n] eqn:EC. cbn in HR. destruct HR as (HK & HPP & PR & HN).
      cbn [fst snd].
      rewrite DH1.
      set (e := nthN slot (d_h d) h_empty) in *.
      assert (EE : e = nth (N.to_nat slot) (d_h d) h_empty) by (unfold e; apply nthN_nth).
      assert (EIN : In e (d_h d)) by (rewrite EE; apply nth_In; rewrite WHL; lia).
      assert (HPE : h_p e <> None).
      { pose proof (proj1 (LRK m d (pws c) LA LBL LR) e EIN) as (KD & KI & K0 & KHP & KRW & KZB & KGZ & KFD).
        cbn in KIN. destruct KIN as [X|[X|[X|[X|[X|[X|[]]]]]]]; rewrite <- X in HKE0.
        - destruct (proj1 KRW HKE0) as (bs & ->). discriminate.
        - destruct (proj1 KZB HKE0) as (bs & ->). discriminate.
        - destruct (proj1 KD HKE0) as (z & ds & ->). discriminate.
        - destruct (proj1 KI HKE0) as (z & s0 & ->). discriminate.
        - destruct (proj1 KGZ HKE0) as (g & ->). discriminate.
        - destruct (proj1 KFD HKE0) as (fd & ->). discriminate. }
      rewrite <- EE in HPP.
      assert (P0 : 0 < p).
      { destruct (h_p e) as [o|] eqn:HPO; [| contradiction]. apply (LRNZ o p). exact HPP. }
      split; [reflexivity|].
      split; [reflexivity|]. split; [exact D1|].
      split; [rewrite D1; exact MINV|].
      split; [lia|].
      split; [split; [exact SL| split; [reflexivity| split; [exact HKE0| split; [exact HPE| split; [exact HPP| exact P0]]]]]|].
      split; [exact MU|]. split; [exact WM|]. exact PRES.
    -  
      unfold hget0_postSU. cbn [fst snd].
      exists y1, y11, y12, y13, y14, y15, m'.
      assert (A0 : H_hget.hget_p (H_hget.hget_res c pl kind) = 0) by (unfold H_hget.hget_res; rewrite U8V, BRG; reflexivity).
      rewrite A0.
      split; [reflexivity|].
      split; [reflexivity|]. split; [exact D1|].
      split; [rewrite D1; exact MINV|].
      split; [lia|].
      split; [exact I|].
      split; [exact MU|]. split; [exact WM|]. exact PRES.
  Qed.
End Hget0PfSU.
