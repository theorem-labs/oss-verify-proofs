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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import hget0_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import hgetN_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section HgetNPfSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).

  

  Lemma presSU_of_hgetN_munch : forall F st L sp sA (m m' : mem),
    RHEAP st (ac_lb F ++ L) m -> ATOP <= sp - 32 -> sp <= ac_sp F - SU_DS_FRAME ->
    ac_sp F - SU_DS_FRAME <= sA -> sA + 8 <= ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF ->
    munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (sA, sA + 8); (sp - 32, sp)] m m' -> wmono psegsUS m m' ->
    presSU F (winArmSU F) m m'.
  Proof using rc.
    intros F st L sp sA m m' HP SPA SPB SAL SAH MU WM a Ha HC. pose proof ATOP_lo as AL.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn [outside].
    unfold pclientSU, winArmSU, winVSU, winDSU, PRELRO_LO, GLOBALS_TOP, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - split; [intros R; apply H2; left; lia|].
      split; [intros R; apply H2; right; lia|].
      split; [lia| exact I].
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      split; [lia| split; [lia| split; [lia| exact I]]].
    - split; [lia| split; [lia| split; [lia| exact I]]].
  Qed.

  Theorem hgetN_siteSU_proof : hgetN_siteSU_stmt.
  Proof using rc.
    intros gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LRF LRV LRK LRNZ. unfold hgetN_siteSU_body.
    intros F d st m c kind sp sA sold x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
           x29 x30 x31 FR fc AOK MC KIN SPL SPH SAL SAH SA8 OC.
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
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME, SU_DS_SAVES_OFF in *.
    assert (KR : 0 <= kind < 2^31).
    { clear - KIN. cbn in KIN. unfold K_RAW, K_ZBUF, K_DEF, K_INF, K_GZ, K_FD in KIN. lia. }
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
      MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz kind) (wz sA) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz hget0_siteSU.SU_DSL_HGET0) fc None m (seg_rom psegsUS)).
    { unfold dsl_choice.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d1) /\ s' = st /\ ms' =
        MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz kind) (wz sA) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz hget0_siteSU.SU_DSL_HGET0) fc None m (seg_rom psegsUS)).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold b0, d1. destruct (d_fe d <=? d_pc d); reflexivity.
      - intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
    apply implMD_pure.
     
    assert (DH1 : d_h d1 = d_h d) by (rewrite D1; destruct d; reflexivity).
    assert (WFC : vmc_wf c).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF).
      all: first [ (clear - IB1 IB2 IB3 BR WPL W4 AL ALO; unfold zlength in *; lia) | (unfold zlength in *; lia) | idtac ].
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
      unfold SU_V_OFF, VSIZE in *.
      repeat split; first [ (clear - A16 AL ALO ARS ATR AB47 IB1 IB2 IB3 BR WPL WCUR; unfold zlength in *; lia)
                          | (unfold zlength in *; lia) ]. }
    assert (PLO : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; lia).
     
    assert (OAP : 0 < sA) by (clear - AL ALO SPL SPH SAL; lia).
    assert (OAV : sA + 8 <= ac_sp F + SU_V_OFF \/ ac_sp F + SU_V_OFF + VSIZE <= sA) by (left; unfold SU_V_OFF; clear - SAH; lia).
    assert (OAF : sA + 8 <= sp - 32 \/ sp <= sA) by (right; clear - SPH SAL; lia).
    assert (OAG : sA + 8 <= mv_prog c \/ mv_prog c + mv_prog_len c <= sA) by (right; clear - PLO SPL SPH SAL; lia).
    assert (WBW : PA_fr_lib.wbelow [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (sA, sA + 8); (sp - 32, sp)]
                    (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow, SU_V_OFF. clear - SPL SPH SAL SAH.
      repeat constructor; cbn [fst snd]; lia. }
    assert (PCB : d_op_off d <= (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) <= d_fe d).
    { destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
     
    unfold wz, hget0_siteSU.SU_DSL_HGET0.
    eapply evt_mono.
    { exact (tr_hget_SU_proof.tr_hget_SU_proof sp (ac_sp F + SU_V_OFF) sA sold c pl kind (ac_lo F) m FR fc
               x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
               V U8RO MEMI U8P KR OC OAP SA8 OAV OAF OAG STL SPL SPV PLO). }
    intros ms' (y1 & y11 & y12 & y13 & y14 & y15 & m' & -> & MU & WM & MI' & V' & _ & STK' & OC').
    rewrite U8PC in V'.
     
    destruct (stk_split psegsUS m sp sA (ac_sp F) STH ltac:(clear - SPH SAL SAH; lia)) as [SB1 SB23].
    destruct (stk_split psegsUS m sA (sA + 8) (ac_sp F) SB23 ltac:(clear - SAH; lia)) as [_ SB3].
    assert (SB1' : stk psegsUS m' sp sA).
    { eapply (stk_transport_disjoint psegsUS); [exact SB1| exact MU| exact WM|].
      cbn [disjoint_from]. unfold SU_V_OFF. clear - SPH SAL SAH. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (SB3' : stk psegsUS m' (sA + 8) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact SB3| exact MU| exact WM|].
      cbn [disjoint_from]. unfold SU_V_OFF. clear - SPH SAL SAH. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (SB2' : stk psegsUS m' sA (sA + 8)).
    { pose proof (stk_of_rw_cells psegsUS m' sA _ OC') as X. cbn [cells_size csize] in X.
      replace (sA + 8) with (sA + Z.of_nat 8) by lia. exact X. }
    assert (STH' : stk psegsUS m' sp (ac_sp F)).
    { apply (stk_merge psegsUS m' sp sA (ac_sp F) SB1'); [| clear - SPH SAL SAH; lia].
      apply (stk_merge psegsUS m' sA (sA + 8) (ac_sp F) SB2' SB3'). clear - SAH; lia. }
    assert (ST' : stk psegsUS m' (ac_lo F) (ac_sp F)) by exact (stk_merge psegsUS m' (ac_lo F) sp (ac_sp F) STK' STH' ltac:(lia)).
    assert (MINV : MemInvSUc librep hp F (sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) st m'
                     (set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))).
    { eapply (PA_fr_lib.minvc_step librep hp LRF LRV F d _ st m m' _ c _);
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact ST'| exact V'
              | (apply vm_rel_sd_pcU; exact REL) | (apply vm_wf_sd_pcU; [exact WF| exact PCB])
              | reflexivity | (destruct d; reflexivity) | apply Z.le_refl | (destruct d; apply Z.le_refl) ]. }
    assert (PRES : presSU F (winArmSU F) m m').
    { assert (SPA : ATOP <= sp - 32) by (clear - SPL ALO; lia).
      eapply (presSU_of_hgetN_munch F st (LA ++ LBL) sp sA m m');
        [exact HP| exact SPA| exact SPH| exact SAL| exact SAH| exact MU| exact WM]. }
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N b0 mod 16)%N kind (d_h d1)) as [slot|] eqn:HS.
    -  
      destruct BRG as (SL & SC & HKE0).
      unfold hgetN_postSU. cbn [fst snd].
      exists y1, y11, y12, y13, y14, y15, m'.
      assert (SLL : (N.to_nat slot < length (mv_h c))%nat) by (rewrite (wf_h_len c WFC); unfold NHANDLES; lia).
      assert (A0 : H_hget.hget_p (H_hget.hget_res c pl kind) = nthN slot (pws c) 0).
      { unfold H_hget.hget_res. rewrite U8V, SC. rewrite (pws_nthN_hppU c slot SLL).
        destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n]. reflexivity. }
      rewrite A0.
      pose proof (hs_rel_nth hp (d_h d) (mv_h c) (N.to_nat slot) h_empty hzero HSR ltac:(rewrite WHL; lia)) as HR.
      rewrite (pws_nthN_hppU c slot SLL).
      destruct (nth (N.to_nat slot) (mv_h c) hzero) as [[k p] n] eqn:EC. cbn in HR. destruct HR as (HK & HPP & PR & HN).
      assert (NOUT : H_hget.hget_n (H_hget.hget_res c pl kind) sold = Z_to_bv 64 n).
      { unfold H_hget.hget_res. rewrite U8V, SC. try rewrite EC. reflexivity. }
      rewrite NOUT in OC'.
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
      rewrite <- EE in HPP, HN.
      assert (P0 : 0 < p).
      { destruct (h_p e) as [o|] eqn:HPO; [| contradiction]. apply (LRNZ o p). exact HPP. }
      assert (OUT : rw_cells psegsUS m' sA [C8 (wz (h_n e))]) by (rewrite <- HN; exact OC').
      split; [reflexivity|].
      split; [reflexivity|]. split; [exact D1|].
      split; [rewrite D1; exact MINV|].
      split; [lia|].
      split; [split; [exact SL| split; [reflexivity| split; [exact HKE0| split; [exact HPE| split; [exact HPP
                       | split; [exact P0| exact OUT]]]]]]|].
      split; [exact MU|]. split; [exact WM|]. exact PRES.
    -  
      unfold hgetN_postSU. cbn [fst snd].
      exists y1, y11, y12, y13, y14, y15, m'.
      assert (A0 : H_hget.hget_p (H_hget.hget_res c pl kind) = 0) by (unfold H_hget.hget_res; rewrite U8V, BRG; reflexivity).
      assert (NOUT : H_hget.hget_n (H_hget.hget_res c pl kind) sold = sold)
        by (unfold H_hget.hget_res; rewrite U8V, BRG; reflexivity).
      rewrite NOUT in OC'.
      rewrite A0.
      split; [reflexivity|].
      split; [reflexivity|]. split; [exact D1|].
      split; [rewrite D1; exact MINV|].
      split; [lia|].
      split; [exact OC'|].
      split; [exact MU|]. split; [exact WM|]. exact PRES.
  Qed.
End HgetNPfSU.
