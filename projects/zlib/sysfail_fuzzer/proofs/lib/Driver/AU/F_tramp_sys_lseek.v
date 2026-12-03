(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sys_lseek_k F_tramp_sys_lseek_c1 F_tramp_sys_lseek_c2 F_tramp_sys_lseek_c3.
 
Lemma lseek_rest : lseek_rest_P (fun _ _ _ => True).
Proof.
  unfold lseek_rest_P. intros until lo. intros _.
  destruct (desc_of s fd) as [d|] eqn:E.
  2: exact (lseek_rest_bad RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd off whence en lo E).
  assert (N : desc_of s fd <> None) by congruence.
  destruct (Z.eq_dec whence 0) as [W0 | W0].
  1: exact (lseek_rest_set RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd off whence en lo (conj N W0)).
  destruct (Z.eq_dec whence 1) as [W1 | W1].
  1: exact (lseek_rest_cur RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd off whence en lo (conj N W1)).
  destruct (Z.eq_dec whence 2) as [W2 | W2].
  1: exact (lseek_rest_end RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd off whence en lo (conj N W2)).
  exact (lseek_rest_inv RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd off whence en lo (conj N (conj W0 (conj W1 W2)))).
Qed.

 
Lemma lseek_rest_eq : forall (RNG : footprint) (s : sysS) (errv : word) (fd off whence en lo r e' : Z) (s' : sysS),
  lseek_body s (bv_unsigned errv) fd off whence en = (r, e', s') ->
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 off -> (- 2 ^ 63 <= off < 2 ^ 63)%Z ->
  a2 = Z_to_bv 64 whence -> (- 2 ^ 31 <= whence < 2 ^ 31)%Z ->
  a3 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a5 = Z_to_bv 64 AddrAUS.d_fabsent ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - 16 \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_lseek_post psegsAUS AddrAUS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r e' s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_lseek + 0x48))) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG s errv fd off whence en lo r e' s' MODEL.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m.
  pose proof (lseek_rest RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv fd off whence en lo I) as R.
  rewrite MODEL in R. exact R.
Qed.

Lemma tramp_sys_lseekSAU_spec :
  TrampSysStmtSAU.tramp_sys_lseekSAU_stmt.
Proof.
  unfold TrampSysStmtSAU.tramp_sys_lseekSAU_stmt, TrampSysStmtF.tramp_sys_lseek_stmtF.
  intros until lo. intros SC ERR ST LO -> FD -> OFF -> WH MI SEP1 SEP2 SEP3 TP. intros RIMG RSTK RERR.
  rewrite sys_lseek_body.
  pose proof (conj SC I) as SCK.
  pose proof SC as SC0.
  destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
  pose proof WF as WF0. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  destruct (list6 _ LL) as (l0 & l1 & l2 & l3 & l4 & l5 & EL).
  destruct (list6 _ LP) as (p0 & p1 & p2 & p3 & p4 & p5 & EP).
  destruct (list6 _ LC) as (c0 & c1 & c2 & c3 & c4 & c5 & EC).
  assert (Rl2 : 0 <= l2 <= PLAN_MAX) by (rewrite EL in RL; apply (proj1 (Forall_forall _ _) RL); cbn; tauto).
  assert (Rp2 : 0 <= p2 < 2 ^ 32) by (rewrite EP in RP; apply (proj1 (Forall_forall _ _) RP); cbn; tauto).
  assert (Rc2 : 0 <= c2 < 2 ^ 32) by (rewrite EC in RC; apply (proj1 (Forall_forall _ _) RC); cbn; tauto).
  unfold PLAN_MAX in Rl2.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
   
  pose proof (munch_refl [(addr! (AddrAUS.d_fabsent + 40), addr! (AddrAUS.d_fabsent + 88))]%Z m) as MUt.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s 0 WF0 H0)) in SC0.
  destruct SC0 as (_ & _ & CL & CP & CC & _ & _ & _ & CT & _ & _ & _).
  pose proof (conj CT I) as CTK. clear CT.
  pose proof (conj ERR I) as ERRK. clear ERR.
  rewrite EL in CL. rewrite EP in CP. rewrite EC in CC. cbn [map] in CL, CP, CC.
  match type of CL with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 16)) in CL by reflexivity end.
  match type of CP with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 40)) in CP by reflexivity end.
  match type of CC with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 64)) in CC by reflexivity end.
  clear C0 C1 C2 C3 C4.
  destruct (lseek_body (ticked s K_LSEEK) (bv_unsigned errv) fd off whence (entry_of s K_LSEEK)) as [[r e'] s'] eqn:MODEL.
  unfold entry_ms.
  lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep.
  lstep. if_cases K; zify_cond K.
  -  
    lstep.
    assert (KP : l2 <= p2).
    { apply Z.nlt_ge. intro KL. apply (proj2 (sx32_u32_lt p2 l2 Rp2 ltac:(lia))) in KL.
      exact (proj1 (Z.le_ngt _ _) K KL). }
    assert (EN1 : entry_of s K_LSEEK = -1).
    { rewrite entry_of_eq, EP, EL. change (nthz [p0; p1; p2; p3; p4; p5] K_LSEEK) with p2.
      change (nthz [l0; l1; l2; l3; l4; l5] K_LSEEK) with l2.
      replace (p2 <? l2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    rewrite EN1 in MODEL.
    apply (rw_cells_C4_low psegsAUS _ _ [C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1)]
             [C4 (Z_to_bv 64 p3); C4 (Z_to_bv 64 p4); C4 (Z_to_bv 64 p5)] _ (m32 (p2 + 1)) (tick_low p2 Rp2)) in CP.
    apply (rw_cells_C4_low psegsAUS _ _ [C4 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1)]
             [C4 (Z_to_bv 64 c3); C4 (Z_to_bv 64 c4); C4 (Z_to_bv 64 c5)] _ (m32 (c2 + 1)) (tick_low c2 Rc2)) in CC.
    pose proof (sys_wf_ticked s K_LSEEK ltac:(unfold K_LSEEK; lia) WF0) as WFt.
    rewrite ticked_eq, EP, EC in WFt, MODEL.
    change (nthz [p0; p1; p2; p3; p4; p5] K_LSEEK) with p2 in WFt, MODEL.
    change (nthz [c0; c1; c2; c3; c4; c5] K_LSEEK) with c2 in WFt, MODEL.
    change (setz [p0; p1; p2; p3; p4; p5] K_LSEEK (m32 (p2 + 1))) with [p0; p1; m32 (p2 + 1); p3; p4; p5] in WFt, MODEL.
    change (setz [c0; c1; c2; c3; c4; c5] K_LSEEK (m32 (c2 + 1))) with [c0; c1; m32 (c2 + 1); c3; c4; c5] in WFt, MODEL.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (sys_cells_counts psegsAUS AddrAUS.d_fabsent _ m m1 s _ _ WFt (magree_of_munch psegsAUS Wt m m1 MUt WM)
                    ltac:(intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; lia)
                    (proj1 SCK) CP CC) as SC1
    end.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS Wt m m1 MUt WM) (proj1 ERRK)) as ERR;
      assert (ERRR : forall a, errno_addr tp <= a < errno_addr tp + Z.of_nat (cells_size [C4 errv]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; unfold SYS_END, PLAN_TAB in SEP3;
            repeat split; try exact I; lia);
      specialize (ERR ERRR); clear ERRR
    end.
    eapply evtF_mono.
    + eapply (lseek_rest_eq RNG _ errv fd off whence (-1) lo r e' s' MODEL).
      * exact SC1.
      * exact ERR.
      * exact ST.
      * unfold LSEEK_DEPTH in LO. exact LO.
      * reflexivity.
      * exact FD.
      * reflexivity.
      * exact OFF.
      * reflexivity.
      * exact WH.
      * reflexivity.
      * left. reflexivity.
      * reflexivity.
      * exact MI.
      * exact SEP1.
      * exact SEP2.
      * exact SEP3.
      * exact TP.
      * exact RIMG.
      * exact RSTK.
      * exact RERR.
    + intros ms' HP. unfold tramp_sys_lseek_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' ER'))).
  -  
    lstep. lstep. lstep. lstep. lstep.
    apply (proj1 (sx32_u32_lt p2 l2 Rp2 ltac:(lia))) in K.
    rewrite (sx32_u32_low p2 Rp2).
     
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS Wt m m1 MUt WM) (proj1 CTK)) as CT1;
      assert (CTR : forall a, PLAN_TAB AddrAUS.d_fabsent <= a <
                      PLAN_TAB AddrAUS.d_fabsent + Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; unfold PLAN_TAB in Ha; cbn [outside]; repeat split; try exact I; lia);
      specialize (CT1 CTR); clear CTR
    end.
    pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
    assert (HP2 : (Z.to_nat p2 < 256)%nat) by lia.
    pose proof (rw_cells_split_CB psegsAUS _ (PLAN_TAB AddrAUS.d_fabsent) [] 1536 _ []
                  [(256 * 2 + Z.to_nat p2)%nat; 1%nat; (1023 - Z.to_nat p2)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
    clear CT1. cbn [app mk_CB_cells] in CT3.
    match type of CT3 with rw_cells _ ?mm ?A [?c1; ?c2; ?c3] =>
      apply (proj1 (rw_cells_app psegsAUS mm A [c1] [c2; c3])) in CT3; destruct CT3 as [_ CT3];
      apply (proj1 (rw_cells_app psegsAUS mm _ [c2] [c3])) in CT3; destruct CT3 as [TB _]
    end.
    rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab s))) (256 * 2 + Z.to_nat p2)%nat (Z_to_bv 8 0)
               ltac:(rewrite CW; lia)) in TB.
    rewrite (map_nth (Z_to_bv 8) (concat (s_tab s)) 0) in TB.
    assert (FTL : Forall (fun t => length t = 256%nat) (s_tab s)).
    { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
    rewrite (nth_concat_rows (s_tab s) 2 (Z.to_nat p2) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP2) in TB.
    apply rw_cells_CB1_C1 in TB.
    match type of TB with rw_cells _ _ ?A _ =>
      replace A with (addr! (AddrAUS.d_fabsent - 1054208) + p2 + 512) in TB
        by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
    end.
    lstep. lstep.
    assert (ENB : entry_of s K_LSEEK = nth (Z.to_nat p2) (nth 2 (s_tab s) []) 0).
    { rewrite entry_of_eq, EP, EL. change (nthz [p0; p1; p2; p3; p4; p5] K_LSEEK) with p2.
      change (nthz [l0; l1; l2; l3; l4; l5] K_LSEEK) with l2.
      replace (p2 <? l2) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    assert (XR : 0 <= nth (Z.to_nat p2) (nth 2 (s_tab s) []) 0 < 256).
    { assert (R2 : In (nth 2 (s_tab s) []) (s_tab s)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
      destruct (proj1 (Forall_forall _ _) FT _ R2) as [RL2 RB2].
      apply (proj1 (Forall_forall _ _) RB2). apply nth_In. rewrite RL2. unfold PLAN_MAX. lia. }
    rewrite ENB in MODEL.
    apply (rw_cells_C4_low psegsAUS _ _ [C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1)]
             [C4 (Z_to_bv 64 p3); C4 (Z_to_bv 64 p4); C4 (Z_to_bv 64 p5)] _ (m32 (p2 + 1)) (tick_low p2 Rp2)) in CP.
    apply (rw_cells_C4_low psegsAUS _ _ [C4 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1)]
             [C4 (Z_to_bv 64 c3); C4 (Z_to_bv 64 c4); C4 (Z_to_bv 64 c5)] _ (m32 (c2 + 1)) (tick_low c2 Rc2)) in CC.
    pose proof (sys_wf_ticked s K_LSEEK ltac:(unfold K_LSEEK; lia) WF0) as WFt.
    rewrite ticked_eq, EP, EC in WFt, MODEL.
    change (nthz [p0; p1; p2; p3; p4; p5] K_LSEEK) with p2 in WFt, MODEL.
    change (nthz [c0; c1; c2; c3; c4; c5] K_LSEEK) with c2 in WFt, MODEL.
    change (setz [p0; p1; p2; p3; p4; p5] K_LSEEK (m32 (p2 + 1))) with [p0; p1; m32 (p2 + 1); p3; p4; p5] in WFt, MODEL.
    change (setz [c0; c1; c2; c3; c4; c5] K_LSEEK (m32 (c2 + 1))) with [c0; c1; m32 (c2 + 1); c3; c4; c5] in WFt, MODEL.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (sys_cells_counts psegsAUS AddrAUS.d_fabsent _ m m1 s _ _ WFt (magree_of_munch psegsAUS Wt m m1 MUt WM)
                    ltac:(intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; lia)
                    (proj1 SCK) CP CC) as SC1
    end.
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS Wt m m1 MUt WM) (proj1 ERRK)) as ERR;
      assert (ERRR : forall a, errno_addr tp <= a < errno_addr tp + Z.of_nat (cells_size [C4 errv]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; unfold SYS_END, PLAN_TAB in SEP3;
            repeat split; try exact I; lia);
      specialize (ERR ERRR); clear ERRR
    end.
    eapply evtF_mono.
    + eapply (lseek_rest_eq RNG _ errv fd off whence (nth (Z.to_nat p2) (nth 2 (s_tab s) []) 0) lo r e' s' MODEL).
      * exact SC1.
      * exact ERR.
      * exact ST.
      * unfold LSEEK_DEPTH in LO. exact LO.
      * reflexivity.
      * exact FD.
      * reflexivity.
      * exact OFF.
      * reflexivity.
      * exact WH.
      * cbv beta. apply zext_byte. exact XR.
      * right. exact XR.
      * reflexivity.
      * exact MI.
      * exact SEP1.
      * exact SEP2.
      * exact SEP3.
      * exact TP.
      * exact RIMG.
      * exact RSTK.
      * exact RERR.
    + intros ms' HP. unfold tramp_sys_lseek_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' ER'))).
Qed.
