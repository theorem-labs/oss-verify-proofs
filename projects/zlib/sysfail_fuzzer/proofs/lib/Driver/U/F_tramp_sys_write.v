(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import WriteKitP WriteCaseP WriteGoP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma write_rest_eq : forall (s : sysS) (errv buf : word) (fd n en lo r e' : Z) (s' : sysS) (src : list byte),
  write_body s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned buf =? 0) en = (r, e', s') ->
  forall ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (fj : list byte),
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7; C8 s6; C8 s5o; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0o; C8 ra] ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a2 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
  (bv_unsigned buf <> 0%Z -> bytes_at psegsUS m (bv_unsigned buf) src /\ length src = Z.to_nat (write_src_len n)) ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 80 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0%Z ->
     (bv_unsigned buf + write_src_len n <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + write_src_len n <= bv_unsigned sp - 80 \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + write_src_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  (164 <= bv_unsigned tp)%Z ->
  evt psegsUS (tramp_sys_write_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 F fc lo m
                r e' s')
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrUS.d_fabsent) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_write + 0x78))) fc None m (seg_rom psegsUS)).
Proof.
  intros s errv buf fd n en lo r e' s' src MODEL.
  intros ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fj.
  pose proof (write_rest ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv buf fd n en lo src fj I) as R.
  rewrite MODEL in R. exact R.
Qed.

Lemma tramp_sys_writeSU_spec :
  TrampSysStmtSU.tramp_sys_writeSU_stmt.
Proof.
  unfold TrampSysStmtSU.tramp_sys_writeSU_stmt, tramp_sys_write_stmt.
  intros until lo. intros SC ERR ST LO -> FD -> NR SRC MI SEP1 SEP2 SEP3 SEP4 TP.
  unfold WRITE_DEPTH in LO, SEP1, SEP2, SEP4.
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  whide SEP4. whide SRC.
  rewrite sys_write_body.
  pose proof (conj SC I) as SCK.
  pose proof SC as SC0.
  destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
  pose proof WF as WF0. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  destruct (list6 _ LL) as (l0 & l1 & l2 & l3 & l4 & l5 & EL).
  destruct (list6 _ LP) as (p0 & p1 & p2 & p3 & p4 & p5 & EP).
  destruct (list6 _ LC) as (c0 & c1 & c2 & c3 & c4 & c5 & EC).
  assert (Rl1 : 0 <= l1 <= PLAN_MAX) by (rewrite EL in RL; apply (proj1 (Forall_forall _ _) RL); right; left; reflexivity).
  assert (Rp1 : 0 <= p1 < 2 ^ 32) by (rewrite EP in RP; apply (proj1 (Forall_forall _ _) RP); right; left; reflexivity).
  assert (Rc1 : 0 <= c1 < 2 ^ 32) by (rewrite EC in RC; apply (proj1 (Forall_forall _ _) RC); right; left; reflexivity).
  unfold PLAN_MAX in Rl1.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrUS.d_fabsent + 40), addr! (AddrUS.d_fabsent + 88))]%Z m) as MUt.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF0 H0)) in SC0.
  destruct SC0 as (_ & _ & CL & CP & CC & _ & _ & _ & CT & _ & _ & _).
  pose proof (conj CT I) as CTK. clear CT.
  pose proof (conj ERR I) as ERRK. clear ERR.
  rewrite EL in CL. rewrite EP in CP. rewrite EC in CC. cbn [map] in CL, CP, CC.
  match type of CL with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 16)) in CL by reflexivity end.
  match type of CP with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 40)) in CP by reflexivity end.
  match type of CC with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 64)) in CC by reflexivity end.
  clear C0 C1 C2 C3 C4.
  destruct (write_body (ticked s K_WRITE) (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0)
              (entry_of s K_WRITE)) as [[r e'] s'] eqn:MODEL.
  carve_frame 80%nat ST.
  lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep. lstep. lstep. lstep. lstep.
  lstep. lstep.
   
  apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 p0)]
           [C4 (Z_to_bv 64 p2); C4 (Z_to_bv 64 p3); C4 (Z_to_bv 64 p4); C4 (Z_to_bv 64 p5)] _ (m32 (p1 + 1)) (tick_low p1 Rp1)) in CP.
  apply (rw_cells_C4_low psegsUS _ _ [C4 (Z_to_bv 64 c0)]
           [C4 (Z_to_bv 64 c2); C4 (Z_to_bv 64 c3); C4 (Z_to_bv 64 c4); C4 (Z_to_bv 64 c5)] _ (m32 (c1 + 1)) (tick_low c1 Rc1)) in CC.
  pose proof (sys_wf_ticked s K_WRITE ltac:(unfold K_WRITE; lia) WF0) as WFt.
  assert (ENE : entry_of s K_WRITE = if p1 <? l1 then nth (Z.to_nat p1) (nth 1 (s_tab s) []) 0 else -1).
  { rewrite entry_of_eq, EP, EL. reflexivity. }
  rewrite ENE in MODEL. clear ENE.
  rewrite ticked_eq, EP, EC in WFt, MODEL.
  change (nthz [p0; p1; p2; p3; p4; p5] K_WRITE) with p1 in WFt, MODEL.
  change (nthz [c0; c1; c2; c3; c4; c5] K_WRITE) with c1 in WFt, MODEL.
  change (setz [p0; p1; p2; p3; p4; p5] K_WRITE (m32 (p1 + 1))) with [p0; m32 (p1 + 1); p2; p3; p4; p5] in WFt, MODEL.
  change (setz [c0; c1; c2; c3; c4; c5] K_WRITE (m32 (c1 + 1))) with [c0; m32 (c1 + 1); c2; c3; c4; c5] in WFt, MODEL.
  match type of MUt with munch ?Wt m ?m1 =>
    pose proof (sys_cells_counts psegsUS AddrUS.d_fabsent _ m m1 s _ _ WFt (magree_of_munch psegsUS Wt m m1 MUt WM)
                  ltac:(intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; lia)
                  (proj1 SCK) CP CC) as SC1
  end.
  match type of MUt with munch ?Wt m ?m1 =>
    pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS Wt m m1 MUt WM) (proj1 ERRK)) as ERR;
    assert (ERRR : forall a, errno_addr tp <= a < errno_addr tp + Z.of_nat (cells_size [C4 errv]) -> outside Wt a)
      by (intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; unfold SYS_END, PLAN_TAB in SEP3;
          repeat split; try exact I; lia);
    specialize (ERR ERRR); clear ERRR
  end.
  match type of MUt with munch ?Wt m ?m1 =>
    assert (SRC1 : bv_unsigned a1 <> 0 -> bytes_at psegsUS m1 (bv_unsigned a1) src /\ length src = Z.to_nat (write_src_len n));
    [ let HB := fresh "HB" in let S1 := fresh "S1" in let S2 := fresh "S2" in
      intro HB; destruct (SRC HB) as [S1 S2]; split; [| exact S2];
      apply (bytes_at_transport psegsUS _ m m1 _ _ S1 MUt); cbn [disjoint_from];
      rewrite S2, Z2Nat.id by (apply wsl_nonneg; lia);
      destruct (SEP4 HB) as (SA & SB & _); unfold SYS_END, PLAN_TAB in SA;
      repeat split; try exact I; lia
    | ]
  end.
  lstep. if_cases K; zify_cond K.
  -  
    lstep.
    assert (KP : l1 <= p1).
    { apply Z.nlt_ge. intro KL. apply (proj2 (sx32_u32_lt p1 l1 Rp1 ltac:(lia))) in KL.
      exact (proj1 (Z.le_ngt _ _) K KL). }
    replace (p1 <? l1) with false in MODEL by (symmetry; apply Z.ltb_ge; lia).
    eapply evt_mono.
    + eapply (write_rest_eq _ errv a1 fd n (-1) lo r e' s' src MODEL).
      * exact SC1.
      * exact ERR.
      * exact ST.
      * exact LO.
      * exact FR.
      * reflexivity.
      * exact FD.
      * reflexivity.
      * left. reflexivity.
      * reflexivity.
      * exact NR.
      * exact SRC1.
      * exact MI.
      * exact SEP1.
      * exact SEP2.
      * exact SEP3.
      * exact SEP4.
      * exact TP.
    + intros ms' HP. unfold tramp_sys_write_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' ER'))).
  -  
    lstep. lstep. lstep. lstep. lstep.
    apply (proj1 (sx32_u32_lt p1 l1 Rp1 ltac:(lia))) in K.
    rewrite (sx32_u32_low p1 Rp1).
     
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS Wt m m1 MUt WM) (proj1 CTK)) as CT1;
      assert (CTR : forall a, PLAN_TAB AddrUS.d_fabsent <= a <
                      PLAN_TAB AddrUS.d_fabsent + Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; unfold PLAN_TAB in Ha; unfold SYS_END, PLAN_TAB in SEP2;
            cbn [outside]; repeat split; try exact I; lia);
      specialize (CT1 CTR); clear CTR
    end.
    pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
    assert (HP1 : (Z.to_nat p1 < 256)%nat) by lia.
    pose proof (rw_cells_split_CB psegsUS _ (PLAN_TAB AddrUS.d_fabsent) [] 1536 _ []
                  [(256 * 1 + Z.to_nat p1)%nat; 1%nat; (1279 - Z.to_nat p1)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
    clear CT1. cbn [app mk_CB_cells] in CT3.
    match type of CT3 with rw_cells _ ?mm ?A [?c1; ?c2; ?c3] =>
      apply (proj1 (rw_cells_app psegsUS mm A [c1] [c2; c3])) in CT3; destruct CT3 as [_ CT3];
      apply (proj1 (rw_cells_app psegsUS mm _ [c2] [c3])) in CT3; destruct CT3 as [TB _]
    end.
    rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab s))) (256 * 1 + Z.to_nat p1)%nat (Z_to_bv 8 0)
               ltac:(rewrite CW; lia)) in TB.
    rewrite (map_nth (Z_to_bv 8) (concat (s_tab s)) 0) in TB.
    assert (FTL : Forall (fun t => length t = 256%nat) (s_tab s)).
    { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
    rewrite (nth_concat_rows (s_tab s) 1 (Z.to_nat p1) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP1) in TB.
    apply rw_cells_CB1_C1 in TB.
    match type of TB with rw_cells _ _ ?A _ =>
      replace A with (addr! (AddrUS.d_fabsent - 1054208) + p1 + 256) in TB
        by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
    end.
    lstep. lstep. lstep.
    assert (XR : 0 <= nth (Z.to_nat p1) (nth 1 (s_tab s) []) 0 < 256).
    { assert (R1 : In (nth 1 (s_tab s) []) (s_tab s)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
      destruct (proj1 (Forall_forall _ _) FT _ R1) as [RL1 RB1].
      apply (proj1 (Forall_forall _ _) RB1). apply nth_In. rewrite RL1. unfold PLAN_MAX. lia. }
    replace (p1 <? l1) with true in MODEL by (symmetry; apply Z.ltb_lt; lia).
    eapply evt_mono.
    + eapply (write_rest_eq _ errv a1 fd n (nth (Z.to_nat p1) (nth 1 (s_tab s) []) 0) lo r e' s' src MODEL).
      * exact SC1.
      * exact ERR.
      * exact ST.
      * exact LO.
      * exact FR.
      * reflexivity.
      * exact FD.
      * cbv beta. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
        rewrite (Z.mod_small _ 256 XR). rewrite (land255_id _ XR). reflexivity.
      * right. exact XR.
      * reflexivity.
      * exact NR.
      * exact SRC1.
      * exact MI.
      * exact SEP1.
      * exact SEP2.
      * exact SEP3.
      * exact SEP4.
      * exact TP.
    + intros ms' HP. unfold tramp_sys_write_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' ER'))).
Qed.
