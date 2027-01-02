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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import WriteKitP WriteCaseP ReadKitP ReadGoP ReadCaseP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma read_rest : read_rest_P (fun _ _ _ _ _ => True).
Proof.
  unfold read_rest_P. intros until junk. intros _ SC ERR ST LO FR A0 FD A3 EN A2 NR BUF MI SEP1 SEP2 SEP3 SEP4 TP.
  assert (DW : ropen s fd \/ ~ ropen s fd).
  { unfold ropen. destruct (Z_le_dec 3 fd); [| right; lia].
    destruct (Z_lt_dec fd 67); [| right; lia].
    destruct (Z.eq_dec (d_used (fd_slot s (fd - 3))) 0); [right; lia |].
    destruct (Z.eq_dec (d_acc (fd_slot s (fd - 3))) 1); [right; lia | left; lia]. }
  destruct DW as [WO | WN].
  2: exact (read_rest_bad ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo junk WN SC ERR ST LO FR A0 FD A3 EN A2 NR BUF MI SEP1 SEP2 SEP3 SEP4 TP).
  destruct (Z_lt_le_dec SSIZE_MAX n) as [N1 | N1].
  1: { assert (N1' : n > SSIZE_MAX) by lia.
       exact (read_rest_efault_n ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv buf fd n en lo junk (conj WO N1') SC ERR ST LO FR A0 FD A3 EN A2 NR BUF MI SEP1 SEP2 SEP3 SEP4 TP). }
  destruct (rw_overflows (d_off (fd_slot s (fd - 3))) n) eqn:OV.
  1: exact (read_rest_einval ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo junk (conj WO (conj N1 OV)) SC ERR ST LO FR A0 FD A3 EN A2 NR BUF MI SEP1 SEP2 SEP3
              SEP4 TP).
  exact (read_rest_go ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m s errv buf fd n en lo junk (conj WO (conj N1 OV)) SC ERR ST LO FR A0 FD A3 EN A2 NR BUF MI SEP1 SEP2 SEP3
           SEP4 TP).
Qed.

 
Lemma read_rest_eq : forall (s : sysS) (errv buf : word) (fd n en lo r e' : Z) (bs : list Z) (s' : sysS) (junk : list byte),
  read_body s (bv_unsigned errv) fd n (bv_unsigned buf =? 0) en = (r, e', bs, s') ->
  forall ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0o; C8 ra] ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a3 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a2 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
  (bv_unsigned buf <> 0%Z -> rw_cells psegsUS m (bv_unsigned buf) [CB (Z.to_nat (read_dst_len n)) junk]) ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0%Z ->
     (bv_unsigned buf + read_dst_len n <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + read_dst_len n <= bv_unsigned sp - 48 \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + read_dst_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  (164 <= bv_unsigned tp)%Z ->
  evt psegsUS (tramp_sys_read_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) (read_dst_len n) junk m r e' bs s')
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 a1 a2 a3 (Z_to_bv 64 AddrUS.d_fabsent)
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x6c))) fc None m (seg_rom psegsUS)).
Proof.
  intros s errv buf fd n en lo r e' bs s' junk MODEL.
  intros ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m.
  pose proof (read_rest ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv buf fd n en lo junk I) as R.
  rewrite MODEL in R. exact R.
Qed.

Lemma tramp_sys_readSU_spec :
  TrampSysStmtSU.tramp_sys_readSU_stmt.
Proof.
  unfold TrampSysStmtSU.tramp_sys_readSU_stmt, tramp_sys_read_stmt.
  intros until lo. intros SC ERR ST LO -> FD -> NR DST MI SEP1 SEP2 SEP3 SEP4 TP.
  unfold READ_DEPTH in LO, SEP1, SEP2, SEP4.
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  whide SEP4.
  rewrite sys_read_body.
  pose proof (conj SC I) as SCK.
  pose proof SC as SC0.
  destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
  pose proof WF as WF0. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  destruct (list6 _ LL) as (l0 & l1 & l2 & l3 & l4 & l5 & EL).
  destruct (list6 _ LP) as (p0 & p1 & p2 & p3 & p4 & p5 & EP).
  destruct (list6 _ LC) as (c0 & c1 & c2 & c3 & c4 & c5 & EC).
  assert (Rl0 : 0 <= l0 <= PLAN_MAX) by (rewrite EL in RL; apply (proj1 (Forall_forall _ _) RL); left; reflexivity).
  assert (Rp0 : 0 <= p0 < 2 ^ 32) by (rewrite EP in RP; apply (proj1 (Forall_forall _ _) RP); left; reflexivity).
  assert (Rc0 : 0 <= c0 < 2 ^ 32) by (rewrite EC in RC; apply (proj1 (Forall_forall _ _) RC); left; reflexivity).
  unfold PLAN_MAX in Rl0.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (bv_unsigned a1, bv_unsigned a1 + read_dst_len n);
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (addr! (AddrUS.d_fabsent + 40), addr! (AddrUS.d_fabsent + 88))]%Z m) as MUt.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s 0 WF0 H0)) in SC0.
  destruct SC0 as (_ & _ & CL & CP & CC & _ & _ & _ & CT & _ & _ & _).
  pose proof (conj CT I) as CTK. clear CT.
  pose proof (conj ERR I) as ERRK. clear ERR.
  pose proof (conj DST I) as DSTK. clear DST.
  rewrite EL in CL. rewrite EP in CP. rewrite EC in CC. cbn [map] in CL, CP, CC.
  match type of CL with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 16)) in CL by reflexivity end.
  match type of CP with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 40)) in CP by reflexivity end.
  match type of CC with rw_cells _ _ ?A _ => replace A with (addr! (AddrUS.d_fabsent + 64)) in CC by reflexivity end.
  clear C0 C1 C2 C3 C4.
  destruct (read_body (ticked s K_READ) (bv_unsigned errv) fd n (bv_unsigned a1 =? 0) (entry_of s K_READ))
    as [[[r e'] bs] s'] eqn:MODEL.
  carve_frame 48%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
   
  apply (rw_cells_C4_low psegsUS _ _ []
           [C4 (Z_to_bv 64 p1); C4 (Z_to_bv 64 p2); C4 (Z_to_bv 64 p3); C4 (Z_to_bv 64 p4); C4 (Z_to_bv 64 p5)] _
           (m32 (p0 + 1)) (tick_low p0 Rp0)) in CP.
  apply (rw_cells_C4_low psegsUS _ _ []
           [C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C4 (Z_to_bv 64 c3); C4 (Z_to_bv 64 c4); C4 (Z_to_bv 64 c5)] _
           (m32 (c0 + 1)) (tick_low c0 Rc0)) in CC.
  pose proof (sys_wf_ticked s K_READ ltac:(unfold K_READ; lia) WF0) as WFt.
  assert (ENE : entry_of s K_READ = if p0 <? l0 then nth (Z.to_nat p0) (nth 0 (s_tab s) []) 0 else -1).
  { rewrite entry_of_eq, EP, EL. reflexivity. }
  rewrite ENE in MODEL. clear ENE.
  rewrite ticked_eq, EP, EC in WFt, MODEL.
  change (nthz [p0; p1; p2; p3; p4; p5] K_READ) with p0 in WFt, MODEL.
  change (nthz [c0; c1; c2; c3; c4; c5] K_READ) with c0 in WFt, MODEL.
  change (setz [p0; p1; p2; p3; p4; p5] K_READ (m32 (p0 + 1))) with [m32 (p0 + 1); p1; p2; p3; p4; p5] in WFt, MODEL.
  change (setz [c0; c1; c2; c3; c4; c5] K_READ (m32 (c0 + 1))) with [m32 (c0 + 1); c1; c2; c3; c4; c5] in WFt, MODEL.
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
    assert (DST1 : bv_unsigned a1 <> 0 -> rw_cells psegsUS m1 (bv_unsigned a1) [CB (Z.to_nat (read_dst_len n)) junk]);
    [ let HB := fresh "HB" in let SA := fresh "SA" in let SB := fresh "SB" in
      intro HB; destruct (SEP4 HB) as (SA & SB & _); unfold SYS_END, PLAN_TAB in SA;
      refine (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS Wt m m1 MUt WM) (proj1 DSTK HB) _);
      let a := fresh "a" in let Ha := fresh "Ha" in
      intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; lia
    | ]
  end.
  lstep. if_cases K; zify_cond K.
  -  
    lstep.
    assert (KP : l0 <= p0).
    { apply Z.nlt_ge. intro KL. apply (proj2 (sx32_u32_lt p0 l0 Rp0 ltac:(lia))) in KL.
      exact (proj1 (Z.le_ngt _ _) K KL). }
    replace (p0 <? l0) with false in MODEL by (symmetry; apply Z.ltb_ge; lia).
    eapply evt_mono.
    + eapply (read_rest_eq _ errv a1 fd n (-1) lo r e' bs s' junk MODEL).
      all: first [exact SC1 | exact ERR | exact ST | exact LO | exact FR | reflexivity | exact FD | (left; reflexivity)
                 | exact NR | exact DST1 | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SEP4 | exact TP].
    + intros ms' HP. unfold tramp_sys_read_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER' & BF').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' (conj ER' BF')))).
  -  
    lstep. lstep. lstep. lstep. lstep.
    apply (proj1 (sx32_u32_lt p0 l0 Rp0 ltac:(lia))) in K.
    rewrite (sx32_u32_low p0 Rp0).
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsUS _ m m1 _ _ (magree_of_munch psegsUS Wt m m1 MUt WM) (proj1 CTK)) as CT1;
      assert (CTR : forall a, PLAN_TAB AddrUS.d_fabsent <= a <
                      PLAN_TAB AddrUS.d_fabsent + Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; unfold PLAN_TAB in Ha; unfold SYS_END, PLAN_TAB in SEP2;
            cbn [outside]; repeat split; try exact I; lia);
      specialize (CT1 CTR); clear CTR
    end.
    pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
    assert (HP0 : (Z.to_nat p0 < 256)%nat) by lia.
    pose proof (rw_cells_split_CB psegsUS _ (PLAN_TAB AddrUS.d_fabsent) [] 1536 _ []
                  [(256 * 0 + Z.to_nat p0)%nat; 1%nat; (1535 - Z.to_nat p0)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
    clear CT1. cbn [app mk_CB_cells] in CT3.
    match type of CT3 with rw_cells _ ?mm ?A [?c1; ?c2; ?c3] =>
      apply (proj1 (rw_cells_app psegsUS mm A [c1] [c2; c3])) in CT3; destruct CT3 as [_ CT3];
      apply (proj1 (rw_cells_app psegsUS mm _ [c2] [c3])) in CT3; destruct CT3 as [TB _]
    end.
    rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab s))) (256 * 0 + Z.to_nat p0)%nat (Z_to_bv 8 0)
               ltac:(rewrite CW; lia)) in TB.
    rewrite (map_nth (Z_to_bv 8) (concat (s_tab s)) 0) in TB.
    assert (FTL : Forall (fun t => length t = 256%nat) (s_tab s)).
    { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
    rewrite (nth_concat_rows (s_tab s) 0 (Z.to_nat p0) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP0) in TB.
    apply rw_cells_CB1_C1 in TB.
    match type of TB with rw_cells _ _ ?A _ =>
      replace A with (p0 + addr! (AddrUS.d_fabsent - 1054208)) in TB
        by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
    end.
     
    rewrite (Z.add_comm (addr! (AddrUS.d_fabsent - 1054208)) p0).
    lstep. lstep. lstep.
    assert (XR : 0 <= nth (Z.to_nat p0) (nth 0 (s_tab s) []) 0 < 256).
    { assert (R0 : In (nth 0 (s_tab s) []) (s_tab s)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
      destruct (proj1 (Forall_forall _ _) FT _ R0) as [RL0 RB0].
      apply (proj1 (Forall_forall _ _) RB0). apply nth_In. rewrite RL0. unfold PLAN_MAX. lia. }
    replace (p0 <? l0) with true in MODEL by (symmetry; apply Z.ltb_lt; lia).
    eapply evt_mono.
    + eapply (read_rest_eq _ errv a1 fd n (nth (Z.to_nat p0) (nth 0 (s_tab s) []) 0) lo r e' bs s' junk MODEL).
      all: first [exact SC1 | exact ERR | exact ST | exact LO | exact FR | reflexivity | exact FD | (right; exact XR)
                 | exact NR | exact DST1 | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SEP4 | exact TP
                 | (cbv beta; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 8) with 256;
                    rewrite (Z.mod_small _ 256 XR); rewrite (land255_id _ XR); reflexivity)
                 | (cbv beta; apply zext_byte; exact XR)].
    + intros ms' HP. unfold tramp_sys_read_post in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER' & BF').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' (conj ER' BF')))).
Qed.
