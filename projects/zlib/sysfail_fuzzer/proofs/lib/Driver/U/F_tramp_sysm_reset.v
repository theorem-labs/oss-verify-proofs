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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import WriteKitP ReadKitP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

 
Lemma rst_bytes_eq : forall (b : list Z) k, (k <= length b)%nat ->
  map (Z_to_bv 8) (upd_range b 0 (repeat 0 k)) = repeat (Z_to_bv 8 0) k ++ skipn k (map (Z_to_bv 8) b).
Proof.
  intros b k Hk. unfold upd_range. change (Z.to_nat 0) with 0%nat.
  assert (E : firstn (length b - 0) (repeat 0%Z k) = repeat 0%Z k)
    by (apply firstn_all2; rewrite repeat_length, Nat.sub_0_r; exact Hk).
  rewrite E, repeat_length, firstn_O. cbn [app Nat.add]. rewrite map_app, map_repeat, map_skipn'. reflexivity.
Qed.

 
Lemma rst_join : forall segs m A cs1 cs2,
  rw_cells segs m A cs1 -> rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells segs m A (cs1 ++ cs2).
Proof.
  intros segs m A cs1 cs2 [[W1 B1] (H0 & H1 & H2)] [[W2 B2] (K0 & K1 & K2)].
  split.
  - split; [apply cells_wf_app; split; assumption|].
    rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
  - rewrite cells_size_app, Nat2Z.inj_add. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.ltb_spec i (Z.of_nat (cells_size cs1))) as [L|L].
    + apply H2. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply K2. lia.
Qed.

 
Lemma rst_to_CB : forall segs m A cs,
  rw_cells segs m A cs -> rw_cells segs m A [CB (cells_size cs) (cells_bytes cs)].
Proof.
  intros segs m A cs R. pose proof R as [[W _] _].
  refine (rw_cells_same_bytes segs m A cs _ _ _ _ R).
  - cbn. split; [apply cells_bytes_length; exact W | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

 
Lemma sys_wf_rst : forall s, sys_wf s -> sys_wf (sysm_reset s).
Proof.
  intros s WF. unfold sysm_reset. cbv zeta.
  pose proof (sys_wf_absent _ false (sys_wf_truncate s 0 WF ltac:(lia))) as W.
  set (t := with_absent (file_truncate s 0) false) in *.
  destruct W as (LB & BB & _ & LT & FT & _ & _ & _ & SZ & _).
  unfold sys_wf. cbn [s_absent s_size s_bytes s_fds s_tab s_len s_pos s_calls].
  refine (conj LB (conj BB (conj (repeat_length _ _) (conj LT (conj FT (conj eq_refl (conj eq_refl (conj eq_refl
           (conj SZ (conj _ (conj _ (conj _ _)))))))))))).
  - unfold zeros6. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x. unfold PLAN_MAX. lia.
  - unfold zeros6. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x. lia.
  - unfold zeros6. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x. lia.
  - apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x. cbn. lia.
Qed.



Lemma sys_cells_rst : forall segs B P m m' s b,
  sys_wf (mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6) ->
  magree segs P m m' ->
  (forall a, PLAN_TAB B <= a < SYS_END B -> ~ (B <= a < B + 1624) -> ~ (FBYTES B <= a < FBYTES B + 1048576) -> P a) ->
  sys_cells segs B m s ->
  rw_cells segs m' B [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m' (B + 8)
    ([C8 (Z_to_bv 64 0)] ++ map (fun v => C4 (Z_to_bv 64 v)) zeros6 ++ map (fun v => C4 (Z_to_bv 64 v)) zeros6
     ++ map (fun v => C4 (Z_to_bv 64 v)) zeros6 ++ concat (map desc_cells (repeat desc_zero (Z.to_nat NFD)))) ->
  rw_cells segs m' (FBYTES B) [CB 1048576 (map (Z_to_bv 8) b)] ->
  sys_cells segs B m' (mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6).
Proof.
  intros segs B P m m' s b WF' HM HP SC HA HR HB.
  destruct SC as (_ & _ & CT & _ & (sj & CS) & _).
  unfold sys_cells. cbn [s_absent s_size s_bytes s_fds s_tab s_len s_pos s_calls b2z].
  unfold PLAN_TAB, SYS_END, FBYTES, SINK in *.
  refine (conj HA (conj HR (conj (rw_cells_magree segs P m m' _ _ HM CT _)
         (conj HB (conj (ex_intro _ sj (rw_cells_magree segs P m m' _ _ HM CS _)) WF'))))).
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
Qed.



Lemma rst_tail : forall (ra ra0 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m mx : word -> option byte) (s : sysS) (lo : Z) (b : list Z)
    (x1 : byte) (x8 : word) (j72 j1536 : list byte),
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  sys_wf (mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6) ->
  sysm_reset s = mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6 ->
  (addr! (AddrUS.d_fabsent + 1624) <= bv_unsigned sp + -16 \/ bv_unsigned sp <= addr! (AddrUS.d_fabsent - 1054208)) ->
  lo <= bv_unsigned sp + -16 ->
  munch [(bv_unsigned sp + -16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))] m mx ->
  munch [(bv_unsigned sp + -16, bv_unsigned sp); (AddrUS.d_fabsent, addr! (AddrUS.d_fabsent + 1624));
         (addr! (AddrUS.d_fabsent - 1052672), addr! (AddrUS.d_fabsent - 1052672 + 1048576))] m mx ->
  wmono psegsUS m mx -> mem_inv psegsUS mx -> stk psegsUS mx lo (bv_unsigned sp + -16) ->
  rw_cells psegsUS mx (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
  rw_cells psegsUS mx AddrUS.d_fabsent [C1 x1] ->
  rw_cells psegsUS mx (addr! (AddrUS.d_fabsent + 8)) [C8 x8] ->
  rw_cells psegsUS mx (addr! (AddrUS.d_fabsent + 16)) [CB 72 j72] ->
  rw_cells psegsUS mx (addr! (AddrUS.d_fabsent + 88)) [CB 1536 j1536] ->
  rw_cells psegsUS mx (addr! (AddrUS.d_fabsent - 1052672)) [CB 1048576 (map (Z_to_bv 8) b)] ->
  evt psegsUS (fun ms' => exists r, sys_post psegsUS AddrUS.d_fabsent 16 []
                 (fun m' => sys_cells psegsUS AddrUS.d_fabsent m' (sysm_reset s))
                 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms')
    (MS (mkR ra0 (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 (Z_to_bv 64 AddrUS.d_fabsent) s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_reset + 0x38))) fc None mx (seg_rom psegsUS)).
Proof.
  intros until j1536. intros SC0 WF' RST SEP LO MU MU3 WM MI ST FR CA CSZ CI CD FB.
   
  pose proof (conj FB I) as FBK. clear FB.
  pose proof (munch_refl [(AddrUS.d_fabsent, addr! (AddrUS.d_fabsent + 1624))] mx) as MU4.
  pose proof (wmono_refl psegsUS mx) as WM4.
  lstep. lstep.
  lstep. lstep. lstep. lstep.
  eapply (memset_ZnPS _ _ F fc) with (D := addr! (AddrUS.d_fabsent + 88)) (n := 1536) (junk := j1536);
    [lia | lia | exact CD | exact MI | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MUm WMm MIm DC.
  fix_ret.
   
  pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
  pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CA) as CA2;
    specialize (CA2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
  pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CSZ) as CSZ2;
    specialize (CSZ2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
  pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CI) as CI2;
    specialize (CI2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
  pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG FR) as FR2;
    specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
  assert (ST2 : stk psegsUS m' lo (bv_unsigned sp + -16))
    by (eapply stk_transport_mrd; [exact ST | exact MUm | exact WMm |];
        intros x Hx; destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent + 88))) as [L1 | L1];
        [left; cbn [outside]; split; [lia | exact I] |];
        destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent + 88 + 1536))) as [L2 | L2];
        [right; apply (rw_cells_mrd m' _ _ x DC); cbn [cells_size csize]; lia |
         left; cbn [outside]; split; [lia | exact I]]).
  match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
    assert (MUw : munch W mb mc)
      by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; split; [lia | exact I])
  end end.
  match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
    assert (MU3w : munch W mb mc)
      by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; split; [lia | exact I])
  end end.
  match type of MU4 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
    assert (MU4w : munch W mb mc)
      by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; split; [lia | exact I])
  end end.
  pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
  pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
  pose proof (munch_trans _ _ _ _ MU4 MU4w) as MU4t.
  pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
  pose proof (wmono_trans psegsUS _ _ _ WM4 WMm) as WM4t.
  clear MUw MU3w MU4w MUm WMm MG MU MU3 MU4 WM WM4 CA CSZ CI FR ST CD.
  change (Z.to_nat 1536) with 1536%nat in DC.
   
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
   
  lstep. lstep. lstep. lstep.
  release_frame FR2 ST2 (bv_unsigned sp).
  apply evt_done. eexists. unfold sys_post.
  do 15 eexists. split; [reflexivity |].
  split; [exact MUt |]. split; [exact WMt |]. split; [exact MIm |]. split; [exact ST2 |].
  rewrite RST.
  eapply (sys_cells_rst psegsUS _ _ m _ s b WF' (magree_of_munch psegsUS _ m _ MU3t WMt)).
  - intros a Ha H1 H2. unfold PLAN_TAB, SYS_END, FBYTES in *. cbn [outside].
    repeat split; try exact I; destruct SEP; lia.
  - exact SC0.
  - exact CA2.
  - pose proof (rst_join _ _ _ _ _ CSZ2 CI2) as J1.
    pose proof (rst_join _ _ _ _ _ J1 DC) as J2.
    refine (rw_cells_same_bytes psegsUS m0 _ _ _ _ _ _ J2).
    + vm_compute. repeat split.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
  - refine (rw_cells_magree psegsUS _ mx _ _ _ (magree_of_munch psegsUS _ mx _ MU4t WM4t) (proj1 FBK) _).
    intros a Ha. change (cells_size [CB 1048576 (map (Z_to_bv 8) b)]) with (1048576 + 0)%nat in Ha.
    rewrite Nat.add_0_r, of_nat_1M in Ha. cbn [outside]. repeat split; try exact I; lia.
Qed.

Theorem tramp_sysm_resetSU_spec : TrampSysStmtSU.tramp_sysm_resetSU_stmt.
Proof.
  unfold TrampSysStmtSU.tramp_sysm_resetSU_stmt, tramp_sysm_reset_stmt.
  intros until lo. intros PRE.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  destruct SC as (CA & C1 & CT & CBY & CS & _).
  apply rw_cells_app in C1 as [CSZ CREST].
  pose proof (conj CA (conj CSZ (conj CREST (conj CBY I)))) as KEEP. clear CA CSZ CREST CBY CT CS.
  unfold SYS_END, PLAN_TAB in SEP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))]%Z m) as MU.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU2.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold entry_ms.
  carve_frame 16%nat ST.
  lstep. lstep. lstep.
   
  match type of MU2 with munch ?W2 m ?mc =>
    destruct KEEP as (CA & CSZ & CREST & CBY & _);
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CA) as CA';
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CSZ) as CSZ';
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CREST) as CREST';
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CBY) as CBY'
  end.
  pose proof WF as WF0. destruct WF0 as (LB & _ & LF & _ & _ & LL & LP & LC & SZR & _).
  specialize (CA' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  specialize (CSZ' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  specialize (CREST' ltac:(intros a Ha; rewrite !cells_size_app, !map_C4_size, concat_desc_cells_size, LL, LP, LC, LF in Ha;
                           unfold NFD in Ha; cbn [cells_size csize] in Ha; cbn [outside];
                           repeat split; try exact I; destruct SEP; lia)).
  specialize (CBY' ltac:(intros a Ha;
                         change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha;
                         rewrite Nat.add_0_r, of_nat_1M in Ha; unfold FBYTES in Ha; cbn [outside];
                         repeat split; try exact I; destruct SEP; lia)).
  clear CA CSZ CREST CBY.
  match type of CSZ' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CSZ' end.
  match type of CREST' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CREST' end.
  match type of CBY' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CBY' end.
   
  rewrite !app_assoc in CREST'.
  apply rw_cells_app in CREST' as [CI CD].
  rewrite !cells_size_app, !map_C4_size, LL, LP, LC in CD.
  match type of CD with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CD end.
  apply rst_to_CB in CI. apply rst_to_CB in CD.
  rewrite !cells_size_app, !map_C4_size, LL, LP, LC in CI.
  rewrite concat_desc_cells_size, LF in CD.
  match type of CI with rw_cells _ _ _ [CB ?n _] => let v := eval vm_compute in n in change n with v in CI end.
  match type of CD with rw_cells _ _ _ [CB ?n _] => let v := eval vm_compute in n in change n with v in CD end.
   
  match type of MU2 with munch ?W2 m ?mc =>
    assert (MU3 : munch [(bv_unsigned sp + -16, bv_unsigned sp); (AddrUS.d_fabsent, addr! (AddrUS.d_fabsent + 1624));
                         (addr! (AddrUS.d_fabsent - 1052672), addr! (AddrUS.d_fabsent - 1052672 + 1048576))] m mc)
      by (refine (munch_weaken _ _ _ _ _ MU2); intros x Hx; cbn [outside] in Hx |- *; split; [lia | exact I])
  end.
  clear MU2.
  lstep. lstep. lstep. lstep.
  if_cases K3; zify_cond K3.
  -  
    assert (RST : sysm_reset s = mkSys false 0 (s_bytes s) (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6)
      by (unfold sysm_reset, file_truncate; cbv zeta; rewrite K3; reflexivity).
    assert (WF' : sys_wf (mkSys false 0 (s_bytes s) (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6))
      by (rewrite <- RST; apply sys_wf_rst; exact WF).
    eapply rst_tail; [exact SC0 | exact WF' | exact RST | exact SEP | exact LO | exact MU | exact MU3 | exact WM | exact MI
                     | exact ST | exact FR | exact CA' | exact CSZ' | exact CI | exact CD | exact CBY'].
  -  
    set (n := zmin (s_size s) FILE_MAX).
    assert (HN : 0 < n <= 1048576) by (unfold n, zmin, FILE_MAX; destruct (s_size s <? 1048576) eqn:E;
                                       [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia).
    set (bj := map (Z_to_bv 8) (s_bytes s)) in CBY'.
    destruct (rw_cells_CB_split2 psegsUS _ _ 1048576 bj (Z.to_nat n) (nat_1M_le n ltac:(lia)) CBY') as [CB1 CB2].
    clear CBY'.
    lstep. lstep. if_cases K4; zify_cond K4;
      [ replace (Z_to_bv 64 (s_size s)) with (Z_to_bv 64 n)
          by (f_equal; unfold n, zmin, FILE_MAX; replace (s_size s <? 1048576) with true
                by (symmetry; apply Z.ltb_lt; lia); reflexivity)
      | lstep; replace (Z_to_bv 64 1048576) with (Z_to_bv 64 n)
          by (f_equal; unfold n, zmin, FILE_MAX; replace (s_size s <? 1048576) with false
                by (symmetry; apply Z.ltb_ge; lia); reflexivity) ].
    all: lstep; lstep; lstep; lstep.
    all: eapply (memset_ZnPS _ _ F fc) with (D := AddrUS.d_fbytes) (n := n) (junk := firstn (Z.to_nat n) bj);
           [lia | lia | exact CB1 | exact MI | ].
    all: intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MUm WMm MIm DC.
    all: fix_ret.
     
    all: pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
    all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CA') as CA2;
         specialize (CA2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
    all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CSZ') as CSZ2;
         specialize (CSZ2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
    all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CI) as CI2;
         specialize (CI2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
    all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CD) as CD2;
         specialize (CD2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
    all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG FR) as FR2;
         specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CB2) as CB22;
         specialize (CB22 ltac:(intros x Hx; destruct Hx as [Hx _]; cbn [outside]; split; [lia | exact I])).
    all: assert (ST2 : stk psegsUS m' lo (bv_unsigned sp + -16))
           by (eapply stk_transport_mrd; [exact ST | exact MUm | exact WMm |];
               intros x Hx; destruct (Z_lt_le_dec x AddrUS.d_fbytes) as [L1 | L1];
               [left; cbn [outside]; split; [lia | exact I] |];
               destruct (Z_lt_le_dec x (AddrUS.d_fbytes + n)) as [L2 | L2];
               [right; apply (rw_cells_mrd m' _ _ x DC); cbn [cells_size csize]; lia |
                left; cbn [outside]; split; [lia | exact I]]).
    all: match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
           assert (MUw : munch W mb mc)
             by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                 split; [lia | exact I])
         end end.
    all: match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
           assert (MU3w : munch W mb mc)
             by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                 split; [lia | exact I])
         end end.
    all: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
    all: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
    all: pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
    all: clear MUw MU3w.
     
    all: pose proof (rw_cells_CB_merge2 psegsUS m' AddrUS.d_fbytes _ _ _ _ DC CB22) as M.
    all: assert (LB' : length (s_bytes s) = 1048576%nat)
           by (rewrite LB; unfold FILE_MAX; exact to_nat_1M).
    all: pose proof (nat_1M_le n ltac:(lia)) as HNn.
    all: replace (Z.to_nat n + (1048576 - Z.to_nat n))%nat with 1048576%nat in M by lia.
    all: unfold bj in M; rewrite <- (rst_bytes_eq (s_bytes s) (Z.to_nat n) ltac:(lia)) in M.
    all: set (b := upd_range (s_bytes s) 0 (repeat 0 (Z.to_nat n))) in M.
    all: assert (RST : sysm_reset s = mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6)
           by (unfold sysm_reset, file_truncate; cbv zeta; fold n;
               replace (0 <? n) with true by (symmetry; apply Z.ltb_lt; lia); rewrite Z.sub_0_r; reflexivity).
    all: assert (WF' : sys_wf (mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6))
           by (rewrite <- RST; apply sys_wf_rst; exact WF).
    all: eapply rst_tail; [exact SC0 | exact WF' | exact RST | exact SEP | exact LO | exact MUt | exact MU3t | exact WMt
                          | exact MIm | exact ST2 | exact FR2 | exact CA2 | exact CSZ2 | exact CI2 | exact CD2 | exact M].
Qed.
