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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import WriteKitP ReadKitP F_tramp_sysm_get.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

 
Lemma unl_bytes_eq : forall (b : list Z) k, (k <= length b)%nat ->
  map (Z_to_bv 8) (upd_range b 0 (repeat 0 k)) = repeat (Z_to_bv 8 0) k ++ skipn k (map (Z_to_bv 8) b).
Proof.
  intros b k Hk. unfold upd_range. change (Z.to_nat 0) with 0%nat.
  assert (E : firstn (length b - 0) (repeat 0%Z k) = repeat 0%Z k)
    by (apply firstn_all2; rewrite repeat_length, Nat.sub_0_r; exact Hk).
  rewrite E, repeat_length, firstn_O. cbn [app Nat.add]. rewrite map_app, map_repeat, map_skipn'. reflexivity.
Qed.

Lemma cnt_used_range : forall ds, 0 <= cnt_used ds <= Z.of_nat (length ds).
Proof.
  intros ds. unfold cnt_used. pose proof (List.filter_length_le (fun d => negb (d_used d =? 0)) ds) as H. lia.
Qed.

 
Lemma sys_cells_unl : forall segs B P m m' s b,
  sys_wf (with_absent (with_size (with_bytes s b) 0) true) ->
  magree segs P m m' ->
  (forall a, PLAN_TAB B <= a < SYS_END B -> ~ (B <= a < B + 1) -> ~ (B + 8 <= a < B + 16) ->
             ~ (FBYTES B <= a < FBYTES B + 1048576) -> P a) ->
  sys_cells segs B m s ->
  rw_cells segs m' B [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m' (B + 8) [C8 (Z_to_bv 64 0)] ->
  rw_cells segs m' (FBYTES B) [CB 1048576 (map (Z_to_bv 8) b)] ->
  sys_cells segs B m' (with_absent (with_size (with_bytes s b) 0) true).
Proof.
  intros segs B P m m' s b WF' HM HP SC HA HSZ HB.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot segs B m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & CC & CPRE & CD & CPOST & CT & _ & (sj & CS) & _).
  apply (proj2 (sys_cells_slot segs B m' (with_absent (with_size (with_bytes s b) 0) true) 0 WF' H0)).
  cbn [with_absent with_bytes with_size s_absent s_size s_len s_pos s_calls s_fds s_tab s_bytes b2z].
  pose proof WF as WF0. destruct WF0 as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & _).
  unfold NFD in LF. change (Z.to_nat 64) with 64%nat in LF.
  unfold PLAN_TAB, SYS_END, FBYTES, SINK in *.
  refine (conj HA (conj HSZ
         (conj (rw_cells_magree segs P m m' _ _ HM CL _)
         (conj (rw_cells_magree segs P m m' _ _ HM CP _)
         (conj (rw_cells_magree segs P m m' _ _ HM CC _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPRE _)
         (conj (rw_cells_magree segs P m m' _ _ HM CD _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPOST _)
         (conj (rw_cells_magree segs P m m' _ _ HM CT _)
         (conj HB (conj (ex_intro _ sj (rw_cells_magree segs P m m' _ _ HM CS _)) WF'))))))))))).
  - intros a Ha. rewrite map_C4_size, LL in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LP in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LC in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size in Ha.
    replace (length (firstn (Z.to_nat 0) (s_fds s))) with 0%nat in Ha by reflexivity. exfalso. lia.
  - intros a Ha. rewrite desc_cells_size in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size, length_skipn, LF in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
Qed.

 
Lemma unl_loop : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a0 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (ds : list desc) (d : desc)
    (acc A : Z) (a4 : word),
  A + 24 * Z.of_nat (length (d :: ds)) = addr! (AddrUS.d_fabsent + 1624) -> 0 <= A ->
  0 <= acc -> acc + Z.of_nat (length (d :: ds)) <= 64 ->
  Forall (fun x => - 2 ^ 31 <= d_used x < 2 ^ 31) (d :: ds) ->
  rw_cells psegsUS m A (concat (map desc_cells (d :: ds))) ->
  mem_inv psegsUS m ->
  (forall a4', evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (acc + cnt_used (d :: ds)))
                                   (Z_to_bv 64 (addr! (AddrUS.d_fabsent + 1624)))
                                   (Z_to_bv 64 (addr! (AddrUS.d_fabsent + 1624)))
                                   a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_unlink + 0x3c))) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 acc) (Z_to_bv 64 A)
                        (Z_to_bv 64 (addr! (AddrUS.d_fabsent + 1624)))
                        a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_unlink + 0x28))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q ra sp gp tp t0 t1 t2 s0 s1 a0 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ds.
  induction ds as [| d' ds IH]; intros d acc A a4 HL HA H0 HC HF CS MI K;
    pose proof (Forall_inv HF) as HU; pose proof (Forall_inv_tail HF) as HF'; cbv beta in HU;
    cbn [map concat] in CS; apply rw_cells_app in CS as [CD CR];
    rewrite desc_cells_size in CR; change (Z.of_nat 24) with 24 in CR; unfold desc_cells in CD;
    cbn [length] in HL, HC.
  - lstep. lstep. lstep. lstep. lstep.
    if_cases KC; zify_cond KC.
    + exfalso. lia.
    + rewrite (snez_used _ HU). rewrite (swrap_small (acc + _)) by (destruct (d_used d =? 0); lia).
      replace (A + 24) with (addr! (AddrUS.d_fabsent + 1624)) by lia.
      replace (acc + (if d_used d =? 0 then 0 else 1)) with (acc + cnt_used [d])
        by (rewrite cnt_used_cons; unfold cnt_used; cbn [List.filter length]; lia).
      apply K.
  - lstep. lstep. lstep. lstep. lstep.
    if_cases KC; zify_cond KC.
    + rewrite (snez_used _ HU). rewrite (swrap_small (acc + _)) by (destruct (d_used d =? 0); lia).
      apply (IH d' (acc + (if d_used d =? 0 then 0 else 1)) (A + 24)).
      * cbn [length]. lia.
      * lia.
      * destruct (d_used d =? 0); lia.
      * cbn [length]. destruct (d_used d =? 0); lia.
      * exact HF'.
      * exact CR.
      * exact MI.
      * intros a4'. replace (acc + (if d_used d =? 0 then 0 else 1) + cnt_used (d' :: ds))
                      with (acc + cnt_used (d :: d' :: ds)) by (rewrite (cnt_used_cons d); lia).
        apply K.
    + exfalso. lia.
Qed.

Theorem tramp_sysm_unlinkSU_spec : TrampSysStmtSU.tramp_sysm_unlinkSU_stmt.
Proof.
  unfold TrampSysStmtSU.tramp_sysm_unlinkSU_stmt, tramp_sysm_unlink_stmt.
  intros until lo. intros PRE.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0. pose proof (conj SC I) as SCK.
  pose proof (sys_cells_fds _ _ _ _ SC) as FD.
  destruct SC as (CA & C1 & CT & CBY & CS & WF).
  apply rw_cells_app in C1 as [CSZ _].
  pose proof (conj CA (conj CSZ (conj FD (conj CBY I)))) as KEEP. clear CA CSZ FD CBY CT CS.
  unfold SYS_END, PLAN_TAB in SEP.
  destruct (sysm_unlink s) as [r s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))]%Z m) as MU.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AddrUS.d_fabsent, AddrUS.d_fabsent + 1);
                          (AddrUS.d_fabsent + 8, AddrUS.d_fabsent + 16);
                          (addr! (AddrUS.d_fabsent - 1052672), addr! (AddrUS.d_fabsent - 1052672 + 1048576))]%Z m) as MU3.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold entry_ms.
  carve_frame 16%nat ST.
  lstep. lstep. lstep.
   
  match type of MU2 with munch ?W2 m ?mc =>
    destruct KEEP as (CA & CSZ & FD & CBY & _);
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CA) as CA';
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CSZ) as CSZ';
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) FD) as FD';
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CBY) as CBY'
  end.
  pose proof WF as WF0. destruct WF0 as (_ & _ & LF & _ & _ & _ & _ & _ & SZR & _ & _ & _ & FR0).
  specialize (CA' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  specialize (CSZ' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  specialize (FD' ltac:(intros a Ha; rewrite concat_desc_cells_size, LF in Ha; unfold NFD in Ha; cbn [outside];
                        repeat split; try exact I; destruct SEP; lia)).
  specialize (CBY' ltac:(intros a Ha;
                         change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha;
                         rewrite Nat.add_0_r, of_nat_1M in Ha; unfold FBYTES in Ha; cbn [outside];
                         repeat split; try exact I; destruct SEP; lia)).
  clear CA CSZ FD CBY.
  match type of CSZ' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CSZ' end.
  match type of CBY' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CBY' end.
  destruct (s_absent s) eqn:EA.
  -  
    cbn [b2z] in CA'.
    unfold sysm_unlink in MODEL. rewrite EA in MODEL. cbn [orb] in MODEL. injection MODEL as <- <-.
    lstep. lstep. lstep. lstep. lstep.
    if_cases K; zify_cond K.
    + lstep. lstep. lstep. lstep.
      release_frame FR ST (bv_unsigned sp).
      apply evt_done. unfold sys_post.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MU2 WM)); [| exact (proj1 SCK)].
      intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia.
    + exfalso. clear - K. first [lia | vm_compute in K; congruence].
  -  
    cbn [b2z] in CA'.
    lstep. lstep. lstep. lstep. lstep.
    if_cases K; zify_cond K.
    + exfalso. clear - K. first [lia | vm_compute in K; congruence].
    + lstep. lstep.
      assert (EN : cnt_used (s_fds s) = nfds_open s)
        by (unfold nfds_open; rewrite firstn_all2 by (rewrite LF; unfold NFD; lia); reflexivity).
      assert (FU : Forall (fun x => - 2 ^ 31 <= d_used x < 2 ^ 31) (s_fds s))
        by (eapply Forall_impl; [| exact FR0]; intros x Hx; exact (proj1 Hx)).
      remember (s_fds s) as fds eqn:EF.
      destruct fds as [| d ds]; [cbn in LF; unfold NFD in LF; discriminate |].
      pose proof (cnt_used_range (d :: ds)) as CRg. rewrite LF in CRg. unfold NFD in CRg.
      eapply unl_loop with (ds := ds) (d := d) (acc := 0) (A := addr! (AddrUS.d_fabsent + 88)).
      * rewrite LF. unfold NFD. reflexivity.
      * lia.
      * lia.
      * rewrite LF. unfold NFD. lia.
      * exact FU.
      * exact FD'.
      * exact MI.
      * intros a4'. rewrite Z.add_0_l.
        lstep. if_cases K2; zify_cond K2.
        --  
           assert (KC : cnt_used (d :: ds) <> 0)
             by (intro E; rewrite E in K2; first [apply K2; reflexivity | vm_compute in K2; congruence | lia]).
           unfold sysm_unlink in MODEL. rewrite EA, <- EN in MODEL.
           replace (cnt_used (d :: ds) =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KC).
           cbn [orb negb] in MODEL. injection MODEL as <- <-.
           lstep. lstep. lstep. lstep.
           release_frame FR ST (bv_unsigned sp).
           apply evt_done. unfold sys_post.
           do 15 eexists. split; [reflexivity |].
           split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
           apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MU2 WM)); [| exact (proj1 SCK)].
           intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia.
        --  
           assert (KZ : cnt_used (d :: ds) = 0)
             by (destruct (Z.eq_dec (cnt_used (d :: ds)) 0) as [E | E]; [exact E | exfalso; apply E;
                 first [exact K2 | lia | apply Z.eqb_eq; vm_compute in K2; exact K2]]).
           unfold sysm_unlink in MODEL. rewrite EA, <- EN, KZ in MODEL.
           cbn [orb negb Z.eqb] in MODEL. injection MODEL as <- <-.
           lstep. lstep. if_cases K3; zify_cond K3.
           ++  
              assert (SZ0 : s_size s = 0)
                by (first [exact K3 | rewrite <- (Z.mod_small (s_size s) (2 ^ 64)) by exact SZR;
                                      rewrite <- Z.land_ones by lia; exact K3]).
              clear K3 MU2.
              pose proof (conj CBY' I) as CBYK. clear CBY'.
              match goal with |- context [MS _ _ _ _ _ ?mm _] =>
                pose proof (munch_refl [(AddrUS.d_fabsent, AddrUS.d_fabsent + 1);
                                        (AddrUS.d_fabsent + 8, AddrUS.d_fabsent + 16)] mm) as MU4;
                pose proof (wmono_refl psegsUS mm) as WM4
              end.
              lstep. lstep. lstep. lstep.
              lstep. lstep. lstep. lstep.
              release_frame FR ST (bv_unsigned sp).
              apply evt_done. unfold sys_post.
              do 15 eexists. split; [reflexivity |].
              split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
              replace (file_truncate s 0) with (with_size (with_bytes s (s_bytes s)) 0)
                by (unfold file_truncate; rewrite SZ0; cbn [zmin Z.ltb Z.compare]; rewrite with_bytes_same; reflexivity).
              assert (WF' : sys_wf (with_absent (with_size (with_bytes s (s_bytes s)) 0) true))
                by (rewrite with_bytes_same; apply sys_wf_absent; apply sys_wf_size; [exact WF | lia]).
              eapply (sys_cells_unl psegsUS AddrUS.d_fabsent _ m _ s (s_bytes s) WF' (magree_of_munch psegsUS _ m _ MU3 WM)).
              all: lazymatch goal with
                | |- sys_wf _ => rewrite with_bytes_same; apply sys_wf_size; [exact WF | lia]
                | |- sys_cells _ _ _ _ => exact SC0
                | |- rw_cells _ _ _ [C1 _] => exact CA'
                | |- rw_cells _ _ _ [C8 _] => exact CSZ'
                | |- rw_cells _ _ _ [CB _ _] =>
                    match type of MU4 with munch ?W4 ?ma ?mb =>
                      refine (rw_cells_magree psegsUS _ ma mb _ _ (magree_of_munch psegsUS W4 ma mb MU4 WM4) (proj1 CBYK) _)
                    end;
                    intros a Ha; change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha;
                    rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia
                | |- forall a, _ =>
                    intros a Ha H1 H2 H3; unfold PLAN_TAB, SYS_END, FBYTES in *; cbn [outside];
                    repeat split; try exact I; destruct SEP; lia
                end.
           ++  
              assert (SZN : s_size s <> 0) by (intro E; apply K3; first [exact E | rewrite E; reflexivity]).
              clear K3 MU2.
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
              all: intros t0' t1' t2' a1' a2' a3' a4'' a5' a6' a7' t3' t4' t5' t6' m' MUm WMm MIm DC.
              all: fix_ret.
               
              all: pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
              all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CA') as CA2;
                   specialize (CA2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
              all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CSZ') as CSZ2;
                   specialize (CSZ2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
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
              all: clear MUw MU3w.
              all: pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
               
              all: pose proof (rw_cells_CB_merge2 psegsUS m' AddrUS.d_fbytes _ _ _ _ DC CB22) as M.
              all: assert (LB' : length (s_bytes s) = 1048576%nat)
                     by (destruct WF as (LB & _); rewrite LB; unfold FILE_MAX; exact to_nat_1M).
              all: pose proof (nat_1M_le n ltac:(lia)) as HNn.
              all: replace (Z.to_nat n + (1048576 - Z.to_nat n))%nat with 1048576%nat in M by lia.
              all: unfold bj in M; rewrite <- (unl_bytes_eq (s_bytes s) (Z.to_nat n) ltac:(lia)) in M.
              all: clear MUm WMm MG MU MU3 WM CA' CSZ' FR ST CB1 CB2 CB22 DC.
              all: pose proof (conj M I) as MK; clear M.
              all: pose proof (munch_refl [(AddrUS.d_fabsent, AddrUS.d_fabsent + 1);
                                           (AddrUS.d_fabsent + 8, AddrUS.d_fabsent + 16)] m') as MU4;
                   pose proof (wmono_refl psegsUS m') as WM4.
              all: lstep; lstep; lstep; lstep.
              all: lstep; lstep; lstep; lstep.
              all: release_frame FR2 ST2 (bv_unsigned sp).
              all: apply evt_done; unfold sys_post.
              all: do 15 eexists; split; [reflexivity |].
              all: split; [exact MUt |]; split; [exact WMt |]; split; [exact MIm |]; split; [exact ST2 |].
              all: set (b := upd_range (s_bytes s) 0 (repeat 0 (Z.to_nat n))) in MK.
              all: assert (TR : file_truncate s 0 = with_size (with_bytes s b) 0)
                     by (unfold file_truncate; fold n; replace (0 <? n) with true by (symmetry; apply Z.ltb_lt; lia);
                         rewrite Z.sub_0_r; reflexivity).
              all: rewrite TR.
              all: assert (WF' : sys_wf (with_absent (with_size (with_bytes s b) 0) true))
                     by (rewrite <- TR; apply sys_wf_absent; apply sys_wf_truncate; [exact WF | lia]).
              all: eapply (sys_cells_unl psegsUS AddrUS.d_fabsent _ m _ s b WF' (magree_of_munch psegsUS _ m _ MU3t WMt)).
              all: lazymatch goal with
                | |- sys_wf _ => rewrite <- TR; apply sys_wf_absent; apply sys_wf_truncate; [exact WF | lia]
                | |- sys_cells _ _ _ _ => exact SC0
                | |- rw_cells _ _ _ [C1 _] => exact CA2
                | |- rw_cells _ _ _ [C8 _] => exact CSZ2
                | |- rw_cells _ _ _ [CB _ _] =>
                    match type of MU4 with munch ?W4 ?ma ?mb =>
                      refine (rw_cells_magree psegsUS _ ma mb _ _ (magree_of_munch psegsUS W4 ma mb MU4 WM4) (proj1 MK) _)
                    end;
                    intros a Ha;
                    match type of Ha with context [cells_size ?cs] => change (cells_size cs) with (1048576 + 0)%nat in Ha end;
                    rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia
                | |- forall a, _ =>
                    intros a Ha H1 H2 H3; unfold PLAN_TAB, SYS_END, FBYTES in *; cbn [outside];
                    repeat split; try exact I; destruct SEP; lia
                end.
Qed.
