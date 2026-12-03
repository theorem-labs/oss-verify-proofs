(* fin_from_enqP: the end of an enqueue (with or without the drain) over drain_stmtP and free_postLP; the
   enqueued state's runtime maps are among the free's start maps (HMP), and the drain keeps that. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeKdef.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_thread.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_leaves.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_poison.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_setshadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_glue_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_sec_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_tlsgetaddr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_intalloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_quar_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qput.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qenqueue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_asan_free.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_trans.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_malstate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freelift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_geo0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbmiss OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbrun OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_free_fsb2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestmtP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeKdefP.

Section FinP.
Hypothesis DRAINP : drain_stmtP.

Theorem fin_from_enqP : forall (Σ Σ2 : rtsA) PMc (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) (lo p : Z) T cf,
  vmkeep_stable PMc -> mat_stable PMc ->
  live Σ2 = live_remove p (live Σ) -> frames Σ2 = frames Σ -> lay Σ2 = lay Σ -> credit Σ2 = credit Σ -> incl (rt_maps Σ2) (rt_maps Σ) ->
  l_ACEIL (lay Σ) <= lo -> lo + 0x10000 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  AST SEGTOP_A (rtA_allow Σ2) (enq_post Σ2 (live Σ2) (frames Σ) ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (fun mo => ARTM_A Σ2 mo /\ PMc mo) cf ->
  (forall c', free_postLP Σ PMc ra sp gp (Z_to_bv 64 0x5fd150) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c' -> realizes asegs c' T) ->
  realizes asegs cf T.
Proof.
  intros Σ Σ2 PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo p T cf FDO MST EL EF ELY EC HMP HLO HLO2 Husp Hc Hk.
  set (usp := bv_unsigned sp) in *.
  assert (Hsp : l_ACEIL (lay Σ2) + 0x10000 <= usp) by (rewrite ELY; clear - HLO HLO2; lia).
  destruct (Z_le_gt_dec (RT_state.qbytes (ql Σ2)) 0x100000) as [HBY|HBY].
  -
    assert (W1 : forall ms, enq_post Σ2 (live Σ2) (frames Σ) ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m ms ->
      evt asegs (fun ms' => exists (v t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                   ms' = MS (mkR ra sp gp (Z_to_bv 64 tpA) t0' t1' t2' s0 s1 v a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)
                   /\ ART_A Σ2 m' /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo usp
                   /\ rt_pres (live Σ2) (frames Σ) usp m m' /\ fsb_run (lay Σ) m m') ms).
    { intros ms P. destruct P as (ra0 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2' & s3' & s4' & s5' & t3 & t4 & t5 & t6
                                  & w0 & w1 & w2 & w3 & w4 & w5 & m5 & -> & ART5 & WX5 & WC5 & MI5 & WM5 & ST5 & RP5 & ICF5 & FR5 & FK5).
      pose proof (geo_of_wfx Σ2 WX5) as HG2.
      eapply evt_mono; [apply (ret_tail Σ2 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5'
                                  t3 t4 t5 t6 w0 w1 w2 w3 w4 w5 _ _ F fc m5 lo HG2 ART5 WX5 WC5 HBY MI5 ST5 ltac:(rewrite ELY; exact HLO)
                                  HLO2 Husp ICF5 FR5)|].
      intros ms' P'. destruct P' as (v & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & m' & -> & ART' & MI' & WM' & ST' & MU').
      exists v, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, m'. split; [reflexivity|].
      split; [exact ART'|]. split; [exact MI'|]. split; [exact (wmono_trans asegs _ _ _ WM5 WM')|]. split; [exact ST'|].
      split; [|apply (fsb_run_of_keep _ m m' (wmono_trans asegs _ _ _ WM5 WM')); rewrite <- ELY;
               exact (fsb_keep_trans _ m m5 m' FK5 (fsb_keep_stk Σ2 _ m5 m' (usp - 2208) HG2 ltac:(clear - Hsp; lia) MU'
                                                        ltac:(repeat constructor; cbn [fst]; lia)))].
      intros a Ha. rewrite (MU' a); [exact (RP5 a Ha)|].
      pose proof (ART_wf Σ2 m' ART') as HW2. pose proof HW2 as (_ & _ & HV & _). destruct HV as (_ & _ & V3 & _).
      pose proof (aclient_split Σ2 (live Σ2) usp (bv_unsigned a) HG2 Hsp
                    ltac:(intros p0 n0 Hin; destruct (V3 p0 n0 Hin) as [X|(s & Hs & Hq & Hsn & ->)]; [left; exact X|];
                          right; destruct (In_nth_error _ _ Hs) as (k & Hk'); exists k, s; split; [exact Hk' | split; [exact Hq | split; [exact Hsn | reflexivity]]])
                    ltac:(rewrite EF; exact Ha)) as HO.
      cbn [outside] in HO |- *. clear - HO Hsp. split; [lia | exact I]. }
    apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ2) _ _ _ (fl_ASTA_mat_stable Σ2 PMc MST) W1) Hc).
    intros c1 Hc1. apply Hk. apply AST_exI in Hc1 as [v Hc1].
    exists Σ2, v. split; [|split; [exact EL | split; [exact EF | split; [unfold rt_sp0, RTA, rtA_sp0; cbn; rewrite ELY; reflexivity | split; [cbn; rewrite ELY; reflexivity | split; [exact EC | split; [exact ELY | exact HMP]]]]]]].
    unfold ASTA. eapply AST_conseq; [exact Hc1| |intros mo H; exact H].
    intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & ART' & MI' & WM' & ST' & RP' & FR').
    exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F; reflexivity|].
    split; [split; [exact ART' | split; [exact MI' | exact ST']]|]. exact (conj RP' FR').
  -
    destruct Hc as (Hmc & HP & HPM & HZ).
    destruct HP as (ra0 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2' & s3' & s4' & s5' & t3 & t4 & t5 & t6
                    & w0 & w1 & w2 & w3 & w4 & w5 & m5 & E5 & ART5 & WX5 & WC5 & MI5 & WM5 & ST5 & RP5 & ICF5 & FR5 & FK5).
    assert (Hc' : ASTA RTA Σ2 PMc (eq (MS (mkR ra0 (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 QUAR)
                                             (Z_to_bv 64 (l_T (lay Σ2) + 80)) a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' (Z_to_bv 64 0x100000)
                                             s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x3a378) fc None m5 (seg_rom asegs))) cf).
    { split; [exact Hmc|]. split; [unfold enq_ret_st in E5; exact (eq_sym E5)|]. split; [exact HPM | exact HZ]. }
    apply (DRAINP Σ2 PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 lo usp
             w0 w1 w2 w3 w4 w5 s6 FDO MST ART5 WX5 WC5 ltac:(clear - HBY; lia) FR5 ST5 ltac:(rewrite ELY; exact HLO) ltac:(clear - HLO2; lia)
             ltac:(clear - Husp; unfold USTACK_TOP in *; lia) MI5 T cf Hc').
    intros c2 (Σ' & Hc2 & EL' & EF' & ELY' & EC' & EM').
    assert (W2 : forall ms, (fun ms => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word)
                                         (m' : mem),
           ms = MS (mkR (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp (Z_to_bv 64 tpA) t0' t1' t2' w0 w1 a0' a1' a2' a3' a4' a5'
                        a6' a7' w2 w3 w4 w5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (Z_to_bv 64 0x57aa0) fc None m' (seg_rom asegs)
           /\ ART_A Σ' m' /\ mem_inv asegs m' /\ stk asegs m' lo (usp + -2128)
           /\ rt_pres (live Σ2) (frames Σ2) (usp + -2128) m5 m' /\ fsb_run (lay Σ2) m5 m') ms ->
      evt asegs (fun ms' => exists (v t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (m' : mem),
                   ms' = MS (mkR ra sp gp (Z_to_bv 64 tpA) t0' t1' t2' s0 s1 v a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3' t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom asegs)
                   /\ ART_A Σ' m' /\ mem_inv asegs m' /\ stk asegs m' lo usp
                   /\ rt_pres (live Σ') (frames Σ) usp m m' /\ fsb_run (lay Σ) m m') ms).
    { intros ms P. destruct P as (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & F' & m6 & -> & ART6 & MI6 & ST6 & RP6 & FR6).
      assert (AG : forall a : word, usp - 2128 <= bv_unsigned a < usp -> m6 a = m5 a).
      { intros a Ha. apply RP6. left. clear - Ha Husp. unfold USTACK_TOP in *. lia. }
      destruct ICF5 as (FRs & (jp & FRp) & FRt & (wsb & TB & HTB) & (w & FRb)).
      pose proof (rw_cells_agree_nw asegs m5 m6 _ _ FRs ltac:(intros a Ha; apply AG; cbn [cells_size csize Nat.add] in Ha; lia)) as FRs6.
      pose proof (rw_cells_agree_nw asegs m5 m6 _ _ FRp ltac:(intros a Ha; apply AG; cbn [cells_size csize Nat.add] in Ha; lia)) as FRp6.
      pose proof (rw_cells_agree_nw asegs m5 m6 _ _ FRt ltac:(intros a Ha; apply AG; cbn [cells_size csize Nat.add] in Ha; lia)) as FRt6.
      pose proof (rw_cells_agree_nw asegs m5 m6 _ _ FRb ltac:(intros a Ha; apply AG; cbn [cells_size csize Nat.add] in Ha; lia)) as FRb6.
      pose proof (u64arr_agree_nw asegs m5 m6 _ _ TB ltac:(intros a Ha; apply AG; rewrite HTB in Ha; cbn in Ha; lia)) as TB6.
      replace (Z_to_bv 64 (usp + -2128)) with (Z_to_bv 64 (bv_unsigned sp + -2128)) by reflexivity.
      eapply evt_mono.
      { apply (free_B_spec ra sp gp (Z_to_bv 64 tpA) y0 y1 y2 w0 w1 y3 y4 y5 y6 y7 y8 y9 y10 w2 w3 w4 w5 s6 s7 s8 s9 s10 s11 y11 y12 y13 y14
                 (Z_to_bv 64 0x57aa0) s0 s1 s2 s3 s4 s5 F' fc m6 lo wsb w jp); try assumption.
        all: try (clear - HLO2; lia). all: try (pose proof (geo_of_ART Σ' m6 ART6) as HGx; pose proof (fk_aceil Σ' HGx) as (X1 & _);
                                               rewrite ELY', ELY in X1; clear - X1 HLO; unfold SHB in *; lia). }
      intros ms P7. destruct P7 as (z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & m7 & -> & MU7 & WM7 & MI7 & ST7).
      pose proof (ART_wf Σ' m6 ART6) as HW'. pose proof (geo_of_wf Σ' HW') as HG'.
      assert (HA' : l_ACEIL (lay Σ') <= usp - 2128) by (rewrite ELY', ELY; clear - HLO HLO2; lia).
      exists z3, z0, z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, F', m7. split; [reflexivity|].
      split.
      { apply c_ART; [exact HW'|]. apply (ARTc_stack Σ' (usp - 2128) usp HG' HA' m6 m7 (ART_c _ _ ART6) MU7 WM7).
        - destruct HW' as (_ & _ & _ & _ & (_ & _ & QB & _) & _). exact QB.
        - destruct HW' as (_ & _ & _ & _ & _ & _ & _ & DOK & _). exact DOK. }
      split; [exact MI7|]. split; [exact ST7|].
      split; [|rewrite <- ELY; apply (fsb_run_l _ m m5 m7 WM5 FK5); apply (fsb_run_r _ m5 m6 m7 FR6 WM7); rewrite <- ELY';
               exact (fsb_keep_stk Σ' _ m6 m7 (usp - 2128) HG' HA' MU7 ltac:(repeat constructor; cbn [fst]; lia))].
      intros a Ha. pose proof HW' as (_ & _ & HV & _). destruct HV as (_ & _ & V3 & _).
      assert (HO : outside [(l_ACEIL (lay Σ'), usp)] (bv_unsigned a)).
      { apply (aclient_split Σ' (live Σ') usp _ HG' ltac:(rewrite ELY', ELY; clear - HLO HLO2; lia)); [|rewrite EF', EF; exact Ha].
        intros p0 n0 Hin. destruct (V3 p0 n0 Hin) as [X|(s & Hs & Hq & Hsn & ->)]; [left; exact X|].
        right. destruct (In_nth_error _ _ Hs) as (k & Hk'). exists k, s. split; [exact Hk' | split; [exact Hq | split; [exact Hsn | reflexivity]]]. }
      rewrite (MU7 a) by (cbn [outside] in HO |- *; clear - HO HA'; split; [lia | exact I]).
      rewrite (RP6 a) by (rewrite EL' in Ha; destruct Ha as [Ha|Ha]; [left; unfold USTACK_TOP in *; lia | right; rewrite EF; exact Ha]).
      exact (RP5 a ltac:(rewrite EL' in Ha; exact Ha)). }
    apply (cps_realizes asegs _ _ _ c2 (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ') _ _ _ (fl_ASTA_mat_stable Σ' PMc MST) W2) Hc2).
    intros c3 Hc3. apply Hk. apply AST_exI in Hc3 as [v Hc3].
    exists Σ', v. split; [|split; [exact (eq_trans EL' EL) | split; [exact (eq_trans EF' EF) | split; [unfold rt_sp0, RTA, rtA_sp0; cbn; rewrite ELY', ELY; reflexivity | split; [cbn; rewrite ELY', ELY; reflexivity | split; [exact (eq_trans EC' EC) | split; [exact (eq_trans ELY' ELY) | exact (incl_tran EM' HMP)]]]]]]].
    unfold ASTA. eapply AST_conseq; [exact Hc3| |intros mo H; exact H].
    intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & m' & -> & ART' & MI' & ST' & RP' & FR').
    exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'; reflexivity|].
    split; [split; [exact ART' | split; [exact MI' | exact ST']]|]. exact (conj RP' FR').
Qed.

End FinP.
