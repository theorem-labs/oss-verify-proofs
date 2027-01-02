(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The drain at Put's other return point over the P forms (drain_xfer_p / drain_rec_p / drain_ok_p with the
   P loop, item and batch lemmas). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmtK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_quar_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qrec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qput.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qrecycle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qdorec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qcbrec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cdealloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_led.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_start.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_geo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_istmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_art4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_itemp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_batch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_xfer.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_rhead.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freestmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_drain_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss
  AsanUbsan.W5B.A.RT_drain_fsbr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From LinuxProcessSemantics.Riscv Require DecodeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drainP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_istmtP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_mapsP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_loopP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_recP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_itempP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_batchP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_xferP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_finP.

Local Ltac dpz_np :=
  let ms := fresh "ms" in let X := fresh "X" in let E := fresh "E" in
  intros ms X; cbv beta delta [dpost rh_post] in X;
  repeat lazymatch type of X with
    | @ex _ _ => destruct X as [? X]
    | _ /\ _ => destruct X as [X _]
    end;
  subst ms; cbv [ms_pc rh_entry];
  split; intros E; apply (f_equal bv_unsigned) in E; vm_compute in E; discriminate E.

Theorem drain_xfer_pP : forall (Σ : rtsA) (PMc : Model -> Prop) (ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11
         t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp : Z) (w0 w1 w2 w3 w4 w5 s6 : word),
  vmkeep_stable PMc -> mat_stable PMc ->
  ARTc Σ m -> rt_wfx Σ -> rt_count Σ -> 0x100000 < RT_state.qbytes (ql Σ) ->
  qput_frame m (usp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x57aa0) w0 w1 w2 w3 w4 w5 s6 ->
  stk asegs m lo (usp + -2208) -> l_ACEIL (lay Σ) <= lo -> lo + 0x4000 <= usp + -2208 -> usp <= 2 ^ 47 ->
  mem_inv asegs m ->
  R_quar_defs.qbytes (qg Σ ++ ql Σ) <= 0x10000000 ->
  cps asegs (ASTA RTA Σ PMc (eq (xms0_p Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp)))
    (dfinalP Σ PMc gp s7 s8 s9 s10 s11 w0 w1 w2 w3 w4 w5 s6 fc lo usp m).
Proof.
  intros Σ PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp w0 w1 w2 w3 w4 w5 s6
    FDO MST HA HW HC HBY FR ST HLO HLO2 HSP MI HBYg.
  intros TT cf Hc0 Hk.
  pose proof (xms0_rebase Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp _ HA HW HBY (xfer_evt Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp
                w0 w1 w2 w3 w4 w5 s6 HA HW HC HBY FR ST HLO HLO2 HSP MI HBYg)) as W1.
  lazymatch type of W1 with ?NPT -> _ => assert (NP : NPT) by dpz_np; specialize (W1 NP); clear NP end.
  lazymatch type of W1 with evt asegs _ ?X => assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1') Hc0).
  intros c1 Hc1. apply Hk. exists (set_q Σ [] (qg Σ ++ ql Σ)).
  split; [|split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | exact (incl_refl _)]]]]].
  unfold ASTA. eapply AST_conseq; [exact Hc1| |].
  - intros ms P. exact P.
  - intros mo (HM & HP). split; [|exact HP]. cbn [ARTM RTA]. apply (artm_eq Σ); [reflexivity | reflexivity | reflexivity | exact HM].
Qed.

Theorem drain_rec_pP : fixed_commit_nodeK -> (forall p, dl_ok p -> item_sec_stmtP p) ->
  forall (Σ : rtsA) (PMc : Model -> Prop) (ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp : Z) (w0 w1 w2 w3 w4 w5 s6 : word),
  vmkeep_stable PMc -> mat_stable PMc ->
  ARTc Σ m -> rt_wfx Σ -> rt_count Σ -> 0x100000 < RT_state.qbytes (ql Σ) ->
  qput_frame m (usp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x57aa0) w0 w1 w2 w3 w4 w5 s6 ->
  stk asegs m lo (usp + -2208) -> l_ACEIL (lay Σ) <= lo -> lo + 0x4000 <= usp + -2208 -> usp <= 2 ^ 47 ->
  mem_inv asegs m ->
  0x10000000 < R_quar_defs.qbytes (qg Σ ++ ql Σ) ->
  cps asegs (ASTA RTA Σ PMc (eq (xms0_p Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp)))
    (dr_postP Σ PMc gp s7 s8 s9 s10 s11 w0 w1 w2 w3 w4 w5 s6 fc lo usp m).
Proof.
  intros FC ISEC Σ PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp w0 w1 w2 w3 w4 w5 s6
    FDO MST HA HW HC HBY FR ST HLO HLO2 HSP MI HBYr.
  pose proof (xr_geo Σ HW) as (HG & _).
  pose proof (rt_wfP_start Σ HW HC) as HWP1.
  eapply (cps_seq asegs).
  { eapply (dl_evt Σ PMc _ _ MST). intros ms <-.
    refine (xms0_rebase Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp _ HA HW HBY (rr_evt Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp w0 w1 w2 w3 w4 w5 s6
             HA HW HC HBY FR ST HLO HLO2 HSP MI HBYr) _). dpz_np. }
  eapply (cps_seq asegs); [exact (dd_switch Σ (set_q Σ [] (rec_r (qg Σ ++ ql Σ) QMIN)) PMc _ eq_refl eq_refl eq_refl eq_refl)|].
  apply cps_pointwise.
  intros ms (t0' & t1' & t2' & s0' & s1' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & t3' & t4' & t5' & t6' & m3 & -> & A3 & QR3 & QF3 & PF3
             & ST3 & MI3 & WM3 & RP3 & FK3).
  pose (p := mkDLP Σ m3 usp lo PMc gp s10 s11 F fc s0' s1' s2' s3' s4' s5 (Z_to_bv 64 0x100000) s7 s8 s9).
  assert (HOK : dl_ok p) by (split; [exact FDO|]; split; [exact MST|]; split; [exact HLO|]; split; [exact HLO2|]; split; [exact HSP | exact HG]).
  assert (Einit : ca_init Σ = true).
  { destruct (ca_init Σ) eqn:E; [reflexivity|]. exfalso.
    pose proof HW as (_ & HR & _ & _ & (_ & _ & Q4 & _) & _). pose proof (proj2 (proj2 (proj2 (proj2 (proj2 HR)))) E 24) as E24.
    destruct (qg Σ ++ ql Σ) as [|b0 bs] eqn:EG.
    - cbn in HBYr. lia.
    - assert (Hb0 : In b0 (ql Σ ++ qg Σ)) by (apply (Permutation_in _ (Permutation_app_comm (qg Σ) (ql Σ))); rewrite EG; left; reflexivity).
      destruct (proj1 (Forall_forall _ _) Q4 b0 Hb0) as (ib & Hib & _). rewrite E24 in Hib. destruct ib; discriminate. }
  assert (HS1 : dl_sigP p (set_q Σ [] (rec_r (qg Σ ++ ql Σ) QMIN))) by (split; [repeat split; [exact Einit] | exact (incl_refl _)]).
  pose proof (item_okP FC ISEC p HOK) as ITEMP. pose proof (batch_okP p FC HOK) as BATCHP.
  eapply (cps_seq asegs).
  { eapply (cps_conseq asegs); [exact (dl_from_EP p HOK ITEMP BATCHP _ (rec_x (qg Σ ++ ql Σ) QMIN) HWP1 HS1) | | intros cf Hcf; exact Hcf].
    intros cf Hcf. unfold ASTA in *. eapply AST_conseq; [exact Hcf | | intros mo X; exact X].
    intros ms E. rewrite <- E. exists t0', t1', t2', a4', a5', a6', a7', t3', t4', t5', t6', m3. split; [reflexivity|].
    split; [exact A3|]. split; [exact QR3|]. split; [exact ST3|]. split; [exact MI3|].
    split; [exists []; split; [exact (wmono_out_nil m3 m3 (wmono_refl asegs m3))
                              | split; [constructor | exact (RT_drain_fsb.dl_fsbk_init p)]]|].
    intros a _. reflexivity. }
  apply dl_cps_ex. intros Σ' (HWP' & HS').
  exact (rec_from_RP p HOK Σ' m s2 s3 s4 w0 w1 w2 w3 w4 w5 s6 QF3 PF3 RP3 WM3 FK3 HWP' HS').
Qed.

Theorem drain_ok_pP : fixed_commit_nodeK -> (forall p, dl_ok p -> item_sec_stmtP p) ->
  forall (Σ : rtsA) (PMc : Model -> Prop) (ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp : Z) (w0 w1 w2 w3 w4 w5 s6 : word),
  vmkeep_stable PMc -> mat_stable PMc ->
  ARTc Σ m -> rt_wfx Σ -> rt_count Σ -> 0x100000 < RT_state.qbytes (ql Σ) ->
  qput_frame m (usp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x57aa0) w0 w1 w2 w3 w4 w5 s6 ->
  stk asegs m lo (usp + -2208) -> l_ACEIL (lay Σ) <= lo -> lo + 0x4000 <= usp + -2208 -> usp <= 2 ^ 47 ->
  mem_inv asegs m ->
  cps asegs (ASTA RTA Σ PMc (eq (xms0_p Σ ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m usp)))
    (dr_postP Σ PMc gp s7 s8 s9 s10 s11 w0 w1 w2 w3 w4 w5 s6 fc lo usp m).
Proof.
  intros FC ISEC Σ PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp w0 w1 w2 w3 w4 w5 s6
    FDO MST HA HW HC HBY FR ST HLO HLO2 HSP MI.
  destruct (Z_le_gt_dec (R_quar_defs.qbytes (qg Σ ++ ql Σ)) 0x10000000) as [Hx|Hr].
  - eapply (cps_conseq asegs);
      [exact (drain_xfer_pP Σ PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp
                w0 w1 w2 w3 w4 w5 s6 FDO MST HA HW HC HBY FR ST HLO HLO2 HSP MI Hx) | intros cf X; exact X |].
    intros cf (Σ' & Hcf & E1 & E2 & E3 & E4 & E5). exists Σ'. split; [|exact (conj E1 (conj E2 (conj E3 (conj E4 E5))))].
    unfold ASTA in *. eapply AST_conseq; [exact Hcf | | intros mo X; exact X].
    intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & m' & -> & X1 & X2 & WMx & X4 & X5 & FKx).
    exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', m'.
    split; [reflexivity | exact (conj X1 (conj X2 (conj X4 (conj X5
                                   (fsb_run_of_keep _ m m' WMx (eq_rect _ (fun L => fsb_keep L m m') FKx _ E3))))))].
  - exact (drain_rec_pP FC ISEC Σ PMc ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo usp
             w0 w1 w2 w3 w4 w5 s6 FDO MST HA HW HC HBY FR ST HLO HLO2 HSP MI ltac:(lia)).
Qed.
