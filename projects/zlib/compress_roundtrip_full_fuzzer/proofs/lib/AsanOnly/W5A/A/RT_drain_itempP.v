(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* item_prim_okP: a primary quarantine item over dl_sigP (the recycled state keeps sec and the layout, so its
   runtime maps are the item's start state's). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_sys_stmtK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_quar_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_qrec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_qrecycle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_qdorec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_qcbrec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cdealloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freeE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_sys_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_led.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_art3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_geo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_qcbp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_cdk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_cdeal.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_istmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_drain_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fsbmiss
  AsanOnly.W5A.A.RT_fsbgeo AsanOnly.W5A.A.RT_drain_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_itemp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_istmtP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_mapsP.

Section ItemPP.
Variable p : dlp.
Hypothesis FC : fixed_commit_nodeK.
Hypothesis HOK : dl_ok p.
#[local] Notation Σ0 := (dl_Σ0 p).
#[local] Notation usp := (dl_usp p).
#[local] Notation lo := (dl_lo p).
#[local] Notation PMc := (dl_PMc p).
#[local] Notation C := (dl_usp p - 2288).

Theorem item_prim_okP : item_prim_stmtP p.
Proof using FC HOK.

  intros j Σk b ib ents i rest c ic n Hi HWP HS Hib Eb Hc Hic Hent.
  pose proof HOK as (FDO & MST & HLO & HLO2 & HSP & HG0).
  pose proof (proj1 HS) as (El & Elv & Efr & Ecr & Eql & Einit).
  pose proof (geo_of_wfP _ _ HWP) as HG.
  pose proof HWP as (HL & HR & Hlive & HSW & HQW & HFW & HB & Hdep & _).
  pose proof (hqb_of_wfP _ _ HWP) as HQB.
  pose proof (dl_nums p HLO HLO2 HSP HG0) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
  assert (HLk : l_ACEIL (lay Σk) <= lo) by (rewrite El; exact N9).
  pose proof (proj1 (proj2 (proj2 HR)) c Hc) as (Hcnt & _ & Hcl0).
  assert (Hcl : Forall (fun x => 0 <= x < Z.of_nat (length (r_st (pr Σk c)))) (ca Σk c)) by (eapply Forall_impl; [|exact Hcl0]; intros x (X & _); exact X).
  pose proof (proj1 HR c Hc) as HRW.

  pose proof (recp_eager_joint Σk c ic (CkQuar n) HR HSW HB Hc Hic ltac:(discriminate) Einit) as (HAw & HEg).

  assert (Esk : skipn i ents = (p_abeg (l_SB (lay Σk)) c ic + rz_size n - 16, n) :: skipn (S i) ents)
    by (rewrite (skipn_nth_cons ents i (0, 0) Hi), Hent; reflexivity).
  rewrite Esk in HWP.
  pose proof (rt_wfP_recp Σk b _ n (skipn (S i) ents) rest c ic HWP Hc Hic eq_refl Einit) as HWP'.
  apply cps_pointwise. intros ms (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & -> & DM & QB).
  pose proof DM as (HA & MI & ST & WM0 & RP & FR & QR).
  pose proof FR as (FR1 & FR2 & FR3). pose proof FR2 as CBP0.
  apply (proj1 (rwc_app asegs m _ [C8 (Z_to_bv 64 (l_T (lay Σ0) + 208))] [C8 (Z_to_bv 64 (usp - 2128))])) in CBP0.
  destruct CBP0 as (CBP & _). rewrite <- El in CBP.
  rewrite Hent. cbn [fst].

  eapply (cps_seq asegs).
  { eapply (dl_evt Σk PMc _ _ MST). intros ms0 <-.
    exact (qcbp_evt Σk m C lo c ic n (dl_gp p) t0 t1 t2 (Z_to_bv 64 C) (Z_to_bv 64 INST) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 802648)
             (Z_to_bv 64 803272) (Z_to_bv 64 b) (Z_to_bv 64 (2 ^ 37)) (Z_to_bv 64 (Z.of_nat (length ents)))
             (Z_to_bv 64 (b + 152 + 8 * Z.of_nat i)) (Z_to_bv 64 (Z.of_nat (length ents) + 16)) (Z_to_bv 64 (16 + Z.of_nat i))
             (dl_s10 p) (dl_s11 p) t3 t4 t5 t6 (dl_F p) (dl_fc p) HG HA Hc Hic CBP ST HLk ltac:(lia) ltac:(lia) MI Hlive Hdep HQB). }
  apply cps_pointwise. intros ms1 (t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & HA1 & MU1 & WM1 & MI1 & ST1 & RP1).
  assert (Esp : bv_unsigned (Z_to_bv 64 (C - 112)) = C - 112) by (apply unsigned_lit; lia).
  eapply (cps_conseq asegs).
  - exact (cd_lift Σk PMc m1 c ic (CkQuar n) lo (Z_to_bv 64 0x37e6c) (Z_to_bv 64 (C - 112)) (dl_gp p) t0' t1' t2' (Z_to_bv 64 C)
             (Z_to_bv 64 INST) a4' a5' a6' a7' (Z_to_bv 64 802648) (Z_to_bv 64 803272) (Z_to_bv 64 b) (Z_to_bv 64 (2 ^ 37))
             (Z_to_bv 64 (Z.of_nat (length ents))) (Z_to_bv 64 (b + 152 + 8 * Z.of_nat i)) (Z_to_bv 64 (Z.of_nat (length ents) + 16))
             (Z_to_bv 64 (16 + Z.of_nat i)) (dl_s10 p) (dl_s11 p) t3' t4' t5' t6' (dl_F p) (dl_fc p)
             FDO MST FC HG HA1 Hc Hic Einit HRW Hcl Hcnt ltac:(rewrite Esp; exact ST1) HLk ltac:(rewrite Esp; lia) ltac:(rewrite Esp; lia)
             MI1 Hlive Hdep HQB HL HAw HEg).
  - intros cf Hcf. unfold ASTA in *. eapply AST_conseq; [exact Hcf | intros ms E; rewrite <- E; reflexivity | intros mo X; exact X].
  - intros cf Hcf. exists (recp Σk c ic). split.
    + unfold ASTA in *. eapply AST_conseq; [exact Hcf | | intros mo X; exact X].
      intros ms2 (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & HA2 & MU2 & WM2 & MI2 & ST2 & RP2).
      rewrite Esp in MU2, ST2, RP2.
      rewrite (ret_pc_even 0x37e6c); [| lia | reflexivity].
      exists (Z_to_bv 64 0x37e6c), t0'', t1'', t2'', a0'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m2. split; [reflexivity|].
      assert (RPa : rt_pres (live Σ0) (frames Σ0) (C - 112) m m2).
      { rewrite <- Elv, <- Efr. exact (rt_pres_trans _ _ _ m m1 m2 RP1 RP2). }
      pose proof (pres_munch _ _ _ m m2 RPa) as MUa.
      assert (WMa : wmono asegs m m2) by exact (wmono_trans _ _ _ _ WM1 WM2).
      assert (MUb : munch (W_QCB (p_abeg (l_SB (lay Σk)) c ic) (p_abeg (l_SB (lay Σk)) c ic + rz_size n - 16) n (l_T (lay Σk)) C
                           ++ W_CD (l_T (lay Σk)) (l_SB (lay Σk)) c (C - 112)) m m2).
      { apply (munch_trans _ m m1 m2); eapply munch_weaken; [| exact MU1 | | exact MU2]; intros x Hx; apply outside_app_inv in Hx; destruct Hx as [Hx1 Hx2]; first [exact Hx1 | exact Hx2]. }
      assert (HBAV : forall j', nth_error (r_st (pr Σk 24)) j' = Some CkBatch -> disjoint_from (W_QCB (p_abeg (l_SB (lay Σk)) c ic)
                        (p_abeg (l_SB (lay Σk)) c ic + rz_size n - 16) n (l_T (lay Σk)) C ++ W_CD (l_T (lay Σk)) (l_SB (lay Σk)) c (C - 112))
                        (p_abeg (l_SB (lay Σk)) 24 j') 8192)
        by exact (ip_batch_av Σk c ic n C lo HG Hc Hic HLk ltac:(lia) ltac:(lia)).
      split.
      * split; [exact HA2|]. split; [exact MI2|]. split; [exact ST2|].

        split; [destruct WM0 as (G & WG & HGg & HGf); exists G; split; [exact (wmono_out_wmono G _ m m2 WG WMa) | split; [exact HGg | exact (RT_drain_fsb.dl_fsbk_lay p G m m2 _ HGf MUb ltac:(rewrite <- El; exact (ip_fsb Σk c ic n C lo HG Hc Hic HLk ltac:(lia) ltac:(lia) (C - 112) 0 ltac:(lia) ltac:(lia))))]]|].
        split; [exact (rt_pres_trans _ _ _ _ m m2 RP (rt_pres_mono _ _ (C - 112) (C + 32) m m2 RPa ltac:(lia)))|].
        split.
        -- split; [|split].
           ++ apply (rw_cells_transport asegs _ m m2 _ _ FR1 MUa WMa). cbn [disjoint_from cells_size csize Nat.add Z.of_nat]. unfold USTACK_TOP. lia.
           ++ apply (rw_cells_transport asegs _ m m2 _ _ FR2 MUa WMa). cbn [disjoint_from cells_size csize Nat.add Z.of_nat]. unfold USTACK_TOP. lia.
           ++ apply (rw_cells_transport asegs _ m m2 _ _ FR3 MUa WMa). cbn [disjoint_from cells_size csize Nat.add Z.of_nat]. unfold USTACK_TOP. lia.
        -- apply (qcache_rep_frame _ m m2 C rest QR MUb WMa).
           ++ exact (ip_stack_av Σk c ic n C lo HG Hc Hic HLk ltac:(lia) ltac:(lia) C 32 ltac:(lia) ltac:(lia)).
           ++ apply Forall_forall. intros (b', ents') Hin.
              destruct (dl_batch_of_in Σk _ b' ents' HWP (or_intror Hin)) as (j' & Hj' & Eb'). cbn [fst]. rewrite Eb'. exact (HBAV j' Hj').
      * apply (qbatch_frame _ m m2 b (qfirst rest) ents QB MUb WMa). rewrite Eb. exact (HBAV ib Hib).
    + split; [exact HWP'|]. split.
      * pose proof (recp_fields Σk c ic) as (X1 & X2 & X3 & _ & _ & X6 & _ & _ & _ & _ & _ & X12 & X13 & X14).
        split; [|exact (rtm_incl_same Σk _ _ X3 X1 (proj2 HS))]. split; [rewrite X1; exact El|]. split; [rewrite X13; exact Elv|]. split; [rewrite X14; exact Efr|].
        split; [rewrite X12; exact Ecr|]. split; [rewrite X6; exact Eql | rewrite X2; exact Einit].
      * rewrite recp_st. destruct (Z.eqb_spec 24 c) as [E24|N24]; cbn [andb]; [|exact Hib].
        destruct (Nat.eqb_spec ic ib) as [<-|X]; [| exact Hib]. rewrite <- E24 in Hic. rewrite Hic in Hib. discriminate.
Qed.

End ItemPP.
