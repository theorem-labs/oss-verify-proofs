(* item_prim_okP: a primary quarantine item over dl_sigP (the recycled state keeps sec and the layout, so its
   runtime maps are the item's start state's). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_glue_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_thread.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_poison.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_quar_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qrec_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qrecycle.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qdorec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qcbrec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cdealloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_trans.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freelift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_geo0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_led.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_art3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_geo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_qcbp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_cdk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_cdeal.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_ldefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_istmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_loop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_fsb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbmiss OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbgeo OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_fsb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_itemp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_istmtP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_mapsP.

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
  pose proof HS as ((El & Elv & Efr & Ecr & Eql & Einit) & HSI).
  pose proof (geo_of_wfP _ _ HWP) as HG.
  pose proof HWP as (HL & HR & Hlive & HSW & HQW & HFW & HB & Hdep & _).
  pose proof (hqb_of_wfP _ _ HWP) as HQB.
  pose proof (dl_nums p HLO HLO2 HSP HG0) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
  assert (HLk : l_ACEIL (lay Σk) <= lo) by (rewrite El; exact N9).
  pose proof (proj1 (proj2 (proj2 HR)) c Hc) as (Hcnt & _ & Hcl0).
  assert (Hcl : Forall (fun x => 0 <= x < Z.of_nat (length (r_st (pr Σk c)))) (ca Σk c)) by (eapply Forall_impl; [|exact Hcl0]; intros x (X & _); exact X).
  pose proof (proj1 HR c Hc) as HRW.
  assert (HAw : A_bytes (aw Σk) <= CREDIT0) by (pose proof (eager_max0 Σk HR HSW HB) as (E1 & _ & E3); pose proof (A_bytes_wf_nonneg _ (proj1 (proj2 HB))) as E4; assert (E5 : CREDIT0 = MEMK * EAGER_MAX) by reflexivity; assert (E6 : 0 <= MCOST_PRIM * Z.of_nat (length (live Σk))) by (apply Z.mul_nonneg_nonneg; [apply Z.leb_le; reflexivity | lia]); clear - E1 E3 E4 E5 E6; rewrite E5; unfold MEMK; lia).
  assert (HEg : A_bytes (aw Σk) + rt_eager (recp Σk c ic) <= EAGER_MAX)
    by (pose proof (budget_wf_recp Σk c ic (CkQuar n) HB HR HSW Hc Hic ltac:(discriminate) Einit) as (Q0 & Q1 & Q2 & Q3); pose proof (rt_eager_le_pot _ Q3) as Q4; pose proof (A_bytes_wf_nonneg _ Q1) as Q5; unfold pot_ok in Q2; assert (Q6 : CREDIT0 = MEMK * EAGER_MAX) by reflexivity; assert (Q7 : 0 <= MCOST_PRIM * Z.of_nat (length (live (recp Σk c ic)))) by (apply Z.mul_nonneg_nonneg; [apply Z.leb_le; reflexivity | lia]); assert (Q8 : aw (recp Σk c ic) = aw Σk) by reflexivity; rewrite Q8 in Q2; clear - Q0 Q2 Q4 Q6 Q7; rewrite Q6 in Q2; unfold MEMK in *; lia).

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
    exact (qcbp_evt Σk m C lo c ic n (dl_gp p) t0 t1 t2 (Z_to_bv 64 C) (Z_to_bv 64 INST) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 _)
             (Z_to_bv 64 _) (Z_to_bv 64 b) (Z_to_bv 64 (2 ^ 37)) (Z_to_bv 64 (Z.of_nat (length ents)))
             (Z_to_bv 64 (b + 152 + 8 * Z.of_nat i)) (Z_to_bv 64 (Z.of_nat (length ents) + 16)) (Z_to_bv 64 (16 + Z.of_nat i))
             (dl_s10 p) (dl_s11 p) t3 t4 t5 t6 (dl_F p) (dl_fc p) HG HA Hc Hic CBP ST HLk ltac:(lia) ltac:(lia) MI Hlive Hdep HQB). }
  apply cps_pointwise. intros ms1 (t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & HA1 & MU1 & WM1 & MI1 & ST1 & RP1).
  assert (Esp : bv_unsigned (Z_to_bv 64 (C - 112)) = C - 112) by (apply unsigned_lit; lia).
  eapply (cps_conseq asegs).
  - eapply (cd_lift Σk PMc m1 c ic (CkQuar n) lo (Z_to_bv 64 _) (Z_to_bv 64 (C - 112)) (dl_gp p) t0' t1' t2' (Z_to_bv 64 C)
             (Z_to_bv 64 INST) a4' a5' a6' a7' (Z_to_bv 64 _) (Z_to_bv 64 _) (Z_to_bv 64 b) (Z_to_bv 64 (2 ^ 37))
             (Z_to_bv 64 (Z.of_nat (length ents))) (Z_to_bv 64 (b + 152 + 8 * Z.of_nat i)) (Z_to_bv 64 (Z.of_nat (length ents) + 16))
             (Z_to_bv 64 (16 + Z.of_nat i)) (dl_s10 p) (dl_s11 p) t3' t4' t5' t6' (dl_F p) (dl_fc p)
             FDO MST FC HG HA1 Hc Hic Einit HRW Hcl Hcnt ltac:(rewrite Esp; exact ST1) HLk ltac:(rewrite Esp; lia) ltac:(rewrite Esp; lia)
             MI1 Hlive Hdep HQB HL HAw HEg).
  - intros cf Hcf. unfold ASTA in *. eapply AST_conseq; [exact Hcf | intros ms E; rewrite <- E; reflexivity | intros mo X; exact X].
  - intros cf Hcf. exists (recp Σk c ic). split.
    + unfold ASTA in *. eapply AST_conseq; [exact Hcf | | intros mo X; exact X].
      intros ms2 (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & HA2 & MU2 & WM2 & MI2 & ST2 & RP2).
      rewrite Esp in MU2, ST2, RP2.
      lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?z)] => rewrite (ret_pc_even z); [| lia | reflexivity] end.
      eexists; exists t0'', t1'', t2'', a0'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m2. split; [reflexivity|].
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
        split; [destruct WM0 as (G & WG & HGo); exists G; split; [exact (wmono_out_wmono G _ m m2 WG WMa) | (destruct HGo as (HGo1 & HGo2); split; [exact HGo1 | exact (dl_fsbk_sig p Σk G m m2 _ (proj1 HS) HGo2 MUb (ip_fsb Σk c ic n C lo HG Hc Hic HLk ltac:(lia) ltac:(lia) C 0 ltac:(lia) ltac:(lia)))])]|].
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
      * split; [|exact (rtm_incl_same Σk (recp Σk c ic) _ (proj1 (proj2 (proj2 (recp_fields Σk c ic)))) (proj1 (recp_fields Σk c ic)) HSI)].
        pose proof (recp_fields Σk c ic) as (X1 & X2 & _ & _ & _ & X6 & _ & _ & _ & _ & _ & X12 & X13 & X14).
        split; [rewrite X1; exact El|]. split; [rewrite X13; exact Elv|]. split; [rewrite X14; exact Efr|].
        split; [rewrite X12; exact Ecr|]. split; [rewrite X6; exact Eql | rewrite X2; exact Einit].
      * rewrite recp_st. destruct (Z.eqb_spec 24 c) as [E24|N24]; cbn [andb]; [|exact Hib].
        destruct (Nat.eqb_spec ic ib) as [<-|X]; [| exact Hib]. rewrite <- E24 in Hic. rewrite Hic in Hib. discriminate.
Qed.

End ItemPP.
