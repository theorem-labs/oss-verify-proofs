(* The pass-through free of a large secondary chunk over drain_stmt_pP and free_postLP: the release unmaps the
   chunk (rtm_incl_pass), and the drain after it keeps the maps. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeZ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_deallocate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_asan_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_unwind.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_malpre.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSL1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSL2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSL3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sites.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeFin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeKdef.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbmiss.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbgeo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbrun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_free_fsb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_free_fsb2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_geo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_led.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_art.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_gen.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qcbrec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qpass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freePass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestmtP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeKdefP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_mapsP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsecP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeFinP.

Lemma rtm_incl_pass : forall (Σ : rtsA) (k : nat) (s : secst) (D' : depot), nth_error (sec Σ) k = Some s ->
  incl (rt_maps (recs (free_s Σ k s D') k)) (rt_maps Σ).
Proof.
  intros Σ k s D' Hk. rewrite <- (rt_maps_fs Σ k s D' Hk).
  apply (rtm_incl_recs_len (free_s Σ k s D') k); [|apply incl_refl].
  unfold free_s. cbn [sec]. rewrite upd_length. apply nth_error_Some. rewrite Hk. discriminate.
Qed.

Lemma pass_fin_postP : forall (Σ Σ' : rtsA) PMc (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (p lo : Z)
    (m : mem) c,
  live Σ' = live_remove p (live Σ) -> frames Σ' = frames Σ -> lay Σ' = lay Σ -> credit Σ' = credit Σ -> incl (rt_maps Σ') (rt_maps Σ) ->
  AST SEGTOP_A (rtA_allow Σ') (pass_fin Σ Σ' ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m)
    (fun mo => ARTM_A Σ' mo /\ PMc mo) c ->
  free_postLP Σ PMc ra sp gp (Z_to_bv 64 0x5fd150) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c.
Proof.
  intros Σ Σ' PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c EL EF ELY EC HMP Hc1.
  apply AST_exI in Hc1 as [v Hc1].
  exists Σ', v. split; [|split; [exact EL | split; [exact EF | split; [unfold rt_sp0, RTA, rtA_sp0; cbn; rewrite ELY; reflexivity
                                  | split; [cbn; rewrite ELY; reflexivity | split; [exact EC | split; [exact ELY | exact HMP]]]]]]].
  unfold ASTA. eapply AST_conseq; [exact Hc1| |intros mo H; exact H].
  intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & m' & -> & ART' & MI' & ST' & RP' & FR').
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'; reflexivity|].
  split; [split; [exact ART' | split; [exact MI' | exact ST']]|]. exact (conj RP' FR').
Qed.

Definition drain_stmt_pP : Prop :=
  forall (Σ : rtsA) (PMc : Model -> Prop) (ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp : Z) (w0 w1 w2 w3 w4 w5 s6 : word),
  vmkeep_stable PMc -> mat_stable PMc ->
  ARTc Σ m -> rt_wfx Σ -> rt_count Σ -> 0x100000 < qbytes (ql Σ) ->
  qput_frame m (usp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x57aa0) w0 w1 w2 w3 w4 w5 s6 ->
  stk asegs m lo (usp + -2208) -> l_ACEIL (lay Σ) <= lo -> lo + 0x4000 <= usp + -2208 -> usp <= 2 ^ 47 ->
  mem_inv asegs m ->
  cps asegs
    (ASTA RTA Σ PMc (eq (MS (mkR ra0 (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 QUAR)
                                 (Z_to_bv 64 (l_T (lay Σ) + 80)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 0x100000)
                                 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x3a294) fc None m (seg_rom asegs))))
    (fun cf => exists Σ' : rtsA,
       ASTA RTA Σ' PMc (fun ms => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word)
                                         (m' : mem),
           ms = MS (mkR (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp (Z_to_bv 64 tpA) t0' t1' t2' w0 w1 a0' a1' a2' a3' a4' a5'
                        a6' a7' w2 w3 w4 w5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (Z_to_bv 64 0x57aa0) fc None m' (seg_rom asegs)
           /\ ART_A Σ' m' /\ mem_inv asegs m' /\ stk asegs m' lo (usp + -2128)
           /\ rt_pres (live Σ) (frames Σ) (usp + -2128) m m' /\ fsb_run (lay Σ) m m') cf
       /\ live Σ' = live Σ /\ frames Σ' = frames Σ /\ lay Σ' = lay Σ /\ credit Σ' = credit Σ
       /\ incl (rt_maps Σ') (rt_maps Σ)).

Theorem free_passP : munmap_nodeK -> madvise_nodeK -> drain_stmt_pP -> free_pass_stmtP.
Proof.
  intros MN AN DRAINP Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo k s
    FDO MST -> -> ART0 MI0 CALL UWOK Hk Hq HnP.
  intros TT cf Hc0 Hk'.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA). cbn [rt_sp0 RTA] in LOW. unfold rtA_sp0 in LOW.
  assert (HLO : l_ACEIL (lay Σ) <= lo) by (clear - LOW; unfold l_ACEIL, STACK_WIN in *; lia).
  assert (HLO2 : lo + 0x10000 <= bv_unsigned sp) by (clear - LOR; unfold RT_STACK in *; lia).
  assert (Husp : bv_unsigned sp + 16 <= USTACK_TOP) by exact SPT.
  pose proof (ART_wf Σ m ART0) as HW0. pose proof (geo_of_wf Σ HW0) as HG0.
  pose proof (ss_geo Σ m k s ART0 Hk) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34).
  assert (RSP1 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -2128)) = bv_unsigned sp + -2128)
    by (apply unsigned_lit; clear - HLO2 Husp HLO K32; unfold USTACK_TOP, SHB in *; lia).

  assert (W1 : forall ms, eq (entry_st ra sp gp (Z_to_bv 64 0x5fd150) t0 t1 t2 s0 s1 (Z_to_bv 64 (s_ubeg s)) a1 a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m) ms ->
                       evt asegs (pass_fpost Σ k s ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m) ms)
    by (intros ms <-; exact (pass_front Σ k s ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                               m lo ART0 MI0 CALL UWOK Hk Hq HnP)).
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1) Hc0).
  intros c1 Hc1.
  apply AST_exI in Hc1 as [tr Hc1]. apply AST_exI in Hc1 as [y0 Hc1]. apply AST_exI in Hc1 as [y1 Hc1]. apply AST_exI in Hc1 as [y2 Hc1].
  apply AST_exI in Hc1 as [y3 Hc1]. apply AST_exI in Hc1 as [y4 Hc1]. apply AST_exI in Hc1 as [y5 Hc1]. apply AST_exI in Hc1 as [y6 Hc1].
  apply AST_exI in Hc1 as [y7 Hc1]. apply AST_exI in Hc1 as [y8 Hc1]. apply AST_exI in Hc1 as [y9 Hc1]. apply AST_exI in Hc1 as [y10 Hc1].
  apply AST_exI in Hc1 as [y11 Hc1]. apply AST_exI in Hc1 as [m4 Hc1].
  pose proof Hc1 as (_ & (_ & ARTk4 & SC4 & Htr & MI4 & WM4 & ST4 & RP4 & ICF4 & FR4 & FK4) & _ & _).
  destruct (fe_dep Σ m tr ART0 Htr) as (Dok & Dinv).
  set (D' := fst (depot_put (dep Σ) tr)) in *.
  pose proof (free_s_wf Σ m k s D' ART0 Hk Hq Dok Dinv (depot_put_n (dep Σ) tr)) as HW1.
  pose proof (rp_nth Σ k s D' Hk) as Hk1.
  pose proof (geo_of_wf0 (free_s Σ k s D') HW1) as HG1.
  pose proof HW1 as (_ & _ & HV1 & _ & (_ & _ & HQB1 & _) & _ & HB1 & HD1 & _).
  assert (Hc1' : ASTA RTA (free_s Σ k s D') PMc
                   (eq (dg_ms (mkSec (s_mb s) (s_n s) true) m4 (bv_unsigned sp + -2208) (bv_unsigned sp + -2208)
                          (Z_to_bv 64 0x3a294) gp (Z_to_bv 64 QUAR) (Z_to_bv 64 (l_T (lay Σ) + 80)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
                          (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11
                          F fc y0 y1 y2 y3 y4 (Z_to_bv 64 (s_mb s + 6128)) y5 y6 y7 y8 y9 y10 y11)) c1).
  { eapply AST_conseq; [exact Hc1 | intros ms (E & _); symmetry; exact E |].
    intros mo (HM & HP'). split; [|exact HP']. apply (artm_maps Σ); [reflexivity | apply (rt_maps_fs Σ k s _ Hk) | apply (rt_eager_fs Σ k s _ Hk) | exact HM]. }

  apply (cps_realizes asegs _ _ _ c1
           (dg_releaseK (free_s Σ k s D') k (mkSec (s_mb s) (s_n s) true) m4 lo (bv_unsigned sp + -2208) (bv_unsigned sp + -2208)
              (Z_to_bv 64 0x3a294) gp (Z_to_bv 64 QUAR) (Z_to_bv 64 (l_T (lay Σ) + 80)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
              (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11
              F fc y0 y1 y2 y3 y4 (Z_to_bv 64 (s_mb s + 6128)) y5 y6 y7 y8 y9 y10 y11
              HG1 HV1 HD1 HQB1 Hk1 eq_refl ARTk4 SC4 MI4 ST4 HLO
              ltac:(clear - HLO K32; unfold SHB in *; lia) ltac:(clear - HLO2; lia) ltac:(clear - Husp; unfold USTACK_TOP in *; lia)
              MN AN PMc FDO MST HB1) Hc1').
  intros c2 Hc2.
  apply AST_exI in Hc2 as [z0 Hc2]. apply AST_exI in Hc2 as [z1 Hc2]. apply AST_exI in Hc2 as [z2 Hc2]. apply AST_exI in Hc2 as [z3 Hc2].
  apply AST_exI in Hc2 as [z4 Hc2]. apply AST_exI in Hc2 as [z5 Hc2]. apply AST_exI in Hc2 as [z6 Hc2]. apply AST_exI in Hc2 as [z7 Hc2].
  apply AST_exI in Hc2 as [z8 Hc2]. apply AST_exI in Hc2 as [z9 Hc2]. apply AST_exI in Hc2 as [z10 Hc2]. apply AST_exI in Hc2 as [z11 Hc2].
  apply AST_exI in Hc2 as [z12 Hc2]. apply AST_exI in Hc2 as [z13 Hc2]. apply AST_exI in Hc2 as [z14 Hc2]. apply AST_exI in Hc2 as [m5 Hc2].
  pose proof Hc2 as (_ & (_ & ART5 & MI5 & ST5 & KF5) & _ & _).
  pose proof (rt_wf_recs_pass Σ m k s D' ART0 Hk Hq Dok Dinv (depot_put_n (dep Σ) tr)) as HW2.
  pose proof (recs_fields (free_s Σ k s D') k) as (El & _ & _ & _ & _ & _ & _ & Eql & _ & _ & Ec & Elv & Efr).
  set (Σ2 := recs (free_s Σ k s D') k) in *.
  pose proof (geo_of_wf Σ2 HW2) as HG2.

  pose proof (fp_keepF_stack (free_s Σ k s D') k (mkSec (s_mb s) (s_n s) true) m4 m5 (bv_unsigned sp + -2208) KF5) as AG5.
  assert (ICF5 : icpt_frame m5 (bv_unsigned sp) ra s0 s1 s2 s3 s4 s5)
    by (apply (fp_icpt_agree m4 m5 _ _ _ _ _ _ _ _ ICF4); intros a Ha; apply AG5; clear - Ha Husp; unfold USTACK_TOP in *; lia).
  assert (FR5 : qput_frame m5 (bv_unsigned sp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128))
                  (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (s_mb s + 6128 + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
                  (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6)
    by (apply (fp_qframe_agree m4 m5 _ _ _ _ _ _ _ _ _ _ _ FR4); intros a Ha; apply AG5; clear - Ha Husp; unfold USTACK_TOP in *; lia).
  assert (RP5 : rt_pres (live Σ2) (frames Σ) (bv_unsigned sp) m m5).
  { intros a Ha. destruct KF5 as (W5 & MU5 & _ & _ & CLI5 & _).
    rewrite (MU5 a); [exact (RP4 a Ha)|]. apply CLI5. apply (fp_aclient_sp _ _ (bv_unsigned sp)); [clear; lia|]. exact Ha. }
  assert (FS5 : fsb_run (lay Σ) m m5).
  { apply (fsb_run_l _ m m4 m5 WM4 FK4).
    destruct KF5 as (W5 & MU5 & WB5 & _ & _ & FW5).
    pose proof HG0 as (LO0 & _ & SW0 & _). destruct SW0 as (_ & _ & _ & SF0 & _).
    pose proof (proj1 (Forall_forall _ _) SF0 s (nth_error_In _ _ Hk)) as (_ & GB0 & _ & AF0 & _).
    exists [(s_mb s, s_mb s + smsz (s_n s))]. split.
    - intros x Hx Ho. apply (WB5 x); [|exact Hx]. cbn [outside] in Ho. destruct Ho as (Ho & _).
      destruct (Z_lt_le_dec (bv_unsigned x) (s_mb s)) as [X|X]; [left; exact X | right].
      apply Z.nlt_ge. intros HH. apply Ho. split; [exact X | exact HH].
    - split; [apply fsb_miss_of_pair; apply (fsb_grant_k' (lay Σ) LO0 (s_mb s) (smsz (s_n s)));
              [exact GB0 | unfold apart, kFakeStackSize in *; lia | lia | lia | exact (fsb_miss_pair_nil _)]|].
      exact (fsb_keep_of_pair _ W5 m4 m5 MU5 FW5). }
  replace (ret_pc (Z_to_bv 64 0x3a294)) with (Z_to_bv 64 0x3a294) in Hc2 by (symmetry; exact fp_ret_39ed0).
  destruct (Z_le_gt_dec (RT_state.qbytes (ql Σ2)) 0x100000) as [HBY|HBY].
  -
    pose proof ART5 as (_ & _ & _ & _ & _ & (QL5 & _) & _).
    destruct QL5 as (QL5 & _).
    pose proof (qwf_ql_x Σ2 (fp_wfx Σ2 HW2)) as QW2.
    pose proof (R_quar_defs.qbytes_nonneg _ _ QW2) as HB0.
    assert (EQB : R_quar_defs.qbytes (ql Σ2) = RT_state.qbytes (ql Σ2))
      by (first [exact (RT_freeD.qbytes_eq (ql Σ2)) | exact (eq_sym (RT_drain_start.qbytes_eq (ql Σ2)))]).
    pose proof HW2 as (_ & _ & HV2 & _ & (_ & _ & QB2 & _) & _ & _ & DOK2 & _).
    refine (cps_realizes asegs _ _ _ c2 (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ2) _ _
              (pass_fin Σ Σ2 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m) (fl_ASTA_mat_stable Σ2 PMc MST) _) Hc2 _).
    + intros ms (E & _ & _ & _ & _). subst ms.
      replace (Z_to_bv 64 (bv_unsigned sp + -2208)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -2128)) + -80))
        by (rewrite RSP1; f_equal; lia).
      eapply evt_cut.
      { apply (qput_pass_ret_spec (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (bv_unsigned sp + -2128)) gp (Z_to_bv 64 tpA) z0 z1 z2
                 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81))
                 z3 z4 z5 z6 z7 z8 z9 z10 s7 s8 s9 s10 s11 z11 z12 z13 z14
                 (Z_to_bv 64 0x3a294) (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (s_mb s + 6128 + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
                 (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6
                 (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128)) F fc m5 (l_T (lay Σ) + 80)
                 (R_quar_defs.qbytes (ql Σ2)) lo _ _ _ QL5); rewrite ?RSP1.
        - clear - HB0 HBY EQB. lia.
        - replace (bv_unsigned sp + -2128 - 80) with (bv_unsigned sp + -2208) by lia. exact FR5.
        - replace (bv_unsigned sp + -2128 - 80) with (bv_unsigned sp + -2208) by lia. exact ST5.
        - clear - HLO2; lia.
        - clear - HLO K32. unfold SHB in *. lia.
        - exact MI5. }
      intros ms6 P6. destruct P6 as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & m6 & -> & MU6 & WM6 & MI6 & ST6).
      rewrite RSP1 in MU6, ST6. rewrite fp_ret_570e0.
      assert (HA6 : l_ACEIL (lay Σ2) <= bv_unsigned sp + -2128 - 80) by (rewrite El; clear - HLO HLO2; cbn [free_s lay]; lia).
      apply (pass_tail Σ Σ2 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x0 x1 x2 (Z_to_bv 64 (bv_unsigned sp))
               (Z_to_bv 64 (s_mb s + 6128 + 16)) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
               (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) x11 x12 x13 x14 F fc m m6 lo).
      * exact El.
      * exact Efr.
      * exact HLO.
      * exact HLO2.
      * exact Husp.
      * apply c_ART; [exact HW2|].
        exact (ARTc_stack Σ2 (bv_unsigned sp + -2128 - 80) (bv_unsigned sp + -2128) HG2 HA6 m5 m6 ART5 MU6 WM6 QB2 DOK2).
      * exact MI6.
      * exact ST6.
      * apply (fp_icpt_agree m5 m6 _ _ _ _ _ _ _ _ ICF5). intros a Ha. apply MU6. cbn [outside]. clear - Ha. split; [lia | exact I].
      * intros a Ha. destruct HV2 as (_ & _ & V3 & _).
        assert (HO : outside [(l_ACEIL (lay Σ2), bv_unsigned sp)] (bv_unsigned a)).
        { apply (aclient_split Σ2 (live Σ2) (bv_unsigned sp) _ HG2 ltac:(rewrite El; clear - HLO HLO2; cbn [free_s lay]; lia));
            [|rewrite Efr; exact Ha].
          intros p0 n0 Hin. destruct (V3 p0 n0 Hin) as [X|(s' & Hs & Hq' & Hsn & ->)]; [left; exact X|].
          right. destruct (In_nth_error _ _ Hs) as (k' & Hk2). exists k', s'.
          split; [exact Hk2 | split; [exact Hq' | split; [exact Hsn | reflexivity]]]. }
        rewrite (MU6 a) by (cbn [outside] in HO |- *; clear - HO HA6; split; [lia | exact I]).
        exact (RP5 a Ha).
      * apply (fsb_run_r _ m m5 m6 FS5 WM6).
        exact (fsb_keep_stk Σ2 _ m5 m6 (bv_unsigned sp + -2128 - 80) HG2 HA6 MU6 ltac:(repeat constructor; cbn [fst]; lia)).
    + intros c3 Hc3. apply Hk'.
      exact (pass_fin_postP Σ Σ2 PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc (s_ubeg s) lo m c3 Elv Efr El Ec (rtm_incl_pass Σ k s D' Hk) Hc3).
  -
    assert (Hc2e : ASTA RTA Σ2 PMc (eq (MS (mkR (Z_to_bv 64 0x3a294) (Z_to_bv 64 (bv_unsigned sp + -2208)) gp (Z_to_bv 64 tpA) z0 z1 z2
                                             (Z_to_bv 64 QUAR) (Z_to_bv 64 (l_T (lay Σ2) + 80)) z3 z4 z5 z6 z7 z8 z9 z10
                                             (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (bv_unsigned sp + -2128))
                                             (Z_to_bv 64 (bv_unsigned sp + -81)) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 z11 z12 z13 z14)
                                         F (Z_to_bv 64 0x3a294) fc None m5 (seg_rom asegs))) c2).
    { eapply AST_conseq; [exact Hc2 | intros ms (E & _); symmetry; exact E | intros mo H; exact H]. }
    apply (DRAINP Σ2 PMc (Z_to_bv 64 0x3a294) gp z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
             (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s7 s8 s9 s10 s11 z11 z12 z13 z14 F fc m5 lo
             (bv_unsigned sp)
             (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (s_mb s + 6128 + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
             (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6
             FDO MST ART5 (fp_wfx Σ2 HW2) (proj2 (proj1 (rt_wf_split Σ2) HW2)) (Z.gt_lt _ _ HBY) FR5 ST5 ltac:(rewrite El; exact HLO)
             ltac:(clear - HLO2; lia) ltac:(clear - Husp; unfold USTACK_TOP in *; lia) MI5 TT c2 Hc2e).
    intros c3 (Σ' & Hc3 & EL' & EF' & ELY' & EC' & EM').
    refine (cps_realizes asegs _ _ _ c3 (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ') _ _
              (pass_fin Σ Σ' ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m) (fl_ASTA_mat_stable Σ' PMc MST) _) Hc3 _).
    + intros ms (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & F' & m6 & -> & ART6 & MI6 & ST6 & RP6 & FR6).
      apply (pass_tail Σ Σ' ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x0 x1 x2 (Z_to_bv 64 (bv_unsigned sp))
               (Z_to_bv 64 (s_mb s + 6128 + 16)) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
               (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) x11 x12 x13 x14 F' fc m m6 lo).
      * rewrite ELY'. exact El.
      * rewrite EF'. exact Efr.
      * exact HLO.
      * exact HLO2.
      * exact Husp.
      * exact ART6.
      * exact MI6.
      * exact ST6.
      * apply (fp_icpt_agree m5 m6 _ _ _ _ _ _ _ _ ICF5). intros a Ha. apply RP6. left. clear - Ha Husp. unfold USTACK_TOP in *. lia.
      * intros a Ha. rewrite EL' in Ha.
        rewrite (RP6 a); [exact (RP5 a Ha)|].
        apply (fp_aclient_sp _ _ (bv_unsigned sp)); [clear; lia|]. rewrite Efr. exact Ha.
      * exact (fsb_run_trans _ m m5 m6 FS5 FR6).
    + intros c4 Hc4. apply Hk'.
      exact (pass_fin_postP Σ Σ' PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc (s_ubeg s) lo m c4
               ltac:(rewrite EL'; exact Elv) ltac:(rewrite EF'; exact Efr) ltac:(rewrite ELY'; exact El) ltac:(rewrite EC'; exact Ec) (incl_tran EM' (rtm_incl_pass Σ k s D' Hk)) Hc4).
Qed.
