(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Lib Require Import Tac Arr Bytes ImageA RzCPS SysStep StoreFast FP.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Spec Require Import Prelim StrFun Stdio SjModel AtpModel.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Sj Require Import SjTape SjTapeList.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.P Require Import Str_tac Sj_h_arith Sj_stage1_kit Atp_h_defs.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.A Require Import Shadow.
From OSSVerify.Proofs.simdjson.fuzz_element.lib Require Import B.Layout B.RT_iface B.RT_iface2 B.RT_iface3 B.RT_iface5 B.D_defs B.D_kit B.D_clx B.D_rlkit B.D_libiface B.I_lkit B.Sj_rtf B.Sj_akit B.Sj_acps B.Sj_hkit B.Sj_hkit2
     B.Sj_num_akit B.Sj_h_alloc B.Sj_stage2_iface B.Atp_fzwA B.Atp_setcapA B.Atp_activewA B.Atp_activeA B.Atp_defsA B.Atp_kitA B.Atp_h_defsA B.Atp_pidiA B.Atp_pdtorA B.Atp_walkA
     B.Pj_rtkA BA.Pj_lftoi1A B.Pj_defsA B.Pj_os_defsA B.El_defsA B.El_lf1A B.El_lf2A B.El_lf2bA B.El_phasesA B.El_frontA B.El_parsekA B.El_armkitA B.Atp_elemwA B.El_arm26wA B.El_arm26rA.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Notation wz z := (Z_to_bv 64 z) (only parsing).

Section Arm26.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis RC2 : rt_contracts2 RT.
Variable PMc : Model -> Prop.

Local Ltac ul := unfold FUZZ_STACK, PID_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, SHB in *; lia.

Theorem arm26_okA : forall W, arm_cpsA RT PMc W 26.
Proof using AF RC2.
  intros W Σ K X E sel idx jr jos t ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 t3 t4 t5 t6 F fc m
    FDO MST LK OKE LE WFS SEL IDX AL FRS LPA LVB CRB ARTg MIg STg NEED AM FRM XD AUX SPB POST.
  pose proof LK as [(SPR & SPA') (SPT & SPA) (LLO & LOR) (FPOS & F64 & FSEG & FLO) (FSELF & SHB0 & SHT)].
  destruct X as [usp sp' f lo]. cbn [lf_usp lf_S1 lf_F lf_lo] in *.
  destruct LE as (EDOC & EFD & EKD & ELO & EHI). cbn [lf_usp lf_S1 lf_F lf_lo] in EDOC, EFD, EKD, ELO, EHI.
  pose proof AM as (C16 & C100 & C128 & CE & CO & CS & AI & LIB & NL & IOS). cbn [lf_usp lf_S1 lf_F lf_lo] in C16, C100, C128, CE, CO, CS.
  pose proof (af_sp0_range RT AF Σ m ARTg) as SP0R. pose proof AL as (ALT & ALS & ALP & ALF & WLO).
  change (el_arm_pcA 26) with 0xb2694. unfold lf_st. cbn [lf_usp lf_S1 lf_F lf_lo].
  pose proof OKE as OK'. destruct OK' as [WF' _ _ P1L (T16 & NT8 & TN & TS & TL) _ _ PTR0 _ LOW' [HL HT]].
  pose proof (zlength_nonneg (ae_p1 E)) as ZLN.
  assert (EU : bv_unsigned (wz sp') = sp') by (apply unsigned_lit; ul).
  assert (FLO64 : f + 1024 <= sp' - 80) by (clear - FLO LOR SPR; ul).
  assert (SLO : shad f + 128 <= sp' - 80) by (clear - SHT LOR SPR; ul).
  assert (NEED' : lo + elem_needA TAPE_MAX_DEPTH <= sp')
    by (clear - NEED; unfold arm_needA in NEED; cbn [Z.eqb Pos.eqb orb] in NEED; unfold ATP_ROOT_STACK_A, elem_needA, ATP_LEAFB, TAPE_MAX_DEPTH, RT_STACK in *; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia).
  assert (STAT : forall x, client_static x -> x < sp' - 80) by (intros x Hx; pose proof (client_static_range _ Hx); clear - H LLO LOR SPR; ul).

  pose proof (ael_root_elem E OKE) as [EL NR].
  assert (PAT : ptr_atA E (ae_PTR E) (ae_p1 E)) by (exists []; split; [reflexivity| unfold zlength; cbn [length]; lia]).
  assert (PRE : root_preA RT E Σ m sp' (sp' + 128) (f + 208) 1 jr (elem_needA TAPE_MAX_DEPTH) (elem_costA TAPE_MAX_DEPTH (zlength (ae_p1 E))) TAPE_MAX_DEPTH).
  { unfold root_preA. rewrite ELO, EHI.
    split; [exact CE|]. split; [clear - FPOS; lia|]. split; [clear - FLO; lia|]. split; [clear - F64; Z.div_mod_to_equations; lia|].
    split; [exact C128|]. split; [clear; lia|]. split; [clear - SPR; lia|]. split; [clear - SPA'; Z.div_mod_to_equations; lia|].
    split.
    { intros m' MU WM. apply (el_elem_fobj RT Σ m' f 0 0 (-8) t); [| exact FRS| exact FPOS| exact F64].
      eapply rw_cells_agree_nw; [exact CS|]. apply (agree_of_munch _ _ _ _ MU). intros x Hx. unfold el_shadow_armA in Hx. rewrite el_shadowA_size in Hx.
      unfold elem_W. cbn [outside]. clear - Hx SLO. repeat split; lia. }
    split; [exact ARTg|]. split; [exact MIg|]. split; [exact STg|]. split; [exact NEED'|]. split; [clear - SPA'; Z.div_mod_to_equations; lia|].
    split; [rewrite FRS; cbn [length]; unfold FRAMES_MAX2, TAPE_MAX_DEPTH; lia|].
    split; [clear - CRB; unfold arm_costA in CRB; cbn [Z.eqb Pos.eqb orb] in CRB; unfold ATP_ROOT_COST_A, elem_costA, TAPE_MAX_DEPTH in *; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia|].
    split; [clear - LVB; unfold arm_xliveA in LVB; cbn [Z.eqb Pos.eqb orb] in LVB; lia| exact LPA]. }

  assert (FIN : forall (Σ' : rts RT) (m' : mem) (fc' : bv 32) (F' : bvmap 5 word) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (jr' : list byte),
    ART RT Σ' m' -> mem_inv bsegs m' -> stk bsegs m' lo sp' -> frm0 fc' ->
    rt_live RT Σ' = rt_live RT Σ -> rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
    rt_credit RT Σ - elem_costA TAPE_MAX_DEPTH (zlength (ae_p1 E)) <= rt_credit RT Σ' ->
    (forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp' (bv_unsigned a) -> ~ (sp' + 128 <= bv_unsigned a < sp' + 152) -> m' a = m a) ->
    rw_cells bsegs m' (sp' + 128) [CB 24 jr'] ->
    aevt RT PMc Σ' K (MS (mkR (wz 0xb26a8) (wz sp') gp (wz TPV) t0' t1' t2' (wz usp) (wz sp') a0' a1' a2' a3' a4' a5' a6' a7'
                           (wz f) (wz (shad f)) (wz (f + 32)) (wz (f + 96)) s6 s7 (wz (ae_PTR E)) (wz 0) (wz (zlength (ae_p1 E))) (wz (f + 120)) t3' t4' t5' t6')
                      F' (ret_pc (wz 0xb26a8)) fc' None m' (seg_rom bsegs))).
  { intros Σ' m' fc' F' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' jr' ART' MI' ST' FRM' LV' FRS' SP' CR' AGm OUT'.
    rewrite (ret_pc_even 0xb26a8) by lia. apply (aevt_evt RT AF PMc MST). zstep. apply evt_done.
    assert (AG : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp' x /\ ~ (sp' + 128 <= x < sp' + 152)) -> agree_on P m m').
    { intros P HP a Ha. destruct (HP _ Ha) as [H N]. exact (AGm a H N). }
    assert (INS : forall x, sp' <= x < usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp' x) by (intros x Hx; left; clear - Hx SPT; ul).
    assert (INF : forall x, f <= x < f + 1016 -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp' x).
    { intros x Hx. right; right; right; left. exists f, 4%nat. rewrite FRS. split; [left; reflexivity| change (fs_size 4) with 1024; lia]. }
    assert (INSH : forall x, shad f <= x < shad f + 128 -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp' x).
    { intros x Hx. right; right; right; right. exists f, 4%nat. rewrite FRS. split; [left; reflexivity| change (fs_size 4) with 1024; unfold shad in *; Z.div_mod_to_equations; lia]. }
    apply (POST false (rt_credit RT Σ') Σ' m' fc' F'). unfold arm_postA, artxA. cbn [lf_usp lf_S1 lf_F lf_lo].
    split; [split; [exact ART'| reflexivity]|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact FRM'|].
    split; [exact LV'|]. split; [exact FRS'|]. split; [exact SP'|].
    split; [clear - CR'; unfold arm_costA; cbn [Z.eqb Pos.eqb orb]; unfold ATP_ROOT_COST_A, elem_costA, TAPE_MAX_DEPTH in *; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia|].
    split; [intros a Ha Ho; apply (AGm a Ha); unfold arm_WA in Ho; cbn [outside app lf_usp lf_S1 lf_F lf_lo] in Ho; clear - Ho; lia|].
    split; [| intros X; discriminate X].
    exists jr', jos. unfold arm_memA. cbn [lf_usp lf_S1 lf_F lf_lo].
    split; [eapply rw_cells_agree_nw; [exact C16|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; split; [apply INS; lia| lia]|].
    split; [eapply rw_cells_agree_nw; [exact C100|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; split; [apply INS; lia| lia]|].
    split; [exact OUT'|].
    split; [eapply rw_cells_agree_nw; [exact CE|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; split; [apply INF; lia| lia]|].
    split; [eapply rw_cells_agree_nw; [exact CO|]; apply AG; intros x Hx; cbn [cells_size csize Nat.add] in Hx; split; [apply INF; lia| lia]|].
    split; [eapply rw_cells_agree_nw; [exact CS|]; apply AG; intros x Hx; unfold el_shadow_armA in Hx; rewrite el_shadowA_size in Hx; split; [apply INSH; lia| clear - Hx SLO; lia]|].
    split; [apply (AINV_A_agree E m m' AI); apply AG; intros x Hx; split; [exact (ainv_rng_aclient RT Σ E sp' x AL OKE Hx)| pose proof (ainv_rng_lo E x OKE Hx); clear - H ELO LOR SPR; ul]|].
    split; [apply (el_libA_agree m m' LIB); apply AG; intros x Hx; pose proof (el_lib_rng_static x Hx) as [CSx _]; split; [right; left; exact CSx| pose proof (STAT _ CSx); lia]|].
    split; [apply (libc_nl_agree m m' NL); apply AG; intros x Hx; pose proof (libc_nl_static _ Hx) as CSx; split; [right; left; exact CSx| pose proof (STAT _ CSx); lia]|].
    destruct IOS as (g & G1 & G2). exists g. split; [exact (proj1 (af_got_lib RT AF Σ' m' ART'))|]. apply (ro_cells_agree bsegs m m' _ _ G2). apply AG. intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. split; [right; left; apply client_static_intro; lia| clear - Hx LLO LOR SPR; ul]. }

  apply (aevt_evt RT AF PMc MST).
  assert (EQ : bv_unsigned (wz sp') = sp') by exact EU.
  zstep. zstep. step. step. zstep. apply evt_done. change TPV_A with TPV.
  eapply (aevt_rt RT PMc Σ K _ _
           (atp_root_levelA RT AF RC2 E OKE TAPE_MAX_DEPTH Σ PMc (ae_p1 E) 1 (ae_n E - 1) sp' (sp' + 128) (f + 208) (ae_PTR E)
              (wz 0xb26a8) gp t0 t1 t2 (wz usp) (wz sp') a4 a5 a6 a7 (wz f) (wz (shad f)) (wz (f + 32)) (wz (f + 96)) s6 s7 (wz (ae_PTR E)) (wz 0) (wz (zlength (ae_p1 E))) (wz (f + 120)) t3 t4 t5 t6
              F fc m jr FDO MST AL AI PAT EL ltac:(clear; lia) ltac:(clear; lia) PRE FRM)); [exact FRM|].
  intros c (Σ2 & HA & LV2 & FRS2 & SP2 & CR2). eexists Σ2, _. split; [exact HA|].
  intros ms' (v & m2 & RS & (ART2 & MI2 & ST2) & PRES2 & OREC2 & AI2) FRM2. destruct (out_recA_forget E m2 _ OREC2) as [jo' OUT2].
  destruct RS as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->). cbn [ms_fcsr MS] in FRM2. rewrite ELO in ST2.
  apply (FIN Σ2 m2 fc2 F2 u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 jo' ART2 MI2 ST2 FRM2 LV2 FRS2 SP2 CR2); [| exact OUT2].
  intros a Ha Hn. apply (PRES2 a Ha). cbn [outside]. split; [clear - Hn; lia| exact I].
Qed.
End Arm26.
