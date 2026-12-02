(* SPDX-License-Identifier: MIT *)
(** * GzAInst.GzIEndAL — inflateEnd's call contract [iend_specA] at the LIGHT relation on gzio's ASan image, zlib 1.4


    [iend_specA_okAL]: GzIA/IA_Calls' [iend_specA] at IInstance's light relation over asegs
    ([IInstance.zriG asegs ZA_ZCALLOC ZA_ZCFREE gaddr]) and IInstance's [iblocks], for a model whose inflateEnd is
    IInstance's ([GENDL]: free the state block, Z_OK; PlainE0/GzInst/GzModelsL's [gm_i_end]).  The proof is
    GzIA/IA_Bridge's [iend_specA_ok14] (Bridge14E) with the light model: IRealS's state check and window free are
    gone, the rest (the walks iend_w1L / w3L / w4L, the free, the env and the frame) is word for word. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit Z_dimgA
  Zlib_iface ZG_dview I_lkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA WalkA RtCalleesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Kit IA_End IA_Calls IA_Bridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section Bridge14EL.
Context {DS Cl : Type}.
Variable gops : gz_ops (@M GSt) gptr DS gptr.
Variable env : Cl -> GSt -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> GSt -> GSt -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> GSt -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpcf : cpc_of CFree = e_free.
Variable end_stack : Z.
Hypothesis STK_END : 64 + RT_STACK <= end_stack /\ 64 + cstack_of CFree <= end_stack.
Hypothesis Hlaws : env_laws asegs gaddr env frame client.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of gaddr O).
Hypothesis FREEA : free_specA gops gaddr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
(** the model's inflateEnd is the light instance's *)
Hypothesis GENDL : forall i, gi_end gops i = IInstance.gi_end_of (gfree gops) i.

Local Notation zriL := (IInstance.zriG asegs ZA_ZCALLOC ZA_ZCFREE gaddr).
Local Ltac unf := unfold STACK_WIN, USTACK_TOP, RT_STACK in *.

Theorem iend_specA_okAL :
  iend_specA gops end_stack gaddr zriL IInstance.iblocks env frame cl_live cl_frames RT nstep.
Proof using All.
  unfold iend_specA, call_contract_A.
  intros O S ni ai ti no ao to i p1 p2 Kx DJ OWS SEPI S0 S8 IPOS.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf.
  intros Henv (ZH & ZR & -> & KO) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  unfold IInstance.iblocks, IInstance.GI_STATE_SIZE in *.
  set (si := i) in *.
  rewrite GENDL. unfold IInstance.gi_end_of.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd). subst tp.
  pose proof Hcall as (ST0 & LOW & LOR & SPT & SPA).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Hlive as HL2. apply Forall_app in HL2. destruct HL2 as [HliveO HliveI].
  unfold ZSTREAM_PUB, ZSTREAM_SIZE in DJ, OWS, SEPI.
  destruct (ib_owned_chunk gaddr O S OWS) as (pS & nS & HpS & G1 & G2).
  assert (ING : In (gaddr pS, nS) (rt_live RT Σ)) by (rewrite Forall_forall in HliveO; exact (HliveO (pS, nS) HpS)).
  pose proof (Forall_inv HliveI) as INA. cbn [fst snd] in INA.
  pose proof (af_live_range RT AF Σ m (gaddr pS) nS HART ING) as (Sg0 & SgR & SgI).
  pose proof (af_live_range RT AF Σ m (gaddr si) 7176 HART INA) as (Ai0 & AiR & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R. pose proof (af_sp0_win RT AF Σ m HART) as SP0W.
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. unfold fp_of in HAL. rewrite map_app in HAL. apply Forall_app in HAL.
  destruct HAL as [_ HALi]. cbn [map fst snd] in HALi.
  pose proof (Forall_inv HALi) as A8. cbn [fst] in A8.
  cbn [fp_of map fst snd] in SEPI. pose proof (Forall_inv SEPI) as SA0. cbn [fst snd] in SA0.
  destruct STK_END as (SE1 & SE2).
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  unf.
  assert (G_LO : lo + 64 <= sp_) by lia.
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RSx : 0 < S /\ S mod 8 = 0 /\ S + 112 <= lo) by lia.
  assert (RAx : 0 < gaddr si /\ gaddr si mod 8 = 0 /\ gaddr si + 7176 <= lo) by lia.
  assert (SAx : S + 112 <= gaddr si \/ gaddr si + 7176 <= S) by lia.
  assert (RGx : gaddr pS <= S /\ S + 112 <= gaddr pS + nS) by lia.
  unfold IInstance.zriG in ZR.
  destruct ZR as ((v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & GA & GT) & (jdt & jrs & ZQ)).
  assert (CELLS : rw_cells asegs m S (ia_strm ni ai ti no ao to p1 p2 (gaddr si) jdt jrs)).
  { unfold ia_strm. apply (rw_cells_app m S). split; [exact ZH|]. cbn [cells_size csize Nat.add zs_pub]. exact ZQ. }
  assert (DJh : disj_all [(S + 48, S + 112)] Kx).
  { unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [H _]. split; [exact H| exact I]. }
  assert (DJi : disj_all (fp_of gaddr [(si, 7176)]) Kx).
  { unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [_ H]. exact H. }
  assert (DJs : disj_all [(lo, sp_)] Kx)
    by exact (ib_kx_stack gaddr env frame client Hlaws c s m (O ++ [(si, 7176)]) sp (wz TP_A) lo Kx Henv0 KO).
  assert (EU64 : bv_unsigned (wz (sp_ + -64)) = sp_ + -64) by (apply unsigned_lit; lia).

  (* the model: free, then Z_OK *)
  apply (implMA_bindK nstep Hnobs).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.

  (* entry to the state's free *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. exact (iend_w1L RT AF sp_ lo S (gaddr si) (gaddr pS) nS gp (wz TP_A) s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                   v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 G_LO G_LOS G_SPH RSx RAx SAx RGx
                   Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 F fc m
                   ST0 (af_client_consts RT AF Σ m HART) MI HART LOW INA ING CELLS GA). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & (m1 & x12 & x13 & -> & MU1 & WM1 & MI1 & ST1 & FRc1 & CELLS1 & GA1) & HA1).
  clear HA1x.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HART LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil].
    intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (MU1' : munch ((lo, sp_) :: fp_of gaddr (O ++ [(si, 7176)])) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [H1 _]. split; [lia| exact I]. }
  destruct (Lown c s m m1 (O ++ [(si, 7176)]) sp (wz TP_A) lo Henv0 MU1' WM1 MI1) as [_ Fr1].
  assert (Henv1a : env c s m1 (O ++ [(si, 7176)]) (wz (sp_ + -64)) (wz TP_A) lo).
  { apply (Lpush c s m m1 (O ++ [(si, 7176)]) sp (wz (sp_ + -64)) (wz TP_A) lo Henv0); [rewrite EU64; lia| exact MU1'| exact WM1| exact MI1]. }
  assert (KP01 : keeps asegs Kx m m1).
  { apply (disj_all_keeps asegs _ Kx m m1 MU1 WM1). apply ib_disj_cons; [eapply disj_all_shrink; [exact DJs| lia| lia]| apply ib_disj_nil]. }

  (* zfree(opaque, state): zcfree's tail call of free *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ c1 Hms HA1).
  { intros ms <-. exact (iend_w3L RT AF sp_ lo S (gaddr si) (gaddr pS) nS gp (wz TP_A) s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                   G_LO G_LOS G_SPH RSx RAx SAx RGx Σ ra t0 t1 t2 (wz 0) x12 x13 a4 a5 a6 a7 s6 t3 t4 t5 t6 F fc m1 MI1 ART1 ING CELLS1). }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ _ _ c2 HA2x) as (ms2 & (x11f & -> & _) & HA2). clear HA2x.

  (* free(state) *)
  pose proof (FREEA O [] si 7176) as FC. unfold call_contract_Au in FC. rewrite Hcpcf in FC.
  eapply implMA_mono.
  { eapply FC. 16: exact HA2.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold IA_IEND_RA2; lia). unfold IA_IEND_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).
    - exact (conj Henv1a (conj eq_refl (conj Hlive (conj Hcl (conj Hcf Hbd))))).
    - reflexivity.
    - constructor.
    - rewrite EU64. lia.
    - rewrite EU64. clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - rewrite EU64. lia.
    - exact Hfk.
    - exact Hcr.
    - exact Hlv. }
  intros u s1' cf3 (Σ1 & HC & FRS1 & CR1 & SP1 & VS1 & LV1 & LK1). cbv beta.
  destruct (ASTA_unpack RT Σ1 _ _ cf3 HC) as (ms3 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F3 & fc3 & m3 &
                     -> & Hfc3 & Henv3 & Hfr3 & Hk3 & _).
  cbv beta in Henv3. rewrite app_nil_r in Henv3, Hk3.
  cbn [ms_mem] in Haft. destruct Haft as (ART3 & MI3 & STK3). rewrite EU64 in STK3.
  pose proof Henv3 as (Henv3a & _ & Hlive3 & Hcl3 & Hcf3 & Hbd3).
  assert (ING3 : In (gaddr pS, nS) (rt_live RT Σ1)) by (pose proof Hlive3 as HL; rewrite Forall_forall in HL; exact (HL (pS, nS) HpS)).
  assert (LOW3 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  assert (FR3 : rw_cells asegs m3 (sp_ + -64) (IA_End.ia_saved s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw asegs m1 m3 _ _ FRc1). intros yq Hyq. unfold IA_End.ia_saved in Hyq. cbn [cells_size csize Nat.add] in Hyq.
    apply (Labove c s s1' m1 m3 (wz (sp_ + -64)) [] yq Hfr3); [rewrite EU64; lia| exact I]. }
  assert (CELLS3 : rw_cells asegs m3 S (ia_strm ni ai ti no ao to p1 p2 (gaddr si) jdt jrs)).
  { eapply IInstance.ii_keeps_cells; [exact CELLS1| exact Hk3| exact (ib_in_fp gaddr O pS nS HpS)| lia|].
    unfold ia_strm, gi_privG, zs_pub. cbn [cells_size csize Nat.add app]. lia. }
  assert (KP13 : keeps asegs Kx m1 m3).
  { apply (ib_keeps_mix gaddr O sp_ Kx m1 m3); [exact (ib_kx_free gaddr O [(si, 7176)] sp Kx KO DJi)| exact Hk3|].
    intros x Hx. apply (Labove c s s1' m1 m3 (wz (sp_ + -64)) [] x Hfr3); [rewrite EU64; lia| exact I]. }
  pose proof (Lmono c s s1' m1 m3 sp (wz (sp_ + -64)) [] [] Hfr3 ltac:(rewrite EU64; lia) (fun x H => H)) as Fr2.
  assert (STKF : stk asegs m3 (sp_ + -64) sp_).
  { pose proof (stk_of_rw_cells asegs _ _ _ FR3) as (X1 & X2 & X3). split; [lia|]. split; [lia|].
    intros a Ha. apply X3. unfold IA_End.ia_saved. cbn [cells_size csize Nat.add]. lia. }
  pose proof (Lpop c s1' m3 O sp (wz (sp_ + -64)) (wz TP_A) lo s m (O ++ [(si, 7176)]) Henv3a Henv0
                ltac:(rewrite EU64; lia) ltac:(rewrite EU64; exact STKF)) as Henv3p.

  (* free's return: strm->state = NULL, inflateEnd returns Z_OK *)
  pose proof (asta_pin RT Σ1 _ _ cf3 HC') as HC3. set (mo3 := cfg_model cf3) in HC3.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) mo3 _ _ cf3 mat_stable_true HC3).
  { intros ms <-. exact (iend_w4L RT AF sp_ lo S (gaddr si) (gaddr pS) nS gp (wz TP_A) s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                   G_LO G_LOS G_SPH RSx RAx SAx RGx
                   Σ1 v0 w1 w2 e0 e1 e2 e3 e4 e5 e6 e7 s6 w3 w4 w5 w6 s6 s5 s4 s3 s2 s1 s0 ra F3 fc3 m3 MI3 ART3 ING3 STK3 FR3 CELLS3). }
  intros c4 HA4. exists Σ1.
  destruct (asta_unpin RT Σ1 (fun _ => True) mo3 _ c4 HA4) as [HA4' _].
  split; [| split; [exact FRS1| split; [lia| split; [exact SP1| split; [exact VS1| split; [lia|
    cbv beta in LK1; rewrite app_nil_r in LK1; exact LK1]]]]]].
  apply (asta_mono RT Σ1 (fun _ => True) _ _ c4 HA4'). intros ms (m4 & RS4 & MU4 & WM4 & MI4 & ST4 & CELLS4).
  destruct RS4 as (u0 & u1 & u2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & u3 & u4 & u5 & u6 & F4 & ->).
  assert (MU4' : munch ((lo, sp_) :: fp_of gaddr O) m3 m4).
  { eapply munch_weaken; [| exact MU4]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [H1 H2].
    pose proof (ib_outside_owned gaddr O _ x OWS H2) as H3. cbn [outside] in H3. repeat split; lia. }
  destruct (Lown c s1' m3 m4 O sp (wz TP_A) lo Henv3p MU4' WM4 MI4) as [Henv4 Fr3x].
  assert (ART4 : ART RT Σ1 m4).
  { apply (ART_of_munch RT AF Σ1 m3 m4 _ lo ART3 LOW3 MU4 WM4).
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (gaddr pS), nS. split; [exact ING3| lia]. }
  assert (KP34 : keeps asegs Kx m3 m4).
  { apply (disj_all_keeps asegs _ Kx m3 m4 MU4 WM4). apply ib_disj_cons; [eapply disj_all_shrink; [exact DJs| lia| lia]|].
    apply ib_disj_cons; [eapply disj_all_shrink; [exact DJh| lia| lia]| apply ib_disj_nil]. }
  unfold ia_strm in CELLS4. apply rw_cells_app in CELLS4 as [PUB4 REST4].
  split.
  - unfold gz_post. exists u0, u1, u2, (wz 0), g1, g2, g3, g4, g5, g6, g7, u3, u4, u5, u6, F4, fc3, m4.
    split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc3|].
    cbv beta.
    split.
    { split; [exact Henv4|]. split; [reflexivity|]. split; [exact Hlive3|]. split; [exact Hcl3|]. split; [exact Hcf3| exact Hbd3]. }
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Fr1 (Ltrans _ _ _ _ _ _ _ _ _ Fr2 Fr3x))|].
    split; [exact (keeps_trans asegs Kx m m1 m4 KP01 (keeps_trans asegs Kx m1 m3 m4 KP13 KP34))|].
    split; [apply bv_eq; vm_compute; reflexivity|].
    split; [exact PUB4|].
    destruct (rw_cells_forget asegs m4 _ _ REST4) as (j & Hj). exists j.
    cbn [cells_size csize Nat.add app length gi_privG] in Hj |- *. exact Hj.
  - cbn [ms_mem]. split; [exact ART4| split; [exact MI4| exact ST4]].
Qed.

End Bridge14EL.
