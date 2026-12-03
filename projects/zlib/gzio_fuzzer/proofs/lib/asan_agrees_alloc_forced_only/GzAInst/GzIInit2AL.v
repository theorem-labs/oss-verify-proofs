(* SPDX-License-Identifier: MIT *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance IRealS GiCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require GzCalleesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Kit IA_End IA_Calls IA_Init14S IA_Bridge14S IA_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require IA14_W1 IA14_W2 IA14_W3 IA14_Ret IR14_W1 IR14_W2 IA14_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation shz E := (Z_to_bv 64 (Z.shiftr E 3 + SHB)).

Section Bridge14L.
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
Hypothesis Hcpcm : cpc_of CMalloc = e_malloc.
Variable init2_stack : Z.
(** inflateInit2_'s frame (112 bytes) and inflateReset's (144) with __asan_memset's budget; the frame with malloc's *)
Hypothesis STK_INIT : 256 + RT_STACK <= init2_stack /\ 112 + cstack_of CMalloc <= init2_stack.
Hypothesis Hlaws : env_laws asegs gaddr env frame client.
Hypothesis HlawA : law_A_keep gaddr env frame cl_live cl_frames RT.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of gaddr O).
Hypothesis MALLOCA : malloc_specA gops gaddr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis MEMSETA : memset_icontract RT e_asan_memset.
Hypothesis GINITL : gi_init2 gops = IInstance.gi_init2_of (gmalloc gops).

Local Notation envA := (env_A gaddr env cl_live cl_frames RT).
Local Ltac unf := unfold STACK_WIN, USTACK_TOP, RT_STACK in *.

Theorem iinit2_specA_ok14L :
  iinit2_specA gops init2_stack gaddr (IInstance.zriG asegs ZA_ZCALLOC ZA_ZCFREE gaddr) IInstance.i_tin IInstance.i_tout
    IInstance.iblocks env frame cl_live cl_frames RT nstep.
Proof using All.
  unfold iinit2_specA, call_contract_A.
  intros O S ni ai ti no ao to p1 p2 jmsg jstate jrest Kx DJ OWS S0 S8 LEN.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf.
  intros Henv (ZS & -> & -> & -> & -> & KO) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  rewrite GINITL. unfold IInstance.gi_init2_of.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd). subst tp.
  pose proof Hcall as (ST0 & LOW & LOR & SPT & SPA).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  destruct (ib_owned_chunk gaddr O S OWS) as (pS & nS & HpS & G1 & G2).
  assert (ING : In (gaddr pS, nS) (rt_live RT Σ)) by (rewrite Forall_forall in Hlive; exact (Hlive (pS, nS) HpS)).
  pose proof (af_live_range RT AF Σ m (gaddr pS) nS HART ING) as (Sg0 & SgR & SgI).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R. pose proof (af_sp0_win RT AF Σ m HART) as SP0W.
  destruct STK_INIT as (SI1 & SI2).
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  unf. unfold SEGTOP_A in SgI. unfold ZSTREAM_SIZE in DJ, OWS.
  assert (G_LO : lo + 256 <= sp_) by lia.
  assert (G_LO' : lo + 112 <= sp_) by lia.
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RS3 : S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) by (unfold ZA_SEGTOP; lia).
  assert (RS4 : S + 112 <= lo) by lia.
  assert (RG1 : gaddr pS <= S) by lia.
  assert (RG2 : S + 112 <= gaddr pS + nS) by lia.
  assert (CTX : ia14_ctx sp_ lo S (gaddr pS) nS) by (unfold ia14_ctx; lia).
  assert (VACC : acc asegs m IA14_ZVERSION 1).
  { pose proof (af_acc_lits RT AF Σ m HART) as L. rewrite Forall_forall in L.
    pose proof (L (0x23f40, 4) ltac:(unfold ACC_LITS; cbn [In]; repeat (first [left; reflexivity | right]))) as H.
    cbn [fst snd] in H. exact (acc_sub asegs m 0x23f40 4 IA14_ZVERSION 1 H ltac:(unfold IA14_ZVERSION; lia) ltac:(unfold IA14_ZVERSION; lia)). }
  destruct (VACC 0 ltac:(lia)) as (vb & VBSH & VBOK). rewrite Z.add_0_r in VBSH, VBOK. clear VACC.
  assert (VB : ro_cells asegs m (shad IA14_ZVERSION) [C1 vb]).
  { split; [cbn; split; [reflexivity| exact I]|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact VBSH. }
  assert (HV8 : IA14_ZVERSION mod 8 = 0) by reflexivity.
  assert (VBOK' : bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) by (unfold sh_ok in VBOK; rewrite HV8 in VBOK; lia).
  pose proof (ib_vby m MI) as VBY.
  assert (EU112 : bv_unsigned (wz (sp_ - 112)) = sp_ - 112) by (apply unsigned_lit; lia).
  assert (EU256 : bv_unsigned (wz (sp_ - 112 - 144)) = sp_ - 112 - 144) by (apply unsigned_lit; lia).
  assert (DJs : disj_all [(lo, sp_)] Kx) by exact (ib_kx_stack gaddr env frame client Hlaws c s m O sp (wz TP_A) lo Kx Henv0 KO).

  (* the model: malloc, its answer, the fresh bytes, then the handle *)
  apply (implMA_bindK nstep Hnobs).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.

  (* (1) entry to malloc's trampoline, through zcalloc *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. exact (IA14_W1.ii14_w1 RT AF sp_ lo S (gaddr pS) nS gp (wz TP_A) ni ai ti no ao to p1 p2
                   Σ ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 jmsg jstate jrest vb F fc m
                   CTX ST0 (af_client_consts RT AF Σ m HART) MI HART LOW ING VB VBOK' VBY ZS). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & (m1 & j1 & x4 & x5 & x6 & x7 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1) & HA1).
  clear HA1x.
  assert (WC1 : wclient [(sp_ - 112, sp_); (S + 48, S + 88)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (gaddr pS), nS. split; [exact ING| lia]. }
  pose proof (ART_of_munch RT AF Σ m m1 _ lo HART LOW MU1 WM1 WC1) as ART1.
  assert (MU1' : munch ((lo, sp_) :: fp_of gaddr O) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [H1 H2].
    pose proof (ib_outside_owned gaddr O _ x OWS H2) as H3. cbn [outside] in H3. repeat split; lia. }
  destruct (Lown c s m m1 O sp (wz TP_A) lo Henv0 MU1' WM1 MI1) as [_ Fr1].
  assert (Henv1a : env c s m1 O (wz (sp_ - 112)) (wz TP_A) lo).
  { apply (Lpush c s m m1 O sp (wz (sp_ - 112)) (wz TP_A) lo Henv0); [rewrite EU112; lia| exact MU1'| exact WM1| exact MI1]. }
  assert (KP01 : keeps asegs Kx m m1).
  { apply (disj_all_keeps asegs _ Kx m m1 MU1 WM1). apply ib_disj_cons; [eapply disj_all_shrink; [exact DJs| lia| lia]|].
    apply ib_disj_cons; [eapply disj_all_shrink; [exact DJ| lia| lia]| apply ib_disj_nil]. }

  (* malloc(7176) *)
  pose proof (MALLOCA O 7176 ltac:(lia) ltac:(lia)) as MC. unfold call_contract_Au in MC. rewrite Hcpcm in MC.
  eapply implMA_mono.
  { eapply MC. 16: exact HA1.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU112, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold IA14_RA_ZALLOC; lia). unfold IA14_RA_ZALLOC, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).
    - exact (conj Henv1a (conj eq_refl (conj Hlive (conj Hcl (conj Hcf Hbd))))).
    - reflexivity.
    - constructor.
    - rewrite EU112. lia.
    - rewrite EU112. clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite EU112. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - rewrite EU112. lia.
    - exact Hfk.
    - exact Hcr.
    - exact Hlv. }
  intros rA s1' cf2 (Σ1 & HC & FRS1 & CR1 & SP1 & VS1 & LV1 & LK1). cbv beta.
  destruct (ASTA_unpack RT Σ1 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres1).
  destruct Hres1 as (pA & -> & Ee0 & HpA0 & HpA1 & HwA & (bsA & HlA & HbA) & DpA). subst e0.
  cbv beta iota in Henv2 |- *.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite EU112 in STK2.
  rewrite ib14_ret_zalloc in HC'.
  pose proof Henv2 as (Henv2a & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  pose proof (Forall_inv Hlive2) as INA1. cbn [fst snd] in INA1.
  pose proof (Forall_inv_tail Hlive2) as HliveO.
  assert (ING1 : In (gaddr pS, nS) (rt_live RT Σ1)).
  { pose proof HliveO as HL. rewrite Forall_forall in HL. exact (HL (pS, nS) HpS). }
  assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  pose proof (af_live_range RT AF Σ1 m2 (gaddr pA) 7176 ART2 INA1) as (_ & AR1 & _). rewrite SP1 in AR1.
  pose proof (Halign _ _ _ _ _ _ _ Henv2a) as HAL. cbn [fp_of map fst snd] in HAL.
  pose proof (Forall_inv HAL) as A8. cbn [fst] in A8.
  assert (SAx : S + 112 <= gaddr pA \/ gaddr pA + 7176 <= S).
  { rewrite Forall_forall in DpA. pose proof (DpA _ (ib_in_fp gaddr O pS nS HpS)) as D. cbn [fst snd] in D. lia. }
  unf.
  assert (ALO : gaddr pA + 7176 <= lo) by lia.
  assert (BLK : ia14_blk lo S (gaddr pA)) by (unfold ia14_blk; lia).
  assert (FR2 : rw_cells asegs m2 (sp_ - 112) (ia14_saved j1 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). intros yq Hyq. unfold ia14_saved in Hyq. cbn [cells_size csize Nat.add] in Hyq.
    apply (Labove c s s1' m1 m2 (wz (sp_ - 112)) [] yq Hfr2); [rewrite EU112; lia| exact I]. }
  assert (CELLS2 : rw_cells asegs m2 S (ia14_strm1 ni ai ti no ao to p1 p2 jstate jrest)).
  { eapply IInstance.ii_keeps_cells; [exact CELLS1| exact Hk2| exact (ib_in_fp gaddr O pS nS HpS)| lia|].
    unfold ia14_strm1, zs_pub. cbn [cells_size csize Nat.add app]. lia. }
  assert (KP12 : keeps asegs Kx m1 m2).
  { apply (ib_keeps_mix gaddr O sp_ Kx m1 m2); [| exact Hk2|].
    - unfold kx_off in KO. refine (Forall_impl _ _ KO). intros iv [H|H]; [left; exact H| right; left; exact H].
    - intros x Hx. apply (Labove c s s1' m1 m2 (wz (sp_ - 112)) [] x Hfr2); [rewrite EU112; lia| exact I]. }
  pose proof (Lmono c s s1' m1 m2 sp (wz (sp_ - 112)) [] [] Hfr2 ltac:(rewrite EU112; lia) (fun x H => H)) as Fr2.
  (* the block's first 8 bytes (malloc's junk), and its room past them *)
  pose proof (ib_fresh_cells m2 (gaddr pA) bsA HwA HlA HbA) as BLK2.
  apply (rw_cells_split_CB asegs m2 (gaddr pA) [] (Z.to_nat 7176) bsA [] [8; 7168]%nat) in BLK2; [| reflexivity].
  cbn [mk_CB_cells app] in BLK2.
  destruct (proj1 (rw_cells_app m2 (gaddr pA) [CB 8 (firstn 8 bsA)] [CB 7168 (firstn 7168 (skipn 8 bsA))]) BLK2) as [B8 _].
  apply ib14_cb8 in B8. set (q0 := le_bytes_to_word (firstn 8 bsA)) in B8.
  assert (WRA8 : wr_at asegs m2 (gaddr pA + 8) 7168) by (apply (wr_at_sub m2 (gaddr pA) 7176); [exact HwA| lia| lia| lia]).
  assert (DJA : disj_all [(gaddr pA, gaddr pA + 7176)] Kx) by exact (ib_kx_fresh gaddr O sp Kx (gaddr pA) 7176 lo KO DpA ALO ltac:(lia)).
  clear Hk2 FR1 CELLS1 HbA BLK2.

  (* the model: malloc's answer [inl pA]; then g_fresh's bytes (any do), then init31's handle *)
  cbv beta iota.

  (* (2) malloc's return to __asan_memset(A + 8, 0, 7168) *)
  pose proof (asta_pin RT Σ1 _ _ cf2 HC') as HC2. set (mo2 := cfg_model cf2) in HC2.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) mo2 _ _ cf2 mat_stable_true HC2).
  { intros ms <-. exact (IA14_W2.ii14_w2 sp_ lo S gp (wz TP_A) (gaddr pA) (wz IA14_RA_ZALLOC) v0 v1 v2 e1 e2 e3 e4 e5 e6 e7
                   s2 s5 s9 v3 v4 v5 v6 F2 fc2 m2 HpA0 ALO G_LO G_SPH S0 RS4). }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σ1 _ _ c3 HA3x) as (ms3 & (r3 & r4 & r5 & r6 & r7 & ->) & HA3). clear HA3x.

  (* __asan_memset(A + 8, 0, 7168) *)
  assert (CHK1 : checked_dst RT Σ1 m2 (wz (sp_ - 112)) (gaddr pA + 8) 7168).
  { split; [intros _; split; [exact (acc_sub asegs m2 (gaddr pA) 7176 (gaddr pA + 8) 7168
                                       (proj2 (af_acc_live RT AF Σ1 m2 (gaddr pA) 7176 ART2 INA1)) ltac:(lia) ltac:(lia))
                             | left; exists (gaddr pA), 7176; split; [exact INA1| lia]]|].
    split; [intros k Hk; rewrite EU112; right; right; left; exists (gaddr pA), 7176; split; [exact INA1| lia]| exact WRA8]. }
  assert (CALL1 : call_ok RT Σ1 m2 (wz (sp_ - 112)) lo).
  { unfold call_ok. rewrite EU112. split; [exact STK2|]. split; [exact LOW1|]. unfold RT_STACK, USTACK_TOP.
    split; [lia|]. split; [lia|]. clear - SPA. subst sp_. Z.div_mod_to_equations. lia. }
  destruct (asta_unpin RT Σ1 (fun _ => True) mo2 _ c3 HA3) as [_ Ho3].
  apply (implMA_rt RT nstep Hnobs _ _ _ _ (fun _ => True) mo2 c3 HA3); [| exact Ho3].
  eapply cps_conseq.
  { exact (MEMSETA Σ1 (pin (fun _ => True) mo2) (wz IA14_RA_MEMSET) (wz (sp_ - 112)) gp (wz TP_A) v0 v1 v2
             (wz (S + 80)) (wz (S + 72)) (wz (gaddr pA + 8)) (wz 0) (wz 7168) r3 r4 r5 r6 r7
             (wz (gaddr pA)) (wz S) (wz (S + 64)) (wz (gaddr pA + 8)) (wz SHB) (shz (S + 72)) (shz (S + 80)) s9
             (shz (S + 64)) (wz 31) v3 v4 v5 v6 F2 fc2 m2 (gaddr pA + 8) 7168 (Z_to_bv 8 0) lo
             (pin_fdfs_only _ mo2 fdfs_only_true) (pin_mat_stable _ mo2 mat_stable_true) eq_refl eq_refl eq_refl
             ltac:(lia) ltac:(lia) CHK1 ART2 MI2 CALL1). }
  { intros c0 H0. exact H0. }
  intros c4 Hpost4. exists Σ1. eexists. split; [exact Hpost4|].
  destruct (ASTA_unpack RT Σ1 _ _ c4 Hpost4) as (ms4 & (m4 & RS4m & (ART4 & MI4 & WM4 & ST4) & PRES4 & BZ4) & HA4).
  clear Hpost4.
  destruct RS4m as (w0 & w1 & w2 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & w3 & w4 & w5 & w6 & F4 & ->).
  rewrite EU112 in ST4, PRES4.
  rewrite ib14_ret_memset in HA4.
  assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ - 112) x
                                          /\ ~ (gaddr pA + 8 <= x < gaddr pA + 8 + 7168)) (bv_unsigned a) -> m4 a = m2 a)
    by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
  assert (FR4 : rw_cells asegs m4 (sp_ - 112) (ia14_saved j1 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (ZG_dview.rw_cells_agree asegs m2 m4 _ _ FR2). apply (agree_iv_of_pw _ m2 m4 _ _ PW4);
      [lia| unfold ia14_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold ia14_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (CELLS4 : rw_cells asegs m4 S (ia14_strm1 ni ai ti no ao to p1 p2 jstate jrest)).
  { apply (ZG_dview.rw_cells_agree asegs m2 m4 _ _ CELLS2). apply (agree_iv_of_pw _ m2 m4 _ _ PW4);
      [lia| unfold ia14_strm1, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    intros x Hx. unfold ia14_strm1, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    split; [right; right; left; exists (gaddr pS), nS; split; [exact ING1| lia]| lia]. }
  assert (B8m4 : rw_cells asegs m4 (gaddr pA) [C8 q0]).
  { apply (ZG_dview.rw_cells_agree asegs m2 m4 _ _ B8). apply (agree_iv_of_pw _ m2 m4 _ _ PW4);
      [lia| cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [right; right; left; exists (gaddr pA), 7176; split; [exact INA1| lia]| lia]. }
  assert (WR4 : wr_at asegs m4 (gaddr pA + 8) 7168) by exact (wr_at_transport asegs m2 m4 _ _ WRA8 WM4).
  assert (Z160 : rw_cells asegs m4 (gaddr pA + 8) ib14_z160).
  { pose proof (ib14_zcells m4 (gaddr pA + 8) 7168 0 ib14_z160 BZ4 WR4 ltac:(lia) ltac:(cbn; lia)
                  ib14_z160_wf ib14_z160_bytes) as H.
    rewrite Z.add_0_r in H. exact H. }
  assert (GA4 : rw_cells asegs m4 (gaddr pA) (ia14_scal q0 0 0 0 0 0 0 0 0)).
  { change (ia14_scal q0 0 0 0 0 0 0 0 0) with ([C8 q0] ++ ib14_z160). apply rw_cells_app. split; [exact B8m4|].
    replace (gaddr pA + Z.of_nat (cells_size [C8 q0])) with (gaddr pA + 8) by (cbn [cells_size csize Nat.add]; lia).
    exact Z160. }
  assert (TL4 : rw_cells asegs m4 (gaddr pA + 7160) (ia_tail14 (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4))).
  { pose proof (ib14_zcells m4 (gaddr pA + 8) 7168 7152 (ia_tail14 (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4))
                  BZ4 WR4 ltac:(lia) ltac:(cbn; lia) ib14_tail0_wf ib14_tail0_bytes) as H.
    replace (gaddr pA + 8 + 7152) with (gaddr pA + 7160) in H by lia. exact H. }
  (* the env and the caller's frame across the memset: law_A_keep *)
  assert (Henv2' : envA Σ1 c s1' m2 ((pA, 7176) :: O) (wz (sp_ - 112)) (wz TP_A) lo)
    by exact (conj Henv2a (conj eq_refl (conj Hlive2 (conj Hcl2 (conj Hcf2 Hbd2))))).
  assert (AGR4 : forall a : word, aclient (rt_live RT Σ1) (rt_frames RT Σ1) (bv_unsigned (wz (sp_ - 112))) (bv_unsigned a) ->
                   aclient (rt_live RT Σ1) (rt_frames RT Σ1) (bv_unsigned (wz (sp_ - 112))) (bv_unsigned a) ->
                   outside (fp_of gaddr ((pA, 7176) :: O)) (bv_unsigned a) -> m4 a = m2 a).
  { intros a Hc _ Ho. rewrite EU112 in Hc. apply PRES4; [exact Hc|].
    cbn [fp_of map fst snd outside] in Ho. destruct Ho as [Ho _]. lia. }
  destruct (HlawA Σ1 Σ1 c s1' m2 ((pA, 7176) :: O) (wz (sp_ - 112)) (wz TP_A) lo s1' m2 m4 ((pA, 7176) :: O) (wz (sp_ - 112))
              Henv2' ART2 (Z.le_refl _) Henv2' ART2 AGR4 WM4 MI4 ltac:(rewrite EU112; exact ST4)) as [Henv4a Fr4].
  pose proof (Lmono c s1' s1' m2 m4 sp (wz (sp_ - 112)) [] [] Fr4 ltac:(rewrite EU112; lia) (fun x H => H)) as Fr4'.
  assert (KP24 : keeps asegs Kx m2 m4).
  { apply (ib_keeps_rt gaddr env frame client RT Hlaws Σ1 O sp (sp_ - 112) Kx (gaddr pA + 8) 7168 m2 m4 c s1' KO).
    - exact HliveO.
    - intros iv Hiv. unfold disj_all in DJA. rewrite Forall_forall in DJA. pose proof (DJA iv Hiv) as D.
      cbn [disjoint_from] in D. lia.
    - lia.
    - exact PRES4.
    - exact Fr4'. }
  clear FR2 CELLS2 B8 B8m4 Z160 PW4 AGR4 BZ4.

  (* (3) memset's return to inflateReset's entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) mo2 _ _ c4 mat_stable_true HA4).
  { intros ms <-. exact (IA14_W3.ii14_w3 RT AF sp_ lo S (gaddr pS) nS (gaddr pA) gp (wz TP_A) ni ai ti no ao to p1 p2 Σ1
                   (wz IA14_RA_MEMSET) w0 w1 w2 f1 f2 f3 f4 f5 f6 f7 s9 w3 w4 w5 w6 jstate q0 jrest F4 fc2 m4
                   CTX BLK MI4 ART4 LOW1 ING1 INA1 CELLS4 GA4). }
  intros c5 HA5x.
  destruct (ASTA_unpack RT Σ1 _ _ c5 HA5x) as (ms5 & (m5 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13
                                                    & y14 & -> & MU5 & WM5 & MI5 & CELLS5 & GA5) & HA5).
  clear HA5x CELLS4 GA4.
  assert (WC5 : wclient [(S + 56, S + 64); (gaddr pA, gaddr pA + 168)] (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; right; right; left; exists (gaddr pS), nS; split; [exact ING1| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (gaddr pA), 7176. split; [exact INA1| lia]. }
  pose proof (ART_of_munch RT AF Σ1 m4 m5 _ lo ART4 LOW1 MU5 WM5 WC5) as ART5.
  pose proof (stk_wmono' m4 m5 _ _ ST4 WM5) as ST5.
  assert (FR5 : rw_cells asegs m5 (sp_ - 112) (ia14_saved j1 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (ZG_dview.rw_cells_agree asegs m4 m5 _ _ FR4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5);
      [lia| unfold ia14_saved; cbn [cells_size csize Nat.add]; lia| unfold ia14_saved; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (TL5 : rw_cells asegs m5 (gaddr pA + 7160) (ia_tail14 (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4))).
  { apply (ZG_dview.rw_cells_agree asegs m4 m5 _ _ TL4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5);
      [lia| unfold ia_tail14; cbn [cells_size csize Nat.add]; lia| unfold ia_tail14; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (MU5' : munch ((lo, bv_unsigned (wz (sp_ - 112))) :: fp_of gaddr ((pA, 7176) :: O)) m4 m5).
  { rewrite EU112. eapply munch_weaken; [| exact MU5]. intros x Hx. cbn [outside fp_of map fst snd] in Hx |- *.
    destruct Hx as (H1 & H2 & H3). pose proof (ib_outside_owned gaddr O _ x OWS H3) as H4. cbn [outside] in H4. repeat split; lia. }
  destruct (Lown c s1' m4 m5 ((pA, 7176) :: O) (wz (sp_ - 112)) (wz TP_A) lo Henv4a MU5' WM5 MI5) as [Henv5a Fr5].
  pose proof (Lmono c s1' s1' m4 m5 sp (wz (sp_ - 112)) [] [] Fr5 ltac:(rewrite EU112; lia) (fun x H => H)) as Fr5'.
  assert (KP45 : keeps asegs Kx m4 m5).
  { apply (disj_all_keeps asegs _ Kx m4 m5 MU5 WM5). apply ib_disj_cons; [eapply disj_all_shrink; [exact DJ| lia| lia]|].
    apply ib_disj_cons; [eapply disj_all_shrink; [exact DJA| lia| lia]| apply ib_disj_nil]. }
  clear FR4 TL4 MU5'.

  (* (4) inflateReset's entry to its __asan_memset *)
  assert (LOr : lo + 144 <= sp_ - 112) by lia.
  assert (SPHr : sp_ - 112 + 16 <= 2^47) by lia.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) mo2 _ _ c5 mat_stable_true HA5).
  { intros ms <-. exact (IR14_W1.ir14_w1 RT AF (sp_ - 112) lo S (gaddr pS) nS (gaddr pA) gp (wz TP_A) ni ai ti no ao to p1 p2 jrest
                   Σ1 (wz IA14_RA_IRESET) y1 y2 y3 (wz (S + 80)) (wz (S + 72)) y4 y5 y6 y7 y8 y9 y10
                   (wz (gaddr pA)) (wz (S + 56)) (wz (-2)) (wz (gaddr pA + 8)) (wz SHB) (shz (S + 72)) (shz (S + 80))
                   (shz (S + 56)) (shz (S + 64)) (wz 31) y11 y12 y13 y14 F4 fc2 m5
                   LOr G_LOS SPHr S0 S8 RS3 RS4 RG1 RG2 BLK ST5 (af_client_consts RT AF Σ1 m5 ART5) MI5 ART5 LOW1 ING1 INA1
                   CELLS5 GA5). }
  intros c6 HA6x.
  destruct (ASTA_unpack RT Σ1 _ _ c6 HA6x) as (ms6 & (m6 & jr & j20 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11
                                                    & z12 & -> & MU6 & WM6 & MI6 & ST6 & FRr6 & CELLS6 & GA6) & HA6).
  clear HA6x CELLS5 GA5.
  assert (WC6 : wclient [(sp_ - 112 - 144, sp_ - 112); (S, S + 112); (gaddr pA, gaddr pA + 168)] (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists (gaddr pS), nS; split; [exact ING1| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (gaddr pA), 7176. split; [exact INA1| lia]. }
  pose proof (ART_of_munch RT AF Σ1 m5 m6 _ lo ART5 LOW1 MU6 WM6 WC6) as ART6.
  assert (FR6 : rw_cells asegs m6 (sp_ - 112) (ia14_saved j1 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (ZG_dview.rw_cells_agree asegs m5 m6 _ _ FR5). apply (agree_iv_of_munch _ m5 m6 _ _ MU6);
      [lia| unfold ia14_saved; cbn [cells_size csize Nat.add]; lia| unfold ia14_saved; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (TL6 : rw_cells asegs m6 (gaddr pA + 7160) (ia_tail14 (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4))).
  { apply (ZG_dview.rw_cells_agree asegs m5 m6 _ _ TL5). apply (agree_iv_of_munch _ m5 m6 _ _ MU6);
      [lia| unfold ia_tail14; cbn [cells_size csize Nat.add]; lia| unfold ia_tail14; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (WRS6 : wr_at asegs m6 (S + 40) 16).
  { apply (wr_at_sub m6 S 112); [| lia| lia| lia]. apply (rw_cells_wr_at asegs m6 S _ 112 CELLS6). unfold ir14_strm3, zs_pub.
    cbn [cells_size csize app Nat.add]. lia. }
  assert (MU6' : munch ((lo, bv_unsigned (wz (sp_ - 112))) :: fp_of gaddr ((pA, 7176) :: O)) m5 m6).
  { rewrite EU112. eapply munch_weaken; [| exact MU6]. intros x Hx. cbn [outside fp_of map fst snd] in Hx |- *.
    destruct Hx as (H1 & H2 & H3). pose proof (ib_outside_owned gaddr O _ x OWS H3) as H4. cbn [outside] in H4. repeat split; lia. }
  destruct (Lown c s1' m5 m6 ((pA, 7176) :: O) (wz (sp_ - 112)) (wz TP_A) lo Henv5a MU6' WM6 MI6) as [Henv6a Fr6].
  pose proof (Lmono c s1' s1' m5 m6 sp (wz (sp_ - 112)) [] [] Fr6 ltac:(rewrite EU112; lia) (fun x H => H)) as Fr6'.
  assert (KP56 : keeps asegs Kx m5 m6).
  { apply (disj_all_keeps asegs _ Kx m5 m6 MU6 WM6). apply ib_disj_cons; [eapply disj_all_shrink; [exact DJs| lia| lia]|].
    apply ib_disj_cons; [eapply disj_all_shrink; [exact DJ| lia| lia]|].
    apply ib_disj_cons; [eapply disj_all_shrink; [exact DJA| lia| lia]| apply ib_disj_nil]. }
  clear FR5 TL5 MU6'.

  (* __asan_memset(&strm->total_out, 0, 16) *)
  assert (CHK2 : checked_dst RT Σ1 m6 (wz (sp_ - 112 - 144)) (S + 40) 16).
  { split; [intros _; split; [exact (acc_sub asegs m6 (gaddr pS) nS (S + 40) 16
                                       (proj2 (af_acc_live RT AF Σ1 m6 (gaddr pS) nS ART6 ING1)) ltac:(lia) ltac:(lia))
                             | left; exists (gaddr pS), nS; split; [exact ING1| lia]]|].
    split; [intros k Hk; rewrite EU256; right; right; left; exists (gaddr pS), nS; split; [exact ING1| lia]| exact WRS6]. }
  assert (CALL2 : call_ok RT Σ1 m6 (wz (sp_ - 112 - 144)) lo).
  { unfold call_ok. rewrite EU256. split; [exact ST6|]. split; [exact LOW1|]. unfold RT_STACK, USTACK_TOP.
    split; [lia|]. split; [lia|]. clear - SPA. subst sp_. Z.div_mod_to_equations. lia. }
  destruct (asta_unpin RT Σ1 (fun _ => True) mo2 _ c6 HA6) as [_ Ho6].
  apply (implMA_rt RT nstep Hnobs _ _ _ _ (fun _ => True) mo2 c6 HA6); [| exact Ho6].
  eapply cps_conseq.
  { exact (MEMSETA Σ1 (pin (fun _ => True) mo2) (wz IA14_IRESET_RA_MEMSET) (wz (sp_ - 112 - 144)) gp (wz TP_A) z1 z2 z3
             (wz (gaddr pA)) (wz (gaddr pA + 8)) (wz (S + 40)) (wz 0) (wz 16) z4 z5 z6 z7 z8
             (wz (gaddr pA + 16)) (shz (gaddr pA + 8)) (wz S) (wz (gaddr pA + 8)) (wz SHB) (shz (S + 64)) (shz (S + 72))
             (shz (S + 56)) (shz (gaddr pA + 68)) (wz (gaddr pA)) z9 z10 z11 z12 F4 fc2 m6 (S + 40) 16 (Z_to_bv 8 0) lo
             (pin_fdfs_only _ mo2 fdfs_only_true) (pin_mat_stable _ mo2 mat_stable_true) eq_refl eq_refl eq_refl
             ltac:(lia) ltac:(lia) CHK2 ART6 MI6 CALL2). }
  { intros c0 H0. exact H0. }
  intros c7 Hpost7. exists Σ1. eexists. split; [exact Hpost7|].
  destruct (ASTA_unpack RT Σ1 _ _ c7 Hpost7) as (ms7 & (m7 & RS7 & (ART7 & MI7 & WM7 & ST7) & PRES7 & BZ7) & HA7).
  clear Hpost7.
  destruct RS7 as (u0 & u1 & u2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & u3 & u4 & u5 & u6 & F7 & ->).
  rewrite EU256 in ST7, PRES7.
  rewrite ib14_ret_imemset in HA7.
  assert (PW7 : forall a : word, (fun x => aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ - 112 - 144) x
                                          /\ ~ (S + 40 <= x < S + 40 + 16)) (bv_unsigned a) -> m7 a = m6 a)
    by (intros a [H1 H2]; exact (PRES7 a H1 H2)).
  assert (FRr7 : rw_cells asegs m7 (sp_ - 112 - 144)
                   (ir14_saved jr (wz 31) (shz (S + 64)) (shz (S + 56)) (shz (S + 80)) (shz (S + 72)) (wz SHB)
                      (wz (gaddr pA + 8)) (wz (-2)) (wz (S + 56)) (wz (gaddr pA)) (wz (S + 72)) (wz (S + 80)) (wz IA14_RA_IRESET))).
  { apply (ZG_dview.rw_cells_agree asegs m6 m7 _ _ FRr6). apply (agree_iv_of_pw _ m6 m7 _ _ PW7);
      [lia| unfold ir14_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold ir14_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (FR7 : rw_cells asegs m7 (sp_ - 112) (ia14_saved j1 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (ZG_dview.rw_cells_agree asegs m6 m7 _ _ FR6). apply (agree_iv_of_pw _ m6 m7 _ _ PW7);
      [lia| unfold ia14_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold ia14_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (GA7 : rw_cells asegs m7 (gaddr pA) (ia14_scal (wz S) 16180 6 6 0 0 15 15 0)).
  { apply (ZG_dview.rw_cells_agree asegs m6 m7 _ _ GA6). apply (agree_iv_of_pw _ m6 m7 _ _ PW7);
      [lia| unfold ia14_scal; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold ia14_scal in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [right; right; left; exists (gaddr pA), 7176; split; [exact INA1| lia]| lia]. }
  assert (TL7 : rw_cells asegs m7 (gaddr pA + 7160) (ia_tail14 (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4))).
  { apply (ZG_dview.rw_cells_agree asegs m6 m7 _ _ TL6). apply (agree_iv_of_pw _ m6 m7 _ _ PW7);
      [lia| unfold ia_tail14; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold ia_tail14 in Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [right; right; left; exists (gaddr pA), 7176; split; [exact INA1| lia]| lia]. }
  assert (CELLS7 : rw_cells asegs m7 S (ir14_strm3 ni ai no ao 0 p1 p2 (gaddr pA) j20)).
  { unfold ir14_strm3, zs_pub in CELLS6 |- *. cbn [app] in CELLS6 |- *.
    lazymatch type of CELLS6 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?rest) =>
      change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: rest) with ([c1; c2; c3; c4; c5; c6; c7] ++ [c8; c9] ++ rest) in CELLS6 end.
    lazymatch goal with |- rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?rest) =>
      change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: rest) with ([c1; c2; c3; c4; c5; c6; c7] ++ [c8; c9] ++ rest) end.
    apply rw_cells_app in CELLS6. destruct CELLS6 as [Z1 Z23]. apply rw_cells_app in Z23. destruct Z23 as [_ Z3].
    cbn [cells_size csize Nat.add app] in Z3.
    apply rw_cells_app. split.
    { apply (ZG_dview.rw_cells_agree asegs m6 m7 _ _ Z1). apply (agree_iv_of_pw _ m6 m7 _ _ PW7); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (gaddr pS), nS; split; [exact ING1| lia]| lia]. }
    apply rw_cells_app. cbn [cells_size csize Nat.add app]. split.
    { apply ib14_zeros16; [exact BZ7| exact (wr_at_transport asegs m6 m7 _ _ WRS6 WM7)]. }
    apply (ZG_dview.rw_cells_agree asegs m6 m7 _ _ Z3). apply (agree_iv_of_pw _ m6 m7 _ _ PW7); [lia| cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (gaddr pS), nS; split; [exact ING1| lia]| lia]. }
  (* the env and the caller's frame across the memset: law_A_keep, at inflateInit2_'s frame *)
  assert (STr7 : stk asegs m7 lo (sp_ - 112)).
  { pose proof (stk_release asegs m7 lo (sp_ - 112 - 144) _ ST7 FRr7 ltac:(lia)) as X. unfold ir14_saved in X.
    cbn [cells_size csize Nat.add] in X. replace (sp_ - 112 - 144 + Z.of_nat 144) with (sp_ - 112) in X by lia. exact X. }
  assert (Henv6 : envA Σ1 c s1' m6 ((pA, 7176) :: O) (wz (sp_ - 112)) (wz TP_A) lo)
    by exact (conj Henv6a (conj eq_refl (conj Hlive2 (conj Hcl2 (conj Hcf2 Hbd2))))).
  assert (AGR7 : forall a : word, aclient (rt_live RT Σ1) (rt_frames RT Σ1) (bv_unsigned (wz (sp_ - 112))) (bv_unsigned a) ->
                   aclient (rt_live RT Σ1) (rt_frames RT Σ1) (bv_unsigned (wz (sp_ - 112))) (bv_unsigned a) ->
                   outside (fp_of gaddr ((pA, 7176) :: O)) (bv_unsigned a) -> m7 a = m6 a).
  { intros a Hc _ Ho. rewrite EU112 in Hc. apply PRES7.
    - apply (aclient_mono (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ - 112)); [exact Hc| auto| auto| lia].
    - cbn [fp_of map fst snd outside] in Ho. destruct Ho as [_ Ho]. pose proof (ib_outside_owned gaddr O _ _ OWS Ho) as H.
      cbn [outside] in H. lia. }
  destruct (HlawA Σ1 Σ1 c s1' m6 ((pA, 7176) :: O) (wz (sp_ - 112)) (wz TP_A) lo s1' m6 m7 ((pA, 7176) :: O) (wz (sp_ - 112))
              Henv6 ART6 (Z.le_refl _) Henv6 ART6 AGR7 WM7 MI7 ltac:(rewrite EU112; exact STr7)) as [Henv7a Fr7].
  pose proof (Lmono c s1' s1' m6 m7 sp (wz (sp_ - 112)) [] [] Fr7 ltac:(rewrite EU112; lia) (fun x H => H)) as Fr7'.
  assert (KP67 : keeps asegs Kx m6 m7).
  { apply (ib_keeps_rt gaddr env frame client RT Hlaws Σ1 O sp (sp_ - 112 - 144) Kx (S + 40) 16 m6 m7 c s1' KO).
    - exact HliveO.
    - intros iv Hiv. unfold disj_all in DJ. rewrite Forall_forall in DJ. pose proof (DJ iv Hiv) as D.
      cbn [disjoint_from] in D. lia.
    - lia.
    - exact PRES7.
    - exact Fr7'. }
  clear FRr6 FR6 GA6 TL6 CELLS6 PW7 BZ7 AGR7.

  (* (5) memset's return to inflateReset's return *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) mo2 _ _ c7 mat_stable_true HA7).
  { intros ms <-. exact (IR14_W2.ir14_w2 RT AF (sp_ - 112) lo S (gaddr pS) nS (gaddr pA) gp (wz TP_A) ni ai no ao p1 p2 j20
                   Σ1 (wz IA14_IRESET_RA_MEMSET) u0 u1 u2 (wz (S + 40)) g1 g2 g3 g4 g5 g6 g7 (wz (gaddr pA + 8)) u3 u4 u5 u6
                   jr (wz 31) (shz (S + 64)) (shz (S + 56)) (shz (S + 80)) (shz (S + 72)) (wz SHB) (wz (gaddr pA + 8))
                   (wz (-2)) (wz (S + 56)) (wz (gaddr pA)) (wz (S + 72)) (wz (S + 80)) (wz IA14_RA_IRESET)
                   (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4) F7 fc2 m7
                   LOr G_LOS SPHr S0 S8 RS3 RS4 RG1 RG2 BLK MI7 ART7 LOW1 ING1 INA1 ST7 FRr7 CELLS7 GA7 TL7). }
  intros c8 HA8x.
  destruct (ASTA_unpack RT Σ1 _ _ c8 HA8x) as (ms8 & (m8 & RS8 & MU8 & WM8 & MI8 & ST8 & CELLS8 & GA8 & TL8) & HA8).
  clear HA8x.
  destruct RS8 as (k0 & k1 & k2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & k3 & k4 & k5 & k6 & F8 & ->).
  assert (WC8 : wclient [(sp_ - 112 - 144, sp_ - 112); (S, S + 112); (gaddr pA, gaddr pA + 168); (gaddr pA + 7160, gaddr pA + 7168)]
                  (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists (gaddr pS), nS; split; [exact ING1| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists (gaddr pA), 7176; split; [exact INA1| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (gaddr pA), 7176. split; [exact INA1| lia]. }
  pose proof (ART_of_munch RT AF Σ1 m7 m8 _ lo ART7 LOW1 MU8 WM8 WC8) as ART8.
  assert (FR8 : rw_cells asegs m8 (sp_ - 112) (ia14_saved j1 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (ZG_dview.rw_cells_agree asegs m7 m8 _ _ FR7). apply (agree_iv_of_munch _ m7 m8 _ _ MU8);
      [lia| unfold ia14_saved; cbn [cells_size csize Nat.add]; lia| unfold ia14_saved; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (MU8' : munch ((lo, bv_unsigned (wz (sp_ - 112))) :: fp_of gaddr ((pA, 7176) :: O)) m7 m8).
  { rewrite EU112. eapply munch_weaken; [| exact MU8]. intros x Hx. cbn [outside fp_of map fst snd] in Hx |- *.
    destruct Hx as (H1 & H2 & H3). pose proof (ib_outside_owned gaddr O _ x OWS H3) as H4. cbn [outside] in H4. repeat split; lia. }
  destruct (Lown c s1' m7 m8 ((pA, 7176) :: O) (wz (sp_ - 112)) (wz TP_A) lo Henv7a MU8' WM8 MI8) as [Henv8a Fr8].
  pose proof (Lmono c s1' s1' m7 m8 sp (wz (sp_ - 112)) [] [] Fr8 ltac:(rewrite EU112; lia) (fun x H => H)) as Fr8'.
  assert (KP78 : keeps asegs Kx m7 m8).
  { apply (disj_all_keeps asegs _ Kx m7 m8 MU8 WM8). apply ib_disj_cons; [eapply disj_all_shrink; [exact DJs| lia| lia]|].
    apply ib_disj_cons; [eapply disj_all_shrink; [exact DJ| lia| lia]|].
    apply ib_disj_cons; [eapply disj_all_shrink; [exact DJA| lia| lia]|].
    apply ib_disj_cons; [eapply disj_all_shrink; [exact DJA| lia| lia]| apply ib_disj_nil]. }
  clear FR7 MU8'.

  (* (6) inflateReset's return to inflateInit2_'s: the contract's post *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) mo2 _ _ c8 mat_stable_true HA8).
  { intros ms <-. exact (IA14_Ret.ii14_ret sp_ lo gp (wz TP_A) (wz IA14_RA_IRESET) k0 k1 k2 (wz (S + 80)) (wz (S + 72))
                   d1 d2 d3 d4 d5 d6 d7 (wz (gaddr pA)) (wz (S + 56)) (wz (-2)) (wz (gaddr pA + 8)) (wz SHB) (shz (S + 72))
                   (shz (S + 80)) (shz (S + 56)) (shz (S + 64)) (wz 31) k3 k4 k5 k6
                   j1 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra F8 fc2 m8 G_LO' G_LOS G_SPH MI8 ST8 FR8). }
  intros c9 HA9. exists Σ1.
  destruct (asta_unpin RT Σ1 (fun _ => True) mo2 _ c9 HA9) as [HA9' _].
  assert (ZRI : IInstance.zriG asegs ZA_ZCALLOC ZA_ZCFREE gaddr m8 S pA).
  { unfold ir14_strm4 in CELLS8. apply rw_cells_app in CELLS8 as [_ PRIV8].
    assert (REP : gi_repG asegs ZA_ZCALLOC ZA_ZCFREE m8 S (gaddr pA)).
    { split.
      - exists (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (repeat (Z_to_bv 8 0) 4).
        split; [exact (ia14_post_recast asegs m8 S (gaddr pA) GA8)
               | exact (ia14_tail_recast asegs m8 (gaddr pA) (wz 0) (repeat (Z_to_bv 8 0) 4) TL8)].
      - exists (le4 (wz 0) ++ firstn 4 j20), (skipn 12 j20). exact PRIV8. }
    exact REP. }
  split; [| split; [exact FRS1| split; [exact CR1| split; [exact SP1| split; [exact VS1| split; [exact LV1|
    exact (live_keep_perm_r _ _ _ _ _ _ (Permutation_cons_append O (pA, 7176)) LK1)]]]]]].
  apply (asta_mono RT Σ1 (fun _ => True) _ _ c9 HA9'). intros ms (RS9 & ST9).
  destruct RS9 as (o0 & o1 & o2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & o3 & o4 & o5 & o6 & F9 & ->).
  destruct (stk_split asegs m8 lo (sp_ - 112) sp_ ST9 ltac:(lia)) as [_ STK9].
  pose proof (Lpop c s1' m8 ((pA, 7176) :: O) sp (wz (sp_ - 112)) (wz TP_A) lo s m O Henv8a Henv0
                ltac:(rewrite EU112; lia) ltac:(rewrite EU112; exact STK9)) as Henv9.
  pose proof (Lperm c s1' m8 ((pA, 7176) :: O) (O ++ [(pA, 7176)]) sp (wz TP_A) lo (Permutation_cons_append O (pA, 7176)) Henv9)
    as Henv10.
  unfold ir14_strm4 in CELLS8. apply rw_cells_app in CELLS8 as [PUB8 _].
  split.
  - unfold gz_post. exists o0, o1, o2, (wz 0), h1, h2, h3, h4, h5, h6, h7, o3, o4, o5, o6, F9, fc2, m8.
    split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
    cbv beta iota. change (IInstance.iblocks pA) with [(pA, 7176)].
    split.
    { split; [exact Henv10|]. split; [reflexivity|]. split.
      - apply Forall_app. split; [exact HliveO| apply Forall_cons; [exact INA1| apply Forall_nil]].
      - split; [exact Hcl2| split; [exact Hcf2| rewrite length_app; cbn [length] in Hbd2 |- *; clear - Hbd2; lia]]. }
    split.
    { exact (Ltrans _ _ _ _ _ _ _ _ _ Fr1 (Ltrans _ _ _ _ _ _ _ _ _ Fr2 (Ltrans _ _ _ _ _ _ _ _ _ Fr4'
               (Ltrans _ _ _ _ _ _ _ _ _ Fr5' (Ltrans _ _ _ _ _ _ _ _ _ Fr6' (Ltrans _ _ _ _ _ _ _ _ _ Fr7' Fr8')))))). }
    split.
    { exact (keeps_trans asegs Kx m m1 m8 KP01 (keeps_trans asegs Kx m1 m2 m8 KP12 (keeps_trans asegs Kx m2 m4 m8 KP24
               (keeps_trans asegs Kx m4 m5 m8 KP45 (keeps_trans asegs Kx m5 m6 m8 KP56
               (keeps_trans asegs Kx m6 m7 m8 KP67 KP78)))))). }
    exists pA. split; [reflexivity|].
    split; [apply bv_eq; vm_compute; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exists p1, p2; exact PUB8|].
    split; [exact ZRI|].
    try change (IInstance.iblocks pA) with [(pA, 7176)]. cbn [fp_of map fst snd].
    split; [split; [apply Forall_nil| exact I]|].
    split; [apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]|].
    apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. exact DpA.
  - cbn [ms_mem]. split; [exact ART8| split; [exact MI8| exact ST9]].
Qed.

End Bridge14L.
