(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA Zlib_iface ZA_env.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout D_defs D_kit I_lift Zh_kit I_lkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Zg_dend2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzIB Require Import IA_Kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzIB Require IA_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB RtCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzDeflCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Zrd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzZrdB GzDeflB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section DEndA.
Context {St Cl DS IS : Type}.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable gops : gz_ops (@M St) gptr DS IS.
Variable dinv : deflate_state -> Prop.
Local Notation zrdI := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation dblocksI := (dblocksA ds dw dp dh db).

(** GzW/DInstance's [gd_end_of] over the projections, with the instance's free *)
Definition gd_end_ofA (d : DS) : @M St Z :=
  mbind (gfree gops (Some (db d))) (fun _ =>
  mbind (gfree gops (Some (dh d))) (fun _ =>
  mbind (gfree gops (Some (dp d))) (fun _ =>
  mbind (gfree gops (Some (dw d))) (fun _ =>
  mbind (gfree gops (Some (ds d))) (fun _ =>
  mret (if ds_status (dx d) =? BUSY_STATE then Z_DATA_ERROR else Z_OK)))))).

Hypothesis GEND : forall d, gd_end gops d = gd_end_ofA d.

Variable env : Cl -> St -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (cpc_of cstack_of : gz_callee -> Z).
Variable cfk_of : gz_callee -> nat.
Hypothesis Hcpcf : cpc_of CFree = e_free.
Hypothesis CPCE : cpc_of CDeflateEnd = Zg_dend2A.ZA_DEFLATE_END.
Hypothesis STKE : 0x20000 <= cstack_of CDeflateEnd.
Hypothesis STKF : cstack_of CFree + 80 <= 0x20000.
Hypothesis Hlaws : env_laws bsegs gaddr env frame client.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of gaddr O).
Hypothesis FREEA : free_specA gops gaddr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
(** the model's fact at [dinv] (at the instance [dinvq]: dwf's [df_status]) *)
Hypothesis DE_CHK : forall x, dinv x -> deflateStateCheck x = false.

(** the stream's shadow from its home chunk (as GzDeflB's ENV_DENV) *)
Lemma zsh_home : forall (Σ : rts RT) (m : mem) q n S, ART RT Σ m -> In (q, n) (rt_live RT Σ) ->
  q <= S -> S + 112 <= q + n -> S mod 8 = 0 -> 0 < S -> zsh bsegs m S 14.
Proof.
  intros Σ m q n S HA HIn Q1 Q2 SA S0.
  pose proof (af_live_range RT AF Σ m _ _ HA HIn) as (P0 & PE & _).
  pose proof (af_sp0_range RT AF Σ m HA) as (_ & SP0U).
  destruct (af_acc_live RT AF Σ m _ _ HA HIn) as (_ & ACC).
  unfold STACK_WIN in PE.
  apply zsh_of_acc; [exact SA| lia| unfold USTACK_TOP, UTOP in SP0U; cbn; lia|].
  unfold acc in ACC |- *. intros i Hi. cbn in Hi.
  destruct (ACC (S - q + i) ltac:(lia)) as (bb & B1 & B2). exists bb.
  replace (S + i) with (q + (S - q + i)) by lia. exact (conj B1 B2).
Qed.

Lemma owned_in_app_l : forall (O X : list (gptr * Z)) W, owned_in gaddr O W -> owned_in gaddr (O ++ X) W.
Proof.
  intros O X W H. unfold owned_in in *. refine (Forall_impl _ _ H). intros iv (lo' & hi' & Hin & L1 & H1).
  exists lo', hi'. split; [unfold fp_of in *; rewrite map_app; apply in_or_app; left; exact Hin| split; assumption].
Qed.

Theorem gA_dend_cspecA : dend_cspecA gops gaddr (fun b => zrdI b) dblocksI env frame cl_live cl_frames RT nstep
  cpc_of cstack_of cfk_of.
Proof.
  unfold dend_cspecA, call_contract_A.
  intros O S ni ai ti no ao to d b p1 p2 Kx DJ OWS SEPI S0 S8 IPOS.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf.
  intros Henv (ZH & ZR & -> & KO) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  rewrite GEND. unfold gd_end_ofA.
  rewrite CPCE in HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd). subst tp.
  pose proof Hcall as (ST0 & LOW & LOR & SPT & SPA).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Hlive as HL2. apply Forall_app in HL2. destruct HL2 as [HliveO HliveB].
  destruct (IA_Bridge.ib_owned_chunk gaddr O S OWS) as (pS & nS & HpS & G1 & G2).
  assert (ING : In (gaddr pS, nS) (rt_live RT Σ)) by (rewrite Forall_forall in HliveO; exact (HliveO (pS, nS) HpS)).
  (* zrdA's facts: the private cells, DST, dinv *)
  pose proof ZR as ZR'. unfold zrdA, zrdfA_of, zrdA_of in ZR'. cbv zeta in ZR'.
  destruct ZR' as (((p3 & resv & PR) & DSTd & DI) & _).
  set (L := dlayI ds dw dp dh db S d) in *.
  set (sa := dx d) in *.
  set (z := zstrm_of_cs (ds_strm sa)).
  pose proof (st_lay _ _ _ _ _ _ DSTd) as LAY.
  destruct (st_A _ _ _ _ _ _ DSTd) as (h1 & h2 & h3 & h4 & h5 & GA).
  assert (STAT : ds_status sa = 42 \/ ds_status sa = 57 \/ ds_status sa = 69 \/ ds_status sa = 73 \/ ds_status sa = 91
                 \/ ds_status sa = 103 \/ ds_status sa = 113 \/ ds_status sa = 666)
    by exact (Zg_dend2A.state_check_cases sa (DE_CHK sa DI)).
  assert (CELLS : rw_cells bsegs m S (Zg_dend2A.strm_cells z p1 p2 p3 resv ni ai ti no ao to (Z_drep.dl_As L))).
  { unfold Zg_dend2A.strm_cells. apply Zh_kit.rw_cells_app. split.
    - unfold zs_head in ZH. exact ZH.
    - unfold zs_priv_cells in PR. cbn in PR |- *. exact PR. }
  (* the layout's bounds *)
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R. pose proof (af_sp0_win RT AF Σ m HART) as SP0W.
  pose proof (af_live_range RT AF Σ m (gaddr pS) nS HART ING) as (Sg0 & SgR & SgI).
  assert (INs : In (Z_drep.dl_As L, 5968) (rt_live RT Σ)).
  { rewrite Forall_forall in HliveB. exact (HliveB (ds d, 5968) (or_introl eq_refl)). }
  pose proof (af_live_range RT AF Σ m _ _ HART INs) as (As0 & AsR & _).
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  unfold STACK_WIN, USTACK_TOP, UTOP in *.
  assert (LO : lo + 0x20000 <= sp_) by lia.
  assert (LOS : 0x7fff7f800000 <= lo) by lia.
  assert (SPH : sp_ + 16 <= 2^47) by lia.
  assert (SLO : S + 112 <= lo) by lia.
  assert (AsLO : Z_drep.dl_As L + 5968 <= lo) by lia.
  assert (ZS : zsh bsegs m S 14) by (apply (zsh_home Σ m (gaddr pS) nS S HART ING); lia).
  assert (EU64 : bv_unsigned (wz (sp_ + -64)) = sp_ + -64) by (apply unsigned_lit; lia).

  (* the prologue and the state check (dend_w1a, dend_w1j), up to free(pending) (dend_w1b) *)
  apply (implMA_bindK nstep Hnobs).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. exact (Zg_dend2A.dend_w1a RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa z p1 p2 p3 resv ni ai ti no ao to
                   LO LOS SPH LAY eq_refl SLO AsLO STAT Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 F
                   fc m h1 h2 h3 h4 h5 ST0 (af_client_consts RT AF Σ m HART) MI HART LOW INs CELLS ZS GA). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1 & GA1) & HA1).
  clear HA1x.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HART LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil].
    intros x Hx. left. cbn in Hx |- *. try unfold USTACK_TOP. try unfold UTOP. lia. }
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ c1 Hms HA1).
  { intros ms <-. exact (Zg_dend2A.dend_w1j sp_ S gp (wz TP_A) s7 s8 s9 s10 s11 sa STAT ra t0 t1 t2 a4 a5 a6 a7 s2 s6 t3 t4 t5 t6
                   F fc m1 MI1). }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ _ _ c2 HA2x) as (ms2 & (x13a & x14a & ->) & HA2). clear HA2x.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ c2 Hms HA2).
  { intros ms <-. exact (Zg_dend2A.dend_w1b RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa z p1 p2 p3 resv ni ai ti no ao to
                   LO LOS SPH LAY eq_refl SLO AsLO STAT Σ ra t0 t1 t2 x13a x14a a5 a6 a7 s2 s6 t3 t4 t5 t6
                   F fc m1 h1 h2 h3 h4 h5 MI1 ART1 INs CELLS1 ZS1 GA1). }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σ _ _ c3 HA3x) as (ms3 & (x13b & ->) & HA3). clear HA3x.

  (* the frame push: env at sp - 64 *)
  assert (MU1' : munch ((lo, sp_) :: fp_of gaddr (O ++ dblocksI d)) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [H1 _].
    split; [lia| exact I]. }
  destruct (Lown c s m m1 (O ++ dblocksI d) sp (wz TP_A) lo Henv0 MU1' WM1 MI1) as [_ Fr1].
  assert (Henv1a : env c s m1 (O ++ dblocksI d) (wz (sp_ + -64)) (wz TP_A) lo).
  { apply (Lpush c s m m1 (O ++ dblocksI d) sp (wz (sp_ + -64)) (wz TP_A) lo Henv0); [rewrite EU64; lia| exact MU1'| exact WM1| exact MI1]. }
  set (O4 := O ++ [(ds d, 5968); (dw d, 65536); (dp d, 65536); (dh d, 65536)]).
  assert (EO5 : O ++ dblocksI d = O4 ++ (db d, 65536) :: []).
  { unfold O4, dblocksA. rewrite <- app_assoc. reflexivity. }
  rewrite EO5 in Henv1a, Hlive, Hbd.

  (* free(pending) *)
  pose proof (FREEA O4 [] (db d) 65536) as FC1. unfold call_contract_Au in FC1. rewrite Hcpcf in FC1.
  eapply implMA_mono.
  { eapply FC1. 16: exact HA3.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold Zg_dend2A.DEND_RA1; lia). unfold Zg_dend2A.DEND_RA1, ALLOC_RAS. cbn.
      repeat (first [ left; reflexivity | right ]).
    - exact (conj Henv1a (conj eq_refl (conj Hlive (conj Hcl (conj Hcf Hbd))))).
    - reflexivity.
    - constructor.
    - rewrite EU64. lia.
    - rewrite EU64. clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [exact LOW|].
      split; [cbn; try unfold RT_STACK; try unfold USTACK_TOP; try unfold UTOP; lia|].
      split; [cbn; try unfold RT_STACK; try unfold USTACK_TOP; try unfold UTOP; lia|].
      clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - rewrite EU64. lia.
    - lia.
    - exact Hcr.
    - exact Hlv. }
  intros u1 sA cfA (ΣA & HCA & FRSA & CRA & SPA0 & VSA & LVA & LKA). cbv beta.
  destruct (ASTA_unpack RT ΣA _ _ cfA HCA) as (msA & (HpostA & HaftA) & HCA'). clear HCA.
  unfold gz_post in HpostA.
  destruct HpostA as (vA0 & vA1 & vA2 & eA0 & eA1 & eA2 & eA3 & eA4 & eA5 & eA6 & eA7 & wA3 & wA4 & wA5 & wA6 & FA & fcA & mA &
                      -> & HfcA & HenvA & HfrA & HkA & _).
  cbv beta in HenvA. rewrite app_nil_r in HenvA, HkA.
  cbn [ms_mem] in HaftA. destruct HaftA as (ARTA & MIA & STKA). rewrite EU64 in STKA.
  pose proof HenvA as (HenvAa & _ & HliveA & HclA & HcfA & HbdA).
  assert (INsA : In (Z_drep.dl_As L, 5968) (rt_live RT ΣA)).
  { rewrite Forall_forall in HliveA. apply (HliveA (ds d, 5968)). unfold O4. apply in_or_app. right. left. reflexivity. }
  assert (INGA : In (gaddr pS, nS) (rt_live RT ΣA)).
  { rewrite Forall_forall in HliveA. apply (HliveA (pS, nS)). unfold O4. apply in_or_app. left. exact HpS. }
  assert (CELLSA : rw_cells bsegs mA S (Zg_dend2A.strm_cells z p1 p2 p3 resv ni ai ti no ao to (Z_drep.dl_As L))).
  { eapply ii_keeps_cells; [exact CELLS1| exact HkA| exact (IA_Bridge.ib_in_fp gaddr O4 pS nS ltac:(unfold O4; apply in_or_app; left; exact HpS))| lia|].
    unfold Zg_dend2A.strm_cells, zs_pub. cbn [cells_size csize Nat.add app]. lia. }
  assert (GAA : rw_cells bsegs mA (Z_drep.dl_As L) (Z_drep.dsA_cells L sa h1 h2 h3 h4 h5)).
  { eapply ii_keeps_cells; [exact GA1| exact HkA|
      exact (IA_Bridge.ib_in_fp gaddr O4 (ds d) 5968 ltac:(unfold O4; apply in_or_app; right; left; reflexivity))| apply Z.le_refl|].
    change (Z_drep.dl_As L) with (gaddr (ds d)). unfold Z_drep.dsA_cells. cbn [cells_size csize Nat.add app]. lia. }
  assert (ZSA : zsh bsegs mA S 14) by (apply (zsh_home ΣA mA (gaddr pS) nS S ARTA INGA); lia).
  assert (FRA : rw_cells bsegs mA (sp_ + -64) (Zg_dend2A.dend_saved s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs m1 mA _ _ FR1). intros yq Hyq. unfold Zg_dend2A.dend_saved in Hyq.
    cbn [cells_size csize Nat.add] in Hyq.
    apply (Labove c s sA m1 mA (wz (sp_ + -64)) [] yq HfrA); [rewrite EU64; lia| exact I]. }

  (* dend_w2, up to free(head) *)
  pose proof (asta_pin RT ΣA _ _ cfA HCA') as HCA2. set (moA := cfg_model cfA) in HCA2.
  apply (implMA_bindK nstep Hnobs).
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ ΣA (fun _ => True) moA _ _ cfA mat_stable_true HCA2).
  { intros ms <-. exact (Zg_dend2A.dend_w2 RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa z p1 p2 p3 resv ni ai ti no ao to
                   LO LOS SPH LAY eq_refl SLO AsLO STAT ΣA vA0 vA1 vA2 eA0 eA1 eA2 eA3 eA4 eA5 eA6 eA7 wA3 wA4 wA5 wA6
                   FA fcA mA h1 h2 h3 h4 h5 MIA ARTA INsA CELLSA ZSA GAA). }
  intros cB1 HB1x.
  destruct (ASTA_unpack RT ΣA _ _ cB1 HB1x) as (msB1 & (x13c & ->) & HB1). clear HB1x.
  set (O3 := O ++ [(ds d, 5968); (dw d, 65536); (dp d, 65536)]).
  assert (EO4 : O4 = O3 ++ (dh d, 65536) :: []).
  { unfold O4, O3. rewrite <- app_assoc. reflexivity. }
  rewrite EO4 in HenvAa, HliveA, HbdA.
  pose proof (FREEA O3 [] (dh d) 65536) as FC2. unfold call_contract_Au in FC2. rewrite Hcpcf in FC2.
  eapply implMA_mono.
  { eapply FC2. 16: exact HB1.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold Zg_dend2A.DEND_RA2; lia). unfold Zg_dend2A.DEND_RA2, ALLOC_RAS. cbn.
      repeat (first [ left; reflexivity | right ]).
    - exact (conj HenvAa (conj eq_refl (conj HliveA (conj HclA (conj HcfA HbdA))))).
    - reflexivity.
    - constructor.
    - rewrite EU64. lia.
    - rewrite EU64. clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - exact HfcA.
    - exact (pin_fdfs_only _ moA fdfs_only_true).
    - exact (pin_mat_stable _ moA mat_stable_true).
    - exact ARTA.
    - unfold call_ok. rewrite EU64. split; [exact STKA|]. split; [rewrite SPA0; exact LOW|].
      split; [cbn; try unfold RT_STACK; try unfold USTACK_TOP; try unfold UTOP; lia|].
      split; [cbn; try unfold RT_STACK; try unfold USTACK_TOP; try unfold UTOP; rewrite ?SPA0; lia|].
      clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - rewrite EU64. unfold rt_ceil in *. rewrite ?FRSA, ?SPA0, ?VSA. lia.
    - rewrite FRSA. lia.
    - lia.
    - lia. }
  intros uB sB cfB (ΣB & HCB & FRSB & CRB & SPB0 & VSB & LVB & LKB). cbv beta.
  destruct (ASTA_unpack RT ΣB _ _ cfB HCB) as (msB & (HpostB & HaftB) & HCB'). clear HCB.
  unfold gz_post in HpostB.
  destruct HpostB as (vB0 & vB1 & vB2 & eB0 & eB1 & eB2 & eB3 & eB4 & eB5 & eB6 & eB7 & wB3 & wB4 & wB5 & wB6 & FB & fcB & mB &
                      -> & HfcB & HenvB & HfrB & HkB & _).
  cbv beta in HenvB. rewrite app_nil_r in HenvB, HkB.
  cbn [ms_mem] in HaftB. destruct HaftB as (ARTB & MIB & STKB). rewrite EU64 in STKB.
  pose proof HenvB as (HenvBa & _ & HliveB2 & HclB & HcfB & HbdB).
  assert (INsB : In (Z_drep.dl_As L, 5968) (rt_live RT ΣB)).
  { rewrite Forall_forall in HliveB2. apply (HliveB2 (ds d, 5968)). unfold O3. apply in_or_app. right. left. reflexivity. }
  assert (INGB : In (gaddr pS, nS) (rt_live RT ΣB)).
  { rewrite Forall_forall in HliveB2. apply (HliveB2 (pS, nS)). unfold O3. apply in_or_app. left. exact HpS. }
  assert (CELLSB : rw_cells bsegs mB S (Zg_dend2A.strm_cells z p1 p2 p3 resv ni ai ti no ao to (Z_drep.dl_As L))).
  { eapply ii_keeps_cells; [exact CELLSA| exact HkB| exact (IA_Bridge.ib_in_fp gaddr O3 pS nS ltac:(unfold O3; apply in_or_app; left; exact HpS))| lia|].
    unfold Zg_dend2A.strm_cells, zs_pub. cbn [cells_size csize Nat.add app]. lia. }
  assert (GAB : rw_cells bsegs mB (Z_drep.dl_As L) (Z_drep.dsA_cells L sa h1 h2 h3 h4 h5)).
  { eapply ii_keeps_cells; [exact GAA| exact HkB|
      exact (IA_Bridge.ib_in_fp gaddr O3 (ds d) 5968 ltac:(unfold O3; apply in_or_app; right; left; reflexivity))| apply Z.le_refl|].
    change (Z_drep.dl_As L) with (gaddr (ds d)). unfold Z_drep.dsA_cells. cbn [cells_size csize Nat.add app]. lia. }
  assert (ZSB : zsh bsegs mB S 14) by (apply (zsh_home ΣB mB (gaddr pS) nS S ARTB INGB); lia).
  assert (FRB : rw_cells bsegs mB (sp_ + -64) (Zg_dend2A.dend_saved s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs mA mB _ _ FRA). intros yq Hyq. unfold Zg_dend2A.dend_saved in Hyq.
    cbn [cells_size csize Nat.add] in Hyq.
    apply (Labove c sA sB mA mB (wz (sp_ + -64)) [] yq HfrB); [rewrite EU64; lia| exact I]. }
  pose proof (asta_pin RT ΣB _ _ cfB HCB') as HCB2. set (moB := cfg_model cfB) in HCB2.
  apply (implMA_bindK nstep Hnobs).
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ ΣB (fun _ => True) moB _ _ cfB mat_stable_true HCB2).
  { intros ms <-. exact (Zg_dend2A.dend_w3 RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa z p1 p2 p3 resv ni ai ti no ao to
                   LO LOS SPH LAY eq_refl SLO AsLO STAT ΣB vB0 vB1 vB2 eB0 eB1 eB2 eB3 eB4 eB5 eB6 eB7 wB3 wB4 wB5 wB6
                   FB fcB mB h1 h2 h3 h4 h5 MIB ARTB INsB CELLSB ZSB GAB). }
  intros cBs HBsx.
  destruct (ASTA_unpack RT ΣB _ _ cBs HBsx) as (msBs & (x13B & ->) & HBs). clear HBsx.
  set (O2 := O ++ [(ds d, 5968); (dw d, 65536)]).
  assert (EO3 : O3 = O2 ++ (dp d, 65536) :: []).
  { unfold O3, O2. rewrite <- app_assoc. reflexivity. }
  rewrite EO3 in HenvBa, HliveB2, HbdB.
  pose proof (FREEA O2 [] (dp d) 65536) as FCB. unfold call_contract_Au in FCB. rewrite Hcpcf in FCB.
  eapply implMA_mono.
  { eapply FCB. 16: exact HBs.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold Zg_dend2A.DEND_RA3; lia). unfold Zg_dend2A.DEND_RA3, ALLOC_RAS. cbn.
      repeat (first [ left; reflexivity | right ]).
    - exact (conj HenvBa (conj eq_refl (conj HliveB2 (conj HclB (conj HcfB HbdB))))).
    - reflexivity.
    - constructor.
    - rewrite EU64. lia.
    - rewrite EU64. clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - exact HfcB.
    - exact (pin_fdfs_only _ moB fdfs_only_true).
    - exact (pin_mat_stable _ moB mat_stable_true).
    - exact ARTB.
    - unfold call_ok. rewrite EU64. split; [exact STKB|]. split; [rewrite SPB0, SPA0; exact LOW|].
      split; [cbn; try unfold RT_STACK; try unfold USTACK_TOP; try unfold UTOP; lia|].
      split; [cbn; try unfold RT_STACK; try unfold USTACK_TOP; try unfold UTOP; rewrite ?SPB0, ?SPA0; lia|].
      clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - rewrite EU64. unfold rt_ceil in *. rewrite ?FRSB, ?SPB0, ?VSB, ?FRSA, ?SPA0, ?VSA. lia.
    - rewrite FRSB, FRSA. lia.
    - lia.
    - lia. }
  intros uC sC cfC (ΣC & HCC & FRSC & CRC & SPC0 & VSC & LVC & LKC). cbv beta.
  destruct (ASTA_unpack RT ΣC _ _ cfC HCC) as (msC & (HpostC & HaftC) & HCC'). clear HCC.
  unfold gz_post in HpostC.
  destruct HpostC as (vC0 & vC1 & vC2 & eC0 & eC1 & eC2 & eC3 & eC4 & eC5 & eC6 & eC7 & wC3 & wC4 & wC5 & wC6 & FC & fcC & mC &
                      -> & HfcC & HenvC & HfrC & HkC & _).
  cbv beta in HenvC. rewrite app_nil_r in HenvC, HkC.
  cbn [ms_mem] in HaftC. destruct HaftC as (ARTC & MIC & STKC). rewrite EU64 in STKC.
  pose proof HenvC as (HenvCa & _ & HliveC2 & HclC & HcfC & HbdC).
  assert (INsC : In (Z_drep.dl_As L, 5968) (rt_live RT ΣC)).
  { rewrite Forall_forall in HliveC2. apply (HliveC2 (ds d, 5968)). unfold O2. apply in_or_app. right. left. reflexivity. }
  assert (INGC : In (gaddr pS, nS) (rt_live RT ΣC)).
  { rewrite Forall_forall in HliveC2. apply (HliveC2 (pS, nS)). unfold O2. apply in_or_app. left. exact HpS. }
  assert (CELLSC : rw_cells bsegs mC S (Zg_dend2A.strm_cells z p1 p2 p3 resv ni ai ti no ao to (Z_drep.dl_As L))).
  { eapply ii_keeps_cells; [exact CELLSB| exact HkC| exact (IA_Bridge.ib_in_fp gaddr O2 pS nS ltac:(unfold O2; apply in_or_app; left; exact HpS))| lia|].
    unfold Zg_dend2A.strm_cells, zs_pub. cbn [cells_size csize Nat.add app]. lia. }
  assert (GAC : rw_cells bsegs mC (Z_drep.dl_As L) (Z_drep.dsA_cells L sa h1 h2 h3 h4 h5)).
  { eapply ii_keeps_cells; [exact GAB| exact HkC|
      exact (IA_Bridge.ib_in_fp gaddr O2 (ds d) 5968 ltac:(unfold O2; apply in_or_app; right; left; reflexivity))| apply Z.le_refl|].
    change (Z_drep.dl_As L) with (gaddr (ds d)). unfold Z_drep.dsA_cells. cbn [cells_size csize Nat.add app]. lia. }
  assert (ZSC : zsh bsegs mC S 14) by (apply (zsh_home ΣC mC (gaddr pS) nS S ARTC INGC); lia).
  assert (FRC : rw_cells bsegs mC (sp_ + -64) (Zg_dend2A.dend_saved s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs mB mC _ _ FRB). intros yq Hyq. unfold Zg_dend2A.dend_saved in Hyq.
    cbn [cells_size csize Nat.add] in Hyq.
    apply (Labove c sB sC mB mC (wz (sp_ + -64)) [] yq HfrC); [rewrite EU64; lia| exact I]. }
  pose proof (asta_pin RT ΣC _ _ cfC HCC') as HCC2. set (moC := cfg_model cfC) in HCC2.
  apply (implMA_bindK nstep Hnobs).
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ ΣC (fun _ => True) moC _ _ cfC mat_stable_true HCC2).
  { intros ms <-. exact (Zg_dend2A.dend_w4 RT AF sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa z p1 p2 p3 resv ni ai ti no ao to
                   LO LOS SPH LAY eq_refl SLO AsLO STAT ΣC vC0 vC1 vC2 eC0 eC1 eC2 eC3 eC4 eC5 eC6 eC7 wC3 wC4 wC5 wC6
                   FC fcC mC h1 h2 h3 h4 h5 MIC ARTC INsC CELLSC ZSC GAC). }
  intros cCs HCsx.
  destruct (ASTA_unpack RT ΣC _ _ cCs HCsx) as (msCs & (x13C & ->) & HCs). clear HCsx.
  set (O1 := O ++ [(ds d, 5968)]).
  assert (EO2 : O2 = O1 ++ (dw d, 65536) :: []).
  { unfold O2, O1. rewrite <- app_assoc. reflexivity. }
  rewrite EO2 in HenvCa, HliveC2, HbdC.
  pose proof (FREEA O1 [] (dw d) 65536) as FCC. unfold call_contract_Au in FCC. rewrite Hcpcf in FCC.
  eapply implMA_mono.
  { eapply FCC. 16: exact HCs.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold Zg_dend2A.DEND_RA4; lia). unfold Zg_dend2A.DEND_RA4, ALLOC_RAS. cbn.
      repeat (first [ left; reflexivity | right ]).
    - exact (conj HenvCa (conj eq_refl (conj HliveC2 (conj HclC (conj HcfC HbdC))))).
    - reflexivity.
    - constructor.
    - rewrite EU64. lia.
    - rewrite EU64. clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - exact HfcC.
    - exact (pin_fdfs_only _ moC fdfs_only_true).
    - exact (pin_mat_stable _ moC mat_stable_true).
    - exact ARTC.
    - unfold call_ok. rewrite EU64. split; [exact STKC|]. split; [rewrite SPC0, SPB0, SPA0; exact LOW|].
      split; [cbn; try unfold RT_STACK; try unfold USTACK_TOP; try unfold UTOP; lia|].
      split; [cbn; try unfold RT_STACK; try unfold USTACK_TOP; try unfold UTOP; rewrite ?SPC0, ?SPB0, ?SPA0; lia|].
      clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - rewrite EU64. unfold rt_ceil in *. rewrite ?FRSC, ?SPC0, ?VSC, ?FRSB, ?SPB0, ?VSB, ?FRSA, ?SPA0, ?VSA. lia.
    - rewrite FRSC, FRSB, FRSA. lia.
    - lia.
    - lia. }
  intros uD sD cfD (ΣD & HCD & FRSD & CRD & SPD0 & VSD & LVD & LKD). cbv beta.
  destruct (ASTA_unpack RT ΣD _ _ cfD HCD) as (msD & (HpostD & HaftD) & HCD'). clear HCD.
  unfold gz_post in HpostD.
  destruct HpostD as (vD0 & vD1 & vD2 & eD0 & eD1 & eD2 & eD3 & eD4 & eD5 & eD6 & eD7 & wD3 & wD4 & wD5 & wD6 & FD & fcD & mD &
                      -> & HfcD & HenvD & HfrD & HkD & _).
  cbv beta in HenvD. rewrite app_nil_r in HenvD, HkD.
  cbn [ms_mem] in HaftD. destruct HaftD as (ARTD & MID & STKD). rewrite EU64 in STKD.
  pose proof HenvD as (HenvDa & _ & HliveD2 & HclD & HcfD & HbdD).
  assert (INsD : In (Z_drep.dl_As L, 5968) (rt_live RT ΣD)).
  { rewrite Forall_forall in HliveD2. apply (HliveD2 (ds d, 5968)). unfold O1. apply in_or_app. right. left. reflexivity. }
  assert (INGD : In (gaddr pS, nS) (rt_live RT ΣD)).
  { rewrite Forall_forall in HliveD2. apply (HliveD2 (pS, nS)). unfold O1. apply in_or_app. left. exact HpS. }
  assert (CELLSD : rw_cells bsegs mD S (Zg_dend2A.strm_cells z p1 p2 p3 resv ni ai ti no ao to (Z_drep.dl_As L))).
  { eapply ii_keeps_cells; [exact CELLSC| exact HkD| exact (IA_Bridge.ib_in_fp gaddr O1 pS nS ltac:(unfold O1; apply in_or_app; left; exact HpS))| lia|].
    unfold Zg_dend2A.strm_cells, zs_pub. cbn [cells_size csize Nat.add app]. lia. }
  assert (GAD : rw_cells bsegs mD (Z_drep.dl_As L) (Z_drep.dsA_cells L sa h1 h2 h3 h4 h5)).
  { eapply ii_keeps_cells; [exact GAC| exact HkD|
      exact (IA_Bridge.ib_in_fp gaddr O1 (ds d) 5968 ltac:(unfold O1; apply in_or_app; right; left; reflexivity))| apply Z.le_refl|].
    change (Z_drep.dl_As L) with (gaddr (ds d)). unfold Z_drep.dsA_cells. cbn [cells_size csize Nat.add app]. lia. }
  assert (ZSD : zsh bsegs mD S 14) by (apply (zsh_home ΣD mD (gaddr pS) nS S ARTD INGD); lia).
  assert (FRD : rw_cells bsegs mD (sp_ + -64) (Zg_dend2A.dend_saved s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs mC mD _ _ FRC). intros yq Hyq. unfold Zg_dend2A.dend_saved in Hyq.
    cbn [cells_size csize Nat.add] in Hyq.
    apply (Labove c sC sD mC mD (wz (sp_ + -64)) [] yq HfrD); [rewrite EU64; lia| exact I]. }
  pose proof (asta_pin RT ΣD _ _ cfD HCD') as HCD2. set (moD := cfg_model cfD) in HCD2.
  apply (implMA_bindK nstep Hnobs).
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ ΣD (fun _ => True) moD _ _ cfD mat_stable_true HCD2).
  { intros ms <-. exact (Zg_dend2A.dend_w5 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa z p1 p2 p3 resv ni ai ti no ao to
                   LO LOS SPH LAY eq_refl SLO AsLO vD0 vD1 vD2 eD0 eD1 eD2 eD3 eD4 eD5 eD6 eD7 wD3 wD4 wD5 wD6
                   FD fcD mD MID CELLSD ZSD). }
  intros cDs HDsx.
  destruct (ASTA_unpack RT ΣD _ _ cDs HDsx) as (msDs & (x11D & -> & _) & HDs). clear HDsx.
  pose proof (FREEA O [] (ds d) 5968) as FCD. unfold call_contract_Au in FCD. rewrite Hcpcf in FCD.
  eapply implMA_mono.
  { eapply FCD. 16: exact HDs.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold Zg_dend2A.DEND_RA5; lia). unfold Zg_dend2A.DEND_RA5, ALLOC_RAS. cbn.
      repeat (first [ left; reflexivity | right ]).
    - exact (conj HenvDa (conj eq_refl (conj HliveD2 (conj HclD (conj HcfD HbdD))))).
    - reflexivity.
    - constructor.
    - rewrite EU64. lia.
    - rewrite EU64. clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - exact HfcD.
    - exact (pin_fdfs_only _ moD fdfs_only_true).
    - exact (pin_mat_stable _ moD mat_stable_true).
    - exact ARTD.
    - unfold call_ok. rewrite EU64. split; [exact STKD|]. split; [rewrite SPD0, SPC0, SPB0, SPA0; exact LOW|].
      split; [cbn; try unfold RT_STACK; try unfold USTACK_TOP; try unfold UTOP; lia|].
      split; [cbn; try unfold RT_STACK; try unfold USTACK_TOP; try unfold UTOP; rewrite ?SPD0, ?SPC0, ?SPB0, ?SPA0; lia|].
      clear - SPA. subst sp_. Z.div_mod_to_equations. lia.
    - rewrite EU64. unfold rt_ceil in *. rewrite ?FRSD, ?SPD0, ?VSD, ?FRSC, ?SPC0, ?VSC, ?FRSB, ?SPB0, ?VSB, ?FRSA, ?SPA0, ?VSA. lia.
    - rewrite FRSD, FRSC, FRSB, FRSA. lia.
    - lia.
    - lia. }
  intros u5 sE cfE (ΣE & HCE & FRSE & CRE & SPE0 & VSE & LVE & LKE). cbv beta.
  destruct (ASTA_unpack RT ΣE _ _ cfE HCE) as (msE & (HpostE & HaftE) & HCE'). clear HCE.
  unfold gz_post in HpostE.
  destruct HpostE as (vE0 & vE1 & vE2 & eE0 & eE1 & eE2 & eE3 & eE4 & eE5 & eE6 & eE7 & wE3 & wE4 & wE5 & wE6 & FE & fcE & mE &
                      -> & HfcE & HenvE & HfrE & HkE & _).
  cbv beta in HenvE. rewrite app_nil_r in HenvE, HkE.
  cbn [ms_mem] in HaftE. destruct HaftE as (ARTE & MIE & STKe5). rewrite EU64 in STKe5.
  pose proof HenvE as (HenvEa & _ & HliveE2 & HclE & HcfE & HbdE).
  assert (INGE : In (gaddr pS, nS) (rt_live RT ΣE)).
  { rewrite Forall_forall in HliveE2. exact (HliveE2 (pS, nS) HpS). }
  assert (CELLSE : rw_cells bsegs mE S (Zg_dend2A.strm_cells z p1 p2 p3 resv ni ai ti no ao to (Z_drep.dl_As L))).
  { eapply ii_keeps_cells; [exact CELLSD| exact HkE| exact (IA_Bridge.ib_in_fp gaddr O pS nS HpS)| lia|].
    unfold Zg_dend2A.strm_cells, zs_pub. cbn [cells_size csize Nat.add app]. lia. }
  assert (ZSE : zsh bsegs mE S 14) by (apply (zsh_home ΣE mE (gaddr pS) nS S ARTE INGE); lia).
  assert (FRE : rw_cells bsegs mE (sp_ + -64) (Zg_dend2A.dend_saved s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs mD mE _ _ FRD). intros yq Hyq. unfold Zg_dend2A.dend_saved in Hyq.
    cbn [cells_size csize Nat.add] in Hyq.
    apply (Labove c sD sE mD mE (wz (sp_ + -64)) [] yq HfrE); [rewrite EU64; lia| exact I]. }

  (* the kept intervals: off the stack frame, the stream's private part and the blocks *)
  assert (DJs : disj_all [(lo, sp_)] Kx) by exact (IA_Bridge.ib_kx_stack gaddr env frame client Hlaws c s m (O ++ dblocksI d) sp (wz TP_A) lo Kx Henv0 KO).
  assert (DJh : disj_all [(S + ZSTREAM_PUB, S + ZSTREAM_SIZE)] Kx).
  { unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [H _]. split; [exact H| exact I]. }
  assert (DJb : disj_all (fp_of gaddr (dblocksI d)) Kx).
  { unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [_ H]. exact H. }
  pose proof (IA_Bridge.ib_kx_free gaddr O (dblocksI d) sp Kx KO DJb) as KF.
  assert (KFX : forall X, Forall (fun iv : Z * Z => owned_in gaddr (O ++ X) [iv] \/ sp_ <= fst iv \/ snd iv <= fst iv) Kx).
  { intros X. refine (Forall_impl _ _ KF). intros iv [H|H]; [left; exact (owned_in_app_l O X [iv] H)| right; exact H]. }
  assert (KP01 : keeps bsegs Kx m m1).
  { apply (disj_all_keeps bsegs _ Kx m m1 MU1 WM1). apply IA_Bridge.ib_disj_cons; [eapply disj_all_shrink; [exact DJs| lia| lia]| apply IA_Bridge.ib_disj_nil]. }
  assert (KPA : keeps bsegs Kx m1 mA).
  { apply (IA_Bridge.ib_keeps_mix gaddr O4 sp_ Kx m1 mA (KFX _) HkA).
    intros x Hx. apply (Labove c s sA m1 mA (wz (sp_ + -64)) [] x HfrA); [rewrite EU64; lia| exact I]. }
  assert (KPB : keeps bsegs Kx mA mB).
  { apply (IA_Bridge.ib_keeps_mix gaddr O3 sp_ Kx mA mB (KFX _) HkB).
    intros x Hx. apply (Labove c sA sB mA mB (wz (sp_ + -64)) [] x HfrB); [rewrite EU64; lia| exact I]. }
  assert (KPC : keeps bsegs Kx mB mC).
  { apply (IA_Bridge.ib_keeps_mix gaddr O2 sp_ Kx mB mC (KFX _) HkC).
    intros x Hx. apply (Labove c sB sC mB mC (wz (sp_ + -64)) [] x HfrC); [rewrite EU64; lia| exact I]. }
  assert (KPD : keeps bsegs Kx mC mD).
  { apply (IA_Bridge.ib_keeps_mix gaddr O1 sp_ Kx mC mD (KFX _) HkD).
    intros x Hx. apply (Labove c sC sD mC mD (wz (sp_ + -64)) [] x HfrD); [rewrite EU64; lia| exact I]. }
  assert (KPE : keeps bsegs Kx mD mE).
  { apply (IA_Bridge.ib_keeps_mix gaddr O sp_ Kx mD mE ltac:(pose proof (KFX []) as K0; rewrite app_nil_r in K0; exact K0) HkE).
    intros x Hx. apply (Labove c sD sE mD mE (wz (sp_ + -64)) [] x HfrE); [rewrite EU64; lia| exact I]. }
  pose proof (Lmono c s sA m1 mA sp (wz (sp_ + -64)) [] [] HfrA ltac:(rewrite EU64; lia) (fun x H => H)) as FrA'.
  pose proof (Lmono c sA sB mA mB sp (wz (sp_ + -64)) [] [] HfrB ltac:(rewrite EU64; lia) (fun x H => H)) as FrB'.
  pose proof (Lmono c sB sC mB mC sp (wz (sp_ + -64)) [] [] HfrC ltac:(rewrite EU64; lia) (fun x H => H)) as FrC'.
  pose proof (Lmono c sC sD mC mD sp (wz (sp_ + -64)) [] [] HfrD ltac:(rewrite EU64; lia) (fun x H => H)) as FrD'.
  pose proof (Lmono c sD sE mD mE sp (wz (sp_ + -64)) [] [] HfrE ltac:(rewrite EU64; lia) (fun x H => H)) as FrE'.
  assert (STKF0 : stk bsegs mE (sp_ + -64) sp_).
  { pose proof (stk_of_rw_cells bsegs _ _ _ FRE) as (X1 & X2 & X3). split; [lia|]. split; [lia|].
    intros a Ha. apply X3. unfold Zg_dend2A.dend_saved. cbn [cells_size csize Nat.add]. lia. }
  pose proof (Lpop c sE mE O sp (wz (sp_ + -64)) (wz TP_A) lo s m (O ++ dblocksI d) HenvEa Henv0
                ltac:(rewrite EU64; lia) ltac:(rewrite EU64; exact STKF0)) as HenvEp.

  (* the epilogue: strm->state = NULL, the return code *)
  pose proof (asta_pin RT ΣE _ _ cfE HCE') as HC6. set (mo6 := cfg_model cfE) in HC6.
  eapply (implMA_ret_evt RT AF nstep _ _ _ ΣE (fun _ => True) mo6 _ _ cfE mat_stable_true HC6).
  { intros ms <-. exact (Zg_dend2A.dend_w6 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa z p1 p2 p3 resv ni ai ti no ao to
                   LO LOS SPH LAY eq_refl SLO AsLO STAT vE0 vE1 vE2 eE0 eE1 eE2 eE3 eE4 eE5 eE6 eE7 wE3 wE4 wE5 wE6
                   s6 s5 s4 s3 s2 s1 s0 ra FE fcE mE HfcE MIE STKe5 FRE CELLSE ZSE). }
  intros c6 HA6. exists ΣE.
  destruct (asta_unpin RT ΣE (fun _ => True) mo6 _ c6 HA6) as [HA6' _].
  rewrite app_nil_r in LKA, LKB, LKC, LKD, LKE.
  unfold O4, O3, O2, O1 in LKA, LKB, LKC, LKD.
  rewrite <- ?app_assoc in LKA, LKB, LKC, LKD. cbn [app] in LKA, LKB, LKC, LKD.
  split; [| split; [rewrite FRSE, FRSD, FRSC, FRSB, FRSA; reflexivity| split; [lia| split; [rewrite SPE0, SPD0, SPC0, SPB0, SPA0; reflexivity|
    split; [rewrite VSE, VSD, VSC, VSB, VSA; reflexivity| split; [lia| ]]]]]].
  2: { cbv beta. unfold dblocksA.
       exact (live_keep_trans _ _ _ _ _ _ _ LKA (live_keep_trans _ _ _ _ _ _ _ LKB (live_keep_trans _ _ _ _ _ _ _ LKC
                (live_keep_trans _ _ _ _ _ _ _ LKD LKE)))). }
  apply (asta_mono RT ΣE (fun _ => True) _ _ c6 HA6'). intros ms (m6 & RS6 & MU6 & WM6 & MI6 & ST6 & CELLS6).
  destruct RS6 as (u0 & uu1 & uu2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & u3 & u4 & uu5 & u6 & F6 & fc6 & ->).
  assert (MU6' : munch ((lo, sp_) :: fp_of gaddr O) mE m6).
  { eapply munch_weaken; [| exact MU6]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [H1 H2].
    pose proof (IA_Bridge.ib_outside_owned gaddr O _ x OWS H2) as H3. cbn [outside] in H3. unfold ZSTREAM_SIZE in H3.
    repeat split; lia. }
  destruct (Lown c sE mE m6 O sp (wz TP_A) lo HenvEp MU6' WM6 MI6) as [Henv6 Fr6x].
  assert (LOWE : rt_sp0 RT ΣE - 8388608 <= lo) by (rewrite SPE0, SPD0, SPC0, SPB0, SPA0; exact LOW).
  assert (ART6 : ART RT ΣE m6).
  { apply (ART_of_munch RT AF ΣE mE m6 _ lo ARTE LOWE MU6 WM6).
    apply wclient_cons; [intros x Hx; left; cbn in Hx |- *; try unfold USTACK_TOP; try unfold UTOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (gaddr pS), nS. split; [exact INGE| cbn in Hx |- *; lia]. }
  assert (KP6 : keeps bsegs Kx mE m6).
  { apply (disj_all_keeps bsegs _ Kx mE m6 MU6 WM6). apply IA_Bridge.ib_disj_cons; [eapply disj_all_shrink; [exact DJs| lia| lia]|].
    apply IA_Bridge.ib_disj_cons; [eapply disj_all_shrink; [exact DJh| unfold ZSTREAM_PUB; lia| unfold ZSTREAM_SIZE; lia]| apply IA_Bridge.ib_disj_nil]. }
  unfold Zg_dend2A.strm_cells in CELLS6. apply Zh_kit.rw_cells_app in CELLS6 as [PUB6 REST6].
  split.
  - unfold gz_post. exists u0, uu1, uu2, (wint (if ds_status sa =? BUSY_STATE then Z_DATA_ERROR else Z_OK)),
      g1, g2, g3, g4, g5, g6, g7, u3, u4, uu5, u6, F6, (Fcsr0.fcv fc6), m6.
    split; [rewrite <- ESP; reflexivity|]. split; [exact (Fcsr0.fc_ok fc6)|].
    cbv beta.
    split.
    { split; [exact Henv6|]. split; [reflexivity|]. split; [exact HliveE2|]. split; [exact HclE|]. split; [exact HcfE| exact HbdE]. }
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Fr1 (Ltrans _ _ _ _ _ _ _ _ _ FrA' (Ltrans _ _ _ _ _ _ _ _ _ FrB'
                   (Ltrans _ _ _ _ _ _ _ _ _ FrC' (Ltrans _ _ _ _ _ _ _ _ _ FrD' (Ltrans _ _ _ _ _ _ _ _ _ FrE' Fr6x))))))|].
    split; [exact (keeps_trans bsegs Kx m m1 m6 KP01 (keeps_trans bsegs Kx m1 mA m6 KPA (keeps_trans bsegs Kx mA mB m6 KPB
                   (keeps_trans bsegs Kx mB mC m6 KPC (keeps_trans bsegs Kx mC mD m6 KPD (keeps_trans bsegs Kx mD mE m6 KPE KP6))))))|].
    split; [unfold gzw, wint; reflexivity|].
    split; [unfold zs_head; exact PUB6|].
    destruct (rw_cells_forget bsegs m6 _ _ REST6) as (jj & Hj). exists jj.
    try unfold ZSTREAM_PUB. cbn [cells_size csize Nat.add app length zs_pub] in Hj |- *. exact Hj.
  - cbn [ms_mem]. split; [exact ART6| split; [exact MI6| exact ST6]].
Qed.

End DEndA.
