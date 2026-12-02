(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Prog ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2 Z_updwin_pure Z_infl_cost Z_infl_top_pure.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_infl_cost_bound.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_leave Z_infl_leave2 Z_updwin Z_inflate_glue Z_inflate_mem Z_inflate_top Z_infl_loop Zg_infl_defs Zg_inflate_glue Zg_inflate_mem Zg_inflate_top Zg_zlib_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate HarnessSmall RefZApi RefInflateSafeD RefInflateSafeTY RefInflateSafeTY2 RefInflateEqS RefInflateSafeS1
  RefInflateArmLib RefInflateSafeS2 RefInflate_runA RefUpdWin1 RefInflateRel RefInflateEqB InflateFrameIn ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit Zg_infl_defsA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA Z_infl_lvkitA Zg_infl_leaveA Zg_infl_leaveA1 Zg_infl_leaveA2
  Z_infl_proA5 Zg_infl_proA5 Zg_infl_loopA Zg_infl_armsA Z_updwA2 Zg_infl_defsA Zg_infl_ifaceA Zg_inflate_memA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Zg_inflate_topFL.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqU ZInflF ZInflRq ZSyncRel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_zriAF Zg_infl_ifaceF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

Lemma izs_of_pubA : forall (m : mem) L c z (p1 p2 : list byte),
  rw_cells bsegs m (il_S L) (zs_pub (il_NI L + ic_next_in c) (ic_avail_in c) (ic_total_in c) (il_NO L + ic_next_out c) (ic_avail_out c) (ic_total_out c) p1 p2) ->
  izq haII bsegs m L z -> zs_msg z = ic_msg c -> zs_adler z = ic_adler c -> izs haII bsegs m L c.
Proof.
  intros m L c z p1 p2 PUB (dt & p3 & resv & PRIV) E1 E2. exists p1, p2, dt, p3, resv.
  unfold izs_call_cells. apply (proj2 (rw_cells_app m _ _ _)). split; [exact PUB| rewrite <- E1, <- E2; exact PRIV].
Qed.

Lemma izs_to_pubA : forall (m : mem) L c, izs haII bsegs m L c ->
  (exists p1 p2, rw_cells bsegs m (il_S L) (zs_pub (il_NI L + ic_next_in c) (ic_avail_in c) (ic_total_in c) (il_NO L + ic_next_out c) (ic_avail_out c) (ic_total_out c) p1 p2))
  /\ izq haII bsegs m L (zstrm_of_icall c).
Proof.
  intros m L c (p1 & p2 & dt & p3 & resv & H). unfold izs_call_cells in H. apply (proj1 (rw_cells_app m _ _ _)) in H. destruct H as [H1 H2].
  split; [exists p1, p2; exact H1|]. exists dt, p3, resv. exact H2.
Qed.

Lemma is_window_blk_updw_core : forall s src e c, is_window_blk (updw_core s src e c) = is_window_blk s.
Proof. intros s src e c. pose proof (updw_core_shape s src e c) as E. cbv zeta in E. rewrite E. destruct s; reflexivity. Qed.
Lemma is_window_blk_fresh : forall s wb junk, is_window_blk (Z_updwin.s_fresh s wb junk) = Some wb.
Proof. intros s wb junk. destruct s; reflexivity. Qed.

Lemma w_r_mkW : forall s c r, w_r (mkW s c r) = r. Proof. reflexivity. Qed.
Lemma ichunks_unfold : forall L s, ichunks L s = match is_window_blk s with Some _ => [(il_Aw L, ZI_WIN)] | None => [] end ++ [(il_As L, ZI_SIZE)].
Proof. reflexivity. Qed.
Lemma w_s_mkW : forall s c r, w_s (mkW s c r) = s. Proof. reflexivity. Qed.
Lemma s_fresh_unfold : forall s (wb : ZProg.blk) junk,
  Z_updwin.s_fresh s wb junk = iset_window (iset_window_blk s (Some wb)) (iarr_u8_of (gwb junk) 0 32768).
Proof. reflexivity. Qed.

Lemma lvw_back : forall w', is_back (w_s (lv_w w')) = is_back (w_s w').
Proof.
  intros [s c r]. unfold Z_infl_leave.lv_w. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst].
  destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); reflexivity.
Qed.

Lemma updw_core_back : forall s src e copy, is_back (updw_core s src e copy) = is_back s.
Proof. intros s src e copy. pose proof (updw_core_shape s src e copy) as E. cbv zeta in E. rewrite E. destruct s; reflexivity. Qed.
Lemma s_blk_back : forall s wb junk src e copy,
  is_back (updw_core (iset_window (iset_window_blk s (Some wb)) (iarr_u8_of (Z_updwin_pure.gwb junk) 0 32768)) src e copy) = is_back s.
Proof. intros s wb junk src e copy. rewrite updw_core_back. destruct s; reflexivity. Qed.

(* the flush relation from compress's widened one, plus the reqwrap / reqbits facts *)
Lemma ICALLF_of : forall s1 s2, ICALL s1 s2 -> rq s2 = rq s1 -> ICALLF s1 s2.
Proof.
  intros s1 s2 (E & U & I1 & I2) RQ. unfold rq in RQ. injection RQ as R1 R2. unfold ICALLF.
  exact (conj E (conj U (conj I1 (conj I2 (conj R1 R2))))).
Qed.
Lemma PATIqF_of : forall s, PATIq s -> rq s = (5, 15) -> PATIqF s.
Proof.
  intros s (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & _) RQ. unfold rq in RQ. injection RQ as R1 R2. unfold PATIqF.
  exact (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 (conj P6 (conj P7 (conj P8 (conj R1 R2))))))))).
Qed.

Lemma PATIq_bk : forall s, PATIq s -> Z_zriA.bk_ok s.   (* B: PATIq carries bk_ok last *)
Proof. intros s (_ & _ & _ & _ & _ & _ & _ & _ & B). exact B. Qed.

Lemma rq_iset_window : forall s a, rq (iset_window s a) = rq s. Proof. intros s a. destruct s. reflexivity. Qed.
Lemma rq_iset_window_blk : forall s b, rq (iset_window_blk s b) = rq s. Proof. intros s b. destruct s. reflexivity. Qed.
(* the leave state of the main loop keeps the entry state's reqwrap / reqbits *)
Lemma rq_loop_leave : forall s zc fl w', inf_loop ivar_ref fl (W0 s zc) = (SLeave, w') -> rq (w_s (lv_w w')) = rq s.
Proof.
  intros s zc fl w' EL. pose proof (rq_inf_loop ivar_ref fl (W0 s zc)) as R. rewrite EL in R. cbn [snd] in R.
  unfold lv_w. cbn [w_s]. rewrite rq_lv_pre, rq_s_rest, R. unfold W0. cbn [w_s]. unfold s_entry.
  destruct (is_mode s =? TYPE); [destruct s; reflexivity| reflexivity].
Qed.

Section TOPA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : stack_malloc_contract RT 0.
Hypothesis UPDW : updatewindow_cpsG RT.
Hypothesis ADLER32 : adler32_specA.
Variable fl : Z.
Hypothesis FL : fl = 0 \/ fl = 4.
Hypothesis ARMS : arms_okG RT fl.

Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (S C cl U size As : Z) (w : option Z) (base : list (Z * Z)) (comprc uc : list Z) (x : istream) (p1 p2 : list byte) (lo : Z).
Variables (L0 : ilay) (s_a : inflate_state) (ras0 : list Z) (sf : Z) (sk : nat) (pc kc pu ku : Z) (ain no aout : Z).

Notation ti := (zs_total_in (iz_z x)).
Notation to := (zs_total_out (iz_z x)).
Notation zc := (zi_zcall comprc x ain aout).
Notation usp := (bv_unsigned sp).
Notation Awl := (il_Aw L0).
Notation L := (Z_irep.mkIL S As Awl (C + ti) (U + no)).
Notation rest0 := (firstn (Z.to_nat aout) (skipn (Z.to_nat no) (to_bytes uc))).
Notation hasw := (match w with Some _ => true | None => false end).

Definition XA (spb Fr : Z) : ictx :=
  ipX RT Σ ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo fl sf sk L zc rest0 hasw spb Fr.
Definition wP : option Prog.bptr := match w with Some _ => Some ((0%N, 0), 0) | None => None end.
(* inflate_cpsF's window-want (A/Zg_infl_ifaceF): the model asks for a window and none is allocated yet *)
Definition wantsF : bool := zi_wantsF comprc x ain aout fl && match w with None => true | Some _ => false end.
Lemma topXP_eq : forall spb Fr, ixP (XA spb Fr) = Zg_inflate_topFL.topX ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S C U comprc uc x wP As lo Awl ain no aout fl.
Proof. intros spb Fr. unfold XA, ipX, ixP, Zg_inflate_topFL.topX, wP. cbn. destruct w; reflexivity. Qed.

Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis PUB : rw_cells bsegs m S (zs_pub (C + ti) ain ti (U + no) aout to p1 p2).
Hypothesis ECH : ichunks L0 s_a = i_chunks w As.
Hypothesis ES0 : il_S L0 = S.
Hypothesis HZQ : IREPq haII bsegs m L0 s_a (iz_z x).
Hypothesis HIREL : IREL s_a x.
Hypothesis HATY : ATY s_a.
Hypothesis HPQ : PATIq s_a.
Hypothesis HRQ : rq s_a = rq (iz_s x).
Hypothesis HRQ5 : rq s_a = (5, 15).
Hypothesis LVE : rt_live RT Σ = i_chunks w As ++ base.
Hypothesis SOK : strm_ok RT Σ m S.
Hypothesis INsf : In (sf, sk) (rt_frames RT Σ).
Hypothesis SF1 : sf <= S.
Hypothesis SF2 : S + 112 <= sf + fs_size sk - 8.
Hypothesis ENV : za_env RT Σ m sp lo.
Hypothesis INT : In (ZA_UPDW_RA :: bv_unsigned ra :: ras0) SITE_TRACES.
Hypothesis CH0 : za_chain m sp s0 ras0.
Hypothesis CBYT : bytes_at bsegs m C (to_bytes comprc).
Hypothesis CRNG : Forall (fun c => 0 <= c < 256) comprc.
Hypothesis LCL : zlength comprc = cl.
Hypothesis C0 : 0 < C.
Hypothesis INC : In (pc, kc) base /\ pc <= C /\ C + cl <= pc + kc.
Hypothesis UBYT : bytes_at bsegs m U (to_bytes uc).
Hypothesis LUC : zlength uc = size.
Hypothesis U0 : 0 < U.
Hypothesis INU : In (pu, ku) base /\ pu <= U /\ U + size <= pu + ku.
Hypothesis SEPCU : U + size <= C \/ C + cl <= U.
Hypothesis RTI : 0 <= ti /\ 0 <= ain /\ ti + ain <= cl /\ ain < 2^31.
Hypothesis RNO : 0 <= no /\ 0 <= aout /\ no + aout <= size /\ aout < 2^31.
Hypothesis RTO : 0 <= to /\ to + aout < 2^63.
Hypothesis LVM : Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX.
Hypothesis CRED : mcost ZI_WIN + ZA_INFLATE_COSTG ain aout <= rt_credit RT Σ.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZA_STACK in *; lia.

Lemma topA_lens : arr_len (arr_of_list (zc_input zc)) = ain /\ Z.of_nat (length rest0) = aout.
Proof. exact (Zg_inflate_top.top_lens cl size comprc uc x ain no aout LCL LUC RTI RNO). Qed.

Lemma topA_As : As = il_As L0 /\ match w with Some Aw => is_window_blk s_a <> None /\ Aw = Awl | None => is_window_blk s_a = None end.
Proof. exact (ichunks_eq_inv L0 s_a w As ECH). Qed.

Lemma topA_hasw_iff : hasw = true <-> is_window_blk s_a <> None.
Proof. destruct topA_As as [_ HW]. destruct w as [Aw|]; [destruct HW as [NE _]; split; [intros _; exact NE| reflexivity]| split; [discriminate| intros NE; exfalso; exact (NE HW)]]. Qed.

Lemma topA_live : In (As, ZI_SIZE) (rt_live RT Σ) /\ (forall e, In e base -> In e (rt_live RT Σ))
  /\ (hasw = true -> rt_live RT Σ = [] ++ (Awl, ZI_WIN) :: ([(As, ZI_SIZE)] ++ base))
  /\ (exists ow, rt_live RT Σ = ow ++ (As, ZI_SIZE) :: base /\ (forall e, In e ow -> hasw = true /\ e = (Awl, ZI_WIN))).
Proof.
  destruct topA_As as [_ HW]. rewrite LVE. unfold i_chunks. cbv [z_wsize z_isize the_zapi zinst]. change 7176 with ZI_SIZE. change 32768 with ZI_WIN.
  destruct w as [Aw|]; cbn [app].
  - destruct HW as [_ ->]. split; [right; left; reflexivity|]. split; [intros e He; right; right; exact He|]. split; [intros _; reflexivity|].
    exists [(Awl, ZI_WIN)]. split; [reflexivity|]. intros e [<-|[]]. split; reflexivity.
  - split; [left; reflexivity|]. split; [intros e He; right; exact He|]. split; [intros E; discriminate E|]. exists []. split; [reflexivity|]. intros e [].
Qed.

Lemma topA_lay : ilay_okA haII L s_a /\ IST haII bsegs m L s_a /\ izq haII bsegs m L (iz_z x).
Proof.
  destruct topA_As as [EAs _]. destruct HZQ as [ZQ ST]. destruct L0 as [S0 As0 Aw0 NI0 NO0]. cbn [il_S il_As il_Aw] in *. subst S0 As.
  destruct ST as [GA GT Gl Gw Gc Gwin ARRS LAY].
  split; [exact LAY|]. split; [constructor; [exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]| exact ZQ].
Qed.

Lemma topA_xok : forall spb Fr, (spb = usp - 672 \/ spb = usp - 688) -> spb mod 32 = 0 -> FRF lo L hasw Fr -> ix_ok (XA spb Fr).
Proof.
  intros spb Fr Hspb Hal (F0 & F32 & FLO & FSEG & FAs & FS & FW).
  destruct topA_lens as (LI & LR). destruct topA_As as [EAs HW]. destruct topA_live as (INs & INb & LVw & (ow & LVo & Hown)). destruct topA_lay as (LAY & ST & ZQ).
  destruct ENV as (HA & MI & STK & LOW & ROOM & TOP & AL16 & SP0 & FRM).
  destruct INC as (INpc & PC1 & PC2). destruct INU as (INpu & PU1 & PU2). unfold zlength in LCL, LUC.
  pose proof LAY as ((As0 & As16 & AsH & AsT) & (S0 & S8 & SH & ST0) & AP & SHA & SHS & WL). cbn [il_S il_As il_Aw ii_top haII] in *.
  pose proof (af_sp0_win RT AF Σ m HA) as SPW. pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (af_live_range RT AF Σ m As ZI_SIZE HA INs) as (_ & AsLO & _).
  pose proof (af_live_range RT AF Σ m pc kc HA (INb _ INpc)) as (Pc0 & PcLO & _).
  pose proof (af_live_range RT AF Σ m pu ku HA (INb _ INpu)) as (Pu0 & PuLO & _).
  pose proof (af_frames_range RT AF Σ m sf sk HA INsf) as (_ & SfLO & _ & SfL).
  pose proof (fun p2 n2 H => af_live_disj RT AF Σ m As ZI_SIZE p2 n2 ow base HA LVo H) as DAs.
  assert (DApc : As + ZI_SIZE <= pc \/ pc + kc <= As) by (apply DAs; apply in_or_app; right; exact INpc).
  assert (DApu : As + ZI_SIZE <= pu \/ pu + ku <= As) by (apply DAs; apply in_or_app; right; exact INpu).
  assert (WF : hasw = true -> 0 < Awl /\ Awl mod 16 = 0 /\ Awl + ZI_WIN <= lo /\ In (Awl, ZI_WIN) (rt_live RT Σ)
            /\ (Awl + ZI_WIN <= pc \/ pc + kc <= Awl) /\ (Awl + ZI_WIN <= pu \/ pu + ku <= Awl) /\ (As + ZI_SIZE <= Awl \/ Awl + ZI_WIN <= As)
            /\ (S + 112 <= Awl \/ Awl + ZI_WIN <= S) /\ (Awl + ZI_WIN <= shad S \/ shad S + 14 <= Awl)).
  { intros HH. pose proof (LVw HH) as LV1. assert (INw : In (Awl, ZI_WIN) (rt_live RT Σ)) by (rewrite LV1; left; reflexivity).
    pose proof (af_live_range RT AF Σ m Awl ZI_WIN HA INw) as (W0' & WLO & _).
    pose proof (fun p2 n2 H => af_live_disj RT AF Σ m Awl ZI_WIN p2 n2 [] ([(As, ZI_SIZE)] ++ base) HA LV1 H) as DW. cbn [app] in DW.
    destruct (WL (proj1 topA_hasw_iff HH)) as ((_ & W16 & _) & APw & APSw & SHw).
    split; [exact W0'|]. split; [exact W16|]. split; [clear - WLO LOW RNO RTI; unfold STACK_WIN in *; lia|]. split; [exact INw|].
    split; [apply DW; right; exact INpc|]. split; [apply DW; right; exact INpu|].
    split; [pose proof (DW As ZI_SIZE ltac:(left; reflexivity)) as D1; clear - D1 RNO RTI; lia|]. split; [exact APSw| exact SHw]. }
  constructor; cbn [XA ipX ix_L ix_flush ix_lo ix_input ix_rest0 ix_hasw ix_m0 ix_sp ix_spb ix_Fr ix_live ix_cfr ix_sp0 ix_sf ix_sk ix_frames il_S il_As il_Aw il_NI il_NO];
    rewrite ?LI, ?LR, ?Z_to_bv_bv_unsigned; change (Z.of_nat 1%nat) with 1.
  - clear - Hspb Hal LOW ROOM TOP AL16 SP0 SPW RNO RTI. unfold STACK_WIN, USTACK_TOP, ZA_STACK in *.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact AL16|]. split; [exact Hspb|]. split; [exact Hal|]. split; [exact SP0| lia].
  - clear - S0 S8 SF2 SfLO LOW ST0 AP SHA SHS RNO RTI. unfold STACK_WIN in *.
    split; [exact S0|]. split; [exact S8|]. split; [lia|]. split; [clear - ST0; unfold ZA_SEGTOP in ST0; lia|]. split; [exact AP|]. split; [exact SHA| exact SHS].
  - split; [exact As0|]. split; [exact As16|]. split; [clear - AsLO LOW RNO RTI; unfold STACK_WIN in *; lia| exact INs].
  - clear - C0 RTI RNO PC1 PC2 PcLO LOW. unfold STACK_WIN in *. lia.
  - exists pc, kc. split; [exact (INb _ INpc)|]. split; [clear - PC1 RTI RNO; lia|]. split; [clear - PC2 RTI RNO; lia|]. split; [clear - DApc RNO RTI; unfold apart; lia|].
    intros HH. destruct (WF HH) as (_ & _ & _ & _ & W5 & _). clear - W5 RNO RTI. unfold apart. lia.
  - clear - U0 RTO RNO PU1 PU2 PuLO LOW RTI. unfold STACK_WIN in *. lia.
  - exists pu, ku. split; [exact (INb _ INpu)|]. split; [clear - PU1 RTO RNO RTI; lia|]. split; [clear - PU2 RTO RNO RTI; lia|]. split; [clear - DApu RNO RTI; unfold apart; lia|].
    intros HH. destruct (WF HH) as (_ & _ & _ & _ & _ & W6 & _). clear - W6 RNO RTI. unfold apart. lia.
  - unfold apart. clear - SEPCU RTI RTO RNO. lia.
  - unfold apart. clear - DApc PC1 PC2 RTI RNO. lia.
  - unfold apart. clear - DApu PU1 PU2 RTO RNO RTI. lia.
  - intros HH. destruct (WF HH) as (W1 & W2 & W3 & W4 & _ & _ & _ & W8 & W9). clear - W1 W2 W3 W4 W8 W9 RNO RTI.
    split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|]. split; [exact W9| exact W8].
  - intros HH. destruct (WF HH) as (_ & _ & _ & _ & W5 & _). unfold apart. clear - W5 PC1 PC2 RTI RNO. lia.
  - intros HH. destruct (WF HH) as (_ & _ & _ & _ & _ & W6 & _). unfold apart. clear - W6 PU1 PU2 RTO RNO RTI. lia.
  - intros HH. destruct (WF HH) as (_ & _ & _ & _ & _ & _ & W7 & _). unfold apart. clear - W7 RNO RTI. lia.
  - split; [exact F0|]. split; [exact F32|]. split; [exact FLO|]. split; [exact FSEG|]. split; [exact FAs|]. split; [exact FS| exact FW].
  - split; [exact INsf| split; [exact SF1| exact SF2]].
  - clear - FRM RNO RTI. cbn [length ix_frames XA ipX ix_Fr ix_cfr] in *. unfold FRAMES_MAX, ZA_FRAMES in *. lia.
  - reflexivity.
Qed.

Lemma topA_ZC : ZC zc.
Proof.
  unfold ZC, zi_zcall. cbn [zc_avail_out zc_input]. split; [lia|]. destruct topA_lens as (LI & _). rewrite arr_len_of_list in LI. cbn [zc_input zi_zcall] in LI.
  split; [rewrite LI; lia|]. unfold RefZApi.bytes_ok, zfirstn, zskipn.
  apply Forall_forall. intros v Hv. apply (proj1 (Forall_forall _ _) CRNG).
  rewrite <- (firstn_skipn (Z.to_nat ti) comprc). apply in_or_app. right.
  rewrite <- (firstn_skipn (Z.to_nat ain) (skipn (Z.to_nat ti) comprc)). apply in_or_app. left. exact Hv.
Qed.

Lemma topA_INV : INV s_a.
Proof. destruct HIREL as (_ & _ & H & _). exact H. Qed.

Lemma topA_W0 : forall spb Fr, WINV (W0 s_a zc) /\ PHI (W0 s_a zc) < 64 * (ic_avail_in (w_c (W0 s_a zc)) + ic_avail_out (w_c (W0 s_a zc)) + 64)
               /\ ATY (w_s (W0 s_a zc)) /\ PATG (XA spb Fr) (W0 s_a zc).
Proof.
  intros spb Fr. destruct (WINV_entry' s_a zc topA_INV topA_ZC) as [HW HPHI]. split; [exact HW|]. split; [exact HPHI|].
  split; [apply RefInflateSafeTY2.W0_aty; exact HATY|].
  destruct topA_lens as (LI & LR). rewrite arr_len_of_list in LI.
  apply PATG_of_P.
  2:{
      pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HPQ)))))))) as HBK. cbn [W0 w_s]. unfold s_entry.
      destruct (is_mode s_a =? TYPE) eqn:EM; [| exact HBK]. apply Z.eqb_eq in EM. unfold bk_ok in *. rewrite EM in HBK.
      cbn [is_back is_mode iset_mode]. change (bkmax TYPEDO) with 1050. change (bkmax TYPE) with 1050 in HBK. exact HBK. }
  apply Zg_inflate_glue.W0_PATG; [exact (Z_zriA.PATIq_P _ HPQ)| reflexivity| rewrite LI; lia| cbn [XA ipX ixP Z_infl_defs.ix_rest0 zc_avail_out zi_zcall]; rewrite LR; reflexivity
                              | cbn [XA ipX ixP Z_infl_defs.ix_rest0]; rewrite LR; lia|].
  cbn [XA ipX ixP Z_infl_defs.ix_hasw]. split; [intros NE; apply (proj2 topA_hasw_iff); exact NE| intros HH; apply (proj1 topA_hasw_iff); exact HH].
Qed.

Lemma topA_loop : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp (wz TP_A) t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE m)))
    (fun cf => exists Σ2 spb Fr, ASTA RT Σ2 PMc (LPOSTA RT (XA spb Fr) Σ2 (inf_loop ivar_ref fl (W0 s_a zc))) cf
       /\ ix_ok (XA spb Fr) /\ IΣ RT (XA spb Fr) Σ2
       /\ rt_frames RT Σ2 = (Fr, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ2 = rt_live RT Σ /\ rt_sp0 RT Σ2 = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZA_INFLATE_COSTG ain aout <= rt_credit RT Σ2).
Proof.
  intros. intros T cf Hcf Hk.
  destruct topA_lens as (LI & LR). destruct topA_As as [EAs HW]. destruct topA_live as (INs & INb & LVw & _). destruct topA_lay as (LAY & ST & ZQ).
  destruct ENV as (HA & MI & STK & LOW & ROOM & TOP & AL16 & SP0 & FRM). destruct SOK as (S8' & _ & ACC).
  destruct INC as (INpc & PC1 & PC2). destruct INU as (INpu & PU1 & PU2). unfold zlength in LCL, LUC.
  pose proof LAY as ((As0 & As16 & AsH & AsT) & (S0 & S8 & SH & ST0) & _). cbn [il_S il_As ii_top haII] in As0, As16, AsH, AsT, S0, S8, SH, ST0.
  pose proof (af_sp0_win RT AF Σ m HA) as SPW. pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof topA_INV as (HCORE & [HB1 HB2] & HMF).
  pose proof (proj1 (af_acc_live RT AF Σ m pc kc HA (INb _ INpc))) as WRc.
  assert (CARR : u8arr bsegs m C (to_bytes comprc)) by (split; [exact CBYT| apply (wr_at_sub m pc kc); [exact WRc| lia| unfold to_bytes; rewrite length_map; lia| unfold to_bytes; rewrite length_map; lia]]).
  destruct (iin_of_comprGA m C comprc ti ain CARR CRNG ltac:(lia) ltac:(lia) ltac:(unfold zlength; lia)) as (HIN & LIN1).
  pose proof (proj1 (af_acc_live RT AF Σ m pu ku HA (INb _ INpu))) as WRu.
  assert (UARR : u8arr bsegs m U (to_bytes uc)) by (split; [exact UBYT| apply (wr_at_sub m pu ku); [exact WRu| lia| unfold to_bytes; rewrite length_map; lia| unfold to_bytes; rewrite length_map; lia]]).
  destruct (uncompr_splitGA m U uc no aout UARR ltac:(lia) ltac:(lia) ltac:(unfold zlength; lia)) as (LR0 & U1 & UM & U3).
  assert (MCN : 0 <= mcost ZI_WIN) by (unfold mcost; destruct (ZI_WIN <=? 64512); lia).
  apply (ipro_cps RT AF SM0 Σ PMc ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo fl sf sk L s_a zc rest0 hasw FDO MST HA MI STK
           ltac:(ul) ltac:(ul) ltac:(ul) AL16 LOW FRM ltac:(unfold ZA_INFLATE_COSTG in CRED; lia) LAY) with (t0 := t0) (t1 := t1) (t2 := t2)
        (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) (a6 := a6) (a7 := a7) (t3 := t3) (t4 := t4) (t5 := t5) (t6 := t6) (T := T) (c := cf).
  - eapply izs_of_pubA; [| exact ZQ| reflexivity| reflexivity].
    cbn [il_S il_NI il_NO icall_of_zcall ic_next_in ic_avail_in ic_total_in ic_next_out ic_avail_out ic_total_out zc_strm zc_avail_out zi_zcall].
    rewrite !Z.add_0_r. cbn [zc_input zi_zcall] in LIN1. rewrite LIN1. exact PUB.
  - exact ST.
  - cbn [il_S]. apply (zsh_of_acc m S 14 S8 ltac:(lia) ltac:(ul)). change (8 * Z.of_nat 14) with ZS_SIZEOF. exact ACC.
  - cbn [il_NI]. exact HIN.
  - cbn [il_NO]. rewrite Z_infl_defs.iout_bytes_0. exact UM.
  - cbn [il_As]. exact INs.
  - exact INsf.
  - cbn [il_S]. exact SF1.
  - cbn [il_S]. exact SF2.
  - cbn [il_Aw]. intros HH. rewrite (LVw HH). left. reflexivity.
  - intros NE. apply (proj2 topA_hasw_iff). exact NE.
  - pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM, SYNC in *. lia.
  - lia.
  - split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 HB2)|]. apply Z.pow_le_mono_r; lia.
  - cbn [zc_input zc_avail_out zi_zcall] in LIN1 |- *; rewrite ?LIN1, ?LR; first [lia | reflexivity].
  - cbn [zc_input zc_avail_out zi_zcall] in LIN1 |- *; rewrite ?LIN1, ?LR; first [lia | reflexivity].
  - cbn [zc_input zc_avail_out zi_zcall] in LIN1 |- *; rewrite ?LIN1, ?LR; first [lia | reflexivity].
  - exact topA_xok.
  - exact Hcf.
  - intros cf1 (Σ1 & spb & Fr & Hc1 & XO & HS & FRS1 & LV1 & SP1 & CR1).
    destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & HL & Hc1'). clear Hc1.
    destruct (topA_W0 spb Fr) as (HW0 & HPHI & HT & HP).
    assert (LCB : lcost fl (Z.to_nat (64 * (ic_avail_in (w_c (W0 s_a zc)) + ic_avail_out (w_c (W0 s_a zc)) + 64))) (W0 s_a zc) <= rt_credit RT Σ1).
    { pose proof (Z_infl_cost_bound.lcost_any fl (Z.to_nat (64 * (ic_avail_in (w_c (W0 s_a zc)) + ic_avail_out (w_c (W0 s_a zc)) + 64))) (W0 s_a zc) HW0) as B.
      pose proof (Z_infl_cost_bound.PHI_bound (W0 s_a zc) HW0) as PB. pose proof (RefInflateSafeS1.PHI_nonneg (W0 s_a zc) HW0) as P0.
      cbn [W0 w_r ir_have ir_left zc_avail_out zi_zcall] in PB. cbn [zc_input zi_zcall] in LIN1. rewrite ?arr_len_of_list, ?LIN1 in PB.
      assert (DV : 3 * (PHI (W0 s_a zc) / 112) <= 2 * ain + aout + 14).
      { eapply Z.le_trans; [apply Z.div_mul_le; lia|]. apply Z.div_le_upper_bound; [lia|]. clear - PB P0 RTI RNO; lia. }
      unfold ZA_INFLATE_COSTG in *. clear - B DV CR1 CRED MCN RNO RTI. lia. }
    apply (inf_loopG_of_arms RT AF fl ARMS (XA spb Fr) (W0 s_a zc) Σ1 PMc ms1 FDO MST eq_refl HL XO HS HW0 HT HP HPHI LCB T cf1 Hc1').
    intros cf2 (Σ2 & (LV2 & FRS2 & SP2 & CR2) & Hc2). apply Hk. exists Σ2, spb, Fr.
    split; [exact Hc2|]. split; [exact XO|]. split; [exact (IΣ_same RT _ Σ1 Σ2 _ HS (conj LV2 (conj FRS2 (conj SP2 CR2))))|].
    rewrite LV2, FRS2, SP2. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|].
    pose proof (Z_infl_cost_bound.lcost_any fl (Z.to_nat (64 * (ic_avail_in (w_c (W0 s_a zc)) + ic_avail_out (w_c (W0 s_a zc)) + 64))) (W0 s_a zc) HW0) as B.
    pose proof (Z_infl_cost_bound.PHI_bound (W0 s_a zc) HW0) as PB. pose proof (RefInflateSafeS1.PHI_nonneg (W0 s_a zc) HW0) as P0.
    cbn [W0 w_r ir_have ir_left zc_avail_out zi_zcall] in PB. cbn [zc_input zi_zcall] in LIN1. rewrite ?arr_len_of_list, ?LIN1 in PB.
    assert (DV : 3 * (PHI (W0 s_a zc) / 112) <= 2 * ain + aout + 14).
    { eapply Z.le_trans; [apply Z.div_mul_le; lia|]. apply Z.div_le_upper_bound; [lia|]. clear - PB P0 RTI RNO; lia. }
    unfold ZA_INFLATE_COSTG in *. clear - B DV CR1 CR2 CRED MCN RNO RTI. lia.
Qed.

Lemma topA_cfacts : forall spb Fr stop w',
  inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> PATG (XA spb Fr) w' ->
  (match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end) ->
  let c_f := Zg_inflate_top.fin_c stop w' in
  ic_avail_in c_f = ain - ic_next_in c_f /\ 0 <= ic_next_in c_f <= ain /\ ic_avail_out c_f = aout - ic_next_out c_f /\ 0 <= ic_next_out c_f <= aout
  /\ ic_next_out c_f = ir_put (w_r w') /\ ic_total_out c_f = to + ic_next_out c_f
  /\ (Zg_inflate_topFL.fin_rc fl stop w' = Z_OK -> ic_total_in c_f = ti + ic_next_in c_f)
  /\ ic_outbuf c_f = ic_outbuf (w_c w') /\ ir_in (w_r w') = arr_len (ic_input (w_c w')) /\ - 2^31 <= ir_ret (w_r w') < 2^31.
Proof.
  intros spb Fr stop w' EL HW' HP' HRST. cbv zeta.
  destruct topA_lens as (LI & LR). destruct (topA_W0 spb Fr) as (HW0 & HPHI & _ & _).
  destruct topA_live as (INs & INb & _). destruct ENV as (HA & _). destruct INC as (INpc & PC1 & PC2). destruct INU as (INpu & PU1 & PU2). unfold zlength in LCL, LUC.
  pose proof (af_live_range RT AF Σ m pc kc HA (INb _ INpc)) as (Pc0 & PcLO & _).
  pose proof (af_live_range RT AF Σ m pu ku HA (INb _ INpu)) as (Pu0 & PuLO & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (inf_loop_fi ti (ZIface.zlength (zc_input zc)) (ZIface.zlength (zc_input zc)) fl (W0 s_a zc) (Z_inflate_glue.W0_FI s_a zc)) as HFI.
  rewrite EL in HFI. cbn [fst snd] in HFI.
  assert (HFR : FIR (ZIface.zlength (zc_input zc)) (ZIface.zlength (zc_input zc)) w').
  { destruct stop as [|rc]; [exact (FI_FIR _ _ _ _ HFI) | exact (proj1 HFI)]. }
  destruct HFR as (FI2 & FI3 & FI4).
  assert (EIN : ir_in (w_r w') = arr_len (ic_input (w_c w'))) by (rewrite FI2, FI3; reflexivity).
  pose proof HW' as (_ & HREGS & _). destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _).
  destruct HP' as (_ & _ & _ & _ & _ & _ & Pin & _ & Pout & _). cbn [XA ipX ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0] in Pin, Pout.
  rewrite Pin, LI in Rnh. rewrite Pout, LR in Rpl. cbn [Z.of_nat] in Rpl.
  destruct (Z.eq_dec (is_mode s_a) MEM) as [EM|NM].
  - rewrite (inf_loop_MEM fl (W0 s_a zc)) in EL.
    2:{ unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
    2:{ cbn [W0 w_c icall_of_zcall ic_avail_in]. unfold ZIface.zlength. lia. }
    2:{ cbn [W0 w_c icall_of_zcall ic_avail_out zc_avail_out zi_zcall]. lia. }
    injection EL as <- <-. cbn [Zg_inflate_top.fin_c Zg_inflate_topFL.fin_rc W0 w_c w_r icall_of_zcall ic_avail_in ic_next_in ic_avail_out ic_next_out ic_total_out ic_total_in ic_outbuf ic_input ir_put ir_in ir_ret zc_strm zc_avail_out zi_zcall].
    rewrite arr_len_of_list in LI |- *. cbn [zc_input zi_zcall] in LI. rewrite LI. unfold Z_MEM_ERROR, Z_OK.
    repeat split; try lia; try reflexivity; try (intros E; discriminate E).
  - assert (HBK : BK aout to (W0 s_a zc)).
    { unfold BK, caseA, W0. cbn [w_s w_c w_r icall_of_zcall ic_outbuf ic_total_out ir_out zc_strm zc_avail_out zi_zcall]. unfold arr_make. rewrite arr_len_init.
      pose proof topA_INV as (_ & _ & HMF). pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM.
      split; [reflexivity|]. unfold s_entry. destruct (Z.eqb_spec (is_mode s_a) TYPE) as [E|E]; cbn [is_mode iset_mode];
        (split; [unfold TYPEDO, MEM in *; lia|]); (split; [unfold TYPEDO, SYNC, MEM in *; lia|]); left; split; reflexivity. }
    pose proof (inf_loop_bk fl aout to (W0 s_a zc) HW0 HBK HPHI) as HB. rewrite EL in HB. destruct HB as (_ & HBK' & HRET).
    destruct stop as [|rc]; cbn [Zg_inflate_top.fin_c Zg_inflate_topFL.fin_rc].
    + destruct HFI as (FI1 & _). cbn [zc_strm zi_zcall] in FI1.
      destruct w' as [s' c' r']. unfold Z_infl_leave.lv_w. cbn [w_s w_c w_r] in *.
      destruct (Z_inflate_glue.final_leave_facts s' c' r' ti to aout (proj1 (proj2 HW')) HBK' FI1 EIN ltac:(lia) ltac:(rewrite Pin, LI; ul) ltac:(lia) ltac:(ul)) as (F1' & F2 & F3 & F4 & F5 & F6 & F7 & F8).
      rewrite F1', F2, F3, F4, F5, F6, F7. repeat split; try lia; try exact EIN.
    + destruct HRET as [ERC _]. destruct (HRST ERC) as (R1 & R2 & R3 & R4 & R5).
      destruct HBK' as (_ & _ & _ & BC). rewrite R1, R2, R3, R4, R5.
      assert (ETO : ic_total_out (w_c w') = to).
      { destruct BC as [(A1 & _)|(A1 & _)]; [exact A1|]. rewrite A1, R5, Z.add_0_r. apply wrap64_id. ul. }
      rewrite ETO. rewrite ERC. unfold Z_NEED_DICT, Z_OK. repeat split; try lia; try exact EIN; try (intros E; discriminate E).
Qed.

Lemma topA_hasw_iff2 : forall spb Fr w', PATG (XA spb Fr) w' -> (w = None <-> is_window_blk (w_s w') = None).
Proof.
  intros spb Fr w' (_ & _ & _ & _ & _ & Pwin & _ & _ & _ & _ & _ & (_ & _ & _ & _ & PHW) & _). unfold XA, ipX in Pwin, PHW. cbn [ixP ix_hasw Z_infl_defs.ix_hasw] in Pwin, PHW.
  pose proof topA_hasw_iff as [HI1 HI2]. split.
  - intros E. rewrite E in HI1. destruct (is_window_blk (w_s w')) eqn:EB; [|reflexivity]. exfalso. specialize (Pwin ltac:(discriminate)).
    rewrite E in Pwin. discriminate Pwin.
  - intros E. destruct w as [wp|] eqn:EW; [|reflexivity]. exfalso. exact (PHW eq_refl E).
Qed.

Lemma topA_succ_noask : forall spb Fr stop w', WINV w' -> PATG (XA spb Fr) w' -> Zg_inflate_topFL.asked fl stop w' = false ->
  PATIq (w_s (Zg_inflate_topFL.fin_w fl stop w')) /\ (w = None <-> is_window_blk (w_s (Zg_inflate_topFL.fin_w fl stop w')) = None).
Proof.
  intros spb Fr stop w' HW' HP' HASK. pose proof (topA_hasw_iff2 spb Fr w' HP') as HIFF.
  destruct (Zg_inflate_top.lvw_fields w') as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). cbv zeta in *.
  pose proof HP' as HP0. destruct HP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB & POW & _) & _).
  assert (HIFF1 : w = None <-> is_window_blk (w_s (lv_w w')) = None) by (rewrite F9; exact HIFF).
  pose proof (lvw_back w') as FB.
  assert (PBK : bk_ok (w_s w')) by (pose proof HP' as HP1; unfold PATI in HP1; cbv zeta in HP1; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HP1))))))))))))).
  assert (HPQ' : forall s_f, is_wrap s_f = is_wrap (w_s w') -> is_wbits s_f = is_wbits (w_s w') -> is_head s_f = is_head (w_s w') -> is_flags s_f = is_flags (w_s w') ->
                  is_mode s_f = is_mode (w_s w') -> is_last s_f = is_last (w_s w') -> is_havedict s_f = is_havedict (w_s w') -> is_back s_f = is_back (w_s w') ->
                  (forall i, 0 <= i < arr_len (is_window s_f) -> 0 <= arr_get (is_window s_f) i < 256) -> PATIq s_f).
  { intros s_f E1 E2 E3 E4 E5 E6 E7 EB HB. apply Z_zriA.PATIq_intro; [exact (Zg_inflate_top.PATIq_of_PATG_w _ w' s_f (PATG_P _ _ HP') E1 E2 E3 E4 (or_introl E5) E6 E7 HB)|].
    unfold bk_ok in *. rewrite EB, E5. exact PBK. }
  destruct stop as [|rc]; cbn [Zg_inflate_topFL.fin_w].
  2:{ split; [|exact HIFF]. apply HPQ'; try reflexivity. exact POW. }
  destruct (lv_cond fl (Zg_inflate_top.lv_S0 w') (Zg_inflate_top.lv_C0 w') (w_r w')) eqn:EC; cbn [w_s].
  2:{ split; [|exact HIFF1]. apply HPQ'; try assumption. rewrite F8. exact POW. }
  pose proof (PATG_P _ _ HP') as HPp. rewrite (topXP_eq spb Fr) in HPp.
  destruct (Zg_inflate_topFL.top_wfacts ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S C U cl size comprc uc x wP As lo Awl ain no aout fl LCL LUC RTI RNO _ HW' HPp) as ((Hwb & Hws & Hwn & Hwh & _) & _ & _ & RO & ROP & _).
  destruct (Zg_inflate_glue.updw_core_facts (w_s (lv_w w')) (ic_outbuf (w_c w')) (ir_put (w_r w')) (Zg_inflate_top.lv_o w') Hwb Hws Hwn Hwh ltac:(clear - RO RNO RTI; lia)
              ltac:(rewrite F8; exact POW) ltac:(intros j Hj; apply POB; unfold Zg_inflate_top.lv_o in *; lia)) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
  split; [| rewrite G9; exact HIFF1].
  apply HPQ'; [rewrite G1; exact F1| rewrite G2; exact F2| rewrite G3; exact F3| rewrite G4; exact F4| rewrite G5; exact F5| rewrite G6; exact F6| rewrite G7; exact F7| rewrite updw_core_back; exact (lvw_back w')| exact G8].
Qed.

Definition segs_above_b (segs : list Segment) (bot : Z) : bool := forallb (fun seg => bot <=? Z.of_N (seg_base seg)) segs.

(* inflate_cpsF's post (A/Zg_infl_ifaceF), per final machine state: compress's FINPOST over zi_inflateF ... fl and
   the flush relation zr_iAF *)
Definition FINPOST (Σ' : rts RT) (wn : option Z) (ms : machine_state) : Prop :=
  let '(is', ai', ao', bs, rc) := zi_inflateF comprc x ain aout true fl in
  exists (m' : mem) (p1' p2' : list byte) (ni' : Z),
    ret_st ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
    /\ rt_after RT Σ' usp lo m m'
    /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) usp ([(S, S + ZS_SIZEOF); (U + no, U + no + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
    /\ rw_cells bsegs m' S (zs_pub ni' ai' (zs_total_in (iz_z is')) (U + no + zlength bs) ao' (zs_total_out (iz_z is')) p1' p2')
    /\ (rc = Z_OK -> ni' = C + zs_total_in (iz_z is'))
    /\ zr_iAF m' S (i_chunks wn As) is'
    /\ bytes_at bsegs m' U (to_bytes (zstore uc no bs)).

Lemma topA_iw : forall spb Fr stop w', inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> PATG (XA spb Fr) w' ->
  zi_wantsF comprc x ain aout fl = Zg_inflate_topFL.asked fl stop w'.
Proof.
  intros spb Fr stop w' EL HW' HP'. pose proof (PATG_P _ _ HP') as HPp. rewrite (topXP_eq spb Fr) in HPp.
  destruct (Zg_inflate_topFL.zi_stepGF s_a x comprc ain aout (gwb []) true fl HIREL HATY topA_ZC) as (_ & _ & _ & _ & EWW & _). cbv zeta in EWW.
  rewrite EWW.
  destruct (Zg_inflate_topFL.asked fl stop w') eqn:EA.
  - destruct stop as [|rc]; [|discriminate EA]. rewrite (Zg_inflate_topFL.top_model_ask ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S C U cl size comprc uc x wP As lo s_a Awl ain no aout fl LCL LUC RTI RNO HIREL w' _ EL HW' HPp EA). cbn [snd andb].
    reflexivity.
  - rewrite (Zg_inflate_topFL.top_model_noask ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S C U cl size comprc uc x wP As lo s_a Awl ain no aout fl LCL LUC RTI RNO HIREL stop w' _ EL HW' HPp EA). reflexivity.
Qed.

Lemma topA_noask_fin : forall spb Fr stop w' K Σ4 ms,
  inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> ATY (w_s w') -> PATG (XA spb Fr) w' ->
  (match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end) ->
  Zg_inflate_topFL.asked fl stop w' = false -> ix_ok (XA spb Fr) ->
  (forall a, K a -> CP (XA spb Fr) a) -> (forall a, CP (XA spb Fr) a -> (hasw = true -> ~ (Awl <= a < Awl + ZI_WIN)) -> K a) ->
  rt_live RT Σ4 = rt_live RT Σ ->
  IFINA RT (XA spb Fr) L K (Zg_inflate_topFL.fin_rc fl stop w') (Zg_inflate_topFL.fin_w fl stop w') Σ4 ms ->
  FINPOST Σ4 w ms.
Proof.
  intros spb Fr stop w' K Σ4 ms EL HW' HT' HP' HRST HASK XO KCP CPK LV4 (m' & RS & HMF & ART4).
  pose proof (PATG_P _ _ HP') as HPp. rewrite (topXP_eq spb Fr) in HPp.
  pose proof (Zg_inflate_topFL.top_model_noask ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S C U cl size comprc uc x wP As lo s_a Awl ain no aout fl LCL LUC RTI RNO HIREL stop w' (wans_g (gwb []) true) EL HW' HPp HASK) as EM.
  destruct (Zg_inflate_topFL.zi_stepGF s_a x comprc ain aout (gwb []) true fl HIREL HATY topA_ZC) as (s_c' & EZI & HIREL' & HATY' & EWW & RQc). cbv zeta in EZI, HIREL', HATY', EWW.
  pose proof (inflate_p_rq (wans_g (gwb []) true) s_a zc fl) as RQa.
  rewrite EM in EZI, HIREL', HATY', EWW, RQa. cbn [fst snd] in EZI, HIREL', HATY', EWW, RQa.
  destruct (topA_cfacts spb Fr stop w' EL HW' HP' HRST) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10). cbv zeta in *.
  destruct (topA_succ_noask spb Fr stop w' HW' HP' HASK) as (HPQ' & HIFF').
  assert (ECF : w_c (Zg_inflate_topFL.fin_w fl stop w') = Zg_inflate_top.fin_c stop w').
  { destruct stop; cbn [Zg_inflate_topFL.fin_w Zg_inflate_top.fin_c]; [|reflexivity]. destruct (lv_cond fl (Zg_inflate_top.lv_S0 w') (Zg_inflate_top.lv_C0 w') (w_r w')); reflexivity. }
  assert (ERF : w_r (Zg_inflate_topFL.fin_w fl stop w') = w_r w').
  { destruct stop; cbn [Zg_inflate_topFL.fin_w]; [|reflexivity]. destruct (lv_cond fl (Zg_inflate_top.lv_S0 w') (Zg_inflate_top.lv_C0 w') (w_r w')); reflexivity. }
  destruct (Zg_inflate_topFL.fin_w fl stop w') as [s_f c_f r_f] eqn:EFW. cbn [w_s w_c w_r] in *. subst c_f r_f.
  destruct HMF as (STK' & IR' & ZSH' & IN' & OUT' & MI' & AGK & WM').
  cbn [XA ipX ix_sp ix_lo ix_L ix_rest0 ix_m0 ix_live ix_cfr il_S il_NO w_c w_r w_s ix_ra ix_gp ix_tp ix_s0 ix_s1 ix_s2 ix_s3 ix_s4 ix_s5 ix_s6 ix_s7 ix_s8 ix_s9 ix_s10 ix_s11] in *.
  destruct topA_lens as (LI & LR). destruct topA_As as [EAs HW]. destruct topA_live as (INs & INb & LVw & _). destruct ENV as (HA & _).
  destruct INU as (INpu & PU1 & PU2). destruct INC as (INpc & PC1 & PC2). unfold zlength in LCL, LUC.
  pose proof (af_live_range RT AF Σ m pu ku HA (INb _ INpu)) as (Pu0 & PuLO & _). pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (proj1 (af_acc_live RT AF Σ m pu ku HA (INb _ INpu))) as WRu.
  assert (UARR : u8arr bsegs m U (to_bytes uc)) by (split; [exact UBYT| apply (wr_at_sub m pu ku); [exact WRu| lia| unfold to_bytes; rewrite length_map; lia| unfold to_bytes; rewrite length_map; lia]]).
  destruct (uncompr_splitGA m U uc no aout UARR ltac:(lia) ltac:(lia) ltac:(unfold zlength; lia)) as (LR0 & U1 & UM & U3).

  destruct topA_live as (_ & _ & _ & (ow & LVo & Hown)).
  pose proof (af_live_disj RT AF Σ m As ZI_SIZE pu ku ow base HA LVo ltac:(apply in_or_app; right; exact INpu)) as DApu.
  pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ m sf sk HA INsf))) pu ku (INb _ INpu)) as DSpu. pose proof (fs_size_nonneg sk) as FSN.
  assert (DWpu : hasw = true -> Awl + ZI_WIN <= pu \/ pu + ku <= Awl).
  { intros HH. exact (af_live_disj RT AF Σ m Awl ZI_WIN pu ku [] ([(As, ZI_SIZE)] ++ base) HA (LVw HH) ltac:(cbn [app]; right; exact INpu)). }

  assert (AGU : forall a, U <= a < U + size -> (a < U + no \/ U + no + aout <= a) -> m' (wa a) = m (wa a)).
  { intros a Ha Hne. apply AGK. apply CPK.
    - unfold CP. cbn [XA ipX ix_live ix_cfr ix_sp]. unfold wa. rewrite Z_to_bv_bv_unsigned. rewrite unsigned_lit by ul. split.
      + right; right; left. exists pu, ku. split; [exact (INb _ INpu)| lia].
      + unfold ix_W. cbn [XA ipX ix_L ix_rest0 il_S il_As il_NO outside]. rewrite LR. clear - Ha Hne DApu DSpu SF1 SF2 FSN PU1 PU2 RNO RTI. repeat split; lia.
    - intros HH. unfold wa. rewrite unsigned_lit by ul. pose proof (DWpu HH) as DW. clear - Ha DW PU1 PU2 RNO RTI. lia. }
  assert (U1' : u8arr bsegs m' U (firstn (Z.to_nat no) (to_bytes uc))).
  { destruct U1 as [B1 W1]. split; [| eapply wr_at_wmono'; [exact W1| exact WM']].
    apply (bytes_at_agree bsegs m m' _ _ B1). unfold to_bytes. rewrite length_firstn, length_map. intros a Ha. apply AGU; lia. }
  assert (U3' : u8arr bsegs m' (U + no + aout) (skipn (Z.to_nat no + Z.to_nat aout) (to_bytes uc))).
  { destruct U3 as [B3 W3]. split; [| eapply wr_at_wmono'; [exact W3| exact WM']].
    apply (bytes_at_agree bsegs m m' _ _ B3). unfold to_bytes. rewrite length_skipn, length_map. intros a Ha. apply AGU; lia. }
  assert (ELOB : ir_put (w_r w') <= arr_len (ic_outbuf (Zg_inflate_top.fin_c stop w'))).
  { rewrite C8. pose proof HP' as (_ & _ & _ & _ & _ & _ & _ & _ & Pout & _). cbn [XA ipX ixP Z_infl_defs.ix_rest0 ix_rest0] in Pout. rewrite Pout. clear - LR C4 C5 RNO RTI. lia. }
  pose proof (uncompr_joinGA m' U uc no aout (Zg_inflate_top.fin_c stop w') (ir_put (w_r w')) ltac:(clear - RNO RTI; lia) ltac:(clear - C4 C5 RNO RTI; lia) ltac:(clear - RNO LUC RTI; unfold zlength; lia) ELOB U1' ltac:(unfold iout in OUT'; cbn [il_NO] in OUT'; exact OUT') U3') as UJ.

  destruct (izs_to_pubA m' _ _ (proj1 IR')) as ((q1 & q2 & PUB') & ZQ'). cbn [il_S il_NI il_NO] in PUB'.

  assert (ECH' : ichunks L s_f = i_chunks w As).
  { rewrite <- ECH. unfold ichunks. cbn [il_Aw il_As]. rewrite <- EAs.
    destruct w as [Aw0|] eqn:EW.
    - destruct HW as [NEa _]. destruct (is_window_blk s_f) eqn:E1; [| exfalso; pose proof (proj2 HIFF' eq_refl); congruence].
      destruct (is_window_blk s_a); [reflexivity| exfalso; exact (NEa eq_refl)].
    - rewrite HW. rewrite (proj1 HIFF' eq_refl). reflexivity. }
  assert (ESL : ZIface.zlength (arr_slice (ic_outbuf (Zg_inflate_top.fin_c stop w')) 0 (ic_next_out (Zg_inflate_top.fin_c stop w'))) = ic_next_out (Zg_inflate_top.fin_c stop w')) by (apply zlength_slice; lia).
  unfold FINPOST.
  rewrite EZI. cbn [zr_strm zr_consumed zr_output zr_rc zret_of_icall iz_z zs_total_in zs_total_out zstrm_of_icall].
  change (Prelim.zlength (arr_slice (ic_outbuf (Zg_inflate_top.fin_c stop w')) 0 (ic_next_out (Zg_inflate_top.fin_c stop w'))))
    with (ZIface.zlength (arr_slice (ic_outbuf (Zg_inflate_top.fin_c stop w')) 0 (ic_next_out (Zg_inflate_top.fin_c stop w')))).
  rewrite ESL. rewrite arr_len_of_list in LI. rewrite LI.
  exists m', q1, q2, (C + ti + ic_next_in (Zg_inflate_top.fin_c stop w')).
  split.
  {
    replace (wint (Zg_inflate_topFL.fin_rc fl stop w')) with (wz (Zg_inflate_topFL.fin_rc fl stop w')) by (unfold wint; apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity).
    rewrite <- (Z_to_bv_bv_unsigned sp). exact RS. }
  split. { split; [exact ART4| split; [exact MI'| split; [exact WM'|]]]. rewrite Z_to_bv_bv_unsigned in STK'. exact STK'. }
  split.
  {
    intros a Ha Ho. cbn [app map fst snd outside] in Ho.
    apply AGK. apply CPK.
      + split; [cbn [XA ipX ix_live ix_cfr ix_sp]; rewrite Z_to_bv_bv_unsigned; exact Ha|]. unfold ix_W. cbn [XA ipX ix_L ix_rest0 il_S il_As il_NO outside]. rewrite ?LR.
        unfold ZS_SIZEOF in Ho. destruct Ho as (H1 & H2 & H3).
        assert (HAs : ~ As <= bv_unsigned a < As + ZI_SIZE).
        { clear - H3 RNO RTI. unfold i_chunks in H3. destruct w; cbn [app map fst snd outside] in H3; tauto. }
        clear - H1 H2 HAs RNO RTI. repeat split; lia.
      + intros HH. destruct Ho as (_ & _ & H3). destruct w as [Aw0|]; [| discriminate HH]. destruct HW as [_ ->].
        cbn [i_chunks app map fst snd outside] in H3. exact (proj1 H3). }
  split. { rewrite C1, C3 in PUB'. first [exact PUB' | rewrite <- C5; exact PUB' | rewrite C5; exact PUB' | rewrite <- C5 in PUB'; exact PUB']. }
  split. { intros E. rewrite (C7 E). lia. }
  split.
  { rewrite <- ECH'. exists L, s_f. split; [reflexivity|]. split; [reflexivity|]. split; [split; [exact ZQ'| exact (proj2 IR')]|].
    split; [unfold IRELF; cbn [iz_s]; apply ICALLF_of; [exact HIREL'| rewrite RQc, RQa; symmetry; exact HRQ]|].
    split; [exact HATY'| split; [apply PATIqF_of; [exact HPQ'| rewrite RQa; exact HRQ5]| exact (PATIq_bk _ HPQ')]]. }
  rewrite C5. exact (proj1 UJ).
Qed.

Lemma topA_ask_fin : forall spb Fr w' Aw junk Σ4 ms (s_f : inflate_state) (c_f : icall),
  inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> ATY (w_s w') -> PATG (XA spb Fr) w' ->
  Zg_inflate_topFL.asked fl SLeave w' = true -> ix_ok (XA spb Fr) -> Z.of_nat (length junk) = ZI_WIN ->
  rt_live RT Σ4 = (Aw, ZI_WIN) :: rt_live RT Σ -> rt_sp0 RT Σ4 = rt_sp0 RT Σ -> rt_frames RT Σ4 = rt_frames RT Σ ->

  s_f = updw_core (iset_window (iset_window_blk (w_s (lv_w w')) (@Some ZProg.blk 6%N)) (iarr_u8_of (gwb junk) 0 32768))
                  (ic_outbuf (w_c w')) (ir_put (w_r w')) (Zg_inflate_top.lv_o w') ->
  c_f = w_c (lv_w w') ->
  IFINA RT (XA spb Fr) (il_setw L Aw) (CPW (XA spb Fr) Aw) (Zg_inflate_topFL.fin_rc fl SLeave w') (mkW s_f c_f (w_r w')) Σ4 ms ->
  FINPOST Σ4 (Some Aw) ms.
Proof.
  intros spb Fr w' Aw junk Σ4 ms s_f c_f EL HW' HT' HP' HASK XO LJ LV4 ESP4 EFR4 ESF ECF HIF.
  pose proof (PATG_P _ _ HP') as HPp. rewrite (topXP_eq spb Fr) in HPp.

  pose proof (Zg_inflate_topFL.top_model_ask ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S C U cl size comprc uc x wP As lo s_a Awl ain no aout fl LCL LUC RTI RNO HIREL w' (Some (6%N, gwb junk)) EL HW' HPp HASK) as EM.
  (* by rewriting only: a conversion step on the updw_core term makes the kernel compute the 32768-byte window *)
  assert (RQa : rq s_f = rq s_a).
  { rewrite ESF, rq_updw_core, rq_iset_window, rq_iset_window_blk. exact (rq_loop_leave s_a zc fl w' EL). }
  destruct (Zg_inflate_topFL.zi_step_eqF ain aout fl s_a x comprc (gwb junk) true _ _ _ _ HIREL HATY topA_ZC eq_refl EM) as (s_c' & EZI & HIREL' & HATY' & RQc). clear EM.
  destruct (topA_cfacts spb Fr SLeave w' EL HW' HP' I) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
  assert (EFC : Zg_inflate_top.fin_c SLeave w' = w_c (lv_w w')) by reflexivity. rewrite EFC in C1, C2, C3, C4, C5, C6, C7, C8. clear EFC.
  pose proof (lvw_more w') as (Ews & _ & Ewb & Emd & _ & _ & _ & _ & _ & Eno & Eob & Ein).
  pose proof (Zg_inflate_topFL.top_wfacts ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S C U cl size comprc uc x wP As lo Awl ain no aout fl LCL LUC RTI RNO _ HW' HPp) as (WF1 & _ & _ & RO & ROP & RP & _).
  pose proof HP' as HP0. destruct HP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB & _ & _) & _). cbn [w_r] in POB.
  destruct (Zg_inflate_top.s_blk_facts (w_s (lv_w w')) 6%N junk (ic_outbuf (w_c w')) (ir_put (w_r w')) (Zg_inflate_top.lv_o w') WF1 ltac:(clear - RO RNO RTI; lia)
              ltac:(intros jj Hj; apply POB; clear - Hj ROP RO RNO RTI; unfold Zg_inflate_top.lv_o in *; lia)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  destruct (Zg_inflate_top.lvw_fields w') as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
  lazymatch type of HATY' with ATY ?sf =>
    assert (HPQ' : PATIq sf); [apply Z_zriA.PATIq_intro; [apply (Zg_inflate_top.PATIq_of_PATG_w _ w' sf (PATG_P _ _ HP')); rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7; try assumption; left; exact G5|]
      | ] end.
  {
    pose proof HP' as HP1. unfold PATG in HP1. cbv zeta in HP1.
    pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HP1)))))))))))) as PBK. clear HP1.
    unfold bk_ok in *. rewrite (s_blk_back (w_s (lv_w w')) 6%N junk (ic_outbuf (w_c w')) (ir_put (w_r w')) (Zg_inflate_top.lv_o w')), (lvw_back w'), F5, G5. exact PBK. }

  rewrite <- ESF in HIREL', HATY', HPQ', F1, F2, F3, F4, F5, F6, F7, F8, F9.
  rewrite <- ECF in EZI, HIREL', C1, C2, C3, C4, C5, C6, C7, C8, Eno. clear ESF ECF Eob Ein.
  destruct HIF as (m' & RS & HMF & ART4).
  destruct HMF as (STK' & IR' & ZSH' & IN' & OUT' & MI' & AGK & WM'). destruct IR' as [IZS IST']. cbn [w_s w_c w_r] in IZS, IST', OUT'.
  cbn [XA ipX ix_sp ix_lo ix_L ix_rest0 ix_m0 ix_live ix_cfr il_S il_NO ix_ra ix_gp ix_tp ix_s0 ix_s1 ix_s2 ix_s3 ix_s4 ix_s5 ix_s6 ix_s7 ix_s8 ix_s9 ix_s10 ix_s11]
    in RS, STK', IZS, IST', ZSH', IN', OUT', AGK, WM'.
  unfold Zg_inflate_top.lv_o in RO, ROP.
  destruct topA_lens as (LI & LR). destruct topA_As as [EAs HW]. destruct topA_live as (INs & INb & LVw & _). destruct ENV as (HA & _).
  destruct INU as (INpu & PU1 & PU2). destruct INC as (INpc & PC1 & PC2). unfold zlength in LCL, LUC.
  pose proof (af_live_range RT AF Σ m pu ku HA (INb _ INpu)) as (Pu0 & PuLO & _). pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  pose proof (proj1 (af_acc_live RT AF Σ m pu ku HA (INb _ INpu))) as WRu.
  assert (UARR : u8arr bsegs m U (to_bytes uc)).
  { split; [exact UBYT|]. clear - WRu PU1 PU2 LUC RNO RTI. apply (wr_at_sub m pu ku); [exact WRu| lia| unfold to_bytes; rewrite length_map; lia| unfold to_bytes; rewrite length_map; lia]. }
  destruct (uncompr_splitGA m U uc no aout UARR ltac:(clear - RNO RTI; lia) ltac:(clear - RNO RTI; lia) ltac:(clear - RNO LUC RTI; unfold zlength; lia)) as (LR0 & U1 & UM & U3).

  destruct topA_live as (_ & _ & _ & (ow & LVo & Hown)).
  pose proof (af_live_disj RT AF Σ m As ZI_SIZE pu ku ow base HA LVo ltac:(apply in_or_app; right; exact INpu)) as DApu.
  pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ m sf sk HA INsf))) pu ku (INb _ INpu)) as DSpu. pose proof (fs_size_nonneg sk) as FSN.
  assert (DWpu : hasw = true -> Awl + ZI_WIN <= pu \/ pu + ku <= Awl).
  { intros HH. exact (af_live_disj RT AF Σ m Awl ZI_WIN pu ku [] ([(As, ZI_SIZE)] ++ base) HA (LVw HH) ltac:(cbn [app]; right; exact INpu)). }

  pose proof (af_live_range RT AF Σ4 m' Aw ZI_WIN ART4 ltac:(rewrite LV4; left; reflexivity)) as (AW0 & AWLO & _).
  assert (NCL : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) usp a -> ~ (Aw <= a < Aw + ZI_WIN)).
  { intros a Ha. destruct ENV as (_ & _ & _ & LO1 & LO2 & _).
    pose proof (af_live_range RT AF Σ4 m' Aw ZI_WIN ART4 ltac:(rewrite LV4; left; reflexivity)) as (_ & AW1 & AW2). rewrite ESP4 in AW1.
    destruct Ha as [H|[H|[(p & n & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    - clear - H AW1 LO1 LO2 RNO RTI. unfold ZA_STACK in LO2. lia.
    - pose proof (client_static_range a H) as CR. clear - CR AW2 RNO RTI. unfold SEGTOP_A in *. lia.
    - pose proof (af_live_disj RT AF Σ4 m' Aw ZI_WIN p n [] (rt_live RT Σ) ART4 ltac:(rewrite LV4; reflexivity) Hin) as D. clear - D H RNO RTI. lia.
    - rewrite <- EFR4 in Hin. pose proof (proj2 (proj2 (proj2 (af_frames_range RT AF Σ4 m' f k ART4 Hin))) Aw ZI_WIN ltac:(rewrite LV4; left; reflexivity)) as D.
      clear - D H RNO RTI. lia.
    - rewrite <- EFR4 in Hin. pose proof (proj1 (af_fshadow_apart RT AF Σ4 m' f k ART4 Hin) Aw ZI_WIN ltac:(rewrite LV4; left; reflexivity)) as D.
      clear - D H RNO RTI. lia. }

  assert (AGU : forall a, U <= a < U + size -> (a < U + no \/ U + no + aout <= a) -> m' (wa a) = m (wa a)).
  { intros a Ha Hne. apply AGK. split.
    - unfold CP. cbn [XA ipX ix_live ix_cfr ix_sp]. unfold wa. rewrite Z_to_bv_bv_unsigned. rewrite unsigned_lit by (clear - Ha U0 PU2 PuLO SPR RNO RTI; ul). split.
      + right; right; left. exists pu, ku. split; [exact (INb _ INpu)| clear - Ha PU1 PU2 RNO RTI; lia].
      + unfold ix_W. cbn [XA ipX ix_L ix_rest0 il_S il_As il_NO outside]. rewrite LR. clear - Ha Hne DApu DSpu SF1 SF2 FSN PU1 PU2 RNO RTI. repeat split; lia.
    - unfold wa. rewrite unsigned_lit by (clear - Ha U0 PU2 PuLO SPR RNO RTI; ul). apply NCL. right; right; left. exists pu, ku. split; [exact (INb _ INpu)| clear - Ha PU1 PU2 RNO RTI; lia]. }
  assert (U1' : u8arr bsegs m' U (firstn (Z.to_nat no) (to_bytes uc))).
  { destruct U1 as [B1 W1]. split; [| eapply wr_at_wmono'; [exact W1| exact WM']].
    apply (bytes_at_agree bsegs m m' _ _ B1). unfold to_bytes. rewrite length_firstn, length_map. intros a Ha. apply AGU; clear - Ha RTO RNO LUC RTI; lia. }
  assert (U3' : u8arr bsegs m' (U + no + aout) (skipn (Z.to_nat no + Z.to_nat aout) (to_bytes uc))).
  { destruct U3 as [B3 W3]. split; [| eapply wr_at_wmono'; [exact W3| exact WM']].
    apply (bytes_at_agree bsegs m m' _ _ B3). unfold to_bytes. rewrite length_skipn, length_map. intros a Ha. apply AGU; clear - Ha RTO RNO LUC RTI; lia. }
  assert (ELOB : ir_put (w_r w') <= arr_len (ic_outbuf c_f)).
  { rewrite C8. pose proof HP' as (_ & _ & _ & _ & _ & _ & _ & _ & Pout & _). cbn [XA ipX ixP Z_infl_defs.ix_rest0 ix_rest0] in Pout. rewrite Pout. clear - LR RP RNO RTI; lia. }
  pose proof (uncompr_joinGA m' U uc no aout c_f (ir_put (w_r w')) ltac:(clear - RNO RTI; lia) ltac:(clear - RP RNO RTI; lia) ltac:(clear - RNO LUC RTI; unfold zlength; lia) ELOB U1'
                ltac:(unfold iout in OUT'; cbn [il_NO] in OUT'; exact OUT') U3') as UJ.

  destruct (izs_to_pubA m' _ _ IZS) as ((q1 & q2 & PUB') & ZQ'). cbn [il_S il_NI il_NO] in PUB'.

  assert (ECH' : ichunks (il_setw L Aw) s_f = i_chunks (Some Aw) As).
  { unfold ichunks, i_chunks, il_setw, Z_updwin.il_setw. cbn [il_Aw il_As il_S il_NI il_NO]. cbv [z_wsize z_isize the_zapi zinst]. rewrite F9. reflexivity. }
  assert (ESL : ZIface.zlength (arr_slice (ic_outbuf c_f) 0 (ic_next_out c_f)) = ic_next_out c_f) by (apply zlength_slice; clear - C4 RNO RTI; lia).
  unfold FINPOST.
  rewrite EZI. cbn [zr_strm zr_consumed zr_output zr_rc zret_of_icall iz_z zs_total_in zs_total_out zstrm_of_icall].
  change (Prelim.zlength (arr_slice (ic_outbuf c_f) 0 (ic_next_out c_f))) with (ZIface.zlength (arr_slice (ic_outbuf c_f) 0 (ic_next_out c_f))).
  rewrite ESL. rewrite arr_len_of_list in LI. rewrite LI.
  exists m', q1, q2, (C + ti + ic_next_in c_f).
  split.
  {
    replace (wint (Zg_inflate_topFL.fin_rc fl SLeave w')) with (wz (Zg_inflate_topFL.fin_rc fl SLeave w')) by (unfold wint; apply Z_to_bv_eqm; rewrite Z.mod_mod by (clear; lia); reflexivity).
    rewrite <- (Z_to_bv_bv_unsigned sp). exact RS. }
  split. { split; [exact ART4| split; [exact MI'| split; [exact WM'|]]]. rewrite Z_to_bv_bv_unsigned in STK'. exact STK'. }
  split.
  {
    intros a Ha Ho. cbn [app map fst snd outside] in Ho.
    apply AGK. split.
      + split; [cbn [XA ipX ix_live ix_cfr ix_sp]; rewrite Z_to_bv_bv_unsigned; exact Ha|]. unfold ix_W. cbn [XA ipX ix_L ix_rest0 il_S il_As il_NO outside]. rewrite ?LR.
        unfold ZS_SIZEOF in Ho. destruct Ho as (H1 & H2 & H3).
        assert (HAs : ~ As <= bv_unsigned a < As + ZI_SIZE).
        { clear - H3 RNO RTI. unfold i_chunks in H3. destruct w; cbn [app map fst snd outside] in H3; tauto. }
        clear - H1 H2 HAs RNO RTI. repeat split; lia.
      + apply NCL. exact Ha. }
  split. { rewrite C1, C3 in PUB'. first [exact PUB' | rewrite <- C5; exact PUB' | rewrite C5; exact PUB' | rewrite <- C5 in PUB'; exact PUB']. }
  split. { intros E. rewrite (C7 E). clear; lia. }
  split.
  { rewrite <- ECH'. exists (il_setw L Aw), s_f. split; [reflexivity|]. split; [reflexivity|]. split; [split; [exact ZQ'| exact IST']|].
    split; [unfold IRELF; cbn [iz_s]; apply ICALLF_of; [exact HIREL'| rewrite RQc, RQa; symmetry; exact HRQ]|].
    split; [exact HATY'| split; [apply PATIqF_of; [exact HPQ'| rewrite RQa; exact HRQ5]| exact (PATIq_bk _ HPQ')]]. }
  rewrite C5. exact (proj1 UJ).
Qed.

Local Ltac walk_cps W c Hc Σ := to_cps RT AF W c Hc Σ MST.

Lemma topA_hasw3 : forall spb Fr w', PATG (XA spb Fr) w' -> is_window_blk (w_s w') <> None -> hasw = true.
Proof. intros spb Fr w' HP NE. destruct (topA_hasw_iff2 spb Fr w' HP) as [A B]. destruct w; [reflexivity| exfalso; exact (NE (A eq_refl))]. Qed.
Lemma topA_hasw4 : forall spb Fr w', PATG (XA spb Fr) w' -> is_window_blk (w_s w') = None -> w = None.
Proof. intros spb Fr w' HP E. exact (proj2 (topA_hasw_iff2 spb Fr w' HP) E). Qed.

Lemma topA_stmt : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp (wz TP_A) t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE m)))
    (fun c => exists (Σ' : rts RT) (w' : option Z), ASTA RT Σ' PMc (FINPOST Σ' w') c
       /\ (if wantsF then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunks w' As ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - (if wantsF then mcost ZI_WIN else 0) - ZA_INFLATE_COSTG ain aout
          <= rt_credit RT Σ').
Proof.
  intros. intros T cf Hcf Hk.
  apply (topA_loop t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 T cf Hcf). intros cf1 (Σ2 & spb & Fr & Hc1 & XO & HS & FR2 & LV2 & SP2 & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ cf1 Hc1) as (ms1 & HLP & Hc1'). clear Hc1.
  destruct (inf_loop ivar_ref fl (W0 s_a zc)) as [stop w'] eqn:EL.
  pose proof HLP as (HST & HW' & HA' & HP'). cbn [fst snd] in HST, HW', HA', HP'. clear HLP.
  assert (HRST : match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end).
  { destruct stop as [|rc]; [exact I|].
    destruct HST as (x1 & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x21 & x22 & x24 & x26 & x28 & x29 & x30 & x31 & F' & fc' & m' & _ & _ & _ & H). exact H. }
  destruct (topA_cfacts spb Fr stop w' EL HW' HP' HRST) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
  pose proof (topA_iw spb Fr stop w' EL HW' HP') as EIW.
  pose proof HS as (LVx & FRSx & SP0x).
  destruct topA_lens as (LI & LR). destruct topA_live as (INs & INb & LVw & _).
  pose proof (PATG_P _ _ HP') as HPp. rewrite (topXP_eq spb Fr) in HPp.
  pose proof (Zg_inflate_topFL.top_wfacts ra (wz usp) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S C U cl size comprc uc x wP As lo Awl ain no aout fl LCL LUC RTI RNO _ HW' HPp)
    as (WF1 & RM & RWS & RO & ROP & RP & RL & RH & EWB & EMO & EWS & ENO & EOB). unfold Zg_inflate_top.lv_o in RO, ROP.
  pose proof (lvw_more w') as (_ & _ & _ & _ & _ & _ & _ & _ & Er & _).
  assert (RIN : 0 <= ir_in (w_r w') < 2^31).
  { pose proof HP' as HP0. destruct HP0 as (_ & _ & _ & _ & _ & _ & Pin & _). rewrite C9, Pin. cbn [XA ipX ixP Z_infl_defs.ix_input]. rewrite LI. clear - RTI RNO; lia. }
  assert (PRw : 0 <= ir_put (w_r w') <= Z.of_nat (length (ix_rest0 (XA spb Fr)))).
  { cbn [XA ipX ix_rest0]. rewrite LR. exact RP. }
  assert (LVI2 : forall e, In e (ix_live (XA spb Fr)) -> In e (rt_live RT Σ2)) by (intros e He; rewrite LV2; exact He).
  assert (CHw : forall e, In e (ichunks L (w_s w')) -> In e (rt_live RT Σ)).
  { intros e He. rewrite ichunks_unfold in He. cbn [il_Aw il_As] in He. destruct (is_window_blk (w_s w')) as [b|] eqn:EB.
    - pose proof (topA_hasw3 spb Fr w' HP' ltac:(rewrite EB; discriminate)) as Hh. rewrite (LVw Hh). cbn [app].
      destruct He as [<-|[<-|[]]]; [left; reflexivity| right; left; reflexivity].
    - destruct He as [<-|[]]. exact INs. }
  destruct stop as [|rc].
  -
    pose proof (leaveA_front RT AF ADLER32 (XA spb Fr) w' Σ2 ms1 HST XO HS HW' HA' HP' C9 ltac:(cbn [XA ipX ix_flush]; clear - FL; lia)) as W.
    walk_cps W cf1 Hc1' Σ2. intros cf2 Hc2.
    destruct (ASTA_unpack RT Σ2 _ _ cf2 Hc2) as (ms2 & (x11 & x12 & H2) & Hc2'). clear Hc2.
    change (ix_flush (XA spb Fr)) with fl in H2.
    rewrite <- (Zg_inflate_topFL.lv_cond_v fl (w_s w') (w_c w') (w_r w') ltac:(clear - RO RNO RTI; lia)) in H2.
    change (s_rest (w_s w') (w_r w')) with (Zg_inflate_top.lv_S0 w') in H2. change (c_rest (w_c w') (w_r w')) with (Zg_inflate_top.lv_C0 w') in H2.
    destruct (lv_cond fl (Zg_inflate_top.lv_S0 w') (Zg_inflate_top.lv_C0 w') (w_r w')) eqn:EC.
    +
      assert (LVM2 : Z.of_nat (length (rt_live RT Σ2)) + 1 <= LIVE_MAX) by (rewrite LV2; exact LVM).
      assert (CRED2 : mcost ZI_WIN <= rt_credit RT Σ2) by (clear - CR2 CRED RNO RTI; lia).
      assert (CH0' : za_chain m (wz usp) s0 ras0) by (rewrite Z_to_bv_bv_unsigned; exact CH0).
      assert (Pwin' : is_window_blk (w_s (lv_w w')) <> None -> ix_hasw (XA spb Fr) = true).
      { intros NE. rewrite EWB in NE. exact (topA_hasw3 spb Fr w' HP' NE). }
      assert (PHW' : ix_hasw (XA spb Fr) = true -> is_window_blk (w_s (lv_w w')) <> None).
      { cbn [XA ipX ix_hasw]. intros Hh E. rewrite EWB in E. pose proof (topA_hasw4 spb Fr w' HP' E) as Ew. rewrite Ew in Hh. discriminate Hh. }
      pose proof WF1 as (Hwb & Hws & Hwn & Hwh & _).
      assert (RO' : 0 <= ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w')) < 2^31) by (rewrite Er; clear - RO RNO RTI; lia).
      assert (ROP' : ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w')) <= ir_put (w_r (lv_w w'))) by (rewrite Er; exact ROP).
      assert (ENO' : ic_next_out (w_c (lv_w w')) = ir_put (w_r (lv_w w'))) by (rewrite Er; exact ENO).
      assert (PR2 : 0 <= ir_put (w_r (lv_w w')) <= Z.of_nat (length (ix_rest0 (XA spb Fr)))) by (rewrite Er; exact PRw).
      assert (RR1 : Z.of_nat (length (ix_rest0 (XA spb Fr))) < 2^31) by (cbn [XA ipX ix_rest0]; rewrite LR; clear - RNO RTI; lia).
      pose proof (leaveA_call_cps RT AF PMc FDO MST UPDW (XA spb Fr) (lv_w w') Σ2 x11 x12 ms2 ras0 XO HS eq_refl INT CH0' LVM2 CRED2
                    Pwin' PHW' Hwb Hws Hwn Hwh RO' ROP' ENO' PR2 RR1 H2) as WC.
      apply (WC T cf2 Hc2'). clear WC. intros cf3 (Σ3 & Aw & sw & ow & Hc3 & HM & LV3 & FR3 & SP3 & CR3).
      destruct (ASTA_unpack RT Σ3 _ _ cf3 Hc3) as (ms3 & H3 & Hc3'). clear Hc3.
      rewrite EWB in HM, CR3.
      assert (FRS3 : rt_frames RT Σ3 = ix_frames (XA spb Fr)) by (rewrite FR3; exact FRSx).
      assert (SP03 : rt_sp0 RT Σ3 = ix_sp0 (XA spb Fr)) by (rewrite SP3; exact SP0x).
      assert (LVI3 : forall e, In e (ix_live (XA spb Fr)) -> In e (rt_live RT Σ3)) by (intros e He; rewrite LV3; apply in_or_app; right; exact (LVI2 e He)).
      assert (RI : 0 <= ir_in (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RIN RNO RTI; lia).
      assert (RH' : 0 <= ir_have (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RH RNO RTI; lia).
      assert (ROu : 0 <= ir_out (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RO RL RNO RTI; lia).
      assert (RL' : 0 <= ir_left (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RL RNO RTI; lia).
      assert (RR : - 2^31 <= ir_ret (w_r (lv_w w')) < 2^31) by (rewrite Er; exact C10).
      destruct (is_window_blk (w_s w')) as [b|] eqn:EB.
      *
        destruct HM as (EAw & Esw & Eow). subst Aw sw ow. cbn [app] in LV3.
        pose proof (topA_hasw3 spb Fr w' HP' ltac:(rewrite EB; discriminate)) as Hh.
        assert (HASK : Zg_inflate_topFL.asked fl SLeave w' = false) by (unfold Zg_inflate_topFL.asked, no_window; rewrite EC, EWB; reflexivity).
        assert (CHL : forall e, In e (ichunks (il_setw L Awl) (w_s (mkW (updw_core (w_s (lv_w w')) (ic_outbuf (w_c (lv_w w'))) (ir_put (w_r (lv_w w'))) (ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w'))))
                                                                  (w_c (lv_w w')) (w_r (lv_w w'))))) -> In e (rt_live RT Σ3)).
        { intros e He. rewrite w_s_mkW, ichunks_unfold in He. rewrite is_window_blk_updw_core, EWB in He. unfold il_setw, Z_updwin.il_setw in He. cbn [il_Aw il_As il_S il_NI il_NO app] in He.
          rewrite LV3, LV2, (LVw Hh). cbn [app]. destruct He as [<-|[<-|[]]]; [left; reflexivity| right; left; reflexivity]. }
        pose proof (leaveA_tail_cps RT AF PMc MST (XA spb Fr) (il_setw L Awl) (CPW (XA spb Fr) Awl) _ Σ3 ms3 XO FRS3 SP03 (fun a H => proj1 H) LVI3 CHL eq_refl PR2
                      ltac:(cbn [XA ipX ix_flush]; clear - FL; lia) RI RH' ROu RL' RR H3) as WT.
        apply (WT T cf3 Hc3'). clear WT. intros cf4 (Σ4 & Hc4 & FR4 & LV4 & SP4 & CR4).
        apply Hk. exists Σ4, w. unfold wantsF; rewrite EIW, HASK. cbn [andb].
        split.
        { eapply ASTA_conseq; [exact Hc4|]. intros ms H4.
          apply (topA_noask_fin spb Fr SLeave w' (CPW (XA spb Fr) Awl) Σ4 ms EL HW' HA' HP' I HASK XO (fun a H => proj1 H) ltac:(intros a Ha Hr; split; [exact Ha| exact (Hr Hh)])
                   ltac:(rewrite LV4, LV3, LV2; reflexivity)).
          cbn [Zg_inflate_topFL.fin_rc Zg_inflate_topFL.fin_w]. rewrite EC. unfold Zg_inflate_top.lv_o.
          rewrite Er in H4. rewrite ?w_r_mkW in H4. replace (ix_flush (XA spb Fr)) with fl in H4 by reflexivity. rewrite EOB in H4. exact H4. }
        split; [reflexivity|]. split; [rewrite LV4, LV3, LV2; exact LVE|]. split; [exact FR4|]. split; [rewrite SP4, SP3; exact SP2|].
        clear - CR2 CR3 CR4 RNO RTI. lia.
      *
        destruct HM as ((junk & LJ & Esw) & Eow). subst sw ow.
        pose proof (topA_hasw4 spb Fr w' HP' EB) as Ew.
        assert (HASK : Zg_inflate_topFL.asked fl SLeave w' = true) by (unfold Zg_inflate_topFL.asked, no_window; rewrite EC, EWB; reflexivity).
        assert (CHL : forall e, In e (ichunks (il_setw L Aw) (w_s (mkW (updw_core (Z_updwin.s_fresh (w_s (lv_w w')) 6%N junk) (ic_outbuf (w_c (lv_w w'))) (ir_put (w_r (lv_w w'))) (ir_out (w_r (lv_w w')) - ir_left (w_r (lv_w w'))))
                                                                  (w_c (lv_w w')) (w_r (lv_w w'))))) -> In e (rt_live RT Σ3)).
        { intros e He. rewrite w_s_mkW, ichunks_unfold in He. rewrite is_window_blk_updw_core, is_window_blk_fresh in He. unfold il_setw, Z_updwin.il_setw in He. cbn [il_Aw il_As il_S il_NI il_NO app] in He.
          rewrite LV3, LV2. cbn [app]. destruct He as [<-|[<-|[]]]; [left; reflexivity| right; exact INs]. }
        pose proof (leaveA_tail_cps RT AF PMc MST (XA spb Fr) (il_setw L Aw) (CPW (XA spb Fr) Aw) _ Σ3 ms3 XO FRS3 SP03 (fun a H => proj1 H) LVI3 CHL eq_refl PR2
                      ltac:(cbn [XA ipX ix_flush]; clear - FL; lia) RI RH' ROu RL' RR H3) as WT.
        apply (WT T cf3 Hc3'). clear WT. intros cf4 (Σ4 & Hc4 & FR4 & LV4 & SP4 & CR4).
        apply Hk. exists Σ4, (Some Aw). unfold wantsF; rewrite EIW, HASK, Ew. cbn [andb].
        split.
        { eapply ASTA_conseq; [exact Hc4|]. intros ms H4.
          apply (topA_ask_fin spb Fr w' Aw junk Σ4 ms _ _ EL HW' HA' HP' HASK XO LJ ltac:(rewrite LV4, LV3, LV2; reflexivity) ltac:(rewrite SP4, SP3; exact SP2) FR4 eq_refl eq_refl).
          rewrite Er in H4. rewrite ?w_r_mkW in H4. replace (ix_flush (XA spb Fr)) with fl in H4 by reflexivity.
          replace (ret_model fl (wrap32 (ir_in (w_r w') - ir_have (w_r w'))) (wrap32 (ir_out (w_r w') - ir_left (w_r w'))) (w_r w')) with (Zg_inflate_topFL.fin_rc fl SLeave w') in H4 by reflexivity.
          assert (ELVO : ir_out (w_r w') - ir_left (w_r w') = Zg_inflate_top.lv_o w') by reflexivity.
          rewrite (s_fresh_unfold (w_s (lv_w w')) 6%N junk), EOB, ELVO in H4. exact H4. }
        split; [exists Aw; reflexivity|]. split; [rewrite LV4, LV3, LV2, LVE; rewrite Ew; reflexivity|]. split; [exact FR4|]. split; [rewrite SP4, SP3; exact SP2|].
        clear - CR2 CR3 CR4 RNO RTI. lia.
    +
      assert (HASK : Zg_inflate_topFL.asked fl SLeave w' = false) by (unfold Zg_inflate_topFL.asked; rewrite EC; reflexivity).
      pose proof (ILTA_of_ILVA RT (XA spb Fr) (lv_w w') Σ2 x11 x12 ms2 H2) as H3.
      assert (CHL : forall e, In e (ichunks (ix_L (XA spb Fr)) (w_s (lv_w w'))) -> In e (rt_live RT Σ2)).
      { intros e He. rewrite ichunks_unfold in He. rewrite EWB in He. rewrite LV2. apply CHw. rewrite ichunks_unfold. exact He. }
      assert (PR2 : 0 <= ir_put (w_r (lv_w w')) <= Z.of_nat (length (ix_rest0 (XA spb Fr)))) by (rewrite Er; exact PRw).
      assert (RI : 0 <= ir_in (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RIN RNO RTI; lia).
      assert (RH' : 0 <= ir_have (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RH RNO RTI; lia).
      assert (ROu : 0 <= ir_out (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RO RL RNO RTI; lia).
      assert (RL' : 0 <= ir_left (w_r (lv_w w')) < 2^32) by (rewrite Er; clear - RL RNO RTI; lia).
      assert (RR : - 2^31 <= ir_ret (w_r (lv_w w')) < 2^31) by (rewrite Er; exact C10).
      pose proof (leaveA_tail_cps RT AF PMc MST (XA spb Fr) (ix_L (XA spb Fr)) (CP (XA spb Fr)) (lv_w w') Σ2 ms2 XO FRSx SP0x (fun a H => H) LVI2 CHL eq_refl PR2
                    ltac:(cbn [XA ipX ix_flush]; clear - FL; lia) RI RH' ROu RL' RR H3) as WT.
      apply (WT T cf2 Hc2'). clear WT. intros cf3 (Σ3 & Hc3 & FR3 & LV3 & SP3 & CR3).
      apply Hk. exists Σ3, w. unfold wantsF; rewrite EIW, HASK. cbn [andb].
      split.
      { eapply ASTA_conseq; [exact Hc3|]. intros ms H4.
        apply (topA_noask_fin spb Fr SLeave w' (CP (XA spb Fr)) Σ3 ms EL HW' HA' HP' I HASK XO (fun a H => H) (fun a H _ => H) ltac:(rewrite LV3, LV2; reflexivity)).
        cbn [Zg_inflate_topFL.fin_rc Zg_inflate_topFL.fin_w]. rewrite EC.
        change (ix_flush (XA spb Fr)) with fl in H4. rewrite Er in H4. exact H4. }
      split; [reflexivity|]. split; [rewrite LV3, LV2; exact LVE|]. split; [exact FR3|]. split; [rewrite SP3; exact SP2|].
      clear - CR2 CR3 RNO RTI. lia.
  -
    pose proof (IRETT_of_IRET RT (XA spb Fr) rc w' Σ2 ms1 HST) as H1.
    assert (CHL : forall e, In e (ichunks (ix_L (XA spb Fr)) (w_s w')) -> In e (rt_live RT Σ2)) by (intros e He; rewrite LV2; exact (CHw e He)).
    pose proof (epilogueA_cps RT AF PMc MST (XA spb Fr) (ix_L (XA spb Fr)) (CP (XA spb Fr)) rc w' Σ2 ms1 XO FRSx SP0x (fun a H => H) LVI2 CHL eq_refl PRw H1) as WE.
    apply (WE T cf1 Hc1'). clear WE. intros cf2 (Σ3 & Hc3 & FR3 & LV3 & SP3 & CR3).
    apply Hk. exists Σ3, w. unfold wantsF; rewrite EIW. cbn [Zg_inflate_topFL.asked andb].
    split.
    { eapply ASTA_conseq; [exact Hc3|]. intros ms H4.
      exact (topA_noask_fin spb Fr (SRet rc) w' (CP (XA spb Fr)) Σ3 ms EL HW' HA' HP' HRST eq_refl XO (fun a H => H) (fun a H _ => H) ltac:(rewrite LV3, LV2; reflexivity) H4). }
    split; [reflexivity|]. split; [rewrite LV3, LV2; exact LVE|]. split; [exact FR3|]. split; [rewrite SP3; exact SP2|].
    clear - CR2 CR3 RNO RTI. lia.
Qed.
End TOPA.

(* flush A's inflate at flush 0 or 4 over the flush relation (A/Zg_infl_ifaceF, inflF-r1 a629279c) *)
Theorem inflate_proofFL : forall RT (AF : art_facts RT), stack_malloc_contract RT 0 -> updatewindow_cpsG RT -> adler32_specA ->
  forall fl, (fl = 0 \/ fl = 4) -> arms_okG RT fl -> inflate_cpsF RT fl.
Proof.
  intros RT AF SM0 UPDW ADLER32 fl FL ARMS. unfold inflate_cpsF.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S C cl U size As w base comprc uc is ain no aout p1 p2 lo.
  intros FDO MST -> -> -> PUB ZR LVE SOK ENV (ras0 & INT & CH0) CBYT CRNG LCL C0 (pc & kc & INpc & PC1 & PC2) UBYT LUC U0 (pu & ku & INpu & PU1 & PU2) SEPCU T1 T2 T3 T4 N1 N2 N3 N4 O1 O2.
  cbv zeta. intros LVM CRED.
  destruct ZR as (L0 & s_a & ECH & ES0 & HZQ & HIRF & HATY & HPQF & HBK0).   (* B: the flush relation's last conjunct bk_ok *)
  unfold IRELF, ICALLF in HIRF. destruct HIRF as (HE & HU & HI1 & HI2 & HR1 & HR2).
  assert (HIREL : IREL s_a is) by exact (conj HE (conj HU (conj HI1 HI2))).
  assert (HRQ : rq s_a = rq (iz_s is)) by (unfold rq; rewrite HR1, HR2; reflexivity).
  unfold PATIqF in HPQF. destruct HPQF as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10).
  assert (HPQ : PATIq s_a) by exact (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 (conj P6 (conj P7 (conj P8 HBK0)))))))).   (* B's PATIq: P's + bk_ok *)
  assert (HRQ5 : rq s_a = (5, 15)) by (unfold rq; rewrite P9, P10; reflexivity).
  pose proof SOK as (_ & (sf & sk & INsf & SF1 & SF2) & _). unfold ZS_SIZEOF in SF2.
  change (mcost 32768) with (mcost ZI_WIN) in CRED.
  destruct (zi_inflateF comprc is ain aout true fl) as [[[[is' ai'] ao'] bs] rc] eqn:EI.
  eapply cps_conseq.
  { exact (topA_stmt RT AF SM0 UPDW ADLER32 fl FL ARMS Σ PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m S C cl U size As w base comprc uc is p1 p2 lo L0 s_a ras0 sf sk pc kc pu ku ain no aout
             FDO MST PUB (eq_sym ECH) ES0 HZQ HIREL HATY HPQ HRQ HRQ5 LVE SOK INsf SF1 SF2 ENV INT CH0 CBYT CRNG LCL C0 (conj INpc (conj PC1 PC2)) UBYT LUC U0 (conj INpu (conj PU1 PU2))
             SEPCU (conj T1 (conj T2 (conj T3 T4))) (conj N1 (conj N2 (conj N3 N4))) (conj O1 O2) LVM CRED t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6). }
  { intros c Hc. rewrite Z_to_bv_bv_unsigned. exact Hc. }
  cbv beta. intros c (Σ' & w' & HA & HW & HL & HF & HS & HC).
  unfold FINPOST in HA. rewrite EI in HA.
  destruct (ASTA_unpack RT Σ' _ _ c HA) as (ms & (m' & p1' & p2' & ni' & H7) & Hc'). clear HA.
  exists Σ', w', p1', p2', ni'. split; [| split; [exact HW| split; [exact HL| split; [exact HF| split; [exact HS| exact HC]]]]].
  eapply ASTA_conseq; [exact Hc'|]. intros ms0 <-. exists m'. exact H7.
Qed.
