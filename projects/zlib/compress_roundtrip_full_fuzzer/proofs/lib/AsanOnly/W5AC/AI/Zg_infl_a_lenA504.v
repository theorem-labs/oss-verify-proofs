(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [K504]                     the W5AR tree twin of                             md5                                  (AgentSubmission.W5AD. -> .W5AR., 29 times; by                     ). *)
(* [K504]                    (          s3, option A): the DELTA K504 sibling of Zg_infl_a_lenA.v md5                                 , by                          only lenG_fin / lenG_core / lenG__pre / lenG__core, each +504, in the K504 vocabulary; everything else comes from Zg_infl_a_lenA itself. *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lenA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lenA.v, source md5
  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_a_dist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_c_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_MATCH1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENEXT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_matchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_len1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_lenextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_len1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_lenA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hdrJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_iface504A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_k504A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_len1A504.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenA504.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenextA504.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_lenextA504.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_len1A504.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Notation pullr := RefInflateArmLib.pullr.
Import Zg_infl_c_kit.

Section A_LEN2G.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis DIST_CORE : dist_coreK504 RT.
Hypothesis LEN_FAST : len_fastK504 RT.
Let LENEXT_ON : lenext_core_onG504 RT := lenextG_core_on504 RT AF DIST_CORE.
Let LENEXT_OFF : lenext_core_offG504 RT := lenextG_core_off504 RT AF DIST_CORE.

Lemma lenG_fin504 : forall X s0 c r rt here sb Σ q ms,
  ILOOPk504 RT X (mkW sb c r) Σ PC_LEN_T q ms -> len_QT X here rt r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s0 c r) -> Zg_infl_defs.FLW (is_wrap s0) (is_flags s0) (is_check s0) -> ATY s0 ->
  is_window_blk sb = is_window_blk s0 -> (forall B, iset_back sb B = iset_back s0 B) ->
  ir_in rt = ir_in r -> ir_out rt = ir_out r -> ir_ret rt = ir_ret r -> ir_put rt = ir_put r -> ir_left rt = ir_left r ->
  code_bits here <= ir_bits rt <= 63 -> 0 <= ir_hold rt < 2^64 -> 0 <= ir_have rt < 2^32 -> 0 <= ir_next rt ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  (forall w2, len_tailnext c here rt sb = Some w2 -> WINV w2 /\ is_mode (w_s w2) = LENEXT) ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (len_tail c here rt sb) ms' /\ PATG X (wof (len_tail c here rt sb))) ms.
Proof.
  intros X s0 c r rt here sb Σ q ms HL HQ XO HS HP Pf0 HT0 EWB ESBB EI EO ER EP EL RB RH RHV RNX RPUT HWN.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  eapply evt_cut; [exact (lenA_tail504 (ALLOC := ALLOC) RT AF X sb c r rt here Σ q ms HL HQ XO HS ltac:(rewrite EWB;
    exact Pwin) ltac:(intros _; pose proof (f_equal is_wbits (ESBB 0)) as EB; cbn in EB; rewrite EB; exact Pwb) EI EO ER
    EP EL RB RH RHV RNX RPUT)|].   (* [N4a] *)
  intros ms1 H1. unfold len_tail. unfold len_tailnext in HWN. cbv zeta. cbv zeta in HWN. unfold addback. unfold addback in HWN. unfold lt_lx, lt_s1 in H1.
  rewrite !ESBB in H1. rewrite !ESBB in HWN. rewrite !ESBB.
  set (Bm := swrap32 (is_back sb + code_bits here)) in *.
  destruct (code_op here =? 0).
  { apply evt_done. split; [exact H1|]. cbn [wof].
    eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold LIT, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity|]. exact Pisr. }
  destruct (negb (Z.land (code_op here) 32 =? 0)).
  { apply evt_done. split; [exact H1|]. cbn [wof].
    eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity|]. exact Pisr. }
  destruct (negb (Z.land (code_op here) 64 =? 0)).
  { apply evt_done. split; [exact H1|]. cbn [wof].
    eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity|]. exact Pisr. }
  cbn [orb] in HWN. destruct (HWN _ eq_refl) as [HW3 HM3].
  assert (HP3 : PATG X (mkW (iset_mode (iset_extra (iset_length (iset_back s0 Bm) (code_val here)) (Z.land (code_op here) 15)) LENEXT) c (ddrop rt (code_bits here)))).
  { eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold LENEXT, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity|]. exact Pisr. }
  assert (HT3 : ATY (iset_mode (iset_extra (iset_length (iset_back s0 Bm) (code_val here)) (Z.land (code_op here) 15)) LENEXT)) by (apply (ATY_same s0); [exact HT0| reflexivity..]).
  destruct (Z.eqb_spec (Z.land (code_op here) 15) 0) as [E0|NE0].
  - destruct H1 as (q' & H1' & HE). exact (LENEXT_OFF X _ Σ q' ms1 H1' HE XO HS HW3 HT3 HP3 HM3 E0).
  - destruct H1 as (q' & H1' & HE). exact (LENEXT_ON X _ Σ q' ms1 H1' HE XO HS HW3 HT3 HP3 HM3 NE0).
Qed.

Lemma lenG_core504 : len_coreK504 RT.
Proof.
  intros X [s c r] Σ q ms HL HH E26 XO HS HW HT HP HM. cbn [w_s w_r] in HM, HH, E26, HT.

  destruct (Z.le_gt_cases 6 (ir_have r)) as [GH|GH]; [destruct (Z.le_gt_cases 258 (ir_left r)) as [GL|GL]; [destruct (Z.lt_ge_cases (ir_bits r) 8) as [GB|GB]|]|].
  { rewrite (arm_LEN_fast s c r GH GL GB). exact (LEN_FAST X s c r Σ q ms HL HH E26 XO HS HW HT HP HM GH GL GB). }
  all: assert (HSLOW : ir_have r < 6 \/ ir_left r < 258 \/ 8 <= ir_bits r) by lia.
  all: clear GH; try clear GL; try clear GB.
  all: pose proof (WINV_len_okb _ HW HM) as OKB; unfold len_okb in OKB; cbn [w_s w_c w_r] in OKB.
  all: pose proof HW as (HCORE & HREGS & HMF & _); cbn [w_s w_c w_r] in *.
  all: rewrite HM in HMF; unfold MF in HMF; cbn in HMF; destruct HMF as (_ & _ & [TL _]).
  all: pose proof (Z_infl_a_dist.cpok_ofs_ok _ _ _ _ TL) as CPO.
  all: pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY);
       cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  all: assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  all: pose proof HREGS as (Rn0 & Rh0 & Rnh0 & Rp0 & Rl0 & Rpl0 & [RB0 RH0] & Rin & _).
  all: pose proof (put_rangeG X (mkW s c r) HW HP) as RPUT; cbn [w_r] in RPUT.
  all: replace ((6 <=? ir_have r) && (258 <=? ir_left r) && (ir_bits r <? 8)) with false in OKB
         by (symmetry; apply Bool.not_true_iff_false; intro T; apply andb_prop in T; destruct T as [T T3]; apply andb_prop in T; destruct T as [T1 T2]; apply Z.leb_le in T1, T2; apply Z.ltb_lt in T3; lia).
  all: apply andb_prop in OKB; destruct OKB as [OKB OKD]; apply andb_prop in OKB; destruct OKB as [OKB _]; apply andb_prop in OKB; destruct OKB as [OKB _].
  all: apply andb_prop in OKB; destruct OKB as [RN1 RN2]; apply Z.leb_le in RN1, RN2.
  all: rewrite (arm_LEN_slow s c r HSLOW); cbv zeta.
  all: set (s0 := iset_back s 0) in *.
  all: assert (OKD0 : decode_okb len_two s0 c r (is_lencode s0) (is_lenbits s0) = true) by exact OKD.
  all: change (is_lencode s) with (is_lencode s0); change (is_lenbits s) with (is_lenbits s0).
  all: assert (HP0 : PATG X (mkW s0 c r))
    by (eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| cbn; rewrite HM; unfold LEN, FLAGS, HCRC; lia| reflexivity..| |exact Pisr];
        cbn [is_mode s0 iset_back]; rewrite HM; reflexivity).
  all: assert (HT0 : ATY s0) by (apply (ATY_same s); [exact HT| reflexivity..]).
  all: destruct (decode_okb_lvl1 _ _ _ _ _ _ OKD0) as [RN D1].
  all: destruct (dchk 8 c (dec_idx1 (is_lenbits s0)) code_bits (ctab_size (is_lencode s0)) (code_at s0 (is_lencode s0)) r) as [rf1|] eqn:HD1; [clear D1| contradiction].
  all: change (DECODE1 (is_lencode s0) (is_lenbits s0)) with (DECODE_k 8 (is_lencode s0) (dec_idx1 (is_lenbits s0)) code_bits).
  all: eapply evt_cut; [exact (lenG_gate504 RT X s c r Σ q ms HL HH E26 XO HREGS HP HSLOW)|].
  all: intros msg (qg & HLg & HHg & E21g).
  all: eapply evt_cut; [exact (lenG_pre504 RT AF X s c r Σ qg msg HLg HHg E21g XO HS HREGS HP)|].
  all: intros ms0 (q0 & HL0 & HE0).
  all: eapply evt_cut; [exact (lenG_lvl1504 RT AF X s0 c r rf1 Σ q0 ms0 HL0 HE0 XO HS HREGS HP0 RN CPO HD1)|].
  all: intros ms1 [(r1 & q1 & ED1 & -> & KB1 & RI1 & HREGS1 & HPL1 & HJ1 & HQ1)|(r1 & ED1 & HPL1 & HLV)];
    [| rewrite ED1; apply evt_done; split; [exact HLV|]; cbn [wof]; eapply PATG_pulledA; [exact HP0| exact HPL1] ].
  all: rewrite ED1.
  all: destruct (decG_r1_facts c r r1 HREGS1 HPL1) as ((RNX1 & RHV1 & RNH1 & RB1 & RHB1) & EI1 & EO1 & ER1 & EP1 & EL1).
  all: assert (HN0 : len_next (mkW s c r) =
                if len_two (code_op (code_at s0 (is_lencode s0) (dec_idx1 (is_lenbits s0) (ir_hold r1)))) then
                  match DECODE_k 8 (is_lencode s0) (dec_idx2 (code_at s0 (is_lencode s0) (dec_idx1 (is_lenbits s0) (ir_hold r1))))
                                 (dec_need2 (code_at s0 (is_lencode s0) (dec_idx1 (is_lenbits s0) (ir_hold r1)))) (mkW s0 c r1) with
                  | ARun here (mkW _ _ r2) => len_tailnext c here (ddrop r2 (code_bits (code_at s0 (is_lencode s0) (dec_idx1 (is_lenbits s0) (ir_hold r1)))))
                                                (addback s0 (code_bits (code_at s0 (is_lencode s0) (dec_idx1 (is_lenbits s0) (ir_hold r1)))))
                  | _ => None
                  end
                else len_tailnext c (code_at s0 (is_lencode s0) (dec_idx1 (is_lenbits s0) (ir_hold r1))) r1 s0)
    by (unfold len_next; cbn [w_s w_c w_r]; cbv zeta;
        replace ((6 <=? ir_have r) && (258 <=? ir_left r) && (ir_bits r <? 8)) with false
          by (symmetry; apply Bool.not_true_iff_false; intro T; apply andb_prop in T; destruct T as [T T3]; apply andb_prop in T; destruct T as [T1 T2]; apply Z.leb_le in T1, T2; apply Z.ltb_lt in T3; lia);
        fold s0; change (is_lencode s) with (is_lencode s0); change (is_lenbits s) with (is_lenbits s0);
        change (DECODE1 (is_lencode s0) (is_lenbits s0)) with (DECODE_k 8 (is_lencode s0) (dec_idx1 (is_lenbits s0)) code_bits);
        rewrite ED1; reflexivity).
  all: set (last := code_at s0 (is_lencode s0) (dec_idx1 (is_lenbits s0) (ir_hold r1))) in *.
  all: pose proof (code_bits_range last) as RLB.
  all: pose proof (Zg_infl_defs.REGS_hold64 c r1 HREGS1) as RH1.
  all: change (negb (code_op last =? 0) && (Z.land (code_op last) 240 =? 0)) with (len_two (code_op last)).
  all: change (DECODE2 (is_lencode s0) last) with (DECODE_k 8 (is_lencode s0) (dec_idx2 last) (dec_need2 last)).
  all: assert (HWN : forall sbx herex rtx, len_next (mkW s c r) = len_tailnext c herex rtx sbx ->
                forall w2, len_tailnext c herex rtx sbx = Some w2 -> WINV w2 /\ is_mode (w_s w2) = LENEXT)
    by (intros sbx herex rtx E w2 E2; rewrite <- E in E2; exact (len_next_WINV _ _ HW HM E2)).
  all: destruct (len_two (code_op last)) eqn:TWO.
  1,3,5:
    destruct (decode_okb_lvl2 _ _ _ _ _ _ r1 OKD0 HD1 KB1 TWO) as [K31 D2]; fold last in K31, D2;
    (destruct (dchk 8 c (dec_idx2 last) (dec_need2 last) (ctab_size (is_lencode s0)) (code_at s0 (is_lencode s0)) r1) as [rf2|] eqn:HD2; [clear D2| contradiction]);
    (eapply evt_cut; [exact (lenG_lvl2504 RT AF X s0 c r r1 rf2 Σ q1 ms1 HJ1 HQ1 XO HS HP0 HREGS1 EI1 EO1 EP1 EL1 ER1 RI1 CPO last eq_refl TWO KB1 K31 HD2)|]);
    (intros ms2 [(r2 & q2 & ED2 & -> & KB2 & RI2 & HREGS2 & HPL2 & HJ2 & HQ2)|(r2 & ED2 & HPL2 & HLV)];
      [| rewrite ED2; apply evt_done; split; [exact HLV|]; cbn [wof]; eapply PATG_pulledA; [exact HP0| exact (pulled_trans r r1 r2 (proj1 RB0) HPL1 HPL2)] ]);
    rewrite ED2; rewrite ED2 in HN0;
    destruct (decG_r1_facts c r1 r2 HREGS2 HPL2) as ((RNX2 & RHV2 & RNH2 & RB2 & RHB2) & EI2 & EO2 & ER2 & EP2 & EL2);
    pose proof (Zg_infl_defs.REGS_hold64 c r2 HREGS2) as RH2;
    set (e2 := code_at s0 (is_lencode s0) (dec_idx2 last (ir_hold r2))) in *; pose proof (code_bits_range e2) as RHB;
    assert (KB2' : code_bits last + code_bits e2 <= ir_bits r2) by (unfold dec_need2 in KB2; rewrite wrap32_id in KB2 by lia; exact KB2);
    (assert (HJ2' : ILOOPk504 RT X (mkW s0 c r) Σ PC_LEN_J2 q2 ms2) by (eapply ILOOPk504_regs; [exact HJ2| congruence..]));
    (eapply evt_cut; [exact (lenG_j2504 (ALLOC := ALLOC) RT AF X s0 c r r1 r2 last Σ q2 ms2 HJ2' HQ2 XO HS HP0 RI2 CPO
      ltac:(lia) ltac:(lia) RH2 RPUT)|]);
    intros ms3 (q3 & HJ3 & HQ3); fold e2 in HQ3;
    destruct (Z_infl_a_dist.ddrop_facts' r2 (code_bits last) ltac:(lia) ltac:(lia) RH2) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9);
    rewrite (addback0 s0 (code_bits last) eq_refl RLB); rewrite (addback0 s0 (code_bits last) eq_refl RLB) in HN0;
    (refine (lenG_fin504 X s0 c r (ddrop r2 (code_bits last)) e2 (iset_back s0 (code_bits last)) Σ q3 ms3 HJ3 HQ3 XO HS HP0 Pf0 HT0 eq_refl (fun B => eq_refl) _ _ _ _ _ _ F7 _ _ RPUT (HWN _ _ _ HN0));
      try congruence; try lia).
  all:
    (assert (HJ1' : ILOOPk504 RT X (mkW s0 c r) Σ PC_LEN_J1 q1 ms1) by (eapply ILOOPk504_regs; [exact HJ1| congruence..]));
    (eapply evt_cut; [exact (lenA_direct504 RT AF X s0 c r r1 Σ q1 ms1 HJ1' HQ1 XO HS RI1 CPO TWO)|]);
    intros ms3 (q3 & HJ3 & HQ3); fold last in HQ3;
    (refine (lenG_fin504 X s0 c r r1 last s0 Σ q3 ms3 HJ3 HQ3 XO HS HP0 Pf0 HT0 eq_refl (fun B => eq_refl) EI1 EO1 ER1 EP1 EL1 _ RH1 _ _ RPUT (HWN _ _ _ HN0)); lia).
Qed.

Lemma lenG__pre504 : forall X s c r Σ q ms,
  ILOOPk504 RT X (mkW s c r) Σ PC_LEN_ q ms -> hhomeKJ X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  evt asegs (fun ms' => exists q', ILOOPk504 RT X (mkW (iset_mode s LEN) c r) Σ PC_LEN q' ms' /\ hhomeKJ X r q' /\ h26 q' = wz (il_NI (ix_L X) + ir_next r)) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HW HP.
  destruct HL as (m & -> & HMEM & HA). unfold hhomeKJ in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HW as (_ & HREGS & _). cbn [w_s w_c w_r] in HREGS. destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _).
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  pose proof (put_rangeG X (mkW s c r) HW HP) as RPUT. cbn [w_r] in RPUT.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN_.
  zs. zs. if_true. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  apply evt_done. eexists. split; [eapply ILOOPk504_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ split; [unfold hhomeKJ; hred; repeat split; ireg| hred; reflexivity]. }
  unfold iset_mode. ired. ma_close_imemk504 RT AF m c.
Qed.

Lemma lenG__core504 : len__coreK504 RT.
Proof.
  intros X [s c r] Σ q ms HK HH E26 XO HS HW HT HP HM. cbn [w_s w_r] in HM, HH, E26, HT.
  rewrite arm_LEN__eq.
  pose proof (WINV_LEN_ s c r HW HM) as HW2.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (HP2 : PATG X (mkW (iset_mode s LEN) c r)).
  { eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold LEN, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr]. }
  assert (HT2 : ATY (iset_mode s LEN)) by (apply (ATY_same s); [exact HT| reflexivity..]).
  eapply evt_cut; [exact (lenG__pre504 X s c r Σ q ms HK HH E26 XO HS HW HP)|].
  intros ms1 (q' & H1 & HH' & E26'). exact (lenG_core504 X _ Σ q' ms1 H1 HH' E26' XO HS HW2 HT2 HP2 eq_refl).
Qed.
End A_LEN2G.
