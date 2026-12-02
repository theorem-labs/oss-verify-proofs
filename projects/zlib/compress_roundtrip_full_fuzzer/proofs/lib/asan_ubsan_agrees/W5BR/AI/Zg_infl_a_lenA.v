(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                          md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                        md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_tab.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_a_dist.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_c_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_MATCH1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DISTEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_lenextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_len1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_lenA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.BI.Zg_infl_c_kit2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_len1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation bsegs := RtImageB.rtb_psegs.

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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Notation pullr := RefInflateArmLib.pullr.
Import Zg_infl_c_kit.

Section A_LEN2G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis DIST_CORE : dist_coreG RT.
Hypothesis LEN_FAST : len_fastG RT.

Let LENEXT_ON : lenext_core_onG RT := lenextG_core_on RT AF DIST_CORE.
Let LENEXT_OFF : lenext_core_offG RT := lenextG_core_off RT AF DIST_CORE.

Lemma lenG_fin : forall X s0 c r rt here sb Σ q ms,
  ILOOPV RT X (mkW sb c rt) Σ PC_LEN_T q ms -> len_QT X here rt q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s0 c r) -> Zg_infl_defs.FLW (is_wrap s0) (is_flags s0) (is_check s0) -> ATY s0 ->
  is_window_blk sb = is_window_blk s0 -> 0 <= is_back sb < 256 -> (forall B, iset_back sb B = iset_back s0 B) ->
  ir_in rt = ir_in r -> ir_out rt = ir_out r -> ir_ret rt = ir_ret r -> ir_put rt = ir_put r -> ir_left rt = ir_left r ->
  code_bits here <= ir_bits rt <= 63 -> 0 <= ir_hold rt < 2^64 -> 0 <= ir_have rt < 2^32 -> 0 <= ir_next rt ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  (forall w2, len_tailnext c here rt sb = Some w2 -> WINV w2 /\ is_mode (w_s w2) = LENEXT) ->
  evt bsegs (fun ms' => IPOST RT X Σ (len_tail c here rt sb) ms' /\ PATG X (wof (len_tail c here rt sb))) ms.
Proof.
  intros X s0 c r rt here sb Σ q ms HL HQ XO HS HP Pf0 HT0 EWB BKS ESBB EI EO ER EP EL RB RH RHV RNX RPUT HWN.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof (code_bits_range here) as RBITS. pose proof (code_op_range here) as ROP. pose proof (Z_infl_a_dist.land15_range (code_op here)) as R15.
  eapply evt_cut; [exact (lenA_tail RT AF X sb c rt here Σ q ms HL HQ XO HS ltac:(rewrite EWB; exact Pwin) ltac:(intros _; pose proof (f_equal is_wbits (ESBB 0)) as EB; cbn in EB; rewrite EB; exact Pwb) BKS RB RH RHV RNX ltac:(lia))|].
  intros ms1 H1. unfold len_tail. unfold len_tailnext in HWN. cbv zeta. cbv zeta in HWN. unfold addback. unfold addback in HWN. unfold lt_lx, lt_s1 in H1.
  rewrite !ESBB in H1. rewrite !ESBB in HWN. rewrite !ESBB.
  set (Bm := swrap32 (is_back sb + code_bits here)) in *.
  assert (RBm : 0 <= Bm <= 510) by (unfold Bm; rewrite swrap32_id by lia; lia).
  destruct (code_op here =? 0).
  { apply evt_done. split; [exact H1|]. cbn [wof].
    eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold LIT, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity| exact Pisr|].
    unfold bk_ok, bkmax. cbn -[Z.le Z.add Z.opp]. intros _. lia. }
  destruct (negb (Z.land (code_op here) 32 =? 0)).
  { apply evt_done. split; [exact H1|]. cbn [wof].
    eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity| exact Pisr|].
    unfold bk_ok, bkmax. cbn -[Z.le Z.add Z.opp]. intros _. lia. }
  destruct (negb (Z.land (code_op here) 64 =? 0)).
  { apply evt_done. split; [exact H1|]. cbn [wof].
    eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity| exact Pisr|].
    unfold bk_ok, bkmax. cbn -[Z.le Z.add Z.opp]. intros _. lia. }
  cbn [orb] in HWN. destruct (HWN _ eq_refl) as [HW3 HM3].
  assert (HP3 : PATG X (mkW (iset_mode (iset_extra (iset_length (iset_back s0 Bm) (code_val here)) (Z.land (code_op here) 15)) LENEXT) c (ddrop rt (code_bits here)))).
  { eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold LENEXT, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity| exact Pisr|].
    unfold bk_ok, bkmax. cbn -[Z.le Z.add Z.opp]. intros _. lia. }
  assert (HT3 : ATY (iset_mode (iset_extra (iset_length (iset_back s0 Bm) (code_val here)) (Z.land (code_op here) 15)) LENEXT)) by (apply (ATY_same s0); [exact HT0| reflexivity..]).
  destruct (Z.eqb_spec (Z.land (code_op here) 15) 0) as [E0|NE0].
  - destruct H1 as (q' & H1' & HE). exact (LENEXT_OFF X _ Σ q' ms1 H1' HE XO HS HW3 HT3 HP3 HM3 E0).
  - destruct H1 as (q' & H1' & HE). exact (LENEXT_ON X _ Σ q' ms1 H1' HE XO HS HW3 HT3 HP3 HM3 NE0).
Qed.

Lemma lenG_core : len_coreG RT.
Proof.
  intros X [s c r] Σ q ms HL HH XO HS HW HT HP HM. cbn [w_s w_r] in HM, HH, HT.

  (*                    (          s2): 1.4 takes the fast path only when bits < 8 (W5AD's 1.4 split, word for word
     without W5AD's E26) *)
  destruct (Z.le_gt_cases 6 (ir_have r)) as [GH|GH]; [destruct (Z.le_gt_cases 258 (ir_left r)) as [GL|GL]; [destruct (Z.lt_ge_cases (ir_bits r) 8) as [GB|GB]|]|].
  { rewrite (arm_LEN_fast s c r GH GL GB). exact (LEN_FAST X s c r Σ q ms HL HH XO HS HW HT HP HM GH GL GB). }
  all: assert (HSLOW : ir_have r < 6 \/ ir_left r < 258 \/ 8 <= ir_bits r) by lia.
  all: clear GH; try clear GL; try clear GB.
  all: pose proof (WINV_len_okb _ HW HM) as OKB; unfold len_okb in OKB; cbn [w_s w_c w_r] in OKB.
  all: pose proof HW as (HCORE & HREGS & HMF & _); cbn [w_s w_c w_r] in *.
  all: rewrite HM in HMF; unfold MF in HMF; cbn in HMF; destruct HMF as (_ & _ & [TL _]).
  all: pose proof (Z_infl_a_dist.cpok_ofs_ok _ _ _ _ TL) as CPO.
  all: pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & PBK);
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
    by (eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| cbn; rewrite HM; unfold LEN, FLAGS, HCRC; lia| reflexivity..| |exact Pisr|];
        [ cbn [is_mode s0 iset_back]; rewrite HM; reflexivity
        | unfold bk_ok; cbn [is_back is_mode s0 iset_back]; pose proof (bkmax_range (is_mode s)); lia ]).
  all: assert (HT0 : ATY s0) by (apply (ATY_same s); [exact HT| reflexivity..]).
  all: destruct (decode_okb_lvl1 _ _ _ _ _ _ OKD0) as [RN D1].
  all: destruct (dchk 8 c (dec_idx1 (is_lenbits s0)) code_bits (ctab_size (is_lencode s0)) (code_at s0 (is_lencode s0)) r) as [rf1|] eqn:HD1; [clear D1| contradiction].
  all: change (DECODE1 (is_lencode s0) (is_lenbits s0)) with (DECODE_k 8 (is_lencode s0) (dec_idx1 (is_lenbits s0)) code_bits).
  all: eapply evt_cut; [exact (lenG_pre RT AF X s c r Σ q ms HL HH XO HS HREGS HP ltac:(lia) HSLOW)|].
  all: intros ms0 (q0 & HL0 & HE0).
  all: eapply evt_cut; [exact (lenG_lvl1 RT AF X s0 c r rf1 Σ q0 ms0 HL0 HE0 XO HS HREGS HP0 RN CPO HD1)|].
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
  all: assert (BS0 : 0 <= is_back s0 < 256) by (unfold s0; cbn [is_back iset_back]; lia).
  all: destruct (len_two (code_op last)) eqn:TWO.
  1,3,5:
    destruct (decode_okb_lvl2 _ _ _ _ _ _ r1 OKD0 HD1 KB1 TWO) as [K31 D2]; fold last in K31, D2;
    (destruct (dchk 8 c (dec_idx2 last) (dec_need2 last) (ctab_size (is_lencode s0)) (code_at s0 (is_lencode s0)) r1) as [rf2|] eqn:HD2; [clear D2| contradiction]);
    (eapply evt_cut; [exact (lenG_lvl2 RT AF X s0 c r r1 rf2 Σ q1 ms1 HJ1 HQ1 XO HS HP0 HREGS1 HPL1 RI1 CPO last eq_refl TWO KB1 K31 HD2)|]);
    (intros ms2 [(r2 & q2 & ED2 & -> & KB2 & RI2 & HREGS2 & HPL2 & HJ2 & HQ2)|(r2 & ED2 & HPL2 & HLV)];
      [| rewrite ED2; apply evt_done; split; [exact HLV|]; cbn [wof]; eapply PATG_pulledA; [exact HP0| exact (pulled_trans r r1 r2 (proj1 RB0) HPL1 HPL2)] ]);
    rewrite ED2; rewrite ED2 in HN0;
    destruct (decG_r1_facts c r1 r2 HREGS2 HPL2) as ((RNX2 & RHV2 & RNH2 & RB2 & RHB2) & EI2 & EO2 & ER2 & EP2 & EL2);
    pose proof (Zg_infl_defs.REGS_hold64 c r2 HREGS2) as RH2;
    set (e2 := code_at s0 (is_lencode s0) (dec_idx2 last (ir_hold r2))) in *; pose proof (code_bits_range e2) as RHB;
    assert (KB2' : code_bits last + code_bits e2 <= ir_bits r2) by (unfold dec_need2 in KB2; rewrite wrap32_id in KB2 by lia; exact KB2);
    (assert (HP2 : PATG X (mkW s0 c r2)) by (eapply PATG_pulledA; [exact HP0| exact (pulled_trans r r1 r2 (proj1 RB0) HPL1 HPL2)]));
    (eapply evt_cut; [exact (lenG_j2 RT AF X s0 c r1 r2 last Σ q2 ms2 HJ2 HQ2 XO HS HP2 RI2 CPO ltac:(lia) RH2 ltac:(lia) K31 ltac:(rewrite EP2, EP1; exact RPUT))|]);
    intros ms3 (q3 & HJ3 & HQ3); fold e2 in HQ3;
    destruct (Z_infl_a_dist.ddrop_facts' r2 (code_bits last) ltac:(lia) ltac:(lia) RH2) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9);
    rewrite (addback0 s0 (code_bits last) eq_refl RLB); rewrite (addback0 s0 (code_bits last) eq_refl RLB) in HN0;
    (refine (lenG_fin X s0 c r (ddrop r2 (code_bits last)) e2 (iset_back s0 (code_bits last)) Σ q3 ms3 HJ3 HQ3 XO HS HP0 Pf0 HT0 eq_refl _ (fun B => eq_refl) _ _ _ _ _ _ F7 _ _ RPUT (HWN _ _ _ HN0));
      try congruence; try lia);
    cbn [is_back iset_back]; lia.
  all:
    (eapply evt_cut; [exact (lenG_direct RT AF X s0 c r r1 Σ q1 ms1 HJ1 HQ1 XO HS HP0 EI1 EO1 EP1 EL1 ER1 RNX1 RPUT TWO)|]);
    intros ms3 (q3 & HJ3 & HQ3); fold last in HQ3;
    (refine (lenG_fin X s0 c r r1 last s0 Σ q3 ms3 HJ3 HQ3 XO HS HP0 Pf0 HT0 eq_refl BS0 (fun B => eq_refl) EI1 EO1 ER1 EP1 EL1 _ RH1 _ _ RPUT (HWN _ _ _ HN0)); lia).
Qed.

Lemma arm_LEN_okG : forall flush, arm_stmtg RT flush LEN PC_LEN (arm_LEN ivar_ref).
Proof.
  intros flush X w Σ x11 x12 ms _ HL XO HS HW HT HP HM.
  destruct (ILOOPh_of_ILOOP RT X w Σ _ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & _ & _ & HH).
  exact (lenG_core X w Σ q ms HK HH XO HS HW HT HP HM).
Qed.

Lemma lenG__pre : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LEN_ q ms -> hhome X r q ->
  ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (iset_mode s LEN) c r) Σ PC_LEN q' ms' /\ hhome X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HW HP.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E24). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.   (*                     the 1.4 frame's 7 junk slots (B islots), as        's lenextA *)
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X))).
  { exact (put_rangeG X (mkW s c r) HW HP). }
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN_.
  zs. zs. zs. if_true. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  unfold hide in Pwin.
  apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold hhome. hred. repeat split; try reflexivity; ireg. }
  unfold iset_mode. ired. ma_close_imem RT AF m c.
Qed.

Lemma lenG__core : len__coreG RT.
Proof.
  intros X [s c r] Σ q ms HK HH XO HS HW HT HP HM. cbn [w_s w_r] in HM, HH, HT.
  rewrite arm_LEN__eq.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  pose proof (WINV_LEN_ s c r HW HM) as HW2.
  assert (HP2 : PATG X (mkW (iset_mode s LEN) c r)).
  { eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold LEN, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr| bk_keep]. }
  assert (HT2 : ATY (iset_mode s LEN)) by (apply (ATY_same s); [exact HT| reflexivity..]).
  eapply evt_cut; [exact (lenG__pre X s c r Σ q ms HK HH XO HS HW HP)|].
  intros ms1 (q1 & H1 & HH1). exact (lenG_core X _ Σ q1 ms1 H1 HH1 XO HS HW2 HT2 HP2 eq_refl).
Qed.

Lemma arm_LEN__okG : forall flush, arm_stmtg RT flush LEN_ PC_LEN_ (arm_LEN_ ivar_ref).
Proof.
  intros flush X w Σ x11 x12 ms _ HL XO HS HW HT HP HM.
  destruct (ILOOPh_of_ILOOP RT X _ Σ _ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & _ & _ & HH).
  exact (lenG__core X w Σ q ms HK HH XO HS HW HT HP HM).
Qed.
End A_LEN2G.
