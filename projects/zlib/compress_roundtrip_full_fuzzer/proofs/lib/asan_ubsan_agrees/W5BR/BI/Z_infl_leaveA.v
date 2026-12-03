(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                   RENAME from                         md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                       md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.BI.Z_infl_leaveA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5b-carry P4 (          ): W5B/B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.BI.Z_infl_leaveA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.BI.Z_infl_leaveA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 3e8afeda8313094049d0dd515f151f78 *)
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_leave.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_leave2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeS2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflate_runA.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_lvkitA.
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
Notation lv_condv := Z_infl_leave2.lv_condv.

Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.

Definition ckf (s : inflate_state) : Prop := is_flags s = 0 /\ adler_canon (is_check s).

Section LEAVE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition lv_W (X : ictx) : list ivl :=
  [(ix_spb X - 176, ix_spb X); (il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + 168)].

Lemma lv_W_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (lv_W X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. destruct (xo_sf _ XO) as (INf & F1 & F2). unfold lv_W.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists (ix_sf X), (ix_sk X); rewrite FRS; unfold ix_frames; split; [right; exact INf| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

Lemma leaveA_pre : forall X w Σ ms,
  ILEAVE RT X w Σ ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATI X w ->
  ir_in (w_r w) = arr_len (ic_input (w_c w)) ->
  evt bsegs (ILVJ RT X (lv_w w) Σ) ms.
Proof.
  intros X [s c r] Σ ms HL XO HS HW HTY HP EIN. unfold Z_infl_leave.lv_w. cbn [w_s w_c w_r] in *.
  pose proof (okL_WINV 0 _ HW HTY) as HOK.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RM : HEAD <= is_mode s <= MEM) by exact (MF_mode_range _ _ _ _ HMF). unfold HEAD, MEM in RM.
  assert (RL : 0 <= is_last s <= 1) by lia.
  assert (RIN : 0 <= ir_in r <= 1 /\ ir_in r - ir_have r = ir_next r) by (rewrite Pin in *; lia).
  destruct RIN as [RIN EIH].
  set (o := ir_out r - ir_left r) in *.
  assert (RO : 0 <= o <= 1) by lia.

  assert (HCK : o = 1 -> ckf s).
  { unfold ckf. intros EO1. assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(_ & _ & _ & Pf)]; [exact Pf| exfalso; lia]).
    split; [exact Pf0|]. apply leave_okb_ok; [| rewrite Pw; discriminate| exact Pf0].
    unfold okL in HOK. cbn [w_s] in HOK.
    destruct ((is_mode s =? DICT) || (is_mode s =? MEM) || (is_mode s =? SYNC)) eqn:EM; [|apply andb_prop in HOK; exact (proj1 HOK)].
    exfalso. apply orb_prop in EM. destruct EM as [EM|EM]; [apply orb_prop in EM; destruct EM as [EM|EM]|]; apply Z.eqb_eq in EM.
    - pose proof (Z_infl_defs.NOPUTb_false _ _ PNP (or_intror (or_introl EM))). lia.
    - pose proof (Z_infl_defs.NOPUTb_false _ _ PNP (or_intror (or_intror EM))). lia.
    - rewrite EM in RM. unfold SYNC in RM. lia. }
  rewrite lv_pre_shape. cbv zeta.
  assert (EW : is_wrap (s_rest s r) = 5) by exact Pw.
  assert (EO : wrap32 (ir_out r - ic_avail_out (c_rest c r)) = o) by (cbn [c_rest ic_avail_out icset_avail_in icset_next_in icset_avail_out]; fold o; apply wrap32_id; lia).
  assert (EI : wrap32 (ir_in r - ic_avail_in (c_rest c r)) = ir_next r) by (cbn [c_rest ic_avail_in icset_avail_in]; rewrite EIN, <- Rnh; replace (ir_next r + ir_have r - ir_have r) with (ir_next r) by lia; apply wrap32_id; lia).
  rewrite EO, EI, EW. change (Z.land 5 4 =? 0) with false. cbn [negb andb].
  clear RH Rin HCORE HMF HWB PL PHD HREGS HOK HWF PBK.
  destruct HL as (x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x19 & x20 & x25 & x22 & x28 & x29 & x30 & x31 & F & fc & m & -> & HMEM & HA).
  pose proof HMEM as ((retw & v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. ix_sepS XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (EUS : bv_unsigned (wz (il_S (ix_L X))) = il_S (ix_L X)) by (apply unsigned_lit; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (lv_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (lv_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (lv_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (lv_W_client X Σ XO HS)]. }
  unfold lv_W in MU, AM.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.

  clear Pfl.
  zhide.
  unfold PC_LEAVE.

  zs. zs. zs.
  zs. zs. zs. zs. zs. zs. if_false.   (* [B14]          +                      , NEW at 1.4 *)
  zs. zs.
  zs. zs. zs. if_true.
  zs. zs.
  zs. zs. zs. zs. if_false.   (* [B14]                                GONE at 1.4 *)
  zs. zs.

  zs. zs. zs. if_true. zs. zs.
  zs. zs. zs. if_false. zs. zs.

  zs. zs. zs. zs. zs. if_true.   (* [B14]                                GONE at 1.4 *)
  zs. zs. rewrite ?EIH. zs. zs. rewrite !land_u32_small by lia. rewrite ?EIH. zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. fold o. zs. zs. rewrite !land_u32_small by lia. zs. zs.
  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs.

  zs. zs. zs. zs. if_false.
  rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD. rewrite Pw.
  zs. change (Z.land (bv_unsigned (zx8 (wz 5))) 4) with 4. zs. br_false.
  zs. zs. zs. br_cases K.
  -
    assert (EO0 : o = 0) by lia. clear HCK. rewrite EO0 in *. change (0 =? 0) with true. cbn [negb].
    apply evt_done. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVJ_intro; ired; try reflexivity; try exact (AM _ MU WM); try (f_equal; lia).
    clear XSEP. lv_close_imeml RT AF m c.
  -
    assert (EO1 : o = 1) by lia. assert (EP : ir_put r = 1) by lia. destruct (HCK EO1) as (Pf0 & CK1 & CK2 & CK3). clear HCK.
    pose proof (POB 0 ltac:(lia)) as RBY.
    rewrite EO1 in *. change (1 =? 0) with false. cbn [negb].
    assert (EV : UPDATE_CHECK_bytes (s_rest s r) (is_check (s_rest s r)) (arr_slice (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r) - 1) 1)
                 = adler32_len1 (is_check s) (arr_get (ic_outbuf c) 0)).
    { unfold UPDATE_CHECK_bytes, s_rest, c_rest. ired. rewrite Pf0, EP. cbn [Z.eqb negb].
      change (arr_slice (ic_outbuf c) (1 - 1) 1) with [arr_get (ic_outbuf c) 0]. unfold iadler32_upd.
      apply adler32_model_len1; [exact (conj CK1 (conj CK2 CK3))| exact RBY]. }
    rewrite EV. rewrite Pf0 in GA.

    zs. zs. zs. zs. if_false.
    zs. zs. zs.
    zs. zs. zs. zs. zs. zs. zs.
    replace (il_NO (ix_L X) + ir_put r <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite xor_guard_sub by lia. cbn [Z.b2z]. change (Z.land (Z.lxor 0 18446744073709551615) 1) with 1.
    zs. br_true. zs. br_false.

    zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. replace (il_NO (ix_L X) + ir_put r + - (1)) with (il_NO (ix_L X)) by lia. zs. zs.
    zs.

    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [_ SEPNO0]. pose proof (xo_os _ XO) as SEPOS. unfold apart in SEPOS.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      cp_mid RT AF X Σ m mc MU XO HS HA CPA CPc;   (* n = 0: chunk or frame slot (             B, as A's Zg_infl_leaveA) *)
      destruct (ix_out_home RT AF X Σ mc XO HS (AM mc MU WM) CPc) as (q & l & Hq1 & Hq2 & _ & ACC & _ & _ & INq); clear CPc;
      destruct (ACC (il_NO (ix_L X) - q) ltac:(lia)) as (b & SHC & SHOK); clear ACC;
      replace (q + (il_NO (ix_L X) - q)) with (il_NO (ix_L X)) in SHC, SHOK by lia;
      pose proof OUT as OUTc; unfold iout in OUTc;
      lazymatch type of MU with munch ?W _ _ => apply (u8arr_transport bsegs W m mc) in OUTc end; [| exact MU| exact WM| rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; clear - XSt XNo XLay SEPNO0 SEPOS; lia]
    end.
    pose proof (iout_byte_atA _ _ _ _ _ 0 OUTc ltac:(lia) ltac:(lia)) as BY. rewrite Z.add_0_r in BY. clear OUTc.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        apply (adler32_len1_specA (ix_spb X) (ix_lo X) (is_check s) (il_NO (ix_L X)) (arr_get (ic_outbuf c) 0) b);
        [ first [exact STK| eapply stk_wmono'; [exact STK| exact WM]] | lia| lia| lia| lia| lia| lia| exact RBY| exact BY
        | split; [cbn; tauto| cbn [cells_bytes cbytes app]; exact SHC]| exact SHOK
        | exact (af_client_consts RT AF Σ mc (AM mc MU WM))| assumption] end. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MUa & WMa & MI1 & STK1).
    unfold ZA_ADLER32_RA. rewrite (ret_pc_even 0xa6528) by lia.
    lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast bsegs mc m1 MUa WMa end. clear MUa WMa.

    zs. zs. zs. zs. zs. zs. zs. if_true.   (* [B14]          a5bdc .. a5bf0 (6) + the a5bf4 beq a2 (taken) *)
    zs. zs. zs. zs. zs. zs. if_true.   (* [B14] a5bfc sd check .. a5c0c (5) + the a5c10 beq a0 (taken) *)
    zs. zs.   (* [B14] a5c18, a5c1c sd adler -> PC_LV_J *)
    apply evt_done. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVJ_intro; ired; try reflexivity; try exact (AM _ MU WM); try (f_equal; lia).
    clear XSEP. lv_close_imeml RT AF m c.
Qed.

End LEAVE.
