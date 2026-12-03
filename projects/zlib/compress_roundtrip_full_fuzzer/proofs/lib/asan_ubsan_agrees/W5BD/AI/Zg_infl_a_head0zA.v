(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_head0zA.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                             md5                                  *)
(*                    (gzip-header row 13, route (S) of           s1): NEW at B. The zlib header of inflate's HEAD arm
   at the header window 0 (PATG0, wbits 0) on RT-both: B's own green headzA.headA_zpath (       , the r0 form) with the
   machine's `if (state->wbits == 0) state->wbits = len` taken (                   through;              , the store),
   so the window check is len > 15 only (       ), and        's bltu wbits, len cannot be taken. The plan is the A
   clone W5AD/AI/Zg_infl_a_head0zA (live, 0f7b5d77); the model is W5N Zn_head0_pure.hd_zres0. Post LINV: PATG at the
   header's len (= ix_wb X by PATG0's HDR0, HLEN; via PATG_shared, B's PATG = the shared PATG + bk_ok), or PATG0 (BAD).
   Built in a REPL over                    (            's bxb1 + bx/views/w1 after its build d6). *)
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure3.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_TYPE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_HDR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_HEAD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_lvkitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.BI.Z_infl_a_headA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_a_typeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_a_type2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_head1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsLA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_headzA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.R_cache_defs_x.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_head0_pure.

(** at the header window 0 there is no window (PATG0: is_window_blk = None), so iwin, iarrs's and ilay_okA's window
    parts hold at any state with that window block: state them at the close's state (gw0, A's tactic at bsegs) *)
Ltac gw0 Pwbk :=
  lazymatch goal with |- IMEM ?X {| w_s := ?s' |} ?m1 =>
    let GWn := fresh "GWn" in
    assert (GWn : iwin bsegs m1 (ix_L X) s')
      by (unfold iwin; cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax iset_length]; rewrite Pwbk; exact I);
    lazymatch goal with ARR : iarrs ?s0, LAY : ilay_okA ?I ?L ?s0 |- _ =>
      let ARRn := fresh "ARRn" in let LAYn := fresh "LAYn" in
      assert (ARRn : iarrs s')
        by (destruct ARR as (A1 & A2 & A3 & _); split; [exact A1|]; split; [exact A2|]; split; [exact A3|];
            cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax iset_length]; rewrite Pwbk; intros NE; exfalso; apply NE; reflexivity);
      assert (LAYn : ilay_okA I L s')
        by (destruct LAY as (L1 & L2 & L3 & L4 & L5 & _); split; [exact L1|]; split; [exact L2|]; split; [exact L3|]; split; [exact L4|]; split; [exact L5|];
            cbn [is_window_blk iset_mode iset_wbits iset_check iset_flags iset_dmax iset_length]; rewrite Pwbk; intros NE; exfalso; apply NE; reflexivity)
    end end.

Lemma PATG_shared : forall X w, PATG X w <-> (Zg_infl_defs.PATG (ixP X) w /\ bk_ok (w_s w)).
Proof. intros X w. unfold PATG, Zg_infl_defs.PATG. cbn. tauto. Qed.

Section A_HEAD0Z.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma headA_zpath0 : forall X s c r r0 Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_HEAD_Z q ms -> HDQ X (is_wrap s) r q ->
  ir_in r = ir_in r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_put r = ir_put r0 -> ir_left r = ir_left r0 ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> 16 <= ir_bits r ->
  (BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X) ->
  evt bsegs (fun ms' => IPOST RT X Σ (hd_zres0 s c r) ms' /\ LINV X (wof (hd_zres0 s c r))) ms.
Proof.
  intros X s c r r0 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ EI EO ER EP EL XO HS HREGS HP HM HWB0 HB16 HLEN.
  destruct HL as (m & -> & HMEM & HA). unfold HDQ in HQ. hred_in HQ.
  destruct HQ as (E26 & E20 & E12 & E23 & E13 & E1 & E29). subst x26 x20 x12 x23 x13 x1 x29. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite <- EI, <- EO, <- ER, <- EP, <- EL in FRM. unfold iout in OUT. rewrite <- EP in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct HP as (HP0 & PBK). pose proof HP0 as (Pw & Phd & Pfl & HPUT0 & Pout0 & Pwbk & Phasw & Pws & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush Z_infl_defs.ix_wb] in *.
  pose proof (xo_wb _ XO) as XWB.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold HEAD; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  unfold hd_zres0. cbv zeta.
  rewrite (hd_x_spec (ir_hold r) RH64).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. clear RH Rin PHW P9 Pfl.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (head_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (head_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (head_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (head_W_client RT X Σ XO HS)]. }
  unfold head_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite Phd in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_HEAD_Z.
  zs. zs. zs. if_true. zs. zs. zs. if_true.
  zs. rewrite ?WLm.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 1) 0) as [W1|W1].
  { (* wrap 6: no zlib header allowed, BAD incorrect header check (       ; wbits still 0) *)
    rewrite ?W1. change (0 =? 0) with true. cbn [orb].
    zs. first [if_true | br_true].
    zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP. zs. zs. zs. zs.
    apply evt_done. split.
    + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      gw0 Pwbk. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GWn ARRn LAYn ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pw Phd HM; ma_close_imem RT AF m c).
    + cbn [wof]. right; left. unfold PATG0. split.
      * eapply Zg_infl_defs.PATG0_bad; [exact HP0| reflexivity| left; exact HWB0| reflexivity ..| exact Pisr].
      * cbn [w_s]. revert PBK. bk_keep. }
  assert (W1' : Z.land (is_wrap s) 1 = 1).
  { assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia. destruct Hw as [E|[E|E]]; rewrite E in W1 |- *; [reflexivity| exfalso; apply W1; reflexivity| reflexivity]. }
  rewrite ?W1'. change (1 =? 0) with false. cbn [orb].
  zs. first [if_false | br_false].
  zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  zs. br_cases K; rewrite Z_infl_pure3.hd_x_clang in K by lia; change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia.
  - (* the header check fails: BAD incorrect header check *)
    assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = false).
    { apply Z.eqb_neq. intros E0. apply (proj2 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))) in E0. lia. }
    rewrite E31. cbn [negb].
    zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP. zs. zs. zs. zs.
    apply evt_done. split.
    + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      gw0 Pwbk. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GWn ARRn LAYn ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pw Phd HM; ma_close_imem RT AF m c).
    + cbn [wof]. right; left. unfold PATG0. split.
      * eapply Zg_infl_defs.PATG0_bad; [exact HP0| reflexivity| left; exact HWB0| reflexivity ..| exact Pisr].
      * cbn [w_s]. revert PBK. bk_keep.
  - assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = true) by (apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))); lia).
    rewrite E31. cbn [negb]. clear K E31.
    assert (EB4 : forall h, 0 <= h -> BITSv h 4 = Z.land h 15) by (intros h Hh; rewrite BITSv_mod by lia; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
    rewrite (EB4 _ (proj1 RH64)). unfold Z_DEFLATED.
    zs. zs. zs.
    zs. br_cases K.
    2:{
      replace (Z.land (ir_hold r) 15 =? 8) with false by (symmetry; apply Z.eqb_neq; exact K). cbn [negb].
      zs. zs. zs. zs. zs. zs. if_true. zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
      zs. zs. zs. if_false. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
      zs. zs. zs. zs. zs.
      apply evt_done. split.
      + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        gw0 Pwbk. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GWn ARRn LAYn ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pw Phd HM; ma_close_imem RT AF m c).
      + cbn [wof]. right; left. unfold PATG0. split.
        * eapply Zg_infl_defs.PATG0_bad; [exact HP0| reflexivity| left; exact HWB0| reflexivity ..| exact Pisr].
        * cbn [w_s]. revert PBK. bk_keep. }
    replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].
    assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) (Z.ones 4) <= 15).
    { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2 ^ 4) ltac:(lia)) as Q. change (2 ^ 4) with 16 in Q. lia. }
    change (Z.ones 4) with 15 in RL4.
    assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
    change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4). rewrite (EB4 _ RS4) in HLEN.
    (* [B14        ] 1.4 (       ..       ), as the ASan 1.4 head0zA's [G1]: the window-size check comes FIRST
       (               < l4 ->        : len > 15 is BAD with wbits still 0); then the state's shadow, lw wbits (0),
       len, bnez wbits (not taken),            , bnez wbits (not taken), the wbits cell's shadow (lb, bnez) and the
       store wbits := len (       ). 1.3.1 stored wbits first, then checked. *)
    zs. zs. set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *.
    try change (is_wbits (iset_wbits s (l4 + 8))) with (l4 + 8).
    zs. zs. br_cases K2.   (* [B14]         srli,         andi,         li 7,                < l4 ->         *)
    + (* len > 15: BAD invalid window size (       ); 1.4 checks before the store, so wbits stays 0 *)
      replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
      zs. zs. zs. zs. zs. if_true. zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
      zs. zs. zs. if_true. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
      zs. zs. zs. zs. zs.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. unfold drop4. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        gw0 Pwbk. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GWn ARRn LAYn ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pw Phd HM; ma_close_imem RT AF m c).
      * cbn [wof]. right; left. unfold PATG0. split.
        -- eapply Zg_infl_defs.PATG0_bad; [exact HP0| reflexivity| first [left; exact HWB0 | right; cbn [is_wbits iset_mode iset_wbits]; lia]   (* [B14] 1.4: wbits stays 0 *)
             | reflexivity ..| exact Pisr].
        -- cbn [w_s]. revert PBK. bk_keep.
    + replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
      try (rewrite Z.ltb_irrefl; cbn [orb]).   (* [B14         rows6] as the ASan 1.4 head0zA l.228: 1.4's test has no len > len disjunct *)
      zs. zs. zs. zs. zs. if_true. zs. zs. rewrite ?HWB0. rewrite ?sx32_wz by lia.   (* [B14]        ..        the state's shadow;         ld,               = wbits = 0 *)
      zs. zs. rewrite ?sx32_wz by lia. first [br_false | if_false].   (* [B14]                 = len,                : wbits = 0, falls through *)
      zs.   (* [B14]                     *)
      zs. first [br_false | if_false].   (* [B14]                : wbits = 0, falls through to the store *)
      zs. zs. if_false. zs.   (* [B14]         lb,         bnez: the wbits cell's shadow;         ld *)
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.   (* [B14]         sw wbits := len *)
      zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
      zs. zs. zs. if_false. zs. zs. clear XOS XSEP.
      zs. zs. zs. zs.
      eapply evt_cut.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          apply (adler32_null_specA (ix_spb X) (ix_lo X) 0 0);
          [ first [exact STK| eapply stk_wmono'; [exact STK| exact WM]] | lia| lia| lia| lia| lia| lia
          | exact (af_client_consts RT AF Σ mc (AM mc MU WM))| assumption] end. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mA & -> & MUa & WMa & MI1 & STK1).
      rewrite (ret_pc_even 676848) by lia.   (* [B14        ] 1.4 jal adler32 at         returns to         (1.3.1:        ) *)
      lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast bsegs mc mA MUa WMa end. clear MUa WMa.
      rewrite Z_infl_pure3.dmax_clang in GA by lia.
      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS.
      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. zs. clear SEPNO XSEP.
      zs. zs.
      zs. br_cases K3.
      * replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with true by (symmetry; apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.fdict_clang _ RH64)); lia). cbn [negb].
        zs. zs. zs. zs. if_false. zs. zs. zs. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs. zs. zs. zs.
        apply evt_done. split.
        -- cbn [IPOST]. do 5 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. gw0 Pwbk.
           (clear - RT AF FRM SAV FAK STK1 MI1 ZS GA GT Gl Gw Gc GWn ARRn LAYn ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pw Phd HM; ma_close_imem RT AF m c).
        -- cbn [wof]. left. apply (proj2 (PATG_shared _ _)). split.
           ++ unfold hd_ok_s, r00. eapply Zg_infl_defs.PATG_of_PATG0; [exact HP0| reflexivity| exact (HLEN ltac:(lia))| reflexivity| reflexivity
                | unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.
           ++ cbn [w_s]. unfold hd_ok_s. revert PBK. bk_keep.
      * replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false
          by (symmetry; apply Z.eqb_neq; intros E0; apply (proj2 (Z_infl_pure3.fdict_clang _ RH64)) in E0; lia). cbn [negb].
        zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs. zs. zs. zs.
        apply evt_done. split.
        -- cbn [IPOST]. do 5 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. gw0 Pwbk.
           (clear - RT AF FRM SAV FAK STK1 MI1 ZS GA GT Gl Gw Gc GWn ARRn LAYn ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pw Phd HM; ma_close_imem RT AF m c).
        -- cbn [wof]. left. apply (proj2 (PATG_shared _ _)). split.
           ++ unfold hd_ok_s, r00. eapply Zg_infl_defs.PATG_of_PATG0; [exact HP0| reflexivity| exact (HLEN ltac:(lia))| reflexivity| reflexivity
                | unfold DICTID, FLAGS, HCRC; cbn; lia| reflexivity..| |exact Pisr].
              ired. rewrite HPUT0. reflexivity.
           ++ cbn [w_s]. unfold hd_ok_s. revert PBK. bk_keep.
Qed.
End A_HEAD0Z.
