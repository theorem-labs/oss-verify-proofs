(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                           md5                                 ; global table                     (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N6]                          NEW. The zlib header of inflate's HEAD arm at the header window 0 on the RT ASan
   image (PATG0, wbits 0):        's OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_headzA.headA_zpath with the machine's
   `if (state->wbits == 0) state->wbits = len` taken (       , the store), so the window check is len > 15 only (plain
   twin W5N Zn_infl_a_head0.head_zpath0; the model W5N Zn_head0_pure.hd_zres0). Post LINV: PATG at the header's len
   (= ix_wb X by PATG0's HDR0), or PATG0 (BAD). At the header window 0 there is no window, so the closes state iwin,
   iarrs and ilay_okA at the close's state by hand (gw0). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure3.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.P.Z_infl_a_head.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_TYPE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_HDR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_HEAD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_typeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_type2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_head1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_defsLA.   (* [N6a] arm_stmtgLA, LINV, PATGz *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= islia.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).   (* [N6a] *)
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_headzA.   (* [N6a] the zlib path *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_head1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_badA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_head0_pure.
(** [N6] at the header window 0 there is no window (PATG0: is_window_blk = None), so iwin, iarrs's and ilay_okA's
    window parts hold at any state with that window block: state them at the close's state (itr_groupsA's slia cannot
    read the None, and the window size iwsz reads the wbits the header just stored) *)
Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_on := idtac.
Local Ltac sp_lib :=
        first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.LiaTuning.zify_prune;
                  first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.LiaTuning.zify_noeuclid; Z.euclidean_division_equations_cleanup; xlia Lia.zchecker
                        | Zify.zify; xlia Lia.zchecker ]
                | Zify.zify; xlia Lia.zchecker ].
Local Ltac Lia.lia ::=
  first [ solve [ sp_on; sp_c1; sp_lib ]
        | solve [ sp_on; sp_c2; sp_lib ]
        | sp_lib ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_clear_big;
  first [ solve [ sp_on; sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_on; sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_on; sp_c1; Zify.zify; xlia Lia.zchecker ]
                | solve [ sp_on; sp_c2; Zify.zify; xlia Lia.zchecker ]
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_neg; Zify.zify; xlia Lia.zchecker
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_plain; Zify.zify; xlia Lia.zchecker
                | Zify.zify; xlia Lia.zchecker ] ].
Local Ltac sp_sep :=
  lazymatch goal with
  | XO : ix_ok ?X, XSt : ix_lo ?X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _,
    XNi : (0 < il_NI _ \/ _) /\ _, SEPNI : il_S _ + 112 <= il_NI _ \/ _, SEPNO : il_S _ + 112 <= il_NO _ \/ _,
    XSEP : (il_S _ + 112 <= il_As _ \/ _) /\ _ |- _ =>
      let A1 := fresh "A" in let A2 := fresh "A" in
      pose proof (xo_os _ XO) as A1; pose proof (xo_is _ XO) as A2; hnf in A1; hnf in A2;
      clear - XSt XLay XAs XNo XNi SEPNI SEPNO XSEP A1 A2;
      repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia ]
  end.
Local Ltac islia ::=
  first [ exact I
        | solve [ sp_on; sp_sep ]
        | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA | isep ] ] ].
Ltac gw0 Pwbk :=
  lazymatch goal with |- IMEM ?X {| w_s := ?s' |} ?m1 =>
    let GWn := fresh "GWn" in
    assert (GWn : iwin asegs m1 (ix_L X) s')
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
Section A_HEAD0.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** [N6] the zlib header at the header window 0 from         (state->head is NULL), every wrap 5..7:        's
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_headzA.headA_zpath with the machine's `if (state->wbits == 0) state->wbits = len` taken (       , the
    store), so the window check is len > 15 only (plain twin W5N Zn_infl_a_head0.head_zpath0). Post LINV: PATG at the
    header's len (= ix_wb X by PATG0's HDR0, HLEN), or PATG0 (BAD) *)
Lemma headA_zpath0 : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_HEAD_Z q ms -> HDQ X (is_wrap s) r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> 16 <= ir_bits r ->
  (BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X) ->
  evt asegs (fun ms' => IPOST RT X Σ (hd_zres0 s c r) ms' /\ LINV X (wof (hd_zres0 s c r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM HWB0 HB16 HLEN.
  destruct HL as (m & -> & HMEM & HA). unfold HDQ, hhome in HQ. hred_in HQ.
  destruct HQ as ((E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29) & E26 & E12). subst x1 x10 x30 x31 x28 x7 x19 x27 x20 x29 x26 x12. hred.
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Phd & Pfl & HPUT0 & Pout0 & Pwbk & Phasw & Pws & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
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
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. clear RH Rin PHW P9.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (head_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (head_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (head_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (head_W_client RT X Σ XO HS)]. }
  unfold head_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite Phd, HWB0 in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_HEAD_Z.
  zs. zs. zs. zs. if_true. zs. zs. if_true.
  zs. rewrite ?WLm.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 1) 0) as [W1|W1].
  { (* wrap 6: no zlib header allowed, BAD incorrect header check (wbits still 0) *)
    rewrite ?W1. change (0 =? 0) with true. cbn [orb].
    zs. first [if_true | br_true].
    zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.apart in XOS. zs. clear XOS XSEP. zs.
    apply evt_done. split.
    + cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. gw0 Pwbk; ma_close_imem RT AF m c.
    + cbn [wof]. right; left. eapply Zg_infl_defs.PATG0_bad; [exact HP| reflexivity| left; exact HWB0| reflexivity ..| exact Pisr]. }
  assert (W1' : Z.land (is_wrap s) 1 = 1).
  { assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia. destruct Hw as [E|[E|E]]; rewrite E in W1 |- *; [reflexivity| exfalso; apply W1; reflexivity| reflexivity]. }
  rewrite ?W1'. change (1 =? 0) with false. cbn [orb].
  zs. first [if_false | br_false].
  zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  zs. br_cases K; rewrite Z_infl_pure3.hd_x_clang in K by lia; change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia.
  2:{
    assert (E7 : (hd_x (ir_hold r) mod 31 =? 0) = false).
    { apply Z.eqb_neq. intros E0. apply (proj2 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))) in E0. lia. }
    rewrite E7. cbn [negb].
    zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.apart in XOS. zs. clear XOS XSEP. zs.
    apply evt_done. split.
    + cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. gw0 Pwbk; ma_close_imem RT AF m c.
    + cbn [wof]. right; left. eapply Zg_infl_defs.PATG0_bad; [exact HP| reflexivity| left; exact HWB0| reflexivity ..| exact Pisr]. }
  assert (E7 : (hd_x (ir_hold r) mod 31 =? 0) = true) by (apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))); exact K).
  rewrite E7. cbn [negb]. clear K E7.
  assert (EB4 : forall h, 0 <= h -> BITSv h 4 = Z.land h 15) by (intros h Hh; rewrite BITSv_mod by lia; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite (EB4 _ (proj1 RH64)). unfold Z_DEFLATED.
  zs. zs. zs. zs. br_cases K.
  -
    replace (Z.land (ir_hold r) 15 =? 8) with false by (symmetry; apply Z.eqb_neq; exact K). cbn [negb].
    zs. zs. zs. zs. zs. if_true. zs. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.apart in XOS. zs. clear XOS XSEP.
    zs. zs. zs. zs. zs. zs. zs. zs.
    apply evt_done. split.
    + cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. gw0 Pwbk; ma_close_imem RT AF m c.
    + cbn [wof]. right; left. eapply Zg_infl_defs.PATG0_bad; [exact HP| reflexivity| left; exact HWB0| reflexivity ..| exact Pisr].
  - replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].
    (* [G1        ] 1.4 (       ..       ), as plain 1.4's W5N Zn_infl_a_head0.head_zpath0: the window-size check comes
       FIRST (            : len > 15 is BAD with wbits still 0); then the state's shadow, lw wbits (0), len, beqz wbits
       (taken) to        , bnez wbits (not taken), the wbits cell's shadow (lb, bnez) and the store wbits := len.
       1.3.1 stored wbits first, then checked. *)
    assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) (Z.ones 4) <= 15).
    { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2 ^ 4) ltac:(lia)) as Q. change (2 ^ 4) with 16 in Q. lia. }
    change (Z.ones 4) with 15 in RL4.
    assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
    change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4). rewrite (EB4 _ RS4) in HLEN.
    set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *.
    try change (is_wbits (iset_wbits s (l4 + 8))) with (l4 + 8).
    zs. zs. zs. zs. br_cases K2.   (* [G1]         srl,         and,         li 7,                < l4 ->         *)
    + (* len > 15: BAD invalid window size (       ), wbits := len already stored *)
      replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
      zs. zs. zs. zs. zs. if_true. zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
      zs. zs. zs. if_true. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.apart in XOS. zs. clear XOS XSEP.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
      apply evt_done. split.
      * cbn [IPOST]. do 4 eexists. unfold drop4. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. gw0 Pwbk; ma_close_imem RT AF m c.
      * cbn [wof]. right; left. eapply Zg_infl_defs.PATG0_bad; [exact HP| reflexivity| first [left; exact HWB0 | right; cbn [is_wbits iset_mode iset_wbits]; lia]   (* [G1] 1.4: wbits stays 0 *)
          | reflexivity ..| exact Pisr].
    + replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
      try (rewrite Z.ltb_irrefl; cbn [orb]).
      (* [G1]        ..        the state's shadow;         ld,         lw wbits (0),         len,                   :
         taken to        ;                   : not taken;         lb,         bnez: the wbits cell's shadow;
                 ld,         sw wbits := len *)
      zs. zs. zs. zs. zs. if_true. zs. zs. rewrite ?sx32_wz by lia. zs. zs. rewrite ?HWB0. br_true.
      zs. br_false.
      zs. zs. if_false. zs.
      pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
      zs. clear XOS XSEP.
      zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. Local Ltac sp_on ::= fail. zs. Local Ltac sp_on ::= idtac.
      Local Ltac sp_on ::= fail. zs. Local Ltac sp_on ::= idtac. zs. zs. if_false. zs. zs. clear XOS XSEP.
      zs. zs. zs. zs.
      eapply evt_cut.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          apply (adler32_null_specA (ix_spb X) (ix_lo X) 0 0);
          [ first [exact STK| eapply stk_wmono'; [exact STK| exact WM]] | lia| lia| lia| lia| lia| lia
          | exact (af_client_consts RT AF Σ mc (AM mc MU WM))| assumption] end. }
      cbv beta. intros msz1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mz1 & -> & MUa & WMa & MIz1 & STKz1).
      rewrite (ret_pc_even 666948) by lia.   (* [G1] 1.4 jal adler32 at         returns to         (1.3.1:        ) *)
      lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc mz1 MUa WMa end. clear MUa WMa.
      rewrite Z_infl_pure3.dmax_clang in GA by lia.

      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs. clear XOS.
      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. zs. clear SEPNO XSEP.
      zs. zs.
      zs. br_cases K3.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with true by (symmetry; apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.fdict_clang _ RH64)); exact K3). cbn [negb].
        zs. tail9f304 XO.
        apply evt_done. split.
        -- cbn [IPOST]. do 4 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. gw0 Pwbk; ma_close_imem RT AF m c.
        -- cbn [wof]. left. unfold hd_ok_s, r00. eapply Zg_infl_defs.PATG_of_PATG0; [exact HP| reflexivity| exact (HLEN ltac:(lia))| reflexivity| reflexivity
             | unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false
          by (symmetry; apply Z.eqb_neq; intros E0; apply (proj2 (Z_infl_pure3.fdict_clang _ RH64)) in E0; lia). cbn [negb].
        zs. zs. tail9f304 XO.
        apply evt_done. split.
        -- cbn [IPOST]. do 4 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. gw0 Pwbk; ma_close_imem RT AF m c.
        -- cbn [wof]. left. unfold hd_ok_s, r00. eapply Zg_infl_defs.PATG_of_PATG0; [exact HP| reflexivity| exact (HLEN ltac:(lia))| reflexivity| reflexivity
             | unfold DICTID, FLAGS, HCRC; cbn; lia| reflexivity..| |exact Pisr].
           ired. rewrite HPUT0. reflexivity.
Qed.
End A_HEAD0.
