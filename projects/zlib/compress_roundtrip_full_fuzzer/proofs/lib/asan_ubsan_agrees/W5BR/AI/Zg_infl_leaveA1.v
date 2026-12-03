(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                         md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_leaveA1.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_leaveA1.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_leaveA1.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_leaveA1.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 6028cda928a0432d1d8394f5cb3fc6b1 *)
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.BI.Z_infl_leaveA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_leaveA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).   (* [N6a] *)
Local Notation wz := (Z_to_bv 64).
Notation lv_condv := Z_infl_leave2.lv_condv.

Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.

Lemma b2z_shl : forall b n, 0 <= n -> Z.shiftl (Z.b2z b) n = Z.b2z b * 2^n.
Proof. intros b n Hn. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.
Lemma lor_b2z : forall a b, Z.lor (Z.b2z a) (Z.b2z b) = Z.b2z (a || b).
Proof. intros [|] [|]; reflexivity. Qed.

Section LEAVE1.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma leaveA_dt : forall X w Σ ms,
  ILVJ RT X w Σ ms -> ix_ok X -> IΣ RT X Σ ->
  0 <= is_bits (w_s w) < 64 -> 0 <= is_last (w_s w) <= 1 -> 16180 <= is_mode (w_s w) <= 16211 -> 0 <= is_wsize (w_s w) <= 32768 ->
  (is_window_blk (w_s w) <> None -> ix_hasw X = true) ->
  (is_window_blk (w_s w) <> None -> is_wbits (w_s w) = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (ILVA RT X w Σ PC_LV_WIN (wz (is_wsize (w_s w))) (wz (is_mode (w_s w)))) ms.
Proof.
  intros X [s c r] Σ ms HL XO HS RBt RLs RMd RWs Pwin Pwbw PR. cbn [w_s w_c w_r] in *.
  destruct HL as (x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x19 & x25 & x22 & x28 & x29 & x30 & x31 & F & fc & m & -> & HMEM & HA).
  (* [N6a]         P4: the both leave frame at r (the        hybrid withdrawn       ) *)
  pose proof HMEM as ((retw & v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. ix_sepS XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (EUS : bv_unsigned (wz (il_S (ix_L X))) = il_S (ix_L X)) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As (ix_L X))) = il_As (ix_L X)) by (apply unsigned_lit; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl [(il_S (ix_L X), il_S (ix_L X) + 112)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch [(il_S (ix_L X), il_S (ix_L X) + 112)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' [(il_S (ix_L X), il_S (ix_L X) + 112)] (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'|].
    destruct (xo_sf _ XO) as (INf & F1 & F2).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists (ix_sf X), (ix_sk X). rewrite FRS. unfold ix_frames. split; [right; exact INf| lia]. }
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_LV_J.

  zs. zs. zs. if_false.
  zs. zs. zs. zs. zs. zs. zs. if_false.   (* [B14]          +                      , NEW at 1.4 *)
  zs. zs.
  lazymatch goal with |- context [Z.b2z ?b] => pose proof (zb_b2z_range b) as B1 end.
  zs. rewrite (b2z_shl _ 6) by lia. change (2^6) with 64.

  zs. zs. rewrite ?land_ones64, ?bv_swrap32_id by lia. gF.

  zs. zs. zs. if_false. zs. zs.
  zs. zs. zs. zs. zs.
  lazymatch goal with |- context [Z.b2z (Z.lxor ?a ?k <? 1)] => pose proof (zb_b2z_range (Z.lxor a k <? 1)) as B2 end.
  zs. rewrite (b2z_shl _ 7) by lia. change (2^7) with 128.
  zs. zs. rewrite ?land_ones64, ?bv_swrap32_id by lia. gF.

  zs. zs. zs. zs. zs. zs. zs. zs. rewrite lor_b2z.
  lazymatch goal with |- context [Z.b2z (?a || ?b)] => pose proof (zb_b2z_range (a || b)) as B3 end.
  zs. rewrite (b2z_shl _ 8) by lia. change (2^8) with 256.
  zs. zs. rewrite ?land_ones64, ?bv_swrap32_id by lia. gF.

  zs. zs. zs. zs. zs. if_false. zs.
  zs. zs. zs. zs. zs. zs. if_false. zs.
  apply evt_done. eapply ILVA_intro; ired; try reflexivity; try exact (AM _ MU WM).
  clear XSEP B1 B2 B3. lv_close_imeml RT AF m c.
Qed.

Lemma leaveA_decide : forall X w Σ ms,
  ILVA RT X w Σ PC_LV_WIN (wz (is_wsize (w_s w))) (wz (is_mode (w_s w))) ms -> ix_ok X ->
  16180 <= is_mode (w_s w) <= 16211 -> 0 <= is_wsize (w_s w) <= 32768 -> 0 <= ir_out (w_r w) - ir_left (w_r w) < 2^31 ->
  0 <= ir_left (w_r w) < 2^31 -> 0 <= ir_out (w_r w) < 2^31 -> 0 <= ix_flush X <= 6 ->
  evt bsegs (fun ms' => exists x10 x12,
      ILVA RT X w Σ (if lv_condv (ix_flush X) (is_mode (w_s w)) (is_wsize (w_s w)) (ir_out (w_r w) - ir_left (w_r w)) then PC_LV_CALL else PC_LV_TAIL) x10 x12 ms') ms.
Proof.
  intros X [s c r] Σ ms HL XO RM RW RO RL ROUT RF. cbn [w_s w_c w_r] in *.
  destruct HL as (x5 & x6 & x7 & x11 & x13 & x14 & x15 & x16 & x25 & x22 & x28 & x29 & x30 & x31 & F & fc & m & -> & HMEM & HA).
  pose proof HMEM as ((retw & v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _).
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof (xo_stack _ XO) as XSt.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold Z_infl_leave2.lv_condv, BAD, CHECK, Z_FINISH, PC_LV_WIN, PC_LV_CALL, PC_LV_TAIL.
  zs. br_cases K.
  -
    replace (is_wsize s =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb].
    zs. zs. zs. br_cases K1.
    +
      replace (ir_out r - ir_left r =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb].
      apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA].
    + replace (ir_out r - ir_left r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb].
      zs. zs. zs. br_cases K2.
      *
        replace (is_mode s <? 16209) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb].
        apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA].
      * replace (is_mode s <? 16209) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
        zs. zs. br_cases K3.
        --
           replace (ix_flush X =? 4) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb]. rewrite orb_true_r.
           apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA].
        -- replace (ix_flush X =? 4) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb]. rewrite orb_false_r.
           zs. zs. zs. br_cases K4.
           ++ replace (is_mode s <? 16206) with true by (symmetry; apply Z.ltb_lt; lia).
              apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA].
           ++ replace (is_mode s <? 16206) with false by (symmetry; apply Z.ltb_ge; lia).
              apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA].
  - replace (is_wsize s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb].
    apply evt_done. do 2 eexists. eapply ILVA_intro; try reflexivity; [exact HMEM| exact HA].
Qed.

Lemma leaveA_callpre : forall X w Σ x10 x12 ms,
  ILVA RT X w Σ PC_LV_CALL x10 x12 ms -> ix_ok X -> ic_next_out (w_c w) = ir_put (w_r w) -> 0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (ILVC RT X w Σ) ms.
Proof.
  intros X [s c r] Σ x10 x12 ms HL XO ENO RP. cbn [w_s w_c w_r] in *.
  destruct HL as (x5 & x6 & x7 & x11 & x13 & x14 & x15 & x16 & x25 & x22 & x28 & x29 & x30 & x31 & F & fc & m & -> & HMEM & HA).
  pose proof HMEM as ((retw & v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _ & _ & _ & [ZS _] & ZSH & _).
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_lay _ XO) as (S0 & S8 & SLO & _). pose proof (xo_no _ XO) as XNo.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (EUS : bv_unsigned (wz (il_S (ix_L X))) = il_S (ix_L X)) by (apply unsigned_lit; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS. rewrite ENO in ZS.
  unfold PC_LV_CALL.
  zs. zs. zs. if_true. zs. zs. zs. zs. zs.
  apply evt_done. eapply ILVC_intro; try reflexivity; [exact HMEM| exact HA].
Qed.

Lemma leaveA_back : forall X L' K w Σ (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x22 x25 t3 t4 t5 t6 : word) F (fc : fcsr0) (m : mem),
  ix_ok X -> IMEMT X L' K w m -> ART RT Σ m ->
  evt bsegs (ILTA RT X L' K w Σ)
    (MS (mkR (wz PC_LV_BACK) (wz (ix_spb X)) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_sp X) (wz (ix_spb X)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz (il_S (ix_L X))) (wz (ix_flush X)) (wz (ir_out (w_r w) - ir_left (w_r w))) (wz (ir_have (w_r w)))   (* [B14]          s5 = have at 1.4 B (       ) *)
             x22 (wz (ir_hold (w_r w))) (wz (shad (ix_Fr X))) x25 (wz (ir_ret (w_r w))) (wz (ix_Fr X))
             t3 t4 t5 t6) F (ret_pc (wz PC_LV_BACK)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros XO HMEM HA.
  pose proof HMEM as ((retw & v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _).
  unfold islots in FRM. cbv zeta in FRM.
  pose proof (xo_stack _ XO) as XSt.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_LV_BACK. rewrite (ret_pc_even 0xa6670) by lia.
  zs. zs. zs. br_true.
  apply evt_done. eapply ILTA_intro; try reflexivity; [exact HMEM| exact HA].
Qed.

Lemma ILTA_of_ILVA : forall X w Σ x10 x12 ms, ILVA RT X w Σ PC_LV_TAIL x10 x12 ms -> ILTA RT X (ix_L X) (CP X) w Σ ms.
Proof.
  intros X w Σ x10 x12 ms (x5 & x6 & x7 & x11 & x13 & x14 & x15 & x16 & x25 & x22 & x28 & x29 & x30 & x31 & F & fc & m & -> & HMEM & HA).
  eapply ILTA_intro; try reflexivity; [exact HMEM| exact HA].
Qed.

(* pc-inflate            (route W, F): g-residue W6/P/Z_infl_leave.bufrule_clang6 verbatim (W5P Z_infl_pure2
   bufrule_clang at every flush 0..6, the flush case split on f < 4 / f >= 4) *)
Lemma bufrule_clang6A : forall f i h o l rt,
  0 <= f <= 6 -> 0 <= i < 2 ^ 32 -> 0 <= h < 2 ^ 32 -> 0 <= o < 2 ^ 32 -> 0 <= l < 2 ^ 32 -> - 2 ^ 31 <= rt < 2 ^ 31 ->
  Z.land (Z.lor (Z.b2z (Z.land (f + -4) 18446744073709551615 <? 1)) (Z.b2z (Z.lor (Z.lxor i h) (Z.lxor o l) <? 1)))
         (Z.b2z (Z.land rt 18446744073709551615 <? 1))
  = Z.b2z ((((wrap32 (i - h) =? 0) && (wrap32 (o - l) =? 0)) || (f =? 4)) && (rt =? 0))%bool.
Proof.
  intros f i h o l rt Hf Hi Hh Ho Hl Hr.
  rewrite lor_lxor_lt1 by lia.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  assert (E1 : ((f + -4) mod 2 ^ 64 <? 1) = (f =? 4)).
  { destruct (Z.eqb_spec f 4) as [->|NE]; [reflexivity|]. apply Z.ltb_ge.
    destruct (Z_lt_le_dec f 4) as [L|L].
    - replace ((f + -4) mod 2 ^ 64) with (f + -4 + 2 ^ 64); [lia|]. symmetry. rewrite <- (Z.mod_add _ 1) by lia. apply Z.mod_small. lia.
    - rewrite Z.mod_small by lia. lia. }
  assert (E2 : (rt mod 2 ^ 64 <? 1) = (rt =? 0)).
  { destruct (Z.eqb_spec rt 0) as [->|NE]; [reflexivity|]. apply Z.ltb_ge.
    destruct (Z_lt_le_dec rt 0) as [L|L].
    - replace (rt mod 2 ^ 64) with (rt + 2 ^ 64); [lia|]. symmetry. rewrite <- (Z.mod_add _ 1) by lia. apply Z.mod_small. lia.
    - rewrite Z.mod_small by lia. lia. }
  assert (E3 : (wrap32 (i - h) =? 0) = (i =? h)).
  { rewrite wrap32_mod. destruct (Z.eqb_spec i h) as [->|NE]; [rewrite Z.sub_diag; reflexivity|]. apply Z.eqb_neq.
    destruct (Z_lt_le_dec i h) as [L|L].
    - replace ((i - h) mod 2 ^ 32) with (i - h + 2 ^ 32); [lia|]. symmetry. rewrite <- (Z.mod_add _ 1) by lia. apply Z.mod_small. lia.
    - rewrite Z.mod_small by lia. lia. }
  assert (E4 : (wrap32 (o - l) =? 0) = (o =? l)).
  { rewrite wrap32_mod. destruct (Z.eqb_spec o l) as [->|NE]; [rewrite Z.sub_diag; reflexivity|]. apply Z.eqb_neq.
    destruct (Z_lt_le_dec o l) as [L|L].
    - replace ((o - l) mod 2 ^ 32) with (o - l + 2 ^ 32); [lia|]. symmetry. rewrite <- (Z.mod_add _ 1) by lia. apply Z.mod_small. lia.
    - rewrite Z.mod_small by lia. lia. }
  rewrite E1, E2, E3, E4.
  destruct (f =? 4); destruct ((i =? h) && (o =? l))%bool; destruct (rt =? 0); reflexivity.
Qed.

Lemma leaveA_tail : forall X L' K w Σ ms,
  ILTA RT X L' K w Σ ms -> ix_ok X ->
  0 <= ix_flush X <= 6 -> 0 <= ir_in (w_r w) < 2^32 -> 0 <= ir_have (w_r w) < 2^32 -> 0 <= ir_out (w_r w) < 2^32 -> 0 <= ir_left (w_r w) < 2^32 ->
  - 2^31 <= ir_ret (w_r w) < 2^31 ->
  evt bsegs (IRETT RT X L' K (ret_model (ix_flush X) (wrap32 (ir_in (w_r w) - ir_have (w_r w))) (wrap32 (ir_out (w_r w) - ir_left (w_r w))) (w_r w)) w Σ) ms.
Proof.
  intros X L' K [s c r] Σ ms HL XO RF RI RH RO RL RR. cbn [w_s w_c w_r] in *.
  destruct HL as (x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x20 & x21 & x25 & x23 & x22 & x28 & x29 & x30 & x31 & F & fc & m & -> & HMEM & HA).
  pose proof HMEM as ((retw & v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _).
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in FRM.
  pose proof (xo_stack _ XO) as XSt.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  cbn [w_s w_c w_r]. unfold PC_LV_TAIL. do 12 zs.
  rewrite ?land_ones64 by lia.
  rewrite bufrule_clang6A by lia.
  unfold ret_model. change Z_FINISH with 4. change Z_OK with 0.
  destruct ((((wrap32 (ir_in r - ir_have r) =? 0) && (wrap32 (ir_out r - ir_left r) =? 0)) || (ix_flush X =? 4)) && (ir_ret r =? 0))%bool; cbn [Z.b2z].
  - zs. br_false. zs. apply evt_done. eapply IRETT_intro; try reflexivity; [exact HMEM| exact HA].
  - zs. br_true. apply evt_done. eapply IRETT_intro; try reflexivity; [exact HMEM| exact HA].
Qed.
End LEAVE1.

Definition PC_EPI_1B : Z := 0xa6740.
Definition PC_EPI_2 : Z := 0xa676c.

Definition ifake_shF : list cell :=
  [C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11)); C1 (Z_to_bv 8 (-11))].

Section Epi.
Variables (X : ictx).

Definition ILE (pc : word) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x25 x23 x22 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz (ix_Fr X)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
          x21 x22 x23 (wz (shad (ix_Fr X))) x25 x26 (wz (ix_Fr X)) x28 x29 x30 x31)
     F pc fc None m (seg_rom bsegs).
Hypothesis XO : ix_ok X.

Lemma epiA_1a : forall (h0 h1 h2 : word) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x25 x23 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  rw_cells bsegs m (shad (ix_Fr X)) ifake_sh -> rw_cells bsegs m (ix_Fr X) [C8 h0; C8 h1; C8 h2] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (x10' : word),
      ms = ILE (wz PC_EPI_1B) x5 x6 x7 x10' x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x25 x23 x22 x28 x29 x30 x31 F fc m'
      /\ munch [(shad (ix_Fr X), shad (ix_Fr X) + 8); (ix_Fr X, ix_Fr X + 8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (shad (ix_Fr X)) ifake_shF /\ rw_cells bsegs m' (ix_Fr X) [C8 (wz 1172321806); C8 h1; C8 h2])
    (ILE (wz PC_EPILOGUE) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x25 x23 x22 x28 x29 x30 x31 F fc m).
Proof using XO.
  intros until m. intros SHF HDR MI. unfold ILE, ifake_sh, ifake_shF in *.
  pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & _). pose proof (xo_stack _ XO) as XSt.
  pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SRF.
  unfold shad, SHB in *.
  assert (SEPH : ix_Fr X + 64 <= ix_Fr X / 8 + 2147450880 \/ ix_Fr X / 8 + 2147450880 + 8 <= ix_Fr X) by (clear - F0 FSEG; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(ix_Fr X / 8 + 2147450880, ix_Fr X / 8 + 2147450880 + 8); (ix_Fr X, ix_Fr X + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz (ix_Fr X)) = ix_Fr X) by (apply unsigned_lit; lia).
  zhide. unfold PC_EPILOGUE, PC_EPI_1B.
  lstep. ls. lstep. lstep. lstep. lstep. if_false. lstep.
  ls. ls. ls. ls. ls. ls. ls. ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [replace (ix_Fr X / 8 + 2147450880 + 8) with (ix_Fr X / 8 + 2147450888) in MU by lia; exact MU|]. split; [exact WM|]. split; [assumption|]. split; assumption.
Qed.

Lemma epiA_1b : forall (fl : Z) (x : byte) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x25 x23 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  0 < fl < 2^47 -> ro_cells bsegs m (ix_Fr X + 56) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 x] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = ILE (wz PC_EPI_2) x5 x6 x7 (wz fl) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x25 x23 x22 x28 x29 x30 x31 F fc m'
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)])
    (ILE (wz PC_EPI_1B) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x25 x23 x22 x28 x29 x30 x31 F fc m).
Proof using XO.
  intros until m. intros FL0 FLP FLC MI. unfold ILE in *.
  pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & _). pose proof (xo_stack _ XO) as XSt.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUF : bv_unsigned (wz (ix_Fr X)) = ix_Fr X) by (apply unsigned_lit; lia).
  assert (EFL : bv_unsigned (wz fl) = fl) by (apply unsigned_lit; lia).
  zhide. unfold PC_EPI_1B, PC_EPI_2.
  lstep. ls. lstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| assumption].
Qed.

Lemma epiA_2 : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x25 x23 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  rw_cells bsegs m (bv_unsigned (ix_sp X) + -104) (isaved_cells X) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      ms = MS (mkR (ix_ra X) (ix_sp X) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_s0 X) (ix_s1 X) x26 a1 a2 a3 a4 a5 a6 a7
                   (ix_s2 X) (ix_s3 X) (ix_s4 X) (ix_s5 X) (ix_s6 X) (ix_s7 X) (ix_s8 X) (ix_s9 X) (ix_s10 X) (ix_s11 X) t3 t4 t5 t6)
              F (ret_pc (ix_ra X)) fc None m (seg_rom bsegs))
    (ILE (wz PC_EPI_2) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x25 x23 x22 x28 x29 x30 x31 F fc m).
Proof using XO.
  intros until m. intros SAV MI. unfold ILE, isaved_cells, isaved_regs in *.
  pose proof (xo_stack _ XO) as XSt.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  zhide. unfold PC_EPI_2.
  lstep. lstep. do 13 lstep. lstep. lstep.
  apply evt_done. do 14 eexists. reflexivity.
Qed.
End Epi.
