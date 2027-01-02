(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Use the shared inflate_fast caller proof. *)
(* [K504]                     the W5AR tree twin of                                 md5                                  (AgentSubmission.W5AD. -> .W5AR., 15 times; by                     ). *)
(* [K504]                    (          s3, option A): the DELTA K504 sibling of Zg_infl_a_lenfastA.v md5                                 , by                          only lenfastG_load / lenfastG, each +504, in the K504 vocabulary; everything else comes from Zg_infl_a_lenfastA itself. *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lenfastA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lenfastA.v, source md5
  , mover md5                                  *)
(* reloc-w5rta a790cb61c097ef87e03c0974cf903706 *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.FastEvent.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_a_lenfast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeF3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastMem.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_lenfastA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hdrJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_iface504A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_k504A.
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
Import Z_infl_c_pure.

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
Local Ltac Lia.lia ::=
  first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_clear_big;
  first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
                | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_neg;
                  Zify.zify; xlia Lia.zchecker
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_plain;
                  Zify.zify; xlia Lia.zchecker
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
        | solve [ sp_sep ]
        | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA | isep ] ] ].
Section A_LENFAST.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma lenfastG_load504 : forall X s1 c1 r Σ (x30 x5 x6 x1 x10 x11 x12 x13 x14 x15 x16 x17 x19 x27 x31 x28 x29 x7 : word) F (fc : fcsr0) m,
  IMEMF504 X (mkW s1 c1 (ld_r s1 c1 r)) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ ->
  (is_window_blk s1 <> None -> ix_hasw X = true) ->
  (is_window_blk s1 <> None -> is_wbits s1 = ix_wb X) ->   (* [N4a] *)
  0 <= ic_avail_in c1 < 2^31 -> 0 <= ic_avail_out c1 < 2^31 -> 0 <= ic_next_in c1 -> ic_next_in c1 + ic_avail_in c1 <= arr_len (ix_input X) ->
  0 <= ic_next_out c1 -> ic_next_out c1 + ic_avail_out c1 <= Z.of_nat (length (ix_rest0 X)) ->
  0 <= is_bits s1 <= 63 -> 0 <= is_hold s1 < 2^64 -> 0 <= is_mode s1 < 2^31 ->
  evt asegs (fun ms' =>
      IHEAD RT X (if is_mode s1 =? TYPE then mkW (iset_back s1 (-1)) c1 (ld_r s1 c1 r) else mkW s1 c1 (ld_r s1 c1 r)) Σ ms')
    (MS (mkR x1 (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (il_S (ix_L X))) x19 (wz (il_As (ix_L X) + 96)) (wz SHB) (wz (il_S (ix_L X) + 24))
             (wz (Z.shiftr (il_S (ix_L X) + 24) 3 + SHB)) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (il_S (ix_L X) + 8)) x27 x28 x29 x30 x31)
        F (wz PC_LEN_R) fc None m (seg_rom asegs)).
Proof.
  intros X s1 c1 r Σ x30 x5 x6 x1 x10 x11 x12 x13 x14 x15 x16 x17 x19 x27 x31 x28 x29 x7 F fc m HM HA XO HS Pwin Pwbw RAI RAO RNI RNH RNO RPL RFB RFH RMD.
  pose proof HM as ((r0 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [ld_r ir_in ir_out ir_ret ir_put ir_next ir_have ir_left ir_hold ir_bits w_s w_c w_r] in *.
  rewrite Fin, Fout, Fret in FRM. unfold iout in OUT.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c1 (ic_next_out c1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN_R.

  zs. zs. if_true.
  zs. zs. zs. zs.
  zs. zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. if_true.
  
  zs. zs. zs. zs. if_true.
  zs. zs. zs.
  zs. br_cases K.
  -
    zs. zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.
      clear XOS XSEP. zs.
    replace (is_mode s1 =? TYPE) with true by (symmetry; apply Z.eqb_eq; exact K).
    apply evt_done. unfold ld_r. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_back. ired. ma_close_imemJ RT AF m c1.
  - replace (is_mode s1 =? TYPE) with false by (symmetry; apply Z.eqb_neq; exact K).
    zs. apply evt_done. unfold ld_r. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    ma_close_imemJ RT AF m c1.
Qed.
Hypothesis INFFAST : inflate_fast_specA504 RT.

Lemma lenfastG504 : len_fastK504 RT.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HW HT HP HM GH GL GB.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31 /\ ir_left r < 2^31) by (rewrite Pin in Rnh; rewrite Pout in Rpl; lia).
  assert (OLV : out_live X) by (apply (out_live_of_room X XO); lia).   (* n = 0: 258 <= ir_left r *)
  pose proof (Zg_infl_a_lenfast.ff_typed_LEN (ixP X) s c r HW HP HM GH GL GB (xo_wb _ XO)) as FT.   (* [N4a] *)
  pose proof (WINV_lenfast_okb s c r HW HM GH GL) as LFO.
  pose proof (lenfast_okb_sound s c r LFO) as [FOK CUR]. clear LFO.

  pose proof (arm_LEN_safe (mkW s c r) s c r HW HM (Z.le_refl _)) as PST. rewrite (arm_LEN_fast s c r GH GL GB) in PST.
  unfold lf_res, lf_w in PST. cbv zeta in PST. unfold lf_res, lf_w. cbv zeta.
  change (inflate_fast (RESTORE (mkW s c r))) with (inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)) in CUR.
  change (inflate_fast (RESTORE (mkW s c r))) with (inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)) in PST.
  change (inflate_fast (RESTORE (mkW s c r))) with (inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)).
  destruct (lf_shape' (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r) as (fh & fb & md & ob & fi & fo & ai & ao & omsg & Hmd & Es & Er & Ec).
  clear RH HCORE HMF HWB Pfl PL PHD.

  destruct HL as (m & -> & HMEM & HA). unfold hhomeKJ in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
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
  zhide. unfold PC_LEN.

  zs. zs. br_false. zs. zs. br_false.
  zs. zs. br_false.   (* [A14]          1.4's bits check,                             (GB) *)

  zs. zs. zs. zs. if_true.
  zs. pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs.
  zs. zs. zs. if_true.
  zs.
  zs. zs. zs. if_true.
  zs.
  zs. zs. zs. if_true.
  zs. zs. clear SEPNO XSEP.
  zs. zs. zs. if_true.
  zs. pose proof (xo_os _ XO) as XOS. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs. zs.
  zs. zs. zs. if_true.
  zs. zs. clear XOS XSEP.
  zs. zs. zs.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => assert (HM1 : IMEMK504 X (RESTORE (mkW s c r)) mc) end.
  { unfold RESTORE, InflateState.wset_r. unfold iset_bits; ired. unfold iset_hold; ired.
    unfold icset_avail_out; ired. unfold icset_next_out; ired. unfold icset_avail_in; ired. unfold icset_next_in; ired.
    ma_close_imemk504 RT AF m c. }
  clear LOB.
  eapply evt_cut.
  { eapply (INFFAST X Σ (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r);
      [exact HM1 | exact (AM _ MU WM) | exact XO | exact HS | exact OLV | repeat split; reflexivity | exact FT | exact FOK]. }
  clear HM1 FT FOK FRM SAV FAK STK ZS GA GT padT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM AM HA p1 p2 dt p3 resv.
  cbv beta. intros ms' (x5' & x6' & x1' & x10' & x11' & x12' & x13' & x14' & x15' & x16' & x17' & x31' & x28' & x29' & x7' & F' & fc' & m' & -> & Returned).
  FastEvent.take Returned.
  destruct Returned as (HM' & HA' & _ & EIN & ELEN & PUTM & OB').
  rewrite (ret_pc_even 0xa2098) by lia.

  set (w1 := inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)) in *.
  clearbody w1. destruct w1 as [s1 c1 r1]. cbn [w_s w_c w_r] in Es, Er, Ec, CUR, PUTM, EIN, ELEN, OB', HM', PST. cbn [w_s w_c w_r].
  subst s1 r1. clear Ec ob fi fo ai ao omsg.
  rewrite LOAD_eq in HM', PST |- *.
  unfold RESTORE, InflateState.wset_r in HM', PST, Hmd, CUR, PUTM, EIN, ELEN |- *. cbv zeta in HM'. cbv zeta in PST. cbv zeta in Hmd. cbv zeta in CUR.
  cbv zeta in PUTM. cbv zeta in EIN. cbv zeta in ELEN. cbv zeta.
  ired_in HM'. ired_in PST. ired_in Hmd. ired_in CUR. ired_in PUTM. ired_in EIN. ired_in ELEN. ired.
  rewrite HM in Hmd.
  destruct CUR as (Cn1 & Ca1 & Cna & Cp1 & Cl1 & Cpl).
  assert (RMD : 0 <= md < 2^31) by (destruct Hmd as [E|[E|E]]; rewrite E; unfold LEN, TYPE, BAD; lia).
  assert (RA1 : ic_avail_in c1 < 2^31 /\ ic_avail_out c1 < 2^31) by (rewrite Pin in Cna; rewrite Pout in Cpl; lia).

  assert (RFB : 0 <= fb <= 63 /\ 0 <= fh < 2^64).
  { destruct (md =? TYPE); cbn [RefInflateSafeD.POST] in PST; destruct PST as [(_ & HR1 & _) _]; cbn [w_s w_c w_r] in HR1;
      destruct HR1 as (_ & _ & _ & _ & _ & _ & [RB1 RH1] & _); unfold ld_r in RB1, RH1; cbn [ir_bits ir_hold] in RB1, RH1; ired_in RB1; ired_in RH1;
      (split; [exact RB1| split; [lia| eapply Z.lt_le_trans; [exact (proj2 RH1)| apply Z.pow_le_mono_r; lia]]]). }
  clear PST.

  eapply evt_mono.
  { eapply (lenfastG_load504 X _ c1 r Σ); [exact HM' | exact HA' | exact XO | exact HS | exact Pwin | intros _; ired; exact Pwb | ired; try rewrite <- Pin; lia .. ]. }   (* [N4a] *)
  cbv beta. intros ms2 H2. ired_in H2.
  destruct (md =? TYPE) eqn:ET; try rewrite ET in H2; (split; [exact H2|]); cbn [wof]; unfold ld_r;
      (eapply (Zg_infl_a_lenfast.PATG_call_out (ixP X) s c r _ c1 fh fb HP HM HWF); try reflexivity;
       [ | exact EIN | exact ELEN | exact OB' | lia | exact Cpl]).
  - apply Z.eqb_eq in ET. right; left. ired. exact ET.
  - ired. exact Hmd.
Qed.
End A_LENFAST.
