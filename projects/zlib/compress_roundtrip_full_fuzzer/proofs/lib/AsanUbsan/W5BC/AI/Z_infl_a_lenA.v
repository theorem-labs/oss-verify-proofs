(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_a_lenA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_a_lenA.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_a_lenA.v, source md5
  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_a_dist.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_matchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_distextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_distA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_lenextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_len1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.

Definition lt_s1 (sb : inflate_state) (here Bm : Z) : inflate_state := iset_length (iset_back sb Bm) (code_val here).
Definition lt_lx (sb : inflate_state) (c : icall) (here : Z) (rt : iregs) (Bm : Z) : iw :=
  mkW (iset_mode (iset_extra (lt_s1 sb here Bm) (Z.land (code_op here) 15)) LENEXT) c (ddrop rt (code_bits here)).

Section A_LEN2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma lenA_tail : forall X sb c rt here Σ q ms,
  ILOOPV RT X (mkW sb c rt) Σ PC_LEN_T q ms -> len_QT X here rt q -> ix_ok X -> IΣ RT X Σ -> (is_window_blk sb <> None -> ix_hasw X = true) -> (is_window_blk sb <> None -> is_wbits sb = ix_wb X) ->
  0 <= is_back sb < 256 ->
  code_bits here <= ir_bits rt <= 63 -> 0 <= ir_hold rt < 2^64 -> 0 <= ir_have rt < 2^32 -> 0 <= ir_next rt ->
  0 <= ir_put rt <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' =>
     if code_op here =? 0
     then exists x10 x11 x12 x26 x29, ILOOP RT X (mkW (iset_mode (lt_s1 sb here (swrap32 (is_back sb + code_bits here))) LIT) c (ddrop rt (code_bits here))) Σ PC_DISPATCH x10 x11 x12 x26 x29 ms'
     else if negb (Z.land (code_op here) 32 =? 0)
     then exists x10 x11 x12 x26 x29, ILOOP RT X (mkW (iset_mode (iset_back (lt_s1 sb here (swrap32 (is_back sb + code_bits here))) (-1)) TYPE) c (ddrop rt (code_bits here))) Σ PC_DISPATCH x10 x11 x12 x26 x29 ms'
     else if negb (Z.land (code_op here) 64 =? 0)
     then exists x10 x11 x12 x26 x29, ILOOP RT X (mkW (iset_mode (lt_s1 sb here (swrap32 (is_back sb + code_bits here))) BAD) (icset_msg c MSG_invalid_literal_length_code) (ddrop rt (code_bits here))) Σ PC_DISPATCH x10 x11 x12 x26 x29 ms'
     else if Z.land (code_op here) 15 =? 0
     then exists q', ILOOPh RT X (lt_lx sb c here rt (swrap32 (is_back sb + code_bits here))) Σ PC_LENEXT_OFF q' ms' /\ LXO X (ddrop rt (code_bits here)) q'
     else exists q', ILOOPh RT X (lt_lx sb c here rt (swrap32 (is_back sb + code_bits here))) Σ PC_LENEXT_NB q' ms'
                     /\ LXE X (w_s (lt_lx sb c here rt (swrap32 (is_back sb + code_bits here)))) (ddrop rt (code_bits here)) q') ms.
Proof.
  intros X sb c rt here Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS Pwin Pwbw
         BK RB RH RHV RNX RPUT.
  destruct HL as (m & -> & HMEM & HA).
  unfold len_QT in HQ. hred_in HQ. destruct HQ as (E12 & E13 & E26 & E15 & E23 & E14 & E1).
  subst x12 x13 x26 x15 x23 x14 x1. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. frame_pin328 FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range (il_As (ix_L X)) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put rt) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (code_op_range here) as ROP. pose proof (code_val_range here) as RVAL. pose proof (code_bits_range here) as RBI. pose proof (code_w_range here) as RW.
  pose proof (Z_infl_a_dist.land32_cases (code_op here) ROP) as R32. pose proof (Z_infl_a_dist.land64_cases (code_op here) ROP) as R64.
  pose proof (Z_infl_a_dist.land15_range (code_op here)) as R15.
  pose proof (bv_swrap32_range (is_back sb)) as RBK. pose proof (sx32_wz_u (is_back sb)) as EBK. set (bk := bv_swrap 32 (is_back sb)) in *.
  assert (EBK2 : bk = is_back sb) by (unfold bk; apply bv_swrap32_id; lia).
  zhide. unfold PC_LEN_T.

  zs. rewrite (code_w_g192 here) by lia. zs. first [br_true | if_true].
  zs. zs. zs. if_true.
  zs. zs. rewrite ?EBK. zs. rewrite (code_w_g63 here) by lia. zs. zs. rewrite ?addw_land64 by lia.
  zs. first [br_true | if_true].
  zs. zs. if_true.

  zs. pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
  zs. zs. zs. zs. if_true. zs. rewrite code_w_val. zs. rewrite (code_w_g63 here) by lia. zs. zs. zs. clear XOS XSEP. zs.
  zs. br_cases K0.
  -
    replace (code_op here =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    zs. zs. zs. if_false. zs. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
    apply evt_done. do 5 eexists. eapply ILOOP_intro; unfold lt_s1, ddrop; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold iset_back; ired. unfold iset_length; ired. unfold iset_back; ired. unfold irset_bits; ired. unfold irset_hold; ired.
    frame_recast328 FRM. ma_close_imem RT AF m c.
    all: first [apply le4_swrap32_r | unfold bk; apply le4_back_add].
  - replace (code_op here =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    zs. zs. br_cases K32.
    +
      replace (Z.land (code_op here) 32 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      zs. zs. zs. if_false. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
      zs. zs. zs. if_false. zs. zs. zs. clear XOS XSEP. zs.
      apply evt_done. do 5 eexists. eapply ILOOP_intro; unfold lt_s1, ddrop; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      unfold iset_mode; ired. unfold iset_back; ired. unfold iset_length; ired. unfold iset_back; ired. unfold irset_bits; ired. unfold irset_hold; ired.
      frame_recast328 FRM. ma_close_imem RT AF m c.
      all: first [apply le4_swrap32_r | unfold bk; apply le4_back_add].
    + replace (Z.land (code_op here) 32 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
      zs. zs. br_cases K64.
      *
        replace (Z.land (code_op here) 64 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
        zs. zs. zs. zs. zs. if_true. zs. zs.
        pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
        zs. zs. zs. if_false. zs. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs. zs. zs.
        apply evt_done. do 5 eexists. eapply ILOOP_intro; unfold lt_s1, ddrop; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        unfold iset_mode; ired. unfold iset_back; ired. unfold iset_length; ired. unfold iset_back; ired. unfold irset_bits; ired. unfold irset_hold; ired.
        frame_recast328 FRM. ma_close_imem RT AF m c.
        all: first [apply le4_swrap32_r | unfold bk; apply le4_back_add].
      * replace (Z.land (code_op here) 64 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].

        zs. zs. zs. zs. zs. if_true. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
        zs. zs. zs. if_true. zs. zs. zs. zs. clear XOS XSEP. zs. zs.
        zs. br_cases K15.
        -- replace (Z.land (code_op here) 15 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
           apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]|].
           2:{ unfold LXO, hhome, ddrop. hred. ired. repeat split; try reflexivity; ireg. }
           unfold lt_lx, lt_s1, ddrop. unfold iset_mode; ired. unfold iset_extra; ired. unfold iset_length; ired. unfold iset_back; ired. unfold irset_bits; ired. unfold irset_hold; ired.
           frame_recast328 FRM. ma_close_imem RT AF m c.
           all: first [apply le4_swrap32_r | unfold bk; apply le4_back_add].
        -- replace (Z.land (code_op here) 15 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
           zs.
           apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]|].
           2:{ unfold LXE, hhome, lt_lx, lt_s1, ddrop. hred. ired. repeat split; try reflexivity; ireg. }
           unfold lt_lx, lt_s1, ddrop. unfold iset_mode; ired. unfold iset_extra; ired. unfold iset_length; ired. unfold iset_back; ired. unfold irset_bits; ired. unfold irset_hold; ired.
           frame_recast328 FRM. ma_close_imem RT AF m c.
           all: first [apply le4_swrap32_r | unfold bk; apply le4_back_add].
Qed.

End A_LEN2.
