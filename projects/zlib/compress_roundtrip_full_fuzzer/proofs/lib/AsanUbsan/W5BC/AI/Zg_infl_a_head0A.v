(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(*                    (gzip-header row 12, route (S) of           s1): NEW at B. inflate's HEAD arm at the header
   window 0 on RT-both (O_HEAD: PATG0, wbits 0), every wrap 5..7, with arm_stmt0A's J-level post. The plan is the A
   clone W5AC/AI/Zg_infl_a_head0A (live, 4a0c92b3); the B shapes are B's own green head1A / headA / headzA texts:
   - headG_loop0 / headG_nb16_0: B head1A's headG_loop / headG_nb16 with PATG0's buffer facts and window None in
     place of PATG (the dry leave states iwin at the leave's state, as gw0 does);
   - headA_gz0: my HEAD-gz (Zg_infl_a_headgzA) with `if (state->wbits == 0) state->wbits = 15` taken (        bnez
     falls through;              ), post PATGz at window bits 15 (ix_wb X = 15 by PATG0's HDR0);
   - headA_core0: B headA.headA_core with headA_gz0 / headA_zpath0 (my row 13);
   - arm_HEAD_ok0A: headG_nb16_0, then headA_core0 at the pulled registers (PATG0_regsA:        's row 14).
   Built in a REPL over                    (            's bxb1 + bx/views/w1 after its build d6). *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_infl_pure3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_TYPE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_HDR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_HEAD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_lvkitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.BI.Z_infl_a_headA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_typeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_type2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_head1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_headzA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_headA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_hbufA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.BOBB.Zg_crc32_ifaceB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.GzCrcA.CrcB_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.B.R_cache_defs_x.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zn_head0_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_headgzA.   (*
  hgz_W, hgz_W_client *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_head0zA.   (*
  headA_zpath0, PATG_shared, gw0 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_badA.
  
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.

Section A_HEAD0L.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma headG_loop0 : forall f X s c r0 r Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_HEAD_L q ms -> HDL X (is_wrap s) r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) -> Z.of_nat (length (ix_rest0 X)) < 2^31 -> is_window_blk s = None ->
  ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGq RT X Σ s c r0 (NEEDBITS_k f 16 (mkW s c r)) PC_HEAD_J (HDQ X (is_wrap s))) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HPL0 HAV0 HB0 Pin Pin1 Pout Pout1 Pwbk HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  assert (Pwin : is_window_blk s <> None -> ix_hasw X = true) by (intros NE; exfalso; exact (NE Pwbk)).
  idtac.
  assert (HWBl : is_window_blk s <> None -> is_wbits s = ix_wb X) by (intros NE; exfalso; exact (NE Pwbk)).   (* [P4R] itr_groupsA's iwin transport needs the window-guarded wbits link *)
  destruct HL as (m & -> & HMEM & HA). unfold HDL in HQ. hred_in HQ.
  destruct HQ as (E1 & E13 & E29 & E6 & E17 & E11 & E15 & E16 & E12 & E20 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  (* [P4R] wrap stays symbolic (PATG's Pw is WRAPR now; was rewrite Pw in GA) *)
  zhide. unfold PC_HEAD_L.
  zstep. br_cases K2.
  2:{
    assert (H0 : ir_have r = 0) by lia.
    rewrite (Zg_infl_defs.NB_dry f 16 s c r) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. if_true.
    rewrite ?(stub_zx32 (ir_have r0)) in FRM by lia. rewrite ?(stub_shl3 (ir_have r0)) in FRM. rewrite ?(stub_shl3 (ir_have r0)).
    rewrite ?(R_cache_defs_x.shl32_shr32 (ir_have r0)) in FRM by lia. rewrite
      ?(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_c_tabA.shl32_shr32 (ir_have
      r0)) in FRM by lia.
    unfold hide in Pwin. unfold hide in RH.
    apply evt_done. right. exists r. split; [reflexivity|].
    rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
    replace (il_NI (ix_L X) + ir_next r0 + ir_have r0) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
    eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
    lazymatch goal with |- IMEML ?X0 {| w_s := ?s' |} ?m1 => assert (GWn : iwin bsegs m1 (ix_L X0) s') by (unfold iwin; rewrite Pwbk; exact I) end; lv_close_imeml RT AF m c.   (* [P4R] hybrid frame (       's lvkitA closer) *)
    all: ireg. }

  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
  pose proof (pulled_trans r0 r (pullr c r) HB0 HPL0 HPL1) as HPL01.
  apply (id : _ -> hide _) in RH.
  zstep. zstep. zstep. zstep. zstep. br_true.
  destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zstep. zstep. zstep. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (PULL : forall y5 y16 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_HEAD_P) fc rv mm ro)) end).
  { intros y5 y16. unfold PC_HEAD_P. pose proof IN as INu. unfold iin in INu.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) INu (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD. clear INu.
    zs. zs. clear RD. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. zs. zs. zs. rewrite ?swrap32_small by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia. unfold hide in RH.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
                 | unfold HDL; hred; rewrite E1, E2, E5, E6; repeat split; ireg
                 | exact XO | exact HS | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact Pin | exact Pin1 | exact Pout | exact Pout1 | exact Pwbk
                 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 16 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|].
      split; [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]|].
      unfold hide in RH. unfold HDQ. hred. rewrite E1, E2, E5, E6. repeat split; ireg. }
  zstep. destruct SHOK as [G0 | (Gb1 & Gb2)].
  - rewrite G0. if_false. apply PULL.
  - ifT. zstep. zstep.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply PULL.
Qed.
Lemma headG_nb16_0 : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_HEAD x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG0 X (mkW s c r) -> 5 <= is_wrap s <= 7 ->   (* [P4R] r9b's WR *)
  evt bsegs (NBGq RT X Σ s c r (NEEDBITS 16 (mkW s c r)) PC_HEAD_J (HDQ X (is_wrap s))) ms.
Proof using RT AF.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS HP WR.
  unfold arm_entry in HL. destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as ((Pw & Phd & Pfl & HPUT0 & Pout0 & Pwbk & Phasw & Pws & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & _) & _). cbn [w_s w_c w_r Z_infl_defs.ix_input Z_infl_defs.ix_hasw Z_infl_defs.ix_rest0 ixP] in *.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  apply (id : _ -> hide _) in RH.
  (* [P4R] wrap stays symbolic (PATG's Pw is WRAPR now; was rewrite Pw in GA) *)
  zhide. unfold PC_HEAD.

  zstep. zstep. zstep. zstep. zstep. if_true. zs. zs. cbn [w_s]. rewrite ?sx32_wz by lia.
  br_true.   (* [P4R]               = wrap;                : wrap 5..7 <> 0 *)
  zstep. zstep. br_cases K.
  2:{
    rewrite (Zg_infl_defs.NB_top), (Zg_infl_defs.NB_done 8 16 s c r) by lia.
    zstep. zstep. zstep. zstep.
    apply evt_done. left. eexists r, _. split; [reflexivity|].
    split; [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]|].
    unfold HDQ. hred. repeat split; reflexivity. }

  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite Zg_infl_defs.NB_top. unfold hide in RH.
  eapply (headG_loop0 8%nat X s c r r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
    | unfold HDL; hred; repeat split; reflexivity
    | exact XO | exact HS | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact Pin | exact Pin1 | exact Pout | exact Pout1 | exact Pwbk | lia
    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.
End A_HEAD0L.
(** lia splits each disjunction of the context, also when it cannot succeed: hide them ([hide_ors]) and show them again,
    all, those about the fake frame, or those about its shadow. *)
Local Ltac hide_ors := repeat match goal with H : _ \/ _ |- _ => apply (id : _ -> hide _) in H end.
Local Ltac show_ors := repeat match goal with H : hide _ |- _ => unfold hide in H end.
Local Ltac show_fr := repeat match goal with H : hide (ix_Fr _ + 64 <= _ \/ _ <= ix_Fr _) |- _ => unfold hide in H end.
Local Ltac show_sh :=
  repeat match goal with H : hide (_ <= shad (ix_Fr _) \/ shad (ix_Fr _) + 8 <= _) |- _ => unfold hide in H end.

Section A_HEAD0G.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma headA_gz0 : forall X s c r r0 Σ q ms, ILOOPh RT X (mkW s c r0) Σ PC_HEAD_G q ms -> HDQ X (is_wrap s) r q -> ir_in r = ir_in r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_put r = ir_put r0 -> ir_left r = ir_left r0 -> ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> (is_wrap s = 6 \/ is_wrap s = 7) -> ir_hold r = 35615 -> ix_wb X = 15 -> 16 <= ir_bits r -> evt bsegs (fun ms' => IPOST RT X Σ (ARun tt (mkW (iset_mode (hd_gz_s (iset_wbits s 15) (ir_hold r)) FLAGS) c (r00 r))) ms' /\ PATGz X (mkW (iset_mode (hd_gz_s (iset_wbits s 15) (ir_hold r)) FLAGS) c (r00 r))) ms.
Proof using RT AF.
  intros X s c r r0 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ EI EO ER EP EL XO HS HREGS HP HM HWB0 HW67 HH HX15 HB16.
  destruct HL as (m & -> & HMEM & HA). unfold HDQ in HQ. hred_in HQ.
  destruct HQ as (E26 & E20 & E12 & E23 & E13 & E1 & E29). subst x26 x20 x12 x23 x13 x1 x29. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite <- EI, <- EO, <- ER, <- EP, <- EL in FRM. unfold iout in OUT. rewrite <- EP in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct HP as (HP0 & PBK). pose proof HP0 as (Pw & Phd & Pfl & HPUT0 & Pout0 & Pwbk & Phasw & Pws & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush Z_infl_defs.ix_wb] in *.
  pose proof (xo_wb _ XO) as XWB.
  assert (ECK : icrc32_upd icrc32_init [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] = 4142483145) by (rewrite HH; vm_compute; reflexivity).
  assert (EOL : ir_out r = ir_left r) by lia.
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. apply (id : _ -> hide _) in RH. clear Rin Pfl P9.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hgz_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (hgz_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hgz_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hgz_W_client RT X Σ XO HS)]. }
  unfold hgz_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite Phd in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof FAK as (FK1 & (hb & HBF) & FK3).
  hb_prep RT AF X Σ m XO HS HA.
  assert (LOWSH : shad (ix_Fr X) + 8 <= ix_lo X).   (* the fake frame's shadow is below the stack *)
  { pose proof (af_sp0_win RT AF Σ m HA) as SPW. rewrite SP0 in SPW. unfold STACK_WIN in *. lia. }
  zhide. unfold PC_HEAD_G. hide_ors. apply (id : _ -> hide _) in XNi.

  (*        : &wbits (slot 48), its shadow; lw wbits; bnez taken (wbits = ix_wb X <> 0: kept) *)
  zs. zs. zs. zs. zs. if_true.
  zs. rewrite ?HWB0. rewrite ?sx32_wz by lia. zs. first [br_false | if_false]. zs. zs. if_true. zs. pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  (*        : a0 = a1 = a2 = 0; jal crc32 (crc32(0, Z_NULL, 0) = 0) *)
  zs. zs. zs. zs.
  eapply evt_cut.
  { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      apply (CrcB_wrap.crc32_null_specA RT AF Σ (ix_lo X));
      [ assumption
      | exact (AM mc MU WM)
      | rewrite SP0; lia
      | rewrite EUB; first [exact STK| eapply stk_wmono'; [exact STK| exact WM]]
      | rewrite EUB; unfold CrcB_kit.ZB_CRC32Z_STACK; lia
      | rewrite EUB; unfold USTACK_TOP; lia
      | reflexivity ] end. }
  cbv beta. intros msz1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mz1 & -> & MUa & WMa & MIz1 & STKz1).
  rewrite EUB in MUa, STKz1.
  rewrite (ret_pc_even (symaddr (Symbols.AsanUbsan.s_inflate + 0x21fc)%Z)) by lia.
  lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast bsegs mc mz1 MUa WMa end. clear MUa WMa.

  (*        : &check (slot 352), its shadow (s3), sd a0 (check := 0) *)
  zs. zs. zs. zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  (*        : hbuf[0] := 31 through slot 160 (Fr + 32); bne a3, -1 (the pointer is not -1); hbuf[1] := 139; a2 := 2;
     jal crc32 *)
  zs. zs. zs. show_fr.
  zs. try (change (le1 (wz 31)) with (le1 (zxb (Z_to_bv 8 31))); mem_after_store).
  zs. first [if_true | br_true].
  zs. zs.
  zs. try (change (le1 (wz 139)) with (le1 (zxb (Z_to_bv 8 139))); mem_after_store).
  hide_ors. zs. zs.
  eapply evt_cut.
  { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      lazymatch goal with H : rw_cells bsegs mc (ix_Fr X + 32) (C1 ?b0 :: C1 ?b1 :: ?rest) |- _ =>
        pose proof (hb_bytes2 mc (ix_Fr X + 32) b0 b1 rest H) as BY2;
        pose proof (hb_merge mc (ix_Fr X + 32) _ H) as HBm; cbn [cells_size cells_bytes cbytes csize app Nat.add] in HBm;
        assert (FAKc : ifake X mc) by (eapply ifake_munch_hb;
          [exact FAK| exact MU| exact WM| show_fr; show_sh; maW_cases; split; lia| eexists; exact HBm]);
        eapply (hb_crcA RT AF Σ X mc 0 [b0; b1]);
        [ exact XO | exact HS | exact (AM mc MU WM) | assumption
        | first [assumption| exact STKz1]
        | exact (proj2 (proj2 FAKc))
        | exact BY2 | cbn; lia | lia ] end end. }
  cbv beta. intros msz2 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & mz2 & -> & MUb & WMb & MIz2 & STKz2).
  rewrite ?EUB in MUb, STKz2. rewrite (ret_pc_even (symaddr (Symbols.AsanUbsan.s_inflate + 0x2244)%Z)) by lia.
  lazymatch type of MUb with munch _ ?mc _ => transport_after_call_fast bsegs mc mz2 MUb WMb end. clear MUb WMb.
  lazymatch goal with |- context [crc32_upd 0 ?l] => replace (crc32_upd 0 l) with 4142483145 by (vm_compute; reflexivity) end.

  (*        : the check's shadow again, sd a0 (check := crc32 of 1f 8b); the mode cell's shadow (slot 504);
     INITBITS; mode := FLAGS; next / have / Fr back; j the dispatch *)
  zs. zs. if_true.
  zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. zs. zs. zs. if_true.
  zs. zs. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. zs. zs. zs.
  lazymatch goal with H : rw_cells bsegs _ (ix_Fr X + 32) (C1 _ :: C1 _ :: _) |- _ => hb_merge_in H end.
  rename m1 into mi1. rename m2 into m1. apply evt_done. split.
  + cbn [IPOST]. do 5 eexists. unfold hd_gz_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    rewrite ?ECK.
    (* lia case-splits every disjunction in context: hide the ones the group transports do not read (HW67, the
       fake frame's shadow facts of hb_prep, its 2^31 split, the lay seps' shadow halves), move every group to the
       current memory, then the window, the fake frame and the IMEM parts by lia over their own facts *)
    show_ors. apply (id : _ -> hide _) in HW67. apply (id : _ -> hide _) in XNi.
    repeat match goal with Hs : _ <= shad (ix_Fr X) \/ _ |- _ => apply (id : _ -> hide _) in Hs end.
    apply (id : _ -> hide _) in FSL. apply (id : _ -> hide _) in FRL. apply (id : _ -> hide _) in INq. apply (id : _ -> hide _) in Pi.
    apply (id : _ -> hide _) in H0. apply (id : _ -> hide _) in H2.
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO].
    pose proof (xo_laysep _ XO) as XSEP.
    pose proof XFr as (XF1 & XF2 & XF3 & XF4 & XF5 & XF6 & XF7). apply (id : _ -> hide _) in XF4. apply (id : _ -> hide _) in XFr.
    destruct XSEP as (XSEP1 & XSEP2 & XSEP3). apply (id : _ -> hide _) in XSEP2. apply (id : _ -> hide _) in XSEP3.
    unfold hide in XNi, Pi, H0, H2.
    itr_groupsA MU WM. gw0 Pwbk.
    assert (FAK2 : ifake X m1).
    { eapply ifake_munch_hb; [exact FAK| exact MU| exact WM| | eexists; eassumption].
      unfold hide in FSS, FSA, H, XF4.
      maW_cases.
      - clear - XF4 SRF; split; lia.
      - clear - XF3 LOWSH; split; lia.
      - clear - XF6 FSS; split; lia.
      - clear - XF3 LOWSH XSt; split; lia.
      - clear - XF5 FSA; split; lia.
      - clear - Qo Qo0 H H0; split; lia. }
    apply IMEM_intro; ired.
    - do 7 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM.
    - eapply isaved_munch; [eassumption| exact MU| exact WM
        | maW_cases; clear - XSt XLay XAs XNo XF3; lia
        | clear - XSt; lia].
    - exact FAK2.
    - assumption.
    - first [ lazymatch goal with ZS : rw_cells bsegs m1 (il_S (ix_L X)) _ |- _ =>
                do 5 eexists; unfold izs_call_cells, izs_priv_cells;
                cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; close_cells ZS end
            | lazymatch goal with ZS : izs _ bsegs m1 (ix_L X) _ |- _ =>
                revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ].
    - constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                          try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                          lazymatch goal with GA : rw_cells bsegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end; try apply Z_infl_c_pure.le4_swrap32
                        | first [ assumption | lazymatch goal with GT : rw_cells bsegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                        | assumption| assumption| assumption
                        | first [ assumption | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                        | assumption
                        | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ] ].
    - assumption.
    - assumption.
    - unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ].
    - assumption.
    - (* CP: the footprint is [hbuf; (lo, spb); S; frame; state; out] *)
      apply (CP_agree_fr RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU).
      maW_cases3 x R.
      * right; right; clear - R; lia.
      * left; clear - XSt R; lia.
      * right; left; unfold ix_W; cbn [outside]; intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia].
      * left; clear - XSt R; lia.
      * right; left; unfold ix_W; cbn [outside]; intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia].
      * right; left; unfold ix_W; cbn [outside]; intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia].
    - assumption.
  + unfold hide in HW67, POB, POW.
    unfold PATGz. split.
    { cbn [wof]. unfold Zg_infl_defs.PATGz, Z_infl_defs.OBYT, hd_gz_s, r00. ired. rewrite ECK.
      split; [exact HW67|]. split; [first [lia| rewrite ixP_wb; lia| cbn; lia]|]. split; [exact Phd|].
      split; [left; unfold FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [lia|].
      split; [exact HPUT0|]. split; [exact EOL|].
      split; [intros NE; exfalso; exact (NE Pwbk)|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
      split; [exact Pisr|]. split; [| intros _; left; reflexivity].
      split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [reflexivity| exact PHW]. }
    cbn [w_s]. unfold hd_gz_s. revert PBK. bk_keep.
Qed.
End A_HEAD0G.
Section A_HEAD0C.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** HEAD past its NEEDBITS at the header window 0, every wrap 5..7 (       ..       , as B headA.headA_core): with
    wrap & 2 and the gzip magic, headA_gz0 (PATGz at 15), else headA_zpath0. The header link is PATG0's HDR0 at these
    registers (W5N Zn_head0_pure.hd_len0) *)
Lemma headA_core0 : forall X s c r r0 Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_HEAD_J q ms -> HDQ X (is_wrap s) r q ->
  ir_in r = ir_in r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_put r = ir_put r0 -> ir_left r = ir_left r0 ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> 16 <= ir_bits r ->
  (if negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r =? 35615) then 15
   else if BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <=? 15 then BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 else 15) = ix_wb X ->
  evt bsegs (fun ms' => IPOST RT X Σ (hd_res0 s c r) ms' /\ LINV X (wof (hd_res0 s c r))) ms.
Proof using RT AF.
  intros X s c r r0 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ EI EO ER EP EL XO HS HREGS HP HM HWB0 HB16 HDRe.
  pose proof HP as ((Pw & _ & _ & HPUT0 & _ & Pwbk & _) & _). cbn [w_s w_r] in Pw, Pwbk, HPUT0.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  destruct HL as (m & -> & HMEM & HA). unfold HDQ in HQ. hred_in HQ.
  destruct HQ as (E26 & E20 & E12 & E23 & E13 & E1 & E29). subst x26 x20 x12 x23 x13 x1 x29. hred.
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  (*        ..        write only a1 and read a3 / s8: no memory, so the ILOOPh passes through at the next PC *)
  zhide. unfold hd_res0. unfold PC_HEAD_J.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 2) 0) as [W2|W2].
  - (* wrap 5: no gzip header;                       ;                    to         *)
    cbn [negb andb] in HDRe.
    assert (HLEN : BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X)
      by (intros Hle; rewrite (proj2 (Z.leb_le _ _) Hle) in HDRe; exact HDRe).
    cbn [negb andb].
    zs. rewrite ?WLm, ?W2. zs. first [if_true | br_true].
    eapply (headA_zpath0 RT AF X s c r r0 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold HDQ; hred; repeat split; reflexivity
      | exact EI | exact EO | exact ER | exact EP | exact EL
      | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HWB0 | exact HB16 | exact HLEN ].
  - (* wrap 6 / 7: beqz not taken;         lui / addiw a1 = 0x8b1f;                    *)
    assert (W2' : Z.land (is_wrap s) 2 = 2).
    { assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia. destruct Hw as [E|[E|E]]; rewrite E in W2 |- *; [exfalso; apply W2; reflexivity| reflexivity| reflexivity]. }
    assert (W67 : is_wrap s = 6 \/ is_wrap s = 7).
    { assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia. destruct Hw as [E|[E|E]]; [rewrite E in W2'; discriminate W2'| left; exact E| right; exact E]. }
    cbn [negb andb].
    zs. rewrite ?WLm, ?W2'. zs. first [if_false | br_false].
    zs. zs. zs. br_cases KM.
    + (* not the magic (bne taken): the zlib path at         *)
      assert (KM' : ir_hold r <> 35615) by lia.
      rewrite (proj2 (Z.eqb_neq _ _) KM') in HDRe. cbn [negb andb] in HDRe.
      assert (HLEN : BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X)
        by (intros Hle; rewrite (proj2 (Z.leb_le _ _) Hle) in HDRe; exact HDRe).
      replace (ir_hold r =? 35615) with false by (symmetry; apply Z.eqb_neq; lia).
      eapply (headA_zpath0 RT AF X s c r r0 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold HDQ; hred; repeat split; reflexivity
        | exact EI | exact EO | exact ER | exact EP | exact EL
        | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HWB0 | exact HB16 | exact HLEN ].
    + (* the gzip magic 1f 8b (bne falls through to        ) *)
      assert (HH : ir_hold r = 35615) by lia.
      rewrite (proj2 (Z.eqb_eq _ _) HH) in HDRe. cbn [negb andb] in HDRe.
      assert (HX15 : ix_wb X = 15) by (symmetry; exact HDRe).
      replace (ir_hold r =? 35615) with true by (symmetry; apply Z.eqb_eq; exact HH).
      eapply evt_mono.
      * eapply (headA_gz0 RT AF X s c r r0 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
          [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
          | unfold HDQ; hred; repeat split; reflexivity
          | exact EI | exact EO | exact ER | exact EP | exact EL
          | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HWB0 | exact W67 | exact HH | exact HX15 | exact HB16 ].
      * intros ms' (H1 & H2). split; [exact H1| right; right; exact H2].
Qed.
End A_HEAD0C.

Section A_HEAD0A.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** the HEAD arm at the header window 0 (O_HEAD: PATG0, wbits 0), every wrap 5..7, with arm_stmt0A's J-level post
    (IPOSTJ_of_IPOST) and LINV: headG_nb16_0, then headA_core0 at the pulled registers (plain twin W5N
    Zn_infl_a_head0.arm_HEAD0_ok) *)
Lemma arm_HEAD_ok0A : forall flush, arm_stmt0A RT flush HEAD PC_HEAD (arm_HEAD ivar_ref).
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW _ HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  destruct HP as (HP0 & PBK).
  pose proof HP0 as (Pw & Phd & Pfl & Pput & Pout0 & Pwbk & Phasw & Pws & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush Z_infl_defs.ix_wb] in *.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  destruct P9 as [(_ & HWB0 & HDR)|(EB & _)].
  2:{ exfalso. rewrite HM in EB. unfold HEAD, BAD in EB. lia. }
  rewrite (arm_HEAD_eq0 s c r HWB0).
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
  eapply evt_cut; [exact (headG_nb16_0 RT AF X s c r Σ x11 x12 ms HL XO HS HREGS (conj HP0 PBK) WR)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof]. right; left.
      destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & HB1 & HH1).
      destruct (Zg_infl_defs.pulled_eqs _ _ HPL) as (E1 & E2 & _ & E4 & _).
      unfold PATG0. split; [| exact PBK].
      eapply PATG0_regsA; [exact HP0| assumption..|]. intros _.
      unfold Zg_infl_defs.HDR0. rewrite Zg_infl_defs.NB_top, Zg_infl_defs.NB_dry by lia. exact I. }
  rewrite EN.
  destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & _).
  destruct (Zg_infl_defs.nbG_r1_facts c r r1 16 HREGS1 HPL HB16) as (EI & EO & ER & EP & EL & RB1 & RH164 & RHV1 & RN1).
  (* the header link at the pulled registers: hd_len0 reads the model's NEEDBITS, which is r1 *)
  unfold Zg_infl_defs.HDR0, hd_len0 in HDR. rewrite EN in HDR. cbv beta iota zeta in HDR.
  assert (HDR1 : Zg_infl_defs.HDR0 (ixP X) (mkW s c r1)).
  { assert (EN1 : NEEDBITS 16 (mkW s c r1) = ARun tt (mkW s c r1)) by (rewrite Zg_infl_defs.NB_top; apply Zg_infl_defs.NB_done; lia).
    unfold Zg_infl_defs.HDR0, hd_len0. rewrite EN1. exact HDR. }
  destruct (Zg_infl_defs.pulled_eqs _ _ HPL) as (E1 & E2 & _ & E4 & _).
  assert (HP1 : PATG0 X (mkW s c r1)) by (split; [eapply PATG0_regsA; [exact HP0| assumption..| intros _; exact HDR1]| exact PBK]).
  eapply evt_mono; [exact (headA_core0 RT AF X s c r1 r Σ q1 ms1 HJ HQ EI EO ER EP EL XO HS HREGS1 HP1 HM HWB0 HB16 HDR)|].
  intros ms' (H1 & H2). split; [exact (IPOSTJ_of_IPOST RT X Σ _ _ ms' H1)| exact H2].
Qed.
End A_HEAD0A.
