(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                             md5                                  *)
(*                    (gzip-header row 11, route (S)+(Z) of           s1): NEW at B. HEAD's gzip branch at RT-both
          , the proof of W5BC/AI/Zg_infl_a_headA.headA_gz_stmt (unit-d's B headA, the r0 form). The plan is the A clone
   W5AC/AI/Zg_infl_a_headgzA (live, ae8aacf1); the opening is B's own green headzA.headA_zpath; the hbuf kit is unit-d's
   B relocation W5BC/AI/Zg_infl_hbufA (p4/hdr/bd1, 15300b3b); crc32 is CrcB_wrap's at        . Built in a REPL over
                      (            's bxb1 + bx/views/w1 after its build d6). *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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

(** the gzip branch's footprint at B: the hbuf (Fr + 32, Fr + 36) (CRC2 of the magic is two byte stores there; its
    address is frame slot 160), the stack down to ix_lo (crc32 munches [lo, sp)), and the arm footprint ix_WfS *)
Definition hgz_W (X : ictx) : list ivl := (ix_Fr X + 32, ix_Fr X + 36) :: (ix_lo X, ix_spb X) :: ix_WfS X.

(** lia splits each disjunction of the context, also when it cannot succeed: hide them ([hide_ors]) and show them again,
    all, those about the fake frame, or those about its shadow. *)
Local Ltac hide_ors := repeat match goal with H : _ \/ _ |- _ => apply (id : _ -> hide _) in H end.
Local Ltac show_ors := repeat match goal with H : hide _ |- _ => unfold hide in H end.
Local Ltac show_fr := repeat match goal with H : hide (ix_Fr _ + 64 <= _ \/ _ <= ix_Fr _) |- _ => unfold hide in H end.
Local Ltac show_sh :=
  repeat match goal with H : hide (_ <= shad (ix_Fr _) \/ shad (ix_Fr _) + 8 <= _) |- _ => unfold hide in H end.

Section A_HEADGZ.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma hgz_W_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (hgz_W X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO HS. pose proof (xo_stack _ XO) as XSt. unfold hgz_W.
  apply (wclient_hb RT X Σ _ XO HS).
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| exact (wclient_WfS RT X Σ XO HS)].
Qed.

(** HEAD's gzip branch at B from         (wrap 6 / 7 and the magic 1f 8b; B headA's headA_gz_stmt, the r0 form):
    -        ..       : the shadow of &state->wbits (slot 48), lw wbits, bnez taken (wbits = ix_wb X <> 0: kept);
    -        ..       : a0 = a1 = a2 = 0, jal crc32         (CrcB_wrap.crc32_null_specA: check := 0), then the
      check cell's shadow (s3) and sd at        ;
    -        ..       : hbuf[0] := 31 (sb through slot 160 = Fr + 32), the UBSan pointer test bne a3, -1 (taken),
      hbuf[1] := 139, a2 := 2, jal crc32 (unit-d's B hb_crcA over the two bytes);
    -        ..       : the check shadow again, check := the crc, the mode shadow (slot 504), INITBITS (s8 = t0 = 0),
      mode := 16209 - 28 = FLAGS, next back to slot 536, have to a7, Fr to ra (slot 408), j the dispatch         *)
Lemma headA_gz : headA_gz_stmt RT.
Proof using RT AF.
  intros X s c r r0 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ EI EO ER EP EL XO HS HREGS HP HM HW67 HH HB16 HPUT0.
  destruct HL as (m & -> & HMEM & HA). unfold HDQ in HQ. hred_in HQ.
  destruct HQ as (E26 & E20 & E12 & E23 & E13 & E1 & E29). subst x26 x20 x12 x23 x13 x1 x29. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite <- EI, <- EO, <- ER, <- EP, <- EL in FRM. unfold iout in OUT. rewrite <- EP in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush Z_infl_defs.ix_wb] in *.
  pose proof (xo_wb _ XO) as XWB.
  assert (ECK : icrc32_upd icrc32_init [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] = 4142483145) by (rewrite HH; vm_compute; reflexivity).
  assert (EOL : ir_out r = ir_left r) by lia.
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. apply (id : _ -> hide _) in RH. clear Rin Pfl.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hgz_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (hgz_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hgz_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hgz_W_client X Σ XO HS)]. }
  unfold hgz_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite Phd, Pwb in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof FAK as (FK1 & (hb & HBF) & FK3).
  hb_prep RT AF X Σ m XO HS HA.
  assert (LOWSH : shad (ix_Fr X) + 8 <= ix_lo X).   (* the fake frame's shadow is below the stack *)
  { pose proof (af_sp0_win RT AF Σ m HA) as SPW. rewrite SP0 in SPW. unfold STACK_WIN in *. lia. }
  zhide. unfold PC_HEAD_G. hide_ors. apply (id : _ -> hide _) in XNi.

  (*        : &wbits (slot 48), its shadow; lw wbits; bnez taken (wbits = ix_wb X <> 0: kept) *)
  zs. zs. zs. zs. zs. if_true.
  zs. rewrite ?sx32_wz by lia. zs. br_true.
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
  apply evt_done. split.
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
    itr_groupsA MU WM.
    lazymatch type of MU with munch ?W m m1 =>
      apply (iwin_munch bsegs m m1 (ix_L X) s W) in GW; [| exact MU |];
      [| intros NEw; pose proof (Pwin NEw) as HASW; unfold iwsz; rewrite Pwb; cbn [disjoint_from];
         repeat (match goal with |- _ /\ _ => split end); try exact I; try zsepA; try isep;
         pose proof (XF7 HASW) as XFrW; assert (P2W : 0 <= 2 ^ ix_wb X) by (apply Z.pow_nonneg; lia);
         clear - XFrW P2W; lia ] end.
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
      split; [exact HW67|]. split; [exact Pwb|]. split; [exact Phd|].
      split; [left; unfold FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [lia|].
      split; [exact HPUT0|]. split; [exact EOL|].
      split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
      split; [exact Pisr|]. split; [| intros _; left; reflexivity].
      split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [reflexivity| exact PHW]. }
    cbn [w_s]. unfold hd_gz_s. revert PBK. bk_keep.
Qed.
End A_HEADGZ.

(** the HEAD arm at B with its gzip branch proved *)
Lemma arm_HEAD_okLA {ALLOC : allocator} : forall RT (AF : art_facts RT) flush, arm_stmtgLA RT flush HEAD PC_HEAD
  (arm_HEAD ivar_ref).
Proof. intros RT AF flush. exact (arm_HEAD_okL RT AF flush (headA_gz RT AF)). Qed.
