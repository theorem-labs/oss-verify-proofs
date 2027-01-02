(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N6a]                          NEW. inflate's EXTRA arm on the RT ASan image (rt131), at PATGz: the A twin of
   plain W5N/P/Zn_infl_a_extra, stated as        's r9b
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_defsLA.arm_stmtzA (post IPOSTJ).
   -        : flags' shadow (s6 := its address), byte 1 of flags, FEXTRA (flags & 0x400); off: length := 0 (       :
     slot 504 = shad(length)), mode := NAME, into NAME at
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_nameA.nmA_core);
   - on: length's shadow (t0), lw length (sign-extended), copy = min(length, have) (       ..       ); copy 0: the
     length test (       ); else head's shadow, head NULL, then (       ) flags' shadow, FHCRC: wrap's shadow and
     byte, t0 / ra / left spilled at spb + 8 / 16 / 240, check's shadow, frame next, crc32(check, next, copy)
     (CrcA_wrap.crc32_specA), check := the crc, the registers back; then (       ) next += copy, have -= copy,
     length -= copy (subw / sw), the length test: not 0, the leave (       ); 0, length := 0, mode := NAME, NAME.
   The model: Zn_gzh_model.arm_EXTRA_* (ex_copy, ex_s1). EXLEN's fall-through enters at         through exA_core
   (ILOOPk; slot 504 fixed). *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_gzh_model.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hbufA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hdrJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hdrJ5A.   (* [G1]
  v504 fixed *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_hcrcA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_commentA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_nameA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zn_gzh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation wz := (Z_to_bv 64).
Local Notation pullr := RefInflateArmLib.pullr.
Import Z_infl_c_pure.
(** OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_kitA.ma_close_imemk with the
  frame's junk slots merged back first
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_hdrJA.frame_cbs): EXTRA's
    header crc spills t0 / ra / left at spb + 8 / 16 / 240 (       ..       ) before it falls into NAME *)
Ltac ma_close_imemkF RT AF m c :=
  lazymatch goal with |- IMEMK ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMK_intro
    ltac:(idtac; lazymatch goal with |- iframeK _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 4 eexists; split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM] end end end)
  end end.

Section A_EXTRA.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Lemma exA_core : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_EXTRA q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXTRA -> 0 <= is_length s < 2^32 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_EXTRA (mkW s c r)) ms' /\ LINV X (wof (arm_EXTRA (mkW s c r)))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP HM HLEN.
  pose proof HP as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (GZ : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|E]; rewrite E; reflexivity).
  assert (WR : 0 <= is_wrap s < 256) by (destruct Pw as [E|E]; rewrite E; lia).
  clear Pw P4 P5.
  pose proof XO as XO0. pose proof HREGS as HREGS0.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear PHW PFB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hc_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hc_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hc_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hc_W_client RT X Σ XO HS)]. }
  unfold hc_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  destruct XNi as [XNi0 XNi]. apply (id : _ -> hide _) in XNi0.
  unfold PC_EXTRA.
  zs. zs. zs. zs. if_true.
  rd_subA GA 28%nat 1%nat 1%nat. zs. clear RD.
  zs. rewrite (Zn_gzh_kit.byte1_eq (is_flags s) 2 4 1024) by (reflexivity || lia).
  zs.
  destruct (Z.eqb_spec (Z.land (is_flags s) 1024) 0) as [F0|F1].
  - (* FEXTRA off: length := 0, mode := NAME (       ), into NAME *)
    (* [G1] 1.4                          (FEXTRA off = taken; 1.3.1 had bnez and ld s6,456 / j) *)
    rewrite (arm_EXTRA_skip_run s c r F0). if_true.
    zs. zs. zs. zs. if_true.
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
    zs.
    zs. zs. if_true. zs. zs.
    zs. clear SEPNI SEPNO XOS XIS XSEP.
    eapply (nmA_core RT AF X (iset_mode (iset_length s 0) NAME) c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemk RT AF m c| exact (AM _ MU WM)].
    + unfold hhome; hred; repeat split; ireg.
    + hred; ireg.
    + exact XO0.
    + exact HS.
    + exact HREGS0.
    + unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold NAME, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
    + reflexivity.
  -
    if_false.   (* [G1] 1.4: beqz not taken; then shad(length) from slot 488 (       ) *)
    zs. zs. zs. zs. if_true.
    zs. zs. zs.
    assert (LTU : bv_ltu (sx32 (wz (is_length s))) (wz (ir_have r)) = (is_length s <? ir_have r)).
    { unfold bv_ltu, sx32. rewrite (unsigned_lit (is_length s)) by lia. rewrite !Z_to_bv_unsigned.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
      change (4294967296 / 2) with 2147483648.
      destruct (Z.ltb_spec (is_length s) (ir_have r)); [apply Z.ltb_lt | apply Z.ltb_ge]; Z.div_mod_to_equations; lia. }
    rewrite LTU. clear LTU.
    assert (CR : 0 <= ex_copy s r <= ir_have r) by (unfold ex_copy; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
    assert (CRL : ex_copy s r <= is_length s) by (unfold ex_copy; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
        assert (REST : forall y27 : word, y27 = wz (ex_copy s r) ->
          evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 y27 x24 x25 x26 x27 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s_inflate + 0x1fb0)%Z)) fc rv mm ro)) end).
    { intros y27 E23. subst y27.
      zs. br_cases KZ; rewrite ?unsigned_lit in KZ by lia.
      - rewrite (arm_EXTRA_zero_run s c r F1 KZ). clear F1.
        zs. br_cases KL.   (* [G1] 1.4                  (a2 = lw length since        ) *)
        + assert (SXZ : bv_unsigned (sx32 (wz (is_length s))) = 0 <-> is_length s = 0).
          { unfold sx32. rewrite (unsigned_lit (is_length s)) by lia. rewrite !Z_to_bv_unsigned.
            unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
            change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296 in *. split; intros E; Z.div_mod_to_equations; lia. }
          assert (L0 : is_length s = 0) by (apply SXZ; exact KL).
          replace (negb (is_length s =? 0)) with false by (rewrite L0; reflexivity). cbv iota. clear SXZ KL.
          zs. zs. zs. zs. if_true.
          pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
          unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS
            XO.
          zs.
          zs. zs. if_true. zs. zs.
          zs. clear SEPNI SEPNO XOS XIS XSEP.
          eapply (nmA_core RT AF X (iset_mode (iset_length s 0) NAME) c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
          * eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemk RT AF m c| exact (AM _ MU WM)].
          * unfold hhome; hred; repeat split; ireg.
          * hred; ireg.
          * exact XO0.
          * exact HS.
          * exact HREGS0.
          * unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold NAME, FLAGS, HCRC; cbn; lia
              | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
          * reflexivity.
        + assert (SXZ : bv_unsigned (sx32 (wz (is_length s))) = 0 <-> is_length s = 0).
          { unfold sx32. rewrite (unsigned_lit (is_length s)) by lia. rewrite !Z_to_bv_unsigned.
            unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
            change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296 in *. split; intros E; Z.div_mod_to_equations; lia. }
          assert (L0 : is_length s <> 0) by (intros E; apply KL; apply SXZ; exact E).
          replace (negb (is_length s =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact L0). cbv iota. clear SXZ KL L0.
          zs. zs. zs. zs. zs. if_true.
          apply evt_done. split; [| cbn [wof]; right; right; exact HP].
          cbn [IPOSTJ]. eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMK; [exact HMEM| reflexivity..]| exact HA].
      -
        rewrite (arm_EXTRA_copy_run s c r F1 KZ). unfold ex_s1.
        assert (KZp : 0 < ex_copy s r) by lia. clear F1 KZ.
        zs. zs. zs. zs. if_true. zs. zs. rewrite Phd. if_true.   (* [G1] 1.4                        first *)
        zs. zs. if_true.
        rd_subA GA 28%nat 1%nat 1%nat. zs. clear RD.
        zs. rewrite (Zn_gzh_kit.byte1_eq (is_flags s) 1 2 512) by (reflexivity || lia).
        zs.   (* [G1] 1.4                          right after the and *)
        unfold cm_s1, hcrc_on. rewrite W4. cbn [Z.eqb negb andb].
        destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb].
        + if_true.
          zs. zs. if_true.
          zs. zs. zs. zs. zs. zs.
          assert (EC32 : Z.land (ex_copy s r) 4294967295 = ex_copy s r) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
          assert (ESW : bv_swrap 32 (bv_unsigned (sx32 (wz (is_length s))) - ex_copy s r) = bv_swrap 32 (is_length s - ex_copy s r)).
          { unfold sx32. rewrite (unsigned_lit (is_length s)) by lia. rewrite !Z_to_bv_unsigned.
            unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
            change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations; lia. }
          assert (SWZ : bv_unsigned (wz (bv_swrap 32 (is_length s - ex_copy s r))) = 0 <-> is_length s - ex_copy s r = 0).
          { rewrite Z_to_bv_unsigned.
            unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
            change (4294967296 / 2) with 2147483648. split; intros E; Z.div_mod_to_equations; lia. }
          rewrite ESW, EC32. clear ESW EC32 SWZ.
          assert (SWZ2 : Z.land (bv_swrap 32 (is_length s - ex_copy s r)) 18446744073709551615 = 0 <-> is_length s - ex_copy s r = 0).
          { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
            unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
            change (4294967296 / 2) with 2147483648. split; intros E; Z.div_mod_to_equations; lia. }
          apply (id : _ -> hide _) in SWZ2.
          pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
          unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS
            XO.
          zs.
          zs. br_cases KL2.
          * assert (L0 : is_length s - ex_copy s r = 0) by (unfold hide in SWZ2; apply SWZ2; exact KL2).
            change (is_length (iset_length s (wrap32 (is_length s - ex_copy s r)))) with (wrap32 (is_length s - ex_copy s r)).
            rewrite (wrap32_id (is_length s - ex_copy s r)) by lia.
            replace (negb (is_length s - ex_copy s r =? 0)) with false by (rewrite L0; reflexivity). cbv iota. clear SWZ2 KL2.
            zs. zs. zs. zs. if_true.
            zs.
            zs. zs. if_true. zs. zs.
            zs. clear SEPNI SEPNO XOS XIS XSEP.
            eapply (nmA_core RT AF X (iset_mode (iset_length (iset_length s (is_length s - ex_copy s r)) 0) NAME) c (cm_r1 r (ex_copy s r)) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
            -- eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemk RT AF m c| exact (AM _ MU WM)].
            --
               assert (EH1 : ir_have (cm_r1 r (ex_copy s r)) = ir_have r - ex_copy s r) by (unfold cm_r1; ired; apply wrap32_id; lia).
               unfold hhome; hred; rewrite EH1; unfold cm_r1; ired; repeat split; ireg.
            -- hred; unfold cm_r1; ired; ireg.
            -- exact XO0.
            -- exact HS.
            -- clear - HREGS0 CR HAV. destruct HREGS0 as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
               unfold cm_r1, REGS. ired. rewrite wrap32_id by lia.
               split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
               split; [split; assumption|]. split; [exact Rin|]. split; [exact Rli| exact Rlo].
            -- unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold NAME, FLAGS, HCRC; cbn; lia
                 | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
            -- reflexivity.
          *
            assert (L0 : is_length s - ex_copy s r <> 0) by (unfold hide in SWZ2; intros E; apply KL2; apply SWZ2; exact E).
            assert (EH1 : ir_have (cm_r1 r (ex_copy s r)) = ir_have r - ex_copy s r) by (unfold cm_r1; ired; apply wrap32_id; lia).
            change (is_length (iset_length s (wrap32 (is_length s - ex_copy s r)))) with (wrap32 (is_length s - ex_copy s r)).
            rewrite (wrap32_id (is_length s - ex_copy s r)) by lia.
            replace (negb (is_length s - ex_copy s r =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact L0). cbv iota. clear SWZ2 KL2 L0.
            zs. zs. zs. zs. zs. if_true.
            clear SEPNI SEPNO XOS XIS XSEP.
            apply evt_done. split.
            -- cbn [IPOSTJ]. eapply ILEAVE_intro; ired; rewrite ?EH1; unfold cm_r1; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
               ma_close_imemlJ RT AF m c.
            -- cbn [wof]. unfold hide in Pisr. right; right. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity
                 | left; ired; rewrite HM; unfold EXTRA, FLAGS, HCRC; lia
                 | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
        + (* the header crc (wrap & 4 is on): crc32(check, next, copy) (       ..       ), then the counts *)
          if_false. clear H1.
          zs. zs. zs. zs. zs. if_true.
          rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD.
          zs. rewrite ?zx8_litA by lia. rewrite ?(Z.mod_small (is_wrap s) (2^8)) by lia. rewrite ?W4. zs.
          if_false.
          zs. zs.   (* [G1] 1.4                                     (1.3.1 spilled three) *)
          zs. zs. zs. zs. zs. if_true.
          zs. zs. zs. zs. zs. zs.
          pose proof Rnh as Rnh'. rewrite Pin in Rnh'.
          assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) (ex_copy s r)))) = ex_copy s r).
          { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
          destruct (xo_nich _ XO) as (pi & ki & INp & Hp1 & Hp2 & _).
          pose proof (xo_is _ XO) as XIS0. unfold
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XIS0.
          pose proof (proj1 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNI0.
          eapply evt_cut.
          { unfold hide in XNi0. lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
            lazymatch type of MU with munch ?W _ _ =>
              pose proof (proj2 (af_acc_live RT AF Σ mc pi ki (AM mc MU WM) ltac:(rewrite LV; exact INp))) as ACC;
              pose proof (acc_sub asegs mc pi ki (il_NI (ix_L X) + ir_next r) (ex_copy s r) ACC ltac:(lia) ltac:(lia)) as ACCi; clear ACC;
              pose proof IN as INc; unfold iin in INc;
              apply (u8ro_transport asegs W m mc) in INc; [| exact MU | rewrite av8_length, Z2Nat.id by lia; cbn [disjoint_from]; lia ];
              fold (iin mc X) in INc
            end end.
            pose proof (iin_slice_bytesA _ X (ir_next r) (ex_copy s r) INc ltac:(lia) ltac:(lia) ltac:(lia)) as BY.
            lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
              apply (CrcA_wrap.crc32_specA RT AF Σ (ix_lo X) (is_check s) (il_NI (ix_L X) + ir_next r) (map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) (ex_copy s r))));
              [ assumption
              | exact (af_client_consts RT AF Σ mc (AM mc MU WM))
              | exact (AM mc MU WM)
              | rewrite SP0; lia
              | rewrite EUB; first [exact STK| eapply stk_wmono'; [exact STK| exact WM]]
              | rewrite EUB; unfold CrcA_kit.ZA_CRC32_STACK; lia
              | rewrite EUB; unfold USTACK_TOP; lia
              | lia | lia | rewrite LSL; lia | rewrite LSL; lia | left; rewrite LSL; lia
              | exact BY | rewrite LSL; exact ACCi
              | reflexivity | reflexivity | rewrite LSL; reflexivity ] end. }
          cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & -> & MUa & WMa & MI1 & STK1).
          rewrite EUB in MUa, STK1.
          rewrite (ret_pc_even (symaddr (Symbols.Asan.s_inflate + 0x25f0)%Z)) by lia.
          lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc m3 MUa WMa end. clear MUa WMa.
          clear XIS0 SEPNI0 Hp1 Hp2.   (* the crc's facts; Hp1's disjunction doubles every later lia *)
          rewrite (map_unsigned_bytesA (arr_slice (ix_input X) (ir_next r) (ex_copy s r))).
          2:{ apply Forall_forall. intros b Hb. eapply
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact
            Hb]. intros i _. rewrite <- Pin. exact (Rin i). }
          rewrite <- Pin.
          assert (EC : forall k l, icrc32_upd k l = crc32_upd k l) by reflexivity. rewrite !EC.
          assert (CKR : 0 <= crc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) (ex_copy s r)) < 2^32).
          { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range.
            intros b Hb.
            eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In;
              [|exact Hb]. intros i _. exact (Rin i). }
          zs. zs. if_true.
          pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
          unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS
            XO.
          zs. clear SEPNI SEPNO XOS XIS XSEP.
          zs. zs. zs. zs. zs. zs. zs. zs. zs.   (* [G1] 1.4        ..       : nine reloads *)
          cbn [is_length iset_check].
          zs. zs. if_true.
          zs. zs. zs. zs. zs. zs.
          assert (EC32 : Z.land (ex_copy s r) 4294967295 = ex_copy s r) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
          assert (ESW : bv_swrap 32 (bv_unsigned (sx32 (wz (is_length s))) - ex_copy s r) = bv_swrap 32 (is_length s - ex_copy s r)).
          { unfold sx32. rewrite (unsigned_lit (is_length s)) by lia. rewrite !Z_to_bv_unsigned.
            unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
            change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations; lia. }
          assert (SWZ2 : Z.land (bv_swrap 32 (is_length s - ex_copy s r)) 18446744073709551615 = 0 <-> is_length s - ex_copy s r = 0).
          { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
            unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
            change (4294967296 / 2) with 2147483648. split; intros E; Z.div_mod_to_equations; lia. }
          apply (id : _ -> hide _) in SWZ2.
          assert (EH1 : ir_have (cm_r1 r (ex_copy s r)) = ir_have r - ex_copy s r) by (unfold cm_r1; ired; apply wrap32_id; lia).
          rewrite ESW, EC32. clear ESW EC32.
          pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
          unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS
            XO.
          zs.
          zs. br_cases KL2.
          * assert (L0 : is_length s - ex_copy s r = 0) by (unfold hide in SWZ2; apply SWZ2; exact KL2).
            rewrite (wrap32_id (is_length s - ex_copy s r)) by lia.
            replace (negb (is_length s - ex_copy s r =? 0)) with false by (rewrite L0; reflexivity). cbv iota. clear SWZ2 KL2.
            zs. zs. zs. zs. if_true.
            zs.
            zs. zs. if_true. zs. zs.
            zs. clear SEPNI SEPNO XOS XIS XSEP.
            eapply (nmA_core RT AF X _ c (cm_r1 r (ex_copy s r)) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
            -- eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemkF RT AF m c| exact (AM _ MU WM)].
            -- unfold hhome; hred; rewrite EH1; unfold cm_r1; ired; repeat split; ireg.
            -- hred; unfold cm_r1; ired; ireg.
            -- exact XO0.
            -- exact HS.
            -- clear - HREGS0 CR HAV. destruct HREGS0 as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
               unfold cm_r1, REGS. ired. rewrite wrap32_id by lia.
               split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
               split; [split; assumption|]. split; [exact Rin|]. split; [exact Rli| exact Rlo].
            -- unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold NAME, FLAGS, HCRC; cbn; lia
                 | right; right; exact GZ| exact CKR| reflexivity..| exact Pisr].
            -- reflexivity.
          * assert (L0 : is_length s - ex_copy s r <> 0) by (unfold hide in SWZ2; intros E; apply KL2; apply SWZ2; exact E).
            rewrite (wrap32_id (is_length s - ex_copy s r)) by lia.
            replace (negb (is_length s - ex_copy s r =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact L0). cbv iota. clear SWZ2 KL2 L0.
            zs. zs. zs. zs. zs. if_true.
            clear SEPNI SEPNO XOS XIS XSEP.
            apply evt_done. split.
            -- cbn [IPOSTJ]. eapply ILEAVE_intro; ired; rewrite ?EH1; unfold cm_r1; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
               ma_close_imemlJ RT AF m c.
            -- cbn [wof]. unfold hide in Pisr. right; right. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity
                 | left; ired; rewrite HM; unfold EXTRA, FLAGS, HCRC; lia
                 | right; right; exact GZ| exact CKR| reflexivity..| exact Pisr].
    }
    destruct (Z.ltb_spec (is_length s) (ir_have r)) as [KC|KC].
    + (* length < have (        taken): copy = length, in s11 since         *)
      change (if true then wz 659776 else wz 659772) with (wz 659776).   (* [G1] 1.4         /         (1.3.1         /        ) *)
      apply REST. unfold ex_copy. replace (ir_have r <? is_length s) with false by (symmetry; apply Z.ltb_ge; lia).
      unfold sx32. f_equal. rewrite (unsigned_lit (is_length s)) by lia.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
      change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations; lia.
    + (* length >= have: copy = have (                 ) *)
      change (if false then wz 659776 else wz 659772) with (wz 659772).
      zs. apply REST. unfold ex_copy. destruct (Z.ltb_spec (ir_have r) (is_length s)); f_equal; lia.
Qed.

Lemma arm_EXTRA_okzA : forall flush, arm_stmtzA RT flush EXTRA PC_EXTRA arm_EXTRA.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  unfold arm_entry in HL.
  destruct (ILOOPh_of_ILOOP RT X (mkW s c r) Σ PC_EXTRA _ _ _ _ ms HL) as (q & HQ & _ & _ & _ & E26 & HH).
  exact (exA_core X s c r Σ q ms (ILOOPk_of_ILOOPh RT _ _ _ _ _ _ HQ) HH E26 XO HS HREGS HP HM HLEN).
Qed.
End A_EXTRA.
