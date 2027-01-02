(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N6]                          NEW. inflate's HEAD arm at the header window 0 on the RT ASan image (O_HEAD: PATG0,
   wbits 0), at the r9b statement
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_defsLA.arm_stmt0A (post IPOSTJ).
     Plain twin:                      ; model
   W5N Zn_head0_pure (arm_HEAD_eq0, hd_res0, hd_len0).
   -        : NEEDBITS 16 (headG_nb16_0:        's
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_head1A.headG_nb16 with the
     input facts in place of PATG);
   -         (headA_core0,        's
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_headA.headA_core at PATG0):
     with wrap & 2 and the gzip magic,
     headA_gz0, else the zlib header
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_head0zA.headA_zpath0);
   -         (headA_gz0,        's
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_headgzA.headA_gz): `if
     (state->wbits == 0) state->wbits = 15` taken (the
     store at        ), then crc32(0, Z_NULL, 0), CRC2 of the magic into the fake frame's hbuf, crc32 over it, INITBITS,
     mode := FLAGS; post PATGz at 15 (= ix_wb X by PATG0's HDR0).
   The closes state iwin, iarrs and ilay_okA at the close's state (head0zA's gw0: no window at PATG0); hgz_close0 is
          's section-local hgz_close, copied. *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_infl_pure3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.P.Z_infl_a_head.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_typeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_type2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_head1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsLA.   (* [N6a]
  arm_stmtgLA, LINV, PATGz *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).   (* [N6a] *)
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_headzA.   (*
  [N6a] the zlib path *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_head1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_headA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hbufA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_headgzA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_badA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_head0zA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zn_head0_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
(** [N6]        's OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_headgzA.hgz_close
  (section-local there), copied: the IMEM close of the gzip branch *)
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
Ltac hgz_close0 RT AF X Σ m m1 MU WM XO HS HA FAK2 :=
  let gst := first [ assumption
                   | lazymatch goal with |- ?P _ _ _ _ => unfold P in *; ired; assumption end
                   | lazymatch goal with |- ?P _ => unfold P in *; ired; assumption end ] in
  apply IMEM_intro; ired;
  [ lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 4 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _,
                                       XFr3 : ix_Fr X + 64 <= ix_lo X |- _ => clear - XSt XLay XAs XNo XFr3; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | exact FAK2
  | eassumption
  | first [ lazymatch goal with ZS : rw_cells asegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; close_cells ZS end
          | lazymatch goal with ZS : izs _ asegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]
  | constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                        try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                        lazymatch goal with GA : rw_cells asegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end; try apply Z_infl_c_pure.le4_swrap32
                      | first [ assumption
                              | lazymatch goal with GT : isT asegs m1 _ _ |- _ =>
                                  let pd := fresh "padT" in let GTc := fresh "GTc" in destruct GT as (pd & GTc); exists pd; exact GTc end ]
                      | gst | gst | gst | gst | gst
                      | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end | gst ] ]
  | assumption
  | assumption
  | unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ]
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree_fr RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; left; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia]
            | right; right; clear - R; lia ] end
  | assumption ].
Section A_HEAD0.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** [N6] HEAD's gzip branch at the header window 0 from         (wrap 6 / 7 and the magic 1f 8b): the machine's
    `if (state->wbits == 0) state->wbits = 15` (       ..       ) is taken, then        's
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_headgzA.headA_gz walk: check :=
      crc32(0, Z_NULL, 0), CRC2 of the magic into the fake frame's hbuf and crc32 over it, INITBITS,
    mode := FLAGS. Post PATGz at window bits 15, the call's (ix_wb X = 15 by PATG0's HDR0). Plain twin: W5N
    Zn_infl_a_head0.head_gz0 *)
Lemma headA_gz0 : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_HEAD_G q ms -> HDQ X (is_wrap s) r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 ->
  (is_wrap s = 6 \/ is_wrap s = 7) -> ir_hold r = 35615 -> ix_wb X = 15 -> 16 <= ir_bits r ->
  evt asegs (fun ms' => IPOST RT X Σ (ARun tt (mkW (iset_mode (hd_gz_s (iset_wbits s 15) (ir_hold r)) FLAGS) c (r00 r))) ms'
                        /\ PATGz X (mkW (iset_mode (hd_gz_s (iset_wbits s 15) (ir_hold r)) FLAGS) c (r00 r))) ms.
Proof using RT AF.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM HWB0 HW67 HH HX15 HB16.
  destruct HL as (m & -> & HMEM & HA). unfold HDQ, hhome in HQ. hred_in HQ.
  destruct HQ as ((E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29) & E26 & E12). subst x1 x10 x30 x31 x28 x7 x19 x27 x20 x29 x26 x12. hred.
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Phd & Pfl & HPUT0 & Pout0 & Pwbk & Phasw & Pws & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush Z_infl_defs.ix_wb] in *.
  pose proof (xo_wb _ XO) as XWB.
  assert (ECK : icrc32_upd icrc32_init [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] = 4142483145) by (rewrite HH; vm_compute; reflexivity).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. apply (id : _ -> hide _) in RH. clear Rin Pfl P9.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hgz_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hgz_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hgz_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hgz_W_client RT X Σ XO HS)]. }
  unfold hgz_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite Phd, HWB0 in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof FAK as (FK1 & (hb & HBF) & FK3).
  hb_prep RT AF X Σ m XO HS HA.
  assert (LOWSH : shad (ix_Fr X) + 8 <= ix_lo X).   (* the fake frame's shadow is below the stack *)
  { pose proof (af_sp0_win RT AF Σ m HA) as SPW. rewrite SP0 in SPW. unfold STACK_WIN in *. lia. }
  zhide. unfold PC_HEAD_G.

  (*        : the wbits cell's shadow, lw wbits, bnez (wbits = 0: not taken);        : its shadow, wbits := 15 *)
  apply (id : _ -> hide _) in HW67. apply (id : _ -> hide _) in FSS.
  apply (id : _ -> hide _) in H. apply (id : _ -> hide _) in H1. apply (id : _ -> hide _) in INq.
  apply (id : _ -> hide _) in Pi. apply (id : _ -> hide _) in H0. apply (id : _ -> hide _) in H2.

  zs. zs. zs. zs. zs. if_true.
  zs. rewrite ?sx32_wz by lia. zs. br_false.
  zs. zs. if_true. zs.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zs. clear XOS XSEP.
  (*                  ; a0 = a1 = a2 = 0; jal crc32 (crc32(0, Z_NULL, 0) = 0) *)
  zs. zs. zs. zs. zs.
  eapply evt_cut.
  { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      apply (CrcA_wrap.crc32_null_specA RT AF Σ (ix_lo X));
      [ assumption
      | exact (AM mc MU WM)
      | rewrite SP0; lia
      | rewrite EUB; first [exact STK| eapply stk_wmono'; [exact STK| exact WM]]
      | rewrite EUB; unfold CrcA_kit.ZA_CRC32_STACK; lia
      | rewrite EUB; unfold USTACK_TOP; lia
      | reflexivity ] end. }
  cbv beta. intros msz1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mz1 & -> & MUa & WMa & MIz1 & STKz1).
  rewrite EUB in MUa, STKz1.
  rewrite (ret_pc_even (symaddr (Symbols.Asan.s_inflate + 0x1328)%Z)) by lia.
  lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc mz1 MUa WMa end. clear MUa WMa.

  (*        : &check, its shadow, sd a0 (check := 0) *)
  zs. zs. zs. zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zs. clear XOS XSEP.
  unfold hide in INq, Pi, H0, H2. apply (id : _ -> hide _) in FSA.
  (*        : hbuf[0] := 31, hbuf[1] := 139 (sb into the fake frame's hbuf cell), a2 := 2, jal crc32 *)
  zs. zs. zs.
  zs. try (change (le1 (wz 31)) with (le1 (zxb (Z_to_bv 8 31))); mem_after_store).
  zs. try (change (le1 (wz 139)) with (le1 (zxb (Z_to_bv 8 139))); mem_after_store).
  zs. zs.
  unfold hide in FSS, FSA, H, H1. apply (id : _ -> hide _) in INq. apply (id : _ -> hide _) in Pi.
  eapply evt_cut.
  { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      lazymatch goal with H : rw_cells asegs mc (ix_Fr X + 32) (C1 ?b0 :: C1 ?b1 :: ?rest) |- _ =>
        pose proof (hb_bytes2 mc (ix_Fr X + 32) b0 b1 rest H) as BY2;
        pose proof (hb_merge mc (ix_Fr X + 32) _ H) as HBm; cbn [cells_size cells_bytes cbytes csize app Nat.add] in HBm;
        assert (FAKc : ifake X mc) by (eapply ifake_munch_hb; [exact FAK| exact MU| exact WM| maW_cases; lia| eexists; exact HBm]);
        eapply (hb_crcA RT AF Σ X mc 0 [b0; b1]);
        [ exact XO | exact HS | exact (AM mc MU WM) | assumption
        | first [assumption| exact STKz1]
        | exact (proj2 (proj2 FAKc))
        | exact BY2 | cbn; lia | lia ] end end. }
  cbv beta. intros msz2 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & mz2 & -> & MUb & WMb & MIz2 & STKz2).
  rewrite ?EUB in MUb, STKz2. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_inflate + 0x1360)%Z)) by lia.
  lazymatch type of MUb with munch _ ?mc _ => transport_after_call_fast asegs mc mz2 MUb WMb end. clear MUb WMb.
  apply (id : _ -> hide _) in FSS. apply (id : _ -> hide _) in H. apply (id : _ -> hide _) in H1.
  apply (id : _ -> hide _) in H0. apply (id : _ -> hide _) in H2.
  lazymatch goal with |- context [crc32_upd 0 ?l] => replace (crc32_upd 0 l) with 4142483145 by (vm_compute; reflexivity) end.

  (*        : the check's shadow again, sd a0 (check := crc32 of 1f 8b); the mode cell's shadow; the reloads; INITBITS;
     mode := FLAGS; j the dispatch *)
  zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zs. clear XOS XSEP.
  zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zs. clear XOS XSEP.
  unfold hide in HW67, FSS, H, H1, INq, Pi, H0, H2.
  zs.
  lazymatch goal with H : rw_cells asegs _ (ix_Fr X + 32) (C1 _ :: C1 _ :: _) |- _ => hb_merge_in H end.
  apply evt_done. split.
  + cbn [IPOST]. do 4 eexists. unfold hd_gz_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    rewrite ECK.
    (*        's cure (headgzA): hide the disjunctions the group transports do not read, move every group to the
       current memory, the fake frame by lia over its own facts, then the close; no window here (gw0) *)
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO].
    pose proof (xo_laysep _ XO) as XSEP.
    apply (id : _ -> hide _) in HW67.
    repeat match goal with Hs : _ <= shad (ix_Fr X) \/ _ |- _ => apply (id : _ -> hide _) in Hs end.
    destruct XFr as (XFr1 & XFr2 & XFr3 & XFr4 & XFr5 & XFr6 & XFr7). apply (id : _ -> hide _) in XFr4.
    destruct XSEP as (XSEP1 & XSEP2 & XSEP3). apply (id : _ -> hide _) in XSEP2. apply (id : _ -> hide _) in XSEP3.
    itr_groupsA MU WM.
    lazymatch goal with |- IMEM _ _ ?m1 =>
    lazymatch type of MU with munch ?W m m1 =>
      assert (FAK2 : ifake X m1);
      [ eapply ifake_munch_hb; [exact FAK| exact MU| exact WM| | eexists; eassumption];
        unfold hide in XFr4; repeat match goal with Hs : hide (_ <= shad (ix_Fr X) \/ _) |- _ => unfold hide in Hs end;
        lazymatch goal with Hq1 : qo + lno <= shad (ix_Fr X) \/ _, Hq2 : ix_Fr X + 64 <= qo \/ _ |- _ =>
          clear - XFr3 XFr4 XFr5 XFr6 XSt LOWSH SRF FSS FSA Hq1 Hq2 Qo Qo0 end;
        maW_cases; split; lia
      | gw0 Pwbk; hgz_close0 RT AF X Σ m m1 MU WM XO HS HA FAK2 ]
    end end.
  + cbn [wof]. unfold Zg_infl_defs.PATGz, Z_infl_defs.OBYT, hd_gz_s, r00. ired. rewrite ECK.
    unfold hide in POB, POW.
    split; [exact HW67|]. split; [first [lia| rewrite ixP_wb; lia| cbn; lia]|]. split; [exact Phd|].
    split; [left; unfold FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [lia|].
    split; [exact HPUT0|]. split; [lia|].
    split; [intros NE; exfalso; exact (NE Pwbk)|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [| intros _; left; reflexivity].
    split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [reflexivity| exact PHW].
Qed.
(** [N6]        's OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_head1A.headG_nb16
  with the input facts in place of PATG (plain twin W5N
    Zn_infl_a_head0.head_nb16_0) *)
Lemma headG_nb16_0 : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_HEAD x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> 5 <= is_wrap s <= 7 ->
  evt asegs (NBGq RT X Σ s c r (NEEDBITS 16 (mkW s c r)) PC_HEAD_J (HDQ X (is_wrap s))) ms.
Proof using RT AF.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS Pin Pin1 WR.
  unfold arm_entry in HL. destruct HL as (x5 & x6 & x13 & x14 & x15 & x16 & x17 & x22 & F & fc & m & -> & HMEM & HA). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  apply (id : _ -> hide _) in RH.
  assert (HMEM' : IMEM X (mkW s c r) m).
  { apply IMEM_intro; [exists j0, j112, j512, j520; unfold iframe_cells, islots; cbv zeta; exact FRM| exact SAV| exact FAK| exact STK| exact ZS
      | constructor; [unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact GW| exact ARR| exact LAY]
      | exact ZSH| exact IN| exact OUT| exact MI| exact CPA| exact WM0]. }
  unfold PC_HEAD, PC_HEAD_J.
  zstep. zstep. zstep. zstep. zstep. if_true. zs. zs. cbn [w_s]. rewrite ?sx32_wz by lia.
  br_true.
  zstep. zstep. br_cases K.
  -
    rewrite (Zg_infl_defs.NB_top), (Zg_infl_defs.NB_done 8 16 s c r) by lia.
    apply evt_done. left. eexists r, _. split; [reflexivity| split].
    + eapply ILOOPh_intro; try reflexivity; [exact HMEM'| exact HA].
    + unfold HDQ, hhome. hred. repeat split; reflexivity.
  - zstep. zstep. zstep.
    rewrite Zg_infl_defs.NB_top. unfold hide in RH.
    eapply (headG_loop RT AF 8%nat X s c r r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPh_intro; try reflexivity; [exact HMEM'| exact HA]
      | unfold hhome; hred; repeat split; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity
      | exact (pulled_refl r Rh (conj RB RH)) | lia | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
      (* [G1                   ] 5 single-goal args after hhome, not 6: head1A's headG_loop no longer takes 1.3.1's h22 (ra = head >> 3) *)
Qed.
End A_HEAD0.

Section A_HEAD0C.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** [N6] HEAD past its NEEDBITS at the header window 0, every wrap 5..7 (       ..       ), as        's
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_headA.headA_core: with wrap & 2
      and the gzip magic, headA_gz0 (PATGz at 15), else headA_zpath0. The header
    link is PATG0's HDR0 at these registers (W5N Zn_head0_pure.hd_len0) *)
Lemma headA_core0 : forall X s c r r0 Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_HEAD_J q ms -> HDQ X (is_wrap s) r q ->
  ir_in r = ir_in r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_put r = ir_put r0 ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG0 X (mkW s c r) -> is_mode s = HEAD -> is_wbits s = 0 -> 16 <= ir_bits r ->
  (if negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r =? 35615) then 15
   else if BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <=? 15 then BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 else 15) = ix_wb X ->
  evt asegs (fun ms' => IPOST RT X Σ (hd_res0 s c r) ms' /\ LINV X (wof (hd_res0 s c r))) ms.
Proof.
  intros X s c r r0 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ EI EO ER EP XO HS HREGS HP HM HWB0 HB16 HDRe.
  pose proof HP as (Pw & _ & _ & _ & _ & Pwbk & _). cbn [w_s] in Pw, Pwbk.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  destruct HL as (m & -> & HMEM & HA). unfold HDQ, hhome in HQ. hred_in HQ.
  destruct HQ as ((E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29) & E26 & E12). subst x1 x10 x30 x31 x28 x7 x19 x27 x20 x29 x26 x12. hred.
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite <- EI, <- EO, <- ER, <- EP in FRM. unfold iout in OUT. rewrite <- EP in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  clear RH Rin.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(pose proof HP as (_ & _ & _ & HPUT0 & _); cbn [w_r] in HPUT0; lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (head_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (head_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (head_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (head_W_client RT X Σ XO HS)]. }
  unfold head_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold hd_res0. unfold PC_HEAD_J.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 2) 0) as [W2|W2].
  - (* wrap 5: no gzip header *)
    cbn [negb andb] in HDRe.
    assert (HLEN : BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X)
      by (intros Hle; rewrite (proj2 (Z.leb_le _ _) Hle) in HDRe; exact HDRe).
    cbn [negb andb].
    zs. rewrite ?WLm, ?W2. zs. zs. first [if_true | br_true].
    eapply (headA_zpath0 RT AF X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]; gw0 Pwbk; ma_close_imem RT AF m c
      | unfold HDQ, hhome; hred; repeat split; reflexivity
      | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HWB0 | exact HB16 | exact HLEN ].
  - (* wrap 6 / 7 *)
    assert (W2' : Z.land (is_wrap s) 2 = 2).
    { assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia. destruct Hw as [E|[E|E]]; rewrite E in W2 |- *; [exfalso; apply W2; reflexivity| reflexivity| reflexivity]. }
    assert (W67 : is_wrap s = 6 \/ is_wrap s = 7).
    { assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia. destruct Hw as [E|[E|E]]; [rewrite E in W2'; discriminate W2'| left; exact E| right; exact E]. }
    cbn [negb andb].
    zs. rewrite ?WLm, ?W2'. zs. zs. first [if_false | br_false].
    zs. zs. zs. br_cases KM.
    + (* not the magic: the zlib path *)
      assert (KM' : ir_hold r <> 35615) by lia.
      rewrite (proj2 (Z.eqb_neq _ _) KM') in HDRe. cbn [negb andb] in HDRe.
      assert (HLEN : BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 <= 15 -> BITSv (Z.shiftr (ir_hold r) 4) 4 + 8 = ix_wb X)
        by (intros Hle; rewrite (proj2 (Z.leb_le _ _) Hle) in HDRe; exact HDRe).
      replace (ir_hold r =? 35615) with false by (symmetry; apply Z.eqb_neq; lia).
      clear KM KM'.
      eapply (headA_zpath0 RT AF X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]; gw0 Pwbk; ma_close_imem RT AF m c
        | unfold HDQ, hhome; hred; repeat split; reflexivity
        | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HWB0 | exact HB16 | exact HLEN ].
    + (* the gzip magic 1f 8b *)
      assert (HH : ir_hold r = 35615) by lia.
      rewrite (proj2 (Z.eqb_eq _ _) HH) in HDRe. cbn [negb andb] in HDRe.
      assert (HX15 : ix_wb X = 15) by (symmetry; exact HDRe).
      replace (ir_hold r =? 35615) with true by (symmetry; apply Z.eqb_eq; exact HH).
      eapply evt_mono.
      * eapply (headA_gz0 RT AF X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
          [ eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]; gw0 Pwbk; ma_close_imem RT AF m c
          | unfold HDQ, hhome; hred; repeat split; reflexivity
          | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HWB0 | exact W67 | exact HH | exact HX15 | exact HB16 ].
      * intros ms' (H1 & H2). split; [exact H1| right; right; exact H2].
Qed.
(** [N6] the HEAD arm at the header window 0 (O_HEAD: PATG0, wbits 0), every wrap 5..7, with arm_stmt0A's J-level post
    (IPOSTJ_of_IPOST) and LINV (plain twin W5N Zn_infl_a_head0.arm_HEAD0_ok) *)
Lemma arm_HEAD_ok0A : forall flush, arm_stmt0A RT flush HEAD PC_HEAD (arm_HEAD ivar_ref).
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW _ HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Phd & Pfl & Pput & Pout0 & Pwbk & Phasw & Pws & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush Z_infl_defs.ix_wb] in *.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  destruct P9 as [(_ & HWB0 & HDR)|(EB & _)].
  2:{ exfalso. rewrite HM in EB. unfold HEAD, BAD in EB. lia. }
  rewrite (arm_HEAD_eq0 s c r HWB0).
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
  eapply evt_cut; [exact (headG_nb16_0 RT AF X s c r Σ x11 x12 ms HL XO HS HREGS Pin Pin1 WR)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof]. right; left.
      destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & HB1 & HH1).
      destruct (Zg_infl_defs.pulled_eqs _ _ HPL) as (E22 & E2 & _ & E4 & _).
      eapply PATG0_regsA; [exact HP| assumption..|]. intros _.
      unfold Zg_infl_defs.HDR0. rewrite Zg_infl_defs.NB_top, Zg_infl_defs.NB_dry by lia. exact I. }
  rewrite EN.
  destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & _).
  destruct (Zg_infl_defs.nbG_r1_facts c r r1 16 HREGS1 HPL HB16) as (EI & EO & ER & EP & EL & RB1 & RH164 & RHV1 & RN1).
  (* the header link at the pulled registers: hd_len0 reads the model's NEEDBITS, which is r1 *)
  unfold Zg_infl_defs.HDR0, hd_len0 in HDR. rewrite EN in HDR. cbv beta iota zeta in HDR.
  assert (HDR1 : Zg_infl_defs.HDR0 (ixP X) (mkW s c r1)).
  { assert (EN1 : NEEDBITS 16 (mkW s c r1) = ARun tt (mkW s c r1)) by (rewrite Zg_infl_defs.NB_top; apply Zg_infl_defs.NB_done; lia).
    unfold Zg_infl_defs.HDR0, hd_len0. rewrite EN1. exact HDR. }
  destruct (Zg_infl_defs.pulled_eqs _ _ HPL) as (E22 & E2 & _ & E4 & _).
  assert (HP1 : PATG0 X (mkW s c r1)) by (eapply PATG0_regsA; [exact HP| assumption..| intros _; exact HDR1]).
  eapply evt_mono; [exact (headA_core0 X s c r1 r Σ q1 ms1 HJ HQ EI EO ER EP XO HS HREGS1 HP1 HM HWB0 HB16 HDR)|].
  intros ms' (H1 & H2). split; [exact (IPOSTJ_of_IPOST RT X Σ _ _ ms' H1)| exact H2].
Qed.
End A_HEAD0C.
