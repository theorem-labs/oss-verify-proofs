(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N6a]                     NEW. HEAD's gzip branch (headA_gz_stmt) over             's hbuf crc kit Zg_infl_hbufA (        ); the header of Zg_infl_a_headzA (l.8-86) *)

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
  [N6a] PC_HEAD_G *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_headA.   (*
  [N6a] headA_gz_stmt, HDQ *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hbufA.   (* [N6a]
  's hbuf crc kit ae772367 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.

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
Section A_HEADGZ.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** the gzip branch's footprint: the hbuf (Fr + 32, Fr + 36) (CRC2 of the magic is two byte stores there), the stack
    down to ix_lo (crc32 munches [lo, sp)), and the arm footprint ix_WfS *)
Definition hgz_W (X : ictx) : list ivl := (ix_Fr X + 32, ix_Fr X + 36) :: (ix_lo X, ix_spb X) :: ix_WfS X.
Lemma hgz_W_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (hgz_W X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO HS. pose proof (xo_stack _ XO) as XSt. unfold hgz_W.
  apply (wclient_hb RT X Σ _ XO HS).
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| exact (wclient_WfS RT X Σ XO HS)].
Qed.

(** [N6a] the IMEM close of the gzip branch:
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_hbufA.hb_close_imem's subgoal list
  with its two big-context lia
    steps taken out (the caller has already moved every group to m1 and proved the fake frame as FAK2), and the saved
    registers' lia read off the fake frame's one stack fact XFr3 (the caller splits XFr). In the REPL (        h22,
              ) the kit's close ran 734 s to a Stack overflow in itr_groupsA: lia case-splits every disjunction in
    context, and this branch holds about 16 (hb_prep's shadow facts, the lay seps, HW67) *)
Ltac hgz_close RT AF X Σ m m1 MU WM XO HS HA FAK2 :=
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

(** [N6a] HEAD's gzip branch from         (wrap 6 / 7 and the magic 1f 8b; plain twin W5N Zg_infl_a_head.head_gz):
    the wbits test (not 0, kept), check := crc32(0, Z_NULL, 0) = 0 (       , CrcA_wrap.crc32_null_specA), CRC2 of the
    magic into the fake frame's hbuf (Fr + 32) and crc32 over it (       ,             's hb_crcA), check := that,
    INITBITS, mode := FLAGS (16209 - 28), then the dispatch *)
Lemma headA_gz : headA_gz_stmt RT.
Proof using RT AF.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM HW67 HH HB16 HPUT0.
  destruct HL as (m & -> & HMEM & HA). unfold HDQ, hhome in HQ. hred_in HQ.
  destruct HQ as ((E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29) & E26 & E12). subst x1 x10 x30 x31 x28 x7 x19 x27 x20 x29 x26 x12. hred.
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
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
  pose proof (munch_refl (hgz_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hgz_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hgz_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hgz_W_client X Σ XO HS)]. }
  unfold hgz_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite Phd, Pwb in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof FAK as (FK1 & (hb & HBF) & FK3).
  hb_prep RT AF X Σ m XO HS HA.
  assert (LOWSH : shad (ix_Fr X) + 8 <= ix_lo X).   (* the fake frame's shadow is below the stack *)
  { pose proof (af_sp0_win RT AF Σ m HA) as SPW. rewrite SP0 in SPW. unfold STACK_WIN in *. lia. }
  zhide. unfold PC_HEAD_G.

  (*        : the wbits cell's shadow, lw wbits, bnez (wbits = ix_wb X <> 0: kept) *)
  zs. zs. zs. zs. zs. if_true.
  zs. rewrite ?sx32_wz by lia. zs. br_true.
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
  (* the fake frame's shadow is below the stack, so crc32's footprint [lo, spb) keeps it *)
  assert (FK3z : rw_cells asegs mz1 (shad (ix_Fr X)) ifake_sh).
  { eapply rw_cells_transport; [exact FK3| exact MUa| exact WMa|]. unfold ifake_sh. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    apply disjoint_from_intro. intros lo0 hi0 Hin. cbn [In] in Hin. destruct Hin as [Hin|[]]. injection Hin as <- <-.
    pose proof (af_sp0_win RT AF Σ m HA) as SPW. rewrite SP0 in SPW. unfold STACK_WIN in *. lia. }
  rewrite (ret_pc_even (symaddr (Symbols.Asan.s_inflate + 0x1328)%Z)) by lia.
  lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc mz1 MUa WMa end. clear MUa WMa.

  (*        : &check, its shadow, sd a0 (check := 0) *)
  zs. zs. zs. zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  apply (id : _ -> hide _) in HW67. apply (id : _ -> hide _) in Pgz. apply (id : _ -> hide _) in FSS.
  apply (id : _ -> hide _) in H. apply (id : _ -> hide _) in H1. apply (id : _ -> hide _) in INq.
  apply (id : _ -> hide _) in Pi. apply (id : _ -> hide _) in H0. apply (id : _ -> hide _) in H2.
  zs. clear XOS XSEP.
  unfold hide in INq, Pi, H0, H2. apply (id : _ -> hide _) in FSA.
  (*        : hbuf[0] := 31, hbuf[1] := 139 (sb into the fake frame's hbuf cell), a2 := 2, jal crc32 *)
  zs. zs. zs.
  zs. try (change (le1 (wz 31)) with (le1 (zxb (Z_to_bv 8 31))); mem_after_store).
  zs. try (change (le1 (wz 139)) with (le1 (zxb (Z_to_bv 8 139))); mem_after_store).
  zs. zs.
  unfold hide in HW67, Pgz, FSS, FSA, H, H1.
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
  lazymatch goal with |- context [crc32_upd 0 ?l] => replace (crc32_upd 0 l) with 4142483145 by (vm_compute; reflexivity) end.

  (*        : the check's shadow again, sd a0 (check := crc32 of 1f 8b); the mode cell's shadow; the reloads; INITBITS;
     mode := FLAGS; j the dispatch *)
  zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  apply (id : _ -> hide _) in HW67. apply (id : _ -> hide _) in Pgz. apply (id : _ -> hide _) in FSS.
  apply (id : _ -> hide _) in H. apply (id : _ -> hide _) in H1. apply (id : _ -> hide _) in INq.
  apply (id : _ -> hide _) in Pi. apply (id : _ -> hide _) in H0. apply (id : _ -> hide _) in H2.
  zs. clear XOS XSEP.
  unfold hide in HW67, Pgz, FSS, H, H1, INq, Pi, H0, H2.
  zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  apply (id : _ -> hide _) in HW67. apply (id : _ -> hide _) in Pgz. apply (id : _ -> hide _) in FSS.
  apply (id : _ -> hide _) in H. apply (id : _ -> hide _) in H1. apply (id : _ -> hide _) in INq.
  apply (id : _ -> hide _) in Pi. apply (id : _ -> hide _) in H0. apply (id : _ -> hide _) in H2.
  zs. clear XOS XSEP.
  unfold hide in HW67, Pgz, FSS, H, H1, INq, Pi, H0, H2.
  zs.
  lazymatch goal with H : rw_cells asegs _ (ix_Fr X + 32) (C1 _ :: C1 _ :: _) |- _ => hb_merge_in H end.
  apply evt_done. split.
  + cbn [IPOST]. do 4 eexists. unfold hd_gz_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    rewrite ECK.
    (* [N6a] lia case-splits every disjunction in context: hide the ones the group transports do not read (the shadow
       facts of hb_prep, HW67, the fake frame's 2^31 split, the lay seps' shadow halves), move every group to the
       current memory, then the window and the fake frame by lia over only their own facts, then hgz_close *)
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO].
    pose proof (xo_laysep _ XO) as XSEP.
    apply (id : _ -> hide _) in HW67.
    repeat match goal with Hs : _ <= shad (ix_Fr X) \/ _ |- _ => apply (id : _ -> hide _) in Hs end.
    destruct XFr as (XFr1 & XFr2 & XFr3 & XFr4 & XFr5 & XFr6 & XFr7). apply (id : _ -> hide _) in XFr4.
    destruct XSEP as (XSEP1 & XSEP2 & XSEP3). apply (id : _ -> hide _) in XSEP2. apply (id : _ -> hide _) in XSEP3.
    itr_groupsA MU WM.
    lazymatch goal with |- IMEM _ _ ?m1 =>
    lazymatch type of MU with munch ?W m m1 =>
      first [ lazymatch type of GW with iwin _ m1 _ _ => idtac end |
      apply (iwin_munch asegs m m1 (ix_L X) s W) in GW; [| exact MU |];
      [| intros NEw; pose proof (Pwin NEw) as HASW; unfold iwsz; rewrite Pwb; cbn [disjoint_from];
         repeat (match goal with |- _ /\ _ => split end); try exact I; try zsepA; try isep;
         pose proof (XFr7 HASW) as XFrW; assert (P2W : 0 <= 2 ^ ix_wb X) by (apply Z.pow_nonneg; lia);
         clear - XFrW P2W; lia ] ];
      assert (FAK2 : ifake X m1);
      [ eapply ifake_munch_hb; [exact FAK| exact MU| exact WM| | eexists; eassumption];
        unfold hide in XFr4; repeat match goal with Hs : hide (_ <= shad (ix_Fr X) \/ _) |- _ => unfold hide in Hs end;
        lazymatch goal with Hq1 : qo + lno <= shad (ix_Fr X) \/ _, Hq2 : ix_Fr X + 64 <= qo \/ _ |- _ =>
          clear - XFr3 XFr4 XFr5 XFr6 XSt LOWSH SRF FSS FSA Hq1 Hq2 Qo Qo0 end;
        maW_cases; split; lia
      | hgz_close RT AF X Σ m m1 MU WM XO HS HA FAK2 ]
    end end.
  + cbn [wof]. unfold Zg_infl_defs.PATGz, Z_infl_defs.OBYT, hd_gz_s, r00. ired. rewrite ECK.
    unfold hide in POB, POW.
    split; [exact HW67|]. split; [exact Pwb|]. split; [exact Phd|].
    split; [left; unfold FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [lia|].
    split; [exact HPUT0|]. split; [exact EOL|].
    split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [| intros _; left; reflexivity].
    split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [reflexivity| exact PHW].
Qed.
End A_HEADGZ.

(** [N6a] the HEAD arm with its gzip branch proved *)
Lemma arm_HEAD_okLA {ALLOC : allocator} : forall RT (AF : art_facts RT) flush, arm_stmtgLA RT flush HEAD PC_HEAD
  (arm_HEAD ivar_ref).
Proof. intros RT AF flush. exact (arm_HEAD_okL RT AF flush (headA_gz RT AF)). Qed.
