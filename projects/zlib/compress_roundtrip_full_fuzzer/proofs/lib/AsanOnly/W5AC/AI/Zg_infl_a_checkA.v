(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_checkA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_checkA.v, source md5
  , mover md5                                  *)
(* reloc-w5rta aae53b6d4b973df3e9b8953149669f7d *)
(* [comment removed for export] *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENGTH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_CHECK.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_adler32.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_pureA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_wrap.   (* [N6a] crc32 at
  this image, qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.   (* [N6a]
  crc32_upd_range, arr_slice_In; qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Zg_infl_a_lengthA.   (* [N6a]
  lengthA_gzh: CHECK's gzip fall-through into LENGTH *)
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
(* [N6a] a W5N text in the load closure may set this zify flag to false globally (ZL2C's crc32 walk does); c14's
   proofs here were built with it true *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation wz := (Z_to_bv 64).
Local Notation pullr := RefInflateArmLib.pullr.
Import Z_infl_c_pure.

Definition PC_CHECK_J : Z := 0xa0540.
Definition PC_CHECK_T : Z := 0xa14ac.
Definition PC_CHECK_P : Z := 0x9fd28.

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
Ltac ck_close_common RT AF X Σ m m1 MU WM XO HS HA intro_lemma frame_tac :=
  let SEPNI := fresh "SEPNI" in let SEPNO := fresh "SEPNO" in let XSEP := fresh "XSEP" in
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO];
  pose proof (xo_laysep _ XO) as XSEP;
  itr_groupsA MU WM;
  apply intro_lemma; ired;
  [ frame_tac
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ => clear - XSt XLay XAs XNo; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | let XFr := fresh "XFr" in let SRF := fresh "SRF" in let FSS := fresh "FSS" in let FSA := fresh "FSA" in let FSL := fresh "FSL" in let FRL := fresh "FRL" in
    let q := fresh "q" in let l := fresh "l" in let INq := fresh "INq" in let Q1 := fresh "Q" in let Q2 := fresh "Q" in let H1 := fresh "FS" in let H2 := fresh "FS" in
    pose proof (xo_fr _ XO) as XFr; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart, sh_apart in XFr;
    pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF; unfold SHB, K_HIGH_SHADOW_hi in SRF;
    pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FRL);
    destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _); destruct (ix_fr_apart_out RT AF X Σ m XO HS HA q l INq) as [H1 H2];
    eapply ifake_munch; [eassumption| exact MU| exact WM|];
    maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _ |- _ =>
      clear - XSt XLay XAs XNo XFr SRF FSS FSA Q1 Q2 H1 H2; lia end
  | eassumption
  | first [ lazymatch goal with ZS : rw_cells asegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; rewrite ?wz_wrap64; close_cells ZS end
          | lazymatch goal with ZS : izs _ asegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]
  | constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                        try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                        rewrite ?wz_wrap64; lazymatch goal with GA : rw_cells asegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end; try apply Z_infl_c_pure.le4_swrap32
                      | first [ assumption | lazymatch goal with GT : rw_cells asegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                      | assumption| assumption| assumption
                      | first [ assumption | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                      | assumption
                      | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ] ]
  | assumption
  | assumption
  | unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ]
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia] ] end
  | assumption ].

Ltac ck_close_imemk RT AF m c :=
  lazymatch goal with |- IMEMK ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMK_intro
    ltac:(idtac; lazymatch goal with |- iframeK _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 4 eexists; split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM] end end end)
  end end.

Ltac ck_close_imem RT AF m c :=
  lazymatch goal with |- IMEM ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEM_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 4 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end)
  end end.

(* [A14] g-residue 11-11: close the frame the goal asks for: IMEMK (the K frame, r0's next) or IMEM *)
Ltac ck_close_any RT AF m c := lazymatch goal with |- IMEMK _ _ _ => ck_close_imemk RT AF m c | |- IMEM _ _ _ => ck_close_imem RT AF m c end.
(* [A14] g-residue 11-11: the K frame after 1.4's spill of left into slot 112 (                     , before the
   adler32 call): the slot holds C8 (wz (ir_left r)) where iframeK has CB 8 j112, so j112 := le8 of it, by recast *)
Ltac ck_close_imemk112 RT AF m c j0 j512 j520 :=
  lazymatch goal with |- IMEMK ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMK_intro
    ltac:(idtac; lazymatch goal with |- iframeK _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)), j0, (le8 (wz (ir_left r'))), j512, j520; split;
          [ired; repeat split; reflexivity
          | unfold iframe_cells, islots; cbv zeta; ired;
            apply (rw_cells_recast m1 (ix_spb X) _ _ FRM);
            [ let WF := fresh in pose proof FRM as [[WF _] _]; clear - WF; revert WF; cbn [cells_wf cell_wf]; rewrite ?length_le8; tauto
            | reflexivity ] ] end end end)
  end end.
(* [A14] g-residue 11-11: step to a literal pc, then fail unless there (1.4 renumbers the straight-line steps) *) Local Ltac ck_at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end. Local Ltac zs_to p := repeat (tryif ck_at_pc p then fail else zs); ck_at_pc p.
Section A_CHECK.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis ADLER32 : adler32_specA.

Definition CKQ (X : ictx) (wr : Z) (r1 : iregs) (q : iscrh) : Prop :=   (* [N6a] wr = is_wrap s *)
  h26 q = wz (il_NI (ix_L X) + ir_next r1) /\ h13 q = wz wr /\ h23 q = wz (Z.shiftr (il_As (ix_L X) + 16) 3 + SHB)
  /\ h19 q = wz (ir_bits r1) /\ h27 q = wz (ir_have r1) /\ h20 q = wz (ir_hold r1)
  /\ h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108) /\ h28 q = wz (il_As (ix_L X) + 28) /\ h7 q = wz (il_As (ix_L X) + 56) /\ h29 q = wz (ir_left r1).

Definition CKT (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h23 q = wz (Z.shiftr (il_As (ix_L X) + 16) 3 + SHB) /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ hhome X r q.   (* [A14] 1.4 keeps next in s10 *)

Definition chk_ovA (s : inflate_state) (c : icall) (r : iregs) : option Z :=
  if chk_out r =? 0 then None
  else Some (UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ir_put r - chk_out r) (chk_out r))).

Definition ck_W (X : ictx) : list ivl :=
  [(ix_spb X - 160, ix_spb X + 536); (il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + 168)].
Lemma ck_W_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ck_W X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. destruct (xo_sf _ XO) as (INf & F1 & F2). unfold ck_W.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists (ix_sf X), (ix_sk X); rewrite FRS; unfold ix_frames; split; [right; exact INf| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

(* [N6a] the gzip middle's footprint: crc32's post munches the whole stack below inflate's sp, [lo, sp), so the stack
   part reaches down to lo *)
Definition ck_Wz (X : ictx) : list ivl :=
  [(ix_lo X, ix_spb X + 536); (il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + 168)].
Lemma ck_Wz_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ck_Wz X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. destruct (xo_sf _ XO) as (INf & F1 & F2). unfold ck_Wz.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists (ix_sf X), (ix_sk X); rewrite FRS; unfold ix_frames; split; [right; exact INf| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

Definition PC_CHECK_L : Z := 0x9fd0c.

Lemma checkG_loop : forall f X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CHECK_L q ms -> hhome X r q ->
  h11 q = wz (il_NI (ix_L X) + ir_next r) -> h14 q = wz (il_NI (ix_L X) + ir_next r) -> h15 q = wz (ir_bits r) ->
  h13 q = wz (is_wrap s) -> h23 q = wz (Z.shiftr (il_As (ix_L X) + 16) 3 + SHB) ->   (* [N6a] *)
  ix_ok X -> IΣ RT X Σ -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt asegs (NBGk RT X Σ s c (NEEDBITS_k f 32 (mkW s c r)) PC_CHECK_J (CKQ X (is_wrap s))) ms.
Proof.
  induction f as [|f IH]; intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E11 E14 E15 E13 E26 XO HS HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h11 h13 h14 h15 h23] in E11, E14, E15, E13, E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_CHECK_L.
  zs. br_cases K.
  2:{
      rewrite (Zg_infl_defs.NB_dry f 32 s c r) by lia.
      zs. zs. zs. zs. zs. zs. if_true.
      apply evt_done. right. exists r. split; [reflexivity|].
      eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMK; [exact HMEM| reflexivity..]| exact HA]. }
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E22 & E2 & E5 & E6 & E3 & E4 & E1 & E8 & E9 & RH1).
  apply (id : _ -> hide _) in RH.
  destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y15 y16 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_CHECK_P) fc rv mm ro)) end).
  { intros y15 y16. unfold PC_CHECK_P. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. zs. clear RD. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia.
      eapply IH; [ eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| symmetry; assumption..]| exact HA]
                 | unfold hhome; hred; rewrite E2, E5, E6, E4; repeat split; ireg
                 | hred; rewrite E22; ireg | hred; rewrite E22; ireg | hred; rewrite E6; ireg | hred; reflexivity | hred; reflexivity
                 | exact XO | exact HS | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 32 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| symmetry; assumption..]| exact HA].
      -- unfold CKQ. hred. rewrite E22, E2, E5, E6, E4. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma checkG_nb : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_CHECK x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 5 <= is_wrap s <= 7 ->   (* [N6a] *)
  evt asegs (NBGk RT X Σ s c (NEEDBITS 32 (mkW s c r)) PC_CHECK_J (CKQ X (is_wrap s))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS HP WR.
  unfold arm_entry in HL. destruct HL as (x5 & x6 & x13 & x14 & x15 & x16 & x17 & x22 & F & fc & m & -> & HMEM & HA).
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input] in Pw, Pin, Pin1.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_CHECK.

  (* [A14] 1.4 (       ..): wrap's shadow test (            ), wrap <> 0 (            ), then bltu a1,s3 at        :
     TAKEN when bits > 31 (straight to PC_CHECK_J        ), else mv a1,s10 / mv a5,s3 / mv a4,s10 into PC_CHECK_L.
     1.3.1's bgeu had the opposite sense, so the two cases swap order. *)
  zs_to 0x9fce4. zs. if_true.
  zs_to 0x9fcf0. zs. br_true.   (* [N6a] wrap 5..7 *)
  zs_to 0x9fcfc. zs. br_cases K.
  -
    rewrite (Zg_infl_defs.NB_top), (Zg_infl_defs.NB_done 8 32 s c r) by lia.
    apply evt_done. left. eexists r, _. split; [reflexivity| split].
    + eapply ILOOPk_intro; try reflexivity; [exact (IMEMK_of_IMEM _ _ _ HMEM)| exact HA].
    + unfold CKQ. hred. repeat split; reflexivity.
  -
    zs_to 0x9fd0c.
    rewrite Zg_infl_defs.NB_top. unfold hide in RH.
    eapply (checkG_loop 8%nat X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPk_intro; try reflexivity; [exact (IMEMK_of_IMEM _ _ _ HMEM)| exact HA]
      | unfold hhome; hred; repeat split; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity
      | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Lemma adler32_callG : forall (sp lo adler B : Z) (d : list byte)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (len : Z),
  stk asegs m lo sp -> lo <= sp - 160 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^47 -> Z.of_nat (length d) < 2^32 ->
  (B + Z.of_nat (length d) <= lo \/ sp <= B) ->
  bytes_at asegs m B d -> acc asegs m B (Z.of_nat (length d)) -> client_consts m -> mem_inv asegs m ->
  len = Z.of_nat (length d) ->
  evt asegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (adler32_z_spec adler B d) lo m)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_ADLER32) fc None m (seg_rom asegs)).
Proof. intros. subst. apply ADLER32; assumption. Qed.

Lemma checkA_mid : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CHECK_J q ms -> CKQ X (is_wrap s) r q -> 5 <= is_wrap s <= 7 ->   (* [N6a] *)
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> is_flags s = 0 -> adler_canon (is_check s) -> ir_out r = arr_len (ic_outbuf c) ->
  evt asegs (fun ms' => exists q', ILOOPk RT X (mkW (chk_s3 s r (chk_ovA s c r)) (chk_c3 c r (chk_ovA s c r)) r) Σ PC_CHECK_T q' ms' /\ CKT X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ WR XO HS HREGS HP Pf0 HCK HOUT.
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).   (* [N6a] *)
  assert (WL4m : Z.land (Z.land (is_wrap s) 18446744073709551615) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  destruct HL as (m & -> & HMEM & HA).
  unfold CKQ in HQ. hred_in HQ. destruct HQ as (E17 & E13 & E26 & E19 & E27 & E20 & E1 & E10 & E30 & E31 & E28 & E7 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  destruct HCK as (CK1 & CK2 & CK3).
  assert (ECO : chk_out r = ir_put r).
  { unfold chk_out. rewrite HOUT, <- Rpl. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia. rewrite wrap32_id by lia. reflexivity. }
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31) by lia.
  assert (EOL : ir_out r - ir_left r = ir_put r) by lia.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in POB. clear Rin Pfl PL PHD HREGS PHW POW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ck_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ck_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ck_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (ck_W_client X Σ XO HS)]. }
  unfold ck_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  rewrite Pf0 in GA.   (* [N6a] wrap stays symbolic *)
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_CHECK_J.
  (* [A14] 1.4 CHECK_J        : 1.3.1's `sd a7,496(s1)` (next to the frame) is gone (next stays in s10); the rest is
     1.3.1's sequence at new pcs: total_out's shadow test (            ), its update (add        , sd        ),
     total's shadow test (            ), its update, wrap & 4 (            ), out == left (           ) *)
  zs_to 0xa0550. zs. if_true.
  zs_to 0xa056c. rewrite !land_u32_small by lia. rewrite EOL. zs.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _
    XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zs.
  zs_to 0xa0584. zs. if_true.
  zs_to 0xa059c. clear SEPNI SEPNO XOS XIS XSEP.
  rewrite ?WL4m, ?WL4. zs. first [if_false | br_false].   (* [N6a] wrap & 4 = 4 *)
  zs_to 0xa05a4. zs. br_cases K.
  -
    assert (EP : ir_put r = 0) by lia.
    assert (EOV : chk_ovA s c r = None) by (unfold chk_ovA; rewrite ECO, EP; reflexivity).
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO. rewrite EP.
    apply evt_done. eexists. split.
    { eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)].
      first [ (clear - RT AF FRM SAV FAK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K CK1 CK2 CK3 EOL EP ECO RPUT HOUT LV FRS SP0 STK MI; ck_close_any RT AF m c) | ck_close_any RT AF m c ]. }
    unfold CKT, hhome. hred. repeat split; reflexivity.
  -
    assert (EP : 0 < ir_put r) by lia.
    unfold hide in POB.
    pose proof (av8_zlength (ic_outbuf c) (ir_put r) ltac:(lia)) as LAV.
    assert (EOV : chk_ovA s c r = Some (adler32_z_spec (is_check s) (il_NO (ix_L X)) (av8 (ic_outbuf c) (ir_put r)))).
    { unfold chk_ovA. rewrite ECO. replace (ir_put r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). f_equal.
      unfold UPDATE_CHECK_bytes. rewrite Pf0. cbn [Z.eqb negb]. unfold iadler32_upd.
      rewrite (Zg_infl_pure.adler32_z_spec_any (is_check s) (il_NO (ix_L X)) _ (conj CK1 (conj CK2 CK3))) by lia.
      rewrite Zg_infl_pure.bZ_av8 by (first [lia | intros i Hi; apply POB; lia]). rewrite Z.sub_diag. reflexivity. }
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.
    (* [A14] 1.4: flags' shadow (            ), check's shadow (            ), then sd t4,112(s1) (1.3.1: mv s11,t5)
       ... sub a1, flags == 0 (            ), jal adler32 (       ) *)
    zs_to 0xa05b4. zs. if_true.
    zs_to 0xa05cc. zs. if_true.
    zs_to 0xa05e8. replace (il_NO (ix_L X) + ir_put r + - ir_put r) with (il_NO (ix_L X)) by lia.
    zs. if_true. zs.

    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO0. pose proof (xo_os _ XO) as XOS0. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS0.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      cp_mid RT AF X Σ m mc MU XO HS HA CPA CPc;   (* n = 0: chunk or frame slot *)
      destruct (ix_out_home RT AF X Σ mc XO HS (AM mc MU WM) CPc) as (q & l & Hq1 & Hq2 & _ & ACC & _ & _ & INq);
      pose proof (acc_sub asegs mc q l (il_NO (ix_L X)) (ir_put r) ACC ltac:(lia) ltac:(lia)) as ACCo; clear ACC CPc;
      pose proof OUT as OUTc; unfold iout in OUTc;
      lazymatch type of MU with munch ?W _ _ => apply (u8arr_transport asegs W m mc) in OUTc end; [| exact MU| exact WM| rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; clear - XSt XNo XLay SEPNO0 XOS0; lia]
    end.
    pose proof (iout_prefix_bytesA _ (ix_L X) (ix_rest0 X) c (ir_put r) OUTc ltac:(lia)) as BY. clear OUTc SEPNO0 XOS0 Hq1 Hq2 INq.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        apply (adler32_callG (ix_spb X) (ix_lo X) (is_check s) (il_NO (ix_L X)) (av8 (ic_outbuf c) (ir_put r)));
        [ first [exact STK| eapply stk_wmono'; [exact STK| exact WM]] | lia| lia| lia| lia| lia| rewrite LAV; lia| rewrite LAV; lia| rewrite LAV; lia
        | exact BY | rewrite LAV; exact ACCo
        | exact (af_client_consts RT AF Σ mc (AM mc MU WM))| assumption| rewrite LAV; reflexivity] end. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m1 & -> & MUa & WMa & MI1 & STK1).
    rewrite (ret_pc_even 0xa145c) by lia.
    lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc m1 MUa WMa end. clear MUa WMa.
    (* [A14] 1.4 after the call (       ): eight moves / reloads (ra and t4 come back from the frame), check's
       shadow (            ), ld a2 / sd a1 (state->check,        ), strm->adler's shadow (            ), sd a1 into
       PC_CHECK_T         (1.3.1 also had mv t5,s11 there) *)
    zs_to 0xa147c. zs. if_true.
    zs_to 0xa1488. lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => pose proof (ix_strm_apart RT AF X Σ mc XO HS (AM mc MU WM)) as [SEPNI SEPNO] end.
    pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
    zs.
    zs_to 0xa14a0. zs. if_true.
    zs_to 0xa14ac. clear SEPNI SEPNO XOS XIS XSEP.
    apply evt_done. eexists. split.
    { eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)].
      (* [A14] slot 112 holds the spilled left (       ), so the K frame closes with j112 := le8 left *)
      first [ (clear - RT AF FRM SAV FAK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K CK1 CK2 CK3 EOL EP ECO RPUT HOUT LV FRS SP0 STK1 MI1; ck_close_imemk112 RT AF m c j0 j512 j520) | ck_close_imemk112 RT AF m c j0 j512 j520 ]. }
    unfold CKT, hhome. hred. repeat split; reflexivity.
Qed.

Lemma arm_CHECK_runA : forall s c r r1,
  5 <= is_wrap s <= 7 -> is_flags s = 0 -> NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->   (* [N6a] *)
  arm_CHECK (mkW s c r) = chk_tail (chk_s3 s r1 (chk_ovA s c r1)) (chk_c3 c r1 (chk_ovA s c r1)) r1 (is_wrap s) (ZSWAP32 (ir_hold r1)).
Proof.
  intros s c r r1 Hw Hf HN. unfold chk_ovA.
  assert (EV : chk_v s r1 = ZSWAP32 (ir_hold r1)) by (unfold chk_v; rewrite Hf; reflexivity).
  destruct (Z.eqb_spec (chk_out r1) 0) as [E0|NE0].
  - rewrite (arm_CHECK_run_noupd s c r r1 ltac:(lia) HN (or_intror E0)). rewrite EV. reflexivity.
  - rewrite (arm_CHECK_run_upd s c r r1 ltac:(lia) HN ltac:(assert (E : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct E as [E|[E|E]]; rewrite E; discriminate) NE0). rewrite EV. reflexivity.
Qed.

Lemma checkA_tail : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CHECK_T q ms -> CKT X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> is_flags s = 0 -> adler_canon (is_check s) ->
  5 <= is_wrap s <= 7 ->   (* [N6a] *)
  evt asegs (fun ms' => IPOST RT X Σ (chk_tail s c r (is_wrap s) (ZSWAP32 (ir_hold r))) ms' /\ PATG X (wof (chk_tail s c r (is_wrap s) (ZSWAP32 (ir_hold r))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP Pf0 HCK WR.
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).   (* [N6a] *)
  assert (WZ8 : Z.land (bv_unsigned (zx8 (wz (is_wrap s)))) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  destruct HL as (m & -> & HMEM & HA).
  unfold CKT, hhome in HQ. hred_in HQ. destruct HQ as (E26 & ENX & E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  (* [A14] 1.4: no store of next reaches slot 496 between CHECK_J and here, so the frame is the K frame (r0's next) *)
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  destruct HCK as (CK1 & _).
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POB. apply (id : _ -> hide _) in POW. clear Rin Pfl PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ck_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ck_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ck_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (ck_W_client X Σ XO HS)]. }
  unfold ck_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  rewrite Pf0 in GA.   (* [N6a] wrap stays symbolic *)
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (ZSWAP32_range (ir_hold r)) as RZ.
  zhide.
  unfold PC_CHECK_T.

  zs. zs. if_true. zs.
  rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD. zs. rewrite ?WZ8. zs. first [if_false | br_false].   (* [N6a] wrap & 4 = 4 *)
  zs. zs. zs. zs. if_true. zs. zs. zs.
  first [ if_false | br_false ].
  do 7 zs. do 6 zs. rewrite zswap_clang by lia.

  zs. zs. zs. zs. zs. if_true. zs.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _
    XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zs. br_cases K.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false.   (* [N6a] *) replace (ZSWAP32 (ir_hold r) =? is_check s) with false by (symmetry; apply Z.eqb_neq; exact K).
    cbn [negb andb]. unfold chk_r3, chk_out.
    zs. zs. zs. zs. zs. if_true. zs. zs. zs. zs.
    zs. zs. if_true. zs. zs. zs. zs. clear SEPNI SEPNO XOS XIS XSEP.
    apply evt_done. split.
    + cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity.
      all: lazymatch goal with |- ART _ _ _ => exact (AM _ MU WM) | |- IMEM _ _ _ => idtac | |- _ => rewrite ?wrap32_id by lia; reflexivity end.
      first [ (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K CK1 RZ LV FRS SP0; ck_close_any RT AF m c) | ck_close_any RT AF m c ].
    + cbn [wof]. unfold hide in Pisr. eapply Zg_infl_defs.PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0| left; left; exact Pf0]| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; rewrite ?wrap32_id by lia; lia| reflexivity|]. exact Pisr.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false.   (* [N6a] *) replace (ZSWAP32 (ir_hold r) =? is_check s) with true by (symmetry; apply Z.eqb_eq; exact K).
    cbn [negb andb]. rewrite (arm_LENGTH_skip (iset_mode s LENGTH) c _ (or_intror Pf0)). unfold done_w, chk_r3, chk_out.
    zs. zs. zs. zs. zs. if_true. zs. zs. zs.

    zs. zs. zs. zs. zs. if_true. zs. zs. br_true. zs. zs. zs. zs. if_true. zs. zs. if_false. zs.   (* [N6a] LENGTH's wrap test *)

    zs. zs. if_false. zs. zs. zs. zs. zs. zs. zs. if_true. clear SEPNI SEPNO XOS XIS XSEP.
    apply evt_done. split.
    + cbn [IPOST]. eapply ILEAVE_intro; ired; try reflexivity; try ireg.
      all: lazymatch goal with |- ART _ _ _ => exact (AM _ MU WM) | |- IMEML _ _ _ => idtac | |- _ => rewrite ?wrap32_id by lia; reflexivity end.
      eapply (IMEML_of_IMEMK X _ _ (irset_out (irset_out r (wrap32 (ir_out r - ir_left r))) (ir_left r))); [| reflexivity..].   (* [A14] the K frame *)
      first [ (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd Pf0 Rn Rh Rnh Rp Rl Rpl RB Rli Rlo K CK1 RZ LV FRS SP0; ck_close_any RT AF m c) | ck_close_any RT AF m c ].
    + cbn [wof]. unfold hide in Pisr. eapply Zg_infl_defs.PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0| left; left; exact Pf0]| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; rewrite ?wrap32_id by lia; lia| reflexivity|]. exact Pisr.
Qed.

(** [N6a] CHECK at a zlib stream (wrap 5..7, flags 0): c14's proof at wrap 5, now at every wrap 5..7 *)
Lemma checkA_z : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_CHECK x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = CHECK -> 5 <= is_wrap s <= 7 -> is_flags s = 0 ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_CHECK (mkW s c r)) ms' /\ PATG X (wof (arm_CHECK (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM WR Pz.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in HCORE, HREGS, HMF, HWF, HWB.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pw, Pwb, Phd, Pfl, Pgz, Pwin, Pin, Pin1, Pout, Pout1, Pisr, POB.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (left; left; exact Pz).
  rewrite HM in HMF, HWF. unfold MF, WF in HMF, HWF. cbn in HMF, HWF. destruct HMF as [_ HCK].
  assert (HCKz : adler_canon (is_check s)) by (first [exact (HCK Pz) | exact (HCK Pf0) | exact HCK]).

  eapply evt_cut; [exact (checkG_nb X s c r Σ x11 x12 ms HL XO HS HREGS HP WR)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{
      rewrite (arm_CHECK_dry s c r _ ltac:(lia) EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c r r1 HP HPL). }
  rewrite (arm_CHECK_runA s c r r1 WR Pz EN).

  destruct (Zg_infl_defs.NBG_run_facts c 32 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & _).
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply Zg_infl_defs.PATG_regs; [exact HP| assumption..]).
  assert (HOUT1 : ir_out r1 = arr_len (ic_outbuf c)) by (rewrite EOUT; exact HWF).

  eapply evt_cut; [exact (checkA_mid X s c r1 Σ q1 ms1 HJ HQ1 WR XO HS HREGS1 HP1 Pz HCKz HOUT1)|].
  intros ms2 (q2 & HJ2 & HQ2).
  destruct (chk_c3_facts c r1 (chk_ovA s c r1)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
  destruct (chk_s3_eq s r1 (chk_ovA s c r1)) as (t & ck & ES3 & Rt & Eck).
  assert (EW3 : is_wrap (chk_s3 s r1 (chk_ovA s c r1)) = is_wrap s) by (rewrite ES3; reflexivity).
  rewrite <- EW3.
  apply (checkA_tail X _ _ r1 Σ q2 ms2 HJ2 HQ2 XO HS).
  - unfold REGS in *. rewrite F5, F6. exact HREGS1.
  - rewrite ES3. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| left; left; exact Pz| cbn; rewrite HM; unfold CHECK, FLAGS, HCRC; lia| reflexivity| exact F5| exact F6| reflexivity| reflexivity| reflexivity| reflexivity| cbn [is_mode iset_check iset_total]; rewrite HM; reflexivity|]. exact Pisr.
  - rewrite ES3. exact Pz.
  - rewrite ES3. cbn [is_check iset_check]. rewrite Eck. unfold chk_ovA. destruct (chk_out r1 =? 0); [exact HCKz|].
    unfold UPDATE_CHECK_bytes. rewrite Pz. cbn [Z.eqb negb]. apply adler32_model_canon.
  - rewrite EW3. exact WR.
Qed.
(** [N6a] the model's CHECK at wrap 0 (raw): no trailer, mode := LENGTH, then LENGTH's skip (plain W5N arm_CHECK_raw) *)
Lemma arm_CHECK_rawA : forall s c r, is_wrap s = 0 -> arm_CHECK (mkW s c r) = ALeave (done_w (iset_mode s LENGTH) c r).
Proof.
  intros s c r H. unfold arm_CHECK. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_eq _ _) H). cbn [negb].
  mstep1 (@aret_eq bool). mstep1 set_mode_eq.
  apply arm_LENGTH_skip. left. exact H.
Qed.

(** [N6a] CHECK at wrap 0 (raw): wrap's shadow and load (       ..       ), bnez not taken,                   (s5 := the
    frame's next),           (mode := LENGTH), then LENGTH's own wrap test (       ..) and DONE (       ), the leave *)
Lemma checkA_raw : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_CHECK x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = CHECK -> is_wrap s = 0 ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_CHECK (mkW s c r)) ms' /\ PATG X (wof (arm_CHECK (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM W0.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_CHECK_rawA s c r W0). unfold done_w.
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold CHECK; lia).
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear HCORE HWF HWB Pfl Pgz RH Rin PHW.
  iarm_open HL. fold (iin m X) in IN. ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  rewrite W0 in GA.
  zhide.
  unfold PC_CHECK.
  (* [A14] 1.4: wrap's shadow (            ), wrap = 0 (             not taken),           (1.3.1's detour through
            , s5 := the frame's next, is gone), mode's shadow (            ), mode := LENGTH (sw        ); LENGTH:
     wrap's shadow (            ), wrap = 0 (            ), j DONE        ; mode's shadow (            ), mode := DONE
     (sw        ), then the leave test (            ) *)
  zs_to 0x9fce4. zs. if_true.
  zs_to 0x9fcf0. zs. if_false.
  zs_to 0xa154c. zs. if_true.
  zs_to 0xa155c.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs_to 0xa1570. zs. if_true.
  zs_to 0xa157c. zs. if_false.
  zs_to 0xa3b9c. zs. if_false.
  zs_to 0xa3ba8.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs_to 0xa3bb8. zs. if_true.
  apply evt_done. split.
  + cbn [IPOST]. eapply ILEAVE_intro; unfold iset_mode, irset_ret; ired; try reflexivity; try ireg.
    * eapply (IMEML_of_IMEM X (iset_mode (iset_mode s LENGTH) DONE) c r); [| reflexivity..]. ma_close_imem RT AF m c.
    * exact (AM _ MU WM).
  + cbn [wof]. unfold hide in Pisr. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.
Qed.
(** [N6a] CHECK's middle at a gzip stream (wrap 5..7, flags GZF): as checkA_mid, but with output written the check update
    is crc32 (flags set:                  taken,                          , back at        ,          ), over c14's
    W5A/GzCrcA/CrcA_wrap.crc32_specA at this image *)
Lemma checkA_mid_gz : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CHECK_J q ms -> CKQ X (is_wrap s) r q -> 5 <= is_wrap s <= 7 ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> Zg_infl_defs.GZS (is_flags s) (is_check s) -> ir_out r = arr_len (ic_outbuf c) ->
  evt asegs (fun ms' => exists q', ILOOPk RT X (mkW (chk_s3 s r (chk_ovA s c r)) (chk_c3 c r (chk_ovA s c r)) r) Σ PC_CHECK_T q' ms' /\ CKT X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ WR XO HS HREGS HP GZ HOUT.
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  assert (WL4m : Z.land (Z.land (is_wrap s) 18446744073709551615) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  destruct HL as (m & -> & HMEM & HA).
  unfold CKQ in HQ. hred_in HQ. destruct HQ as (E17 & E13 & E26 & E19 & E27 & E20 & E1 & E10 & E30 & E31 & E28 & E7 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (ECO : chk_out r = ir_put r).
  { unfold chk_out. rewrite HOUT, <- Rpl. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia. rewrite wrap32_id by lia. reflexivity. }
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31) by lia.
  assert (EOL : ir_out r - ir_left r = ir_put r) by lia.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in POB. clear Rin Pfl PL PHD HREGS PHW POW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ck_Wz X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ck_Wz X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ck_Wz X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (ck_Wz_client X Σ XO HS)]. }
  unfold ck_Wz in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_CHECK_J.
  (* [A14] 1.4 CHECK_J, as in checkA_mid (no `sd a7,496(s1)` at 1.4) *)
  zs_to 0xa0550. zs. if_true.
  zs_to 0xa056c. rewrite !land_u32_small by lia. rewrite EOL. zs.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _
    XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zs.
  zs_to 0xa0584. zs. if_true.
  zs_to 0xa059c. clear SEPNI SEPNO XOS XIS XSEP.
  rewrite ?WL4m, ?WL4. zs. first [if_false | br_false].
  zs_to 0xa05a4. zs. br_cases K.
  -
    assert (EP : ir_put r = 0) by lia.
    assert (EOV : chk_ovA s c r = None) by (unfold chk_ovA; rewrite ECO, EP; reflexivity).
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO. rewrite EP.
    apply evt_done. eexists. split.
    { eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]. ck_close_any RT AF m c. }
    unfold CKT, hhome. hred. repeat split; reflexivity.
  -
    assert (EP : 0 < ir_put r) by lia.
    unfold hide in POB.
    pose proof (av8_zlength (ic_outbuf c) (ir_put r) ltac:(lia)) as LAV.
    assert (EOV : chk_ovA s c r = Some (crc32_upd (is_check s)
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZChkAdl.bZ (av8 (ic_outbuf c) (ir_put
      r))))).
    { unfold chk_ovA. rewrite ECO. replace (ir_put r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). f_equal.
      unfold UPDATE_CHECK_bytes. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      rewrite Zg_infl_pure.bZ_av8 by (first [lia | intros i Hi; apply POB; lia]). rewrite Z.sub_diag. reflexivity. }
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.
    (* [A14] 1.4: as checkA_mid up to flags (            , NOT taken at gzip), then jal crc32 (       ) *)
    zs_to 0xa05b4. zs. if_true.
    zs_to 0xa05cc. zs. if_true.
    zs_to 0xa05e8. replace (il_NO (ix_L X) + ir_put r + - ir_put r) with (il_NO (ix_L X)) by lia.
    zs. first [if_false | br_false]. zs.

    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO0. pose proof (xo_os _ XO) as XOS0. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS0.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      cp_mid RT AF X Σ m mc MU XO HS HA CPA CPc;   (* n = 0: chunk or frame slot *)
      destruct (ix_out_home RT AF X Σ mc XO HS (AM mc MU WM) CPc) as (q & l & Hq1 & Hq2 & _ & ACC & _ & _ & INq);
      pose proof (acc_sub asegs mc q l (il_NO (ix_L X)) (ir_put r) ACC ltac:(lia) ltac:(lia)) as ACCo; clear ACC CPc;
      pose proof OUT as OUTc; unfold iout in OUTc;
      lazymatch type of MU with munch ?W _ _ => apply (u8arr_transport asegs W m mc) in OUTc end; [| exact MU| exact WM| rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; clear - XSt XNo XLay SEPNO0 XOS0; lia]
    end.
    pose proof (iout_prefix_bytesA _ (ix_L X) (ix_rest0 X) c (ir_put r) OUTc ltac:(lia)) as BY. clear OUTc SEPNO0 XOS0 Hq1 Hq2 INq.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        apply (CrcA_wrap.crc32_specA RT AF Σ (ix_lo X) (is_check s) (il_NO (ix_L X)) (av8 (ic_outbuf c) (ir_put r)));
        [ assumption
        | exact (af_client_consts RT AF Σ mc (AM mc MU WM))
        | exact (AM mc MU WM)
        | rewrite SP0; lia
        | rewrite EUB; first [exact STK| eapply stk_wmono'; [exact STK| exact WM]]
        | rewrite EUB; unfold CrcA_kit.ZA_CRC32_STACK; lia
        | rewrite EUB; unfold USTACK_TOP; lia
        | lia | lia | rewrite LAV; lia | rewrite LAV; lia | left; rewrite LAV; lia
        | exact BY | rewrite LAV; exact ACCo
        | reflexivity | reflexivity | rewrite LAV; reflexivity ] end. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MUa & WMa & MI1 & STK1).
    rewrite EUB in MUa, STK1.
    rewrite (ret_pc_even 0xa05f0) by lia.
    lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc m1 MUa WMa end. clear MUa WMa.
    (* [A14] 1.4: back at        ,          , then checkA_mid's after-call block *)
    zs_to 0xa147c. zs. if_true.
    zs_to 0xa1488. lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => pose proof (ix_strm_apart RT AF X Σ mc XO HS (AM mc MU WM)) as [SEPNI SEPNO] end.
    pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
    zs.
    zs_to 0xa14a0. zs. if_true.
    zs_to 0xa14ac. clear SEPNI SEPNO XOS XIS XSEP.
    apply evt_done. eexists. split.
    { eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]. ck_close_imemk112 RT AF m c j0 j512 j520. }
    unfold CKT, hhome. hred. repeat split; reflexivity.
Qed.
(* [A14] g-residue             LENGTH entered by CHECK's gzip fall-through carries the K frame at 1.4: slot 496 still
   holds the next of CHECK's entry (1.4 keeps next in s10 and stores it to 496 only on the way to DISPATCH, e.g. the BAD
   path's        ).  lengthA's nbh / gzh in their K form: lengthA_nbh's proof with the frame taken as it is (lengthA
   turns IMEM into IMEMK at once), and lengthA_gzh's proof over it *)
Lemma lengthA_nbhK : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LENGTH q ms -> hhome X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 5 <= is_wrap s <= 7 -> 0 < is_flags s < 65536 ->
  evt asegs (NBGk RT X Σ s c (NEEDBITS 32 (mkW s c r))
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lengthA.PC_LEN_J
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lengthA.LNQ X s)) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP WR FR.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input] in Pin, Pin1.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_LENGTH.
  zs. zs. zs. zs. zs. if_true. zs. zs. br_true.
  zs. zs. zs. zs. if_true. zs. zs. br_true.
  zs. zs. br_cases K.
  -
    rewrite (Zg_infl_defs.NB_top), (Zg_infl_defs.NB_done 8 32 s c r) by lia.
    apply evt_done. left. eexists r, _. split; [reflexivity| split].
    + eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA].
    + unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lengthA.LNQ, hhome.
      hred. repeat split; reflexivity.
  -
    zs. zs. zs.
    rewrite Zg_infl_defs.NB_top. unfold hide in RH.
    eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lengthA.lengthA_loop RT
      AF 8%nat X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold hhome; hred; repeat split; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity
      | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Lemma lengthA_gzhK : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LENGTH q ms -> hhome X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 5 <= is_wrap s <= 7 -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HH E26 XO HS HREGS HP WR GZ.
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & _).
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Zn_gz_pure.arm_LENGTH_gz s c r
    ltac:(lia) ltac:(lia)).
  eapply evt_cut; [exact (lengthA_nbhK X s c r Σ q ms HL HH E26 XO HS HREGS HP WR GZ1)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c r r1 HP HPL). }
  rewrite EN.
  destruct (Zg_infl_defs.NBG_run_facts c 32 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB32 & _).
  assert (HP1 : PATG X (mkW s c r1)) by (exact (PATG_pulledA X s c r r1 HP HPL)).
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lengthA.lengthA_gz_tail RT
    AF X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 WR GZ HB32).
Qed.

(** [N6a] CHECK's tail at a gzip stream (wrap 5..7, flags GZF): flags set, so                    to         (a1 = hold,
    no ZSWAP32: inflate.c `state->flags ? hold : ZSWAP32(hold)`); hold against the check: BAD (incorrect data check),
    or INITBITS, mode := LENGTH, and LENGTH's gzip trailer from         (lengthA_gzh). Plain twin: W5N check_tail_gz *)
Lemma checkA_tail_gz : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CHECK_T q ms -> CKT X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  5 <= is_wrap s <= 7 ->
  evt asegs (fun ms' => IPOST RT X Σ (chk_tail s c r (is_wrap s) (ir_hold r)) ms' /\ PATG X (wof (chk_tail s c r (is_wrap s) (ir_hold r)))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP GZ WR.
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  assert (WZ8 : Z.land (bv_unsigned (zx8 (wz (is_wrap s)))) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (left; right; exact GZ).
  destruct HL as (m & -> & HMEM & HA).
  unfold CKT, hhome in HQ. hred_in HQ. destruct HQ as (E26 & ENX & E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  (* [A14] 1.4: no store of next reaches slot 496 between CHECK_J and here, so the frame is the K frame (r0's next) *)
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (REGS4 : REGS c (irset_bits (irset_hold (chk_r3 r) 0) 0)).
  { unfold chk_r3, REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  pose proof XO as XO0.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POB. apply (id : _ -> hide _) in POW. clear Rin Pfl PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ck_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ck_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ck_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (ck_W_client X Σ XO HS)]. }
  unfold ck_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_CHECK_T.

  zs. zs. if_true. zs.
  rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD. zs. rewrite ?WZ8. zs. first [if_false | br_false].
  zs. zs. zs. zs. if_true. zs. zs. zs.
  first [ if_true | br_true ].

  zs. zs. zs. zs. zs. if_true. zs.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _
    XO) as XIS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zs. br_cases K.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false. replace (ir_hold r =? is_check s) with false by (symmetry; apply Z.eqb_neq; exact K).
    cbn [negb andb]. unfold chk_r3, chk_out.
    zs. zs. zs. zs. zs. if_true. zs. zs. zs. zs.
    zs. zs. if_true. zs. zs. zs. zs. clear SEPNI SEPNO XOS XIS XSEP.
    apply evt_done. split.
    + cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity.
      all: lazymatch goal with |- ART _ _ _ => exact (AM _ MU WM) | |- IMEM _ _ _ => idtac | |- _ => rewrite ?wrap32_id by lia; reflexivity end.
      ck_close_any RT AF m c.
    + cbn [wof]. unfold hide in Pisr. eapply Zg_infl_defs.PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; rewrite ?wrap32_id by lia; lia| reflexivity|]. exact Pisr.
  -
    unfold chk_tail. rewrite WL4. change (4 =? 0) with false. replace (ir_hold r =? is_check s) with true by (symmetry; apply Z.eqb_eq; exact K).
    cbn [negb andb].
    zs. zs. zs. zs. zs. if_true. zs. zs. zs.
    clear SEPNI SEPNO XOS XIS XSEP.
    eapply (lengthA_gzhK X (iset_mode s LENGTH) c (irset_bits (irset_hold (chk_r3 r) 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).   (* [A14] the K frame *)
    + eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)].
      unfold chk_r3, chk_out. ck_close_any RT AF m c.
    + unfold hhome, chk_r3, chk_out. hred. ired. repeat split; try reflexivity; try ireg.
    + unfold chk_r3. ired. reflexivity.
    + exact XO0.
    + exact HS.
    + exact REGS4.
    + unfold hide in Pisr. eapply Zg_infl_defs.PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold LENGTH, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| unfold chk_r3, chk_out; ired; rewrite ?wrap32_id by lia; lia| reflexivity|]. exact Pisr.
    + exact WR.
    + exact GZ.
Qed.
(** [N6a] the model's CHECK past NEEDBITS at a gzip stream: chk_v = hold (no ZSWAP32) *)
Lemma arm_CHECK_runA_gz : forall s c r r1,
  5 <= is_wrap s <= 7 -> 0 < is_flags s -> NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_CHECK (mkW s c r) = chk_tail (chk_s3 s r1 (chk_ovA s c r1)) (chk_c3 c r1 (chk_ovA s c r1)) r1 (is_wrap s) (ir_hold r1).
Proof.
  intros s c r r1 Hw Hf HN. unfold chk_ovA.
  assert (EV : chk_v s r1 = ir_hold r1) by (unfold chk_v; replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
  destruct (Z.eqb_spec (chk_out r1) 0) as [E0|NE0].
  - rewrite (arm_CHECK_run_noupd s c r r1 ltac:(lia) HN (or_intror E0)). rewrite EV. reflexivity.
  - rewrite (arm_CHECK_run_upd s c r r1 ltac:(lia) HN ltac:(assert (E : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct E as [E|[E|E]]; rewrite E; discriminate) NE0). rewrite EV. reflexivity.
Qed.

(** [N6a] CHECK at a gzip stream (wrap 5..7, flags GZF) *)
Lemma checkA_gz : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_CHECK x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = CHECK -> 5 <= is_wrap s <= 7 -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_CHECK (mkW s c r)) ms' /\ PATG X (wof (arm_CHECK (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM WR GZ.
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in HCORE, HREGS, HMF, HWF, HWB.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pw, Pwb, Phd, Pfl, Pgz, Pwin, Pin, Pin1, Pout, Pout1, Pisr, POB.
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.

  eapply evt_cut; [exact (checkG_nb X s c r Σ x11 x12 ms HL XO HS HREGS HP WR)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{
      rewrite (arm_CHECK_dry s c r _ ltac:(lia) EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c r r1 HP HPL). }
  rewrite (arm_CHECK_runA_gz s c r r1 WR ltac:(lia) EN).

  destruct (Zg_infl_defs.NBG_run_facts c 32 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & _).
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply Zg_infl_defs.PATG_regs; [exact HP| assumption..]).
  assert (HOUT1 : ir_out r1 = arr_len (ic_outbuf c)) by (rewrite EOUT; exact HWF).
  pose proof HP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB1 & _)). cbn [w_s w_c w_r] in POB1.
  pose proof HREGS1 as (_ & _ & _ & Rp1 & Rl1 & Rpl1 & _ & _ & _ & Rlo1).
  assert (ECO1 : chk_out r1 = ir_put r1).
  { unfold chk_out. rewrite HOUT1, <- Rpl1. replace (ir_put r1 + ir_left r1 - ir_left r1) with (ir_put r1) by lia. rewrite wrap32_id by lia. reflexivity. }

  eapply evt_cut; [exact (checkA_mid_gz X s c r1 Σ q1 ms1 HJ HQ1 WR XO HS HREGS1 HP1 GZ HOUT1)|].
  intros ms2 (q2 & HJ2 & HQ2).
  destruct (chk_c3_facts c r1 (chk_ovA s c r1)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
  destruct (chk_s3_eq s r1 (chk_ovA s c r1)) as (t & ck & ES3 & Rt & Eck).
  assert (EW3 : is_wrap (chk_s3 s r1 (chk_ovA s c r1)) = is_wrap s) by (rewrite ES3; reflexivity).
  assert (GZ3s : Zg_infl_defs.GZS (is_flags s) ck).
  { split; [exact (proj1 GZ)|]. rewrite Eck. unfold chk_ovA. destruct (chk_out r1 =? 0); cbv beta iota; [exact CKR|].
    unfold UPDATE_CHECK_bytes. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros b
      Hb.
    eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact
      Hb].
    intros i Hi. apply POB1. lia. }
  rewrite <- EW3.
  apply (checkA_tail_gz X _ _ r1 Σ q2 ms2 HJ2 HQ2 XO HS).
  - unfold REGS in *. rewrite F5, F6. exact HREGS1.
  - rewrite ES3. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| left; right; exact GZ3s| cbn; rewrite HM; unfold CHECK, FLAGS, HCRC; lia| reflexivity| exact F5| exact F6| reflexivity| reflexivity| reflexivity| reflexivity| cbn [is_mode iset_check iset_total]; rewrite HM; reflexivity|]. exact Pisr.
  - rewrite ES3. exact GZ3s.
  - rewrite EW3. exact WR.
Qed.

(** [N6a] CHECK at every wrap / flags PATG allows: raw (wrap 0), zlib (flags 0) and gzip (GZF) *)
Lemma arm_CHECK_okG : forall flush, arm_stmtg RT flush CHECK PC_CHECK arm_CHECK.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HP as (Pw & _ & _ & Pfl & _). cbn [w_s w_c w_r] in Pw, Pfl.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  destruct Pw as [W0|WR].
  - exact (checkA_raw X s c r Σ x11 x12 ms HL XO HS HW HP HM W0).
  - assert (WR' : 5 <= is_wrap s <= 7) by (destruct WR as [E|[E|E]]; lia).
    destruct Pf0 as [[Pz|GZ]|(W0 & _)].
    + exact (checkA_z X s c r Σ x11 x12 ms HL XO HS HW HP HM WR' Pz).
    + exact (checkA_gz X s c r Σ x11 x12 ms HL XO HS HW HP HM WR' GZ).
    + exfalso. lia.
Qed.
End A_CHECK.
