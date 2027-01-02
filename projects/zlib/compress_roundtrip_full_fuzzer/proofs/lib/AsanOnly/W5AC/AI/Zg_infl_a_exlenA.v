(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N6]                          NEW. inflate's EXLEN arm on the RT ASan image (the A twin of                      ),
   at the r9b statement
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_defsLA.arm_stmtzA (post IPOSTJ):
   -        : flags & 1024 (FEXTRA) off: state->head is NULL (       ), mode := EXTRA (       ), into EXTRA's core
     (elA_skip / elA_skip0; OS's tail joins at         too);
   - on: bits <= 15 go to the NEEDBITS 16 loop (       , elA_lp0 / elA_loop; OS's tail joins at        ), else
     straight to the              (elA_nbh);
   -         (elA_tail): length := hold, head NULL; with the header crc on (flags & 512, wrap & 4) CRC2 of the hold into
     the fake frame's hbuf (Fr + 32, Zg_infl_hbufA) and crc32 over it (hb_crcA), check := that; INITBITS;
     mode := EXTRA (       ); into EXTRA's core
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_extraA.exA_core).
   The header crc branch closes by hk_close,        's
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_headgzA.hgz_close at IMEMK: the
     kit's hb_close ran
   out of memory here (two 16 GB REPL runs, lia over every disjunction in context). The model's icrc32_upd becomes the
   machine's crc32_upd by a rewrite, never by conversion (W5N Zn_infl_a_exlen's note). *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_extraA.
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
(** [N6] EXLEN's header crc: CRC2 of the hold into the fake frame's hbuf (A twin of W5N Zn_infl_a_exlen's stores) *)
Lemma le1_wz_anyA : forall z, le1 (wz z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  Z.div_mod_to_equations. lia.
Qed.
Lemma le4_wrap32A : forall z, le4 (wz z) = le4 (wz (wrap32 z)).
Proof.
  intros z. apply le4_wz_mod. rewrite Z_to_bv_unsigned, wrap32_mod.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
Lemma byte_wrap8A : forall z, bv_unsigned (Z_to_bv 8 z) = wrap8 z.
Proof.
  intros z. rewrite Z_to_bv_unsigned. unfold wrap8, bv_wrap, bv_modulus. cbn [Z.of_N].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity.
Qed.
Lemma wrap8_rangeA : forall z, 0 <= wrap8 z < 256.
Proof.
  intros z. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound z (2^8) ltac:(lia)). lia.
Qed.

(** [N6] the IMEMK close of a branch whose footprint holds the hbuf:        's
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_headgzA.hgz_close at IMEMK, with
      frame_cbs for the junk slots a spill wrote. The caller has moved every group to m1, proved the fake frame as
    FAK2 and split XFr (XFr3 : Fr + 64 <= lo); no step here runs lia over the whole context *)
Ltac hk_close RT AF X Σ m m1 MU WM XO HS HA FAK2 :=
  let gst := first [ assumption
                   | lazymatch goal with |- ?P _ _ _ _ => unfold P in *; ired; assumption end
                   | lazymatch goal with |- ?P _ => unfold P in *; ired; assumption end ] in
  apply IMEMK_intro; ired;
  [ lazymatch goal with |- iframeK _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
      lazymatch cs with context [il_NI _ + ir_next ?rr] =>
      (* [G1                   ] 4, not 1.3.1's 6: at 1.4 iframeK quantifies j0 j112 j512 j520 after r0 (as ma_close_imemk) *)
      exists (irset_next r' (ir_next rr)); do 4 eexists;
      split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM] end end end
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
                        lazymatch goal with GA : rw_cells asegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end;
                        try apply Z_infl_c_pure.le4_swrap32; try (first [apply le4_wrap32A| symmetry; apply le4_wrap32A])
                      | first [ assumption
                              | lazymatch goal with GT : isT asegs m1 _ _ |- _ =>
                                  let pd := fresh "padT" in let GTc := fresh "GTc" in destruct GT as (pd & GTc); exists pd; exact GTc end
                              | lazymatch goal with GT : rw_cells asegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                      | gst | gst | gst
                      | first [ gst | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                      | gst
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
Section A_EXLEN.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition PC_EL_L : Z := (symaddr (Symbols.Asan.s_inflate + 0x1084)%Z).
Definition PC_EL_P : Z := 0xa0230.
Definition PC_EL_J : Z := (symaddr (Symbols.Asan.s_inflate + 0x10dc)%Z).

(* [G1                   ] ELQ and every elA lemma drop 1.3.1's `h22 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)` (ra; 1.4 keeps head >> 3 only in frame slot 504, fixed by ILOOPk's IMEMK). *)
Definition ELQ (X : ictx) (v12 : word) (r1 : iregs) (q : iscrh) : Prop :=
  h12 q = v12 /\ h26 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ hhome X r1 q.

Lemma elA_loop : forall f X s c r Σ q v12 ms,
  ILOOPk RT X (mkW s c r) Σ PC_EL_L q ms -> hhome X r q ->
  h11 q = wz (il_NI (ix_L X) + ir_next r) -> h14 q = wz (il_NI (ix_L X) + ir_next r) -> h15 q = wz (ir_bits r) ->
  h12 q = v12 -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt asegs (NBGk RT X Σ s c (NEEDBITS_k f 16 (mkW s c r)) PC_EL_J (ELQ X v12)) ms.
Proof.
  induction f as [|f IH]; intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] v12 ms HL HH E11 E14 E15 E12 E26 XO HS HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h11 h12 h14 h15 h26] in E11, E14, E15, E12, E26.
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
  zhide. unfold PC_EL_L.
  zs. br_cases K.
  2:{
      rewrite (Zg_infl_defs.NB_dry f 16 s c r) by lia.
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
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_EL_P) fc rv mm ro)) end).
  { intros y15 y16. unfold PC_EL_P. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. zs. clear RD. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| symmetry; assumption..]| exact HA]
                 | unfold hhome; hred; rewrite E2, E5, E6, E4; repeat split; ireg
                 | hred; rewrite E22; ireg | hred; rewrite E22; ireg | hred; rewrite E6; ireg | hred; reflexivity | hred; rewrite E22; ireg
                 | exact XO | exact HS | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 16 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| symmetry; assumption..]| exact HA].
      -- unfold ELQ, hhome. hred. rewrite E22, E2, E5, E6, E4. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.
Lemma elA_nbh : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_EXLEN q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> Zg_infl_defs.GZF (is_flags s) -> Z.land (is_flags s) 1024 <> 0 ->
  evt asegs (NBGk RT X Σ s c (NEEDBITS 16 (mkW s c r)) PC_EL_J (ELQ X (zx32 (wz (is_flags s))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP GZF F1.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & P5 & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input] in P5, Pin, Pin1.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_EXLEN.
  zs. zs. zs. zs.
  if_true. zs. zs. zs.
  assert (GZ : 0 < is_flags s < 65536) by exact (proj1 GZF).
  assert (EZ : bv_unsigned (zx32 (wz (is_flags s))) = is_flags s).
  { unfold zx32. rewrite (unsigned_lit (is_flags s)) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. }
  rewrite ?EZ. br_true.
  zs. zs. br_cases K.
  -
    rewrite (Zg_infl_defs.NB_top), (Zg_infl_defs.NB_done 8 16 s c r) by lia.
    apply evt_done. left. eexists r, _. split; [reflexivity| split].
    + eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA].
    + unfold ELQ, hhome. hred. repeat split; reflexivity.
  -
    zs. zs. zs.
    rewrite Zg_infl_defs.NB_top. unfold hide in RH.
    eapply (elA_loop 8%nat X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold hhome; hred; repeat split; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity
      | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.
Lemma elA_tail : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_EL_J q ms -> ELQ X (zx32 (wz (is_flags s))) r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 -> 16 <= ir_bits r ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM HLEN HB16.
  pose proof HP as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (GZ : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|E]; rewrite E; reflexivity).
  assert (EZ : bv_unsigned (zx32 (wz (is_flags s))) = is_flags s).
  { unfold zx32. rewrite (unsigned_lit (is_flags s)) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. }
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { clear - HREGS. destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & Rli & Rlo).
    unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (W32R : 0 <= wrap32 (ir_hold r) < 2^32).
  { unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  clear Pw P4 P5 PHW PFB.   (* disjunctions the closes do not need; each one doubles their lia work (Pwin kept: itr_groupsA's window) *)
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM & HA).
  unfold ELQ, hhome in HQ. hred_in HQ. destruct HQ as (E12 & E26 & E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hc_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hc_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hc_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hc_W_client RT X Σ XO HS)]. }
  (* the header crc's footprint: the hbuf (Fr + 32, Fr + 36) on top of hc_W *)
  assert (AM2 : forall m', munch ((ix_Fr X + 32, ix_Fr X + 36) :: hc_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' ((ix_Fr X + 32, ix_Fr X + 36) :: hc_W X) (ix_lo X) HA);
      [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_hb RT X Σ (hc_W X) XO HS (hc_W_client RT X Σ XO HS))]. }
  unfold hc_W in MU, AM, AM2.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  unfold el_s1, hcrc_on. rewrite W4. cbn [Z.eqb negb andb].
  zhide.
  unfold PC_EL_J.
  zs. zs. zs. zs. if_true.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zs.
  zs. zs. zs. zs. zs. if_true. zs. zs. rewrite Phd. if_true.
  zs. rewrite ?EZ. zs.
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb].
  - (* no header crc: INITBITS (       ), mode := EXTRA (       ), into EXTRA *)
    rewrite H0. if_true.
    zs. zs. zs.
    zs. zs. if_true. zs. zs.
    zs. clear SEPNI SEPNO XOS XIS XSEP.
    eapply (exA_core RT AF X (iset_mode (iset_length s (wrap32 (ir_hold r))) EXTRA) c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemk RT AF m c; try (first [apply le4_wrap32A| symmetry; apply le4_wrap32A])| exact (AM _ MU WM)].
    + unfold hhome; hred; repeat split; ireg.
    + hred; ireg.
    + exact XO0.
    + exact HS.
    + exact REGS0.
    + unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
    + reflexivity.
    + cbn [is_length iset_mode iset_length]. exact W32R.
  -
    (* the header crc (flags & 512, wrap & 4): CRC2 of the hold into the fake frame's hbuf and crc32 over it
       (       ..       ), check := that, the reloads, mode := EXTRA (       ), into EXTRA *)
    br_false.
    zs. zs. zs. zs. if_true.
    rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD.
    zs. zs.
    assert (WR : 0 <= is_wrap s < 2^8) by (pose proof HP as (Pw' & _); cbn [w_s w_c w_r ixP] in Pw'; destruct Pw' as [E|E]; rewrite E; lia).
    rewrite zx8_litA by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4.
    if_true.
    apply (id : _ -> hide _) in H1.
    clear SEPNI SEPNO XOS XIS XSEP.   (* the state stores come after the call; their facts are posed there *)
    (* the fake frame's facts; the hbuf cell at the current memory; the footprint grows by the hbuf *)
    hb_prep RT AF X Σ m XO HS HA.
    assert (LOWSH : shad (ix_Fr X) + 8 <= ix_lo X).
    { first [ clear - XSt XLay XFr SRF; lia
            | pose proof (af_sp0_win RT AF Σ m HA) as SPW; rewrite SP0 in SPW; clear - SPW SRF XSt XFr; unfold STACK_WIN in *; lia ]. }
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (FAKc : ifake X mc)
        by (eapply ifake_munch; [exact FAK| exact MU| exact WM|]; clear - XSt XLay XAs XNo XFr SRF FSS FSA LOWSH; maW_cases; lia) end.
    destruct FAKc as (FK1c & (hb & FHB) & FSH). unfold ifake_sh in FSH.
    lazymatch type of MU with munch ?W ?ma ?mb =>
      assert (MU2 : munch ((ix_Fr X + 32, ix_Fr X + 36) :: W) ma mb)
        by (apply (munch_weaken W); [intros x O; cbn [outside] in O; exact (proj2 O)| exact MU]) end.
    clear MU. rename MU2 into MU.
    (* hide the fake frame's shadow facts but FSA (the state stores after the call transport FSH across As): each
       disjunction doubles every store's lia. The chunk facts FRL stay: the hbuf stores transport OUT across the
       output chunk (with FRL hidden the first sb DROPS OUT, REPL hx9 seq 9) *)
    apply (id : _ -> hide _) in FSS.
    repeat match goal with Hs : ?a + ?b <= shad (ix_Fr X) \/ _ |- _ =>
      lazymatch a with il_As _ => fail | _ => apply (id : _ -> hide _) in Hs end end.
    apply (id : _ -> hide _) in Pi.
    (* [G1] 1.4        : no ra spill *)
    (* a0 := hold >> 8; s11 := &check, s3 its shadow; a1 := the hbuf (frame + 56) *)
    zs. zs. zs. zs.
    (* sb hold, sb hold >> 8 into the hbuf *)
    zs. rewrite ?le1_wz_anyA. try mem_after_store.
    zs. rewrite ?le1_wz_anyA. try mem_after_store.
    (*        : check's shadow (lbu, beqz); s6 := s5, s5 := t5; a0 := check; a2 := 2; jal crc32 (hb_crcA) *)
    zs. zs. zs. if_true.
    zs. zs. zs. zs.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        lazymatch goal with H : rw_cells asegs mc (ix_Fr X + 32) (C1 ?b0 :: C1 ?b1 :: ?rest) |- _ =>
          pose proof (hb_bytes2 mc (ix_Fr X + 32) b0 b1 rest H) as BY2;
          eapply (hb_crcA RT AF Σ X mc (is_check s) [b0; b1]);
          [ exact XO | exact HS | exact (AM2 mc MU WM) | assumption
          | first [assumption| exact STK| eapply stk_wmono'; [exact STK| exact WM]]
          | first [exact FSH| assumption]
          | exact BY2 | cbn; lia | lia ] end end. }
    cbv beta. intros ms2 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MUb & WMb & MI2 & STK2).
    rewrite ?EUB in MUb, STK2. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_inflate + 0x1f20)%Z)) by lia.
    lazymatch type of MUb with munch _ ?mc _ => transport_after_call_fast asegs mc m2 MUb WMb end. clear MUb WMb.
    (* the crc as the model's wrap8 list, by a rewrite (never by conversion: W5N Zn_infl_a_exlen's note) *)
    lazymatch goal with |- context [crc32_upd ?k ?l] =>
      replace (crc32_upd k l) with (crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
        by (cbn [map]; rewrite !byte_wrap8A; reflexivity) end.
    (*        : check's shadow; s10 := 0, s3 := 0 (INITBITS); sd a0 (check := crc) *)
    zs. zs. if_true.
    zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
    zs. clear XOS XSEP.
    (* the 9 reloads (       ..       );        : mode's shadow, mode := EXTRA *)
    zs. zs. zs. zs. zs. zs. zs.
    zs. zs. if_true. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
    zs. clear XOS XSEP.
    lazymatch goal with H : rw_cells asegs _ (ix_Fr X + 32) (C1 _ :: C1 _ :: _) |- _ => hb_merge_in H end.
    change (is_check (iset_length s (wrap32 (ir_hold r)))) with (is_check s).
    assert (EC : forall k l, icrc32_upd k l = crc32_upd k l) by reflexivity. rewrite !EC.
    assert (CKR : 0 <= crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] < 2^32).
    { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros
      b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_rangeA. }
    eapply (exA_core RT AF X _ c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPk_intro; ired; try reflexivity; [| exact (AM2 _ MU WM)].
      (*        's cure (headgzA): hide the disjunctions the group transports do not read, move every group to m2,
         then the window and the fake frame by lia over their own facts, then the K-level close *)
      repeat match goal with Hs : hide (ix_Fr X + 64 <= _ \/ _) |- _ => unfold hide in Hs end.
      unfold hide in Pi.
      pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO].
      pose proof (xo_laysep _ XO) as XSEP.
      repeat match goal with Hs : _ <= shad (ix_Fr X) \/ _ |- _ => apply (id : _ -> hide _) in Hs end.
      destruct XFr as (XFr1 & XFr2 & XFr3 & XFr4 & XFr5 & XFr6 & XFr7). apply (id : _ -> hide _) in XFr4.
      destruct XSEP as (XSEP1 & XSEP2 & XSEP3). apply (id : _ -> hide _) in XSEP2. apply (id : _ -> hide _) in XSEP3.
      itr_groupsA MU WM.
      lazymatch goal with |- IMEMK _ _ ?m1 =>
      lazymatch type of MU with munch ?W m m1 =>
        apply (iwin_munch asegs m m1 (ix_L X) _ W) in GW; [| exact MU |];
        [| intros NEw; pose proof (Pwin NEw) as HASW; unfold iwsz; rewrite Pwb, ixP_wb; cbn [disjoint_from];
           repeat (match goal with |- _ /\ _ => split end); try exact I; try zsepA; try isep;
           pose proof (XFr7 HASW) as XFrW; assert (P2W : 0 <= 2 ^ ix_wb X) by (apply Z.pow_nonneg; lia);
           clear - XFrW P2W; lia ];
        assert (FAK2 : ifake X m1);
        [ eapply ifake_munch_hb; [exact FAK| exact MU| exact WM| | eexists; eassumption];
          unfold hide in XFr4; repeat match goal with Hs : hide (_ <= shad (ix_Fr X) \/ _) |- _ => unfold hide in Hs end;
          clear - XSt XLay XAs XNo XFr1 XFr2 XFr3 XFr4 XFr5 XFr6 SRF FSS FSA LOWSH; maW_cases; split; lia
        | hk_close RT AF X Σ m m1 MU WM XO HS HA FAK2 ]
      end end.
    + unfold hhome; hred; repeat split; ireg.
    + hred; ireg.
    + exact XO0.
    + exact HS.
    + exact REGS0.
    + unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| cbn [is_check iset_mode iset_check iset_length]; exact CKR| reflexivity..| exact Pisr].
    + reflexivity.
    + cbn [is_length iset_mode iset_check iset_length]. exact W32R.
Qed.
Definition PC_EL_SK : Z := (symaddr (Symbols.Asan.s_inflate + 0xa8c)%Z).
Definition PC_EL_P0 : Z := (symaddr (Symbols.Asan.s_inflate + 0x1078)%Z).

(** FEXTRA off, past the flags test (       ; OS's tail joins here too): the head pointer's shadow, state->head is
    NULL, mode := EXTRA (       ), into EXTRA at the same registers *)
Lemma elA_skip0 : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_EL_SK q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> Zg_infl_defs.GZF (is_flags s) ->
  0 <= is_length s < 2^32 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_EXTRA (mkW (iset_mode s EXTRA) c r)) ms' /\ LINV X (wof (arm_EXTRA (mkW (iset_mode s EXTRA) c r)))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP HM GZF HLEN.
  pose proof XO as XO0. pose proof HREGS as HREGS0.
  pose proof HP as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear Pw P4 P5 PHW PFB.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  apply (id : _ -> hide _) in RH.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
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
  unfold PC_EL_SK.
  zs. zs. zs. zs. if_true.
  zs. zs. rewrite Phd. if_false.
  zs.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zs. zs. if_true. zs. zs.
  zs. clear SEPNI SEPNO XOS XIS XSEP.
  eapply (exA_core RT AF X (iset_mode s EXTRA) c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
  + eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemk RT AF m c| exact (AM _ MU WM)].
  + unfold hhome; hred; repeat split; ireg.
  + hred; ireg.
  + exact XO0.
  + exact HS.
  + exact HREGS0.
  + unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
      | right; right; exact GZF| exact P6| reflexivity..| exact Pisr].
  + reflexivity.
  + cbn [is_length iset_mode]. exact HLEN.
Qed.

(** FEXTRA off from the arm's entry (       ): the flags' shadow, lwu flags, and 1024, bnez not taken *)
Lemma elA_skip : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_EXLEN q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> Zg_infl_defs.GZF (is_flags s) ->
  0 <= is_length s < 2^32 -> Z.land (is_flags s) 1024 = 0 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_EXTRA (mkW (iset_mode s EXTRA) c r)) ms' /\ LINV X (wof (arm_EXTRA (mkW (iset_mode s EXTRA) c r)))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP HM GZF HLEN F0.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_EXLEN.
  zs. zs. zs. zs.
  if_true. zs. zs. zs.
  assert (GZ : 0 < is_flags s < 65536) by exact (proj1 GZF).
  assert (EZ : bv_unsigned (zx32 (wz (is_flags s))) = is_flags s).
  { unfold zx32. rewrite (unsigned_lit (is_flags s)) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. }
  rewrite ?EZ. br_false.
  unfold hide in RH.
  eapply (elA_skip0 X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]
    | unfold hhome; hred; repeat split; reflexivity | hred; reflexivity
    | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact GZF | exact HLEN ].
Qed.

(** FEXTRA on with bits < 16, from         (EXLEN's own bltu, or OS's tail): the NEEDBITS 16 loop *)
Lemma elA_lp0 : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_EL_P0 q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) -> h12 q = zx32 (wz (is_flags s)) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> ir_bits r < 16 ->
  evt asegs (NBGk RT X Σ s c (NEEDBITS 16 (mkW s c r)) PC_EL_J (ELQ X (zx32 (wz (is_flags s))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 E12 XO HS HREGS HP HB.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h12 h26] in E12, E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input] in Pin, Pin1.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  unfold PC_EL_P0.
  zs. zs. zs.
  rewrite Zg_infl_defs.NB_top.
  eapply (elA_loop 8%nat X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]
    | unfold hhome; hred; repeat split; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity
    | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

(** after the NEEDBITS 16 loop: leave, or the tail (elA_tail) *)
Lemma elA_after : forall X s c r Σ ms,
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 ->
  Z.land (is_flags s) 1024 <> 0 ->
  NBGk RT X Σ s c (NEEDBITS 16 (mkW s c r)) PC_EL_J (ELQ X (zx32 (wz (is_flags s)))) ms ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r Σ ms XO HS HREGS HP HM HLEN F1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_EXLEN_leave s c r _ F1 EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
      eapply Zg_infl_defs.PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]. }
  rewrite (arm_EXLEN_run s c r r1 F1 EN).
  destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & _).
  assert (HP1 : PATGz X (mkW s c r1)) by (eapply Zg_infl_defs.PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]).
  exact (elA_tail X s c r1 Σ q1 ms HJ HQ1 XO HS HREGS1 HP1 HM HLEN HB16).
Qed.

(** FEXTRA on from         (OS's tail) *)
Lemma elA_on0 : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_EL_P0 q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) -> h12 q = zx32 (wz (is_flags s)) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 ->
  Z.land (is_flags s) 1024 <> 0 -> ir_bits r < 16 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HH E26 E12 XO HS HREGS HP HM HLEN F1 HB.
  eapply evt_cut; [exact (elA_lp0 X s c r Σ q ms HL HH E26 E12 XO HS HREGS HP HB)|].
  intros ms1 HNB. exact (elA_after X s c r Σ ms1 XO HS HREGS HP HM HLEN F1 HNB).
Qed.

Lemma elA_core : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_EXLEN q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HH E26 XO HS HREGS HP HM HLEN.
  pose proof HP as (_ & _ & _ & _ & P5 & _). cbn [w_s w_c w_r] in P5.
  assert (GZ : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  destruct (Z.eqb_spec (Z.land (is_flags s) 1024) 0) as [F0|F1].
  - rewrite (arm_EXLEN_skip_run s c r F0). exact (elA_skip X s c r Σ q ms HL HH E26 XO HS HREGS HP HM GZ HLEN F0).
  - eapply evt_cut; [exact (elA_nbh X s c r Σ q ms HL HH E26 XO HS HREGS HP GZ F1)|].
    intros ms1 HNB. exact (elA_after X s c r Σ ms1 XO HS HREGS HP HM HLEN F1 HNB).
Qed.

Lemma arm_EXLEN_okzA : forall flush, arm_stmtzA RT flush EXLEN PC_EXLEN arm_EXLEN.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  unfold arm_entry in HL.
  destruct (ILOOPh_of_ILOOP RT X (mkW s c r) Σ PC_EXLEN _ _ _ _ ms HL) as (q & HQ & _ & _ & _ & E26 & HH).
  exact (elA_core X s c r Σ q ms (ILOOPk_of_ILOOPh RT _ _ _ _ _ _ HQ) HH E26 XO HS HREGS HP HM HLEN).
Qed.
End A_EXLEN.
