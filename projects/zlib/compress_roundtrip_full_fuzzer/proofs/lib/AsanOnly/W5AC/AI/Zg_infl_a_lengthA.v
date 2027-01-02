(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lengthA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lengthA.v, source md5
  *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LIT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENGTH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.Z.RefInflateA_HDR.   (* [N6a] r00,
  qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_gz_pure.   (* [N6a]
  lgz_res, arm_LENGTH_gz *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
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
Section A_LENGTH.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** [N6a] LENGTH's skip, the model's arm_LENGTH_skip: wrap 0 (raw), or wrap 5..7 with flags 0 (zlib). The code (rt131
    ASan): wrap's shadow and load (       ..       ), bnez to the flags test (       ), else DONE (       ); flags'
    shadow and load (..       ), bnez to the trailer (       ), else DONE; DONE stores the mode and leaves (       ).
    c14's text was this at wrap 5 only. *)
Lemma lengthA_skip : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_LENGTH x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = LENGTH -> (is_wrap s = 0 \/ (5 <= is_wrap s <= 7 /\ is_flags s = 0)) ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM SK.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_LENGTH_skip s c r ltac:(destruct SK as [E|(_ & E)]; [left| right]; exact E)). unfold done_w.
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold LENGTH; lia).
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
  zhide.
  unfold PC_LENGTH.
  destruct SK as [W0|(WR & F0)].
  -
    rewrite W0 in GA.
    zs. zs. zs. zs. zs. if_true. zs. zs. if_false. zs.

    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs. zs. zs. zs. if_true.
    apply evt_done. split.
    + cbn [IPOST]. eapply ILEAVE_intro; unfold iset_mode, irset_ret; ired; try reflexivity; try ireg.
      * eapply (IMEML_of_IMEM X (iset_mode s DONE) c r); [| reflexivity..]. ma_close_imem RT AF m c.
      * exact (AM _ MU WM).
    + cbn [wof]. unfold hide in Pisr. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.
  -
    rewrite F0 in GA.
    zs. zs. zs. zs. zs. if_true. zs. zs. br_true.
    zs. zs. zs. zs. if_true. zs. zs. if_false. zs.

    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs. zs. zs. zs. if_true.
    apply evt_done. split.
    + cbn [IPOST]. eapply ILEAVE_intro; unfold iset_mode, irset_ret; ired; try reflexivity; try ireg.
      * eapply (IMEML_of_IMEM X (iset_mode s DONE) c r); [| reflexivity..]. ma_close_imem RT AF m c.
      * exact (AM _ MU WM).
    + cbn [wof]. unfold hide in Pisr. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.
Qed.

(** [N6a] LENGTH at a gzip stream (wrap 5..7, flags GZF): NEEDBITS 32 (       ..       ; the loop's head        :
    a1 = a4 = next, a5 = bits, a3 := old bits, s5 := next + 1), then the trailer's length check from        : wrap & 4
    (a2 kept from        ), total's low 32 bits (lwu at state + 40) against hold (s10); BAD (       : strm->msg, frame
    next, then        : mode := BAD, the dispatch) or INITBITS (       ) and DONE. The A twin of plain       
    Zg_infl_a_check length_loop / length_nb32 / length_gz_tail / arm_LENGTH_gz_ok. *)
Definition PC_LEN_L : Z := 0xa15b8.
Definition PC_LEN_P : Z := 0xa15d4.
Definition PC_LEN_J : Z := 0xa1610.

Definition LNQ (X : ictx) (s : inflate_state) (r1 : iregs) (q : iscrh) : Prop :=
  h12 q = wz (is_wrap s) /\ h26 q = wz (il_NI (ix_L X) + ir_next r1) /\ hhome X r1 q.

Lemma lengthA_loop : forall f X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LEN_L q ms -> hhome X r q ->
  h11 q = wz (il_NI (ix_L X) + ir_next r) -> h14 q = wz (il_NI (ix_L X) + ir_next r) -> h15 q = wz (ir_bits r) ->
  h12 q = wz (is_wrap s) -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt asegs (NBGk RT X Σ s c (NEEDBITS_k f 32 (mkW s c r)) PC_LEN_J (LNQ X s)) ms.
Proof.
  induction f as [|f IH]; intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E11 E14 E15 E12 E26 XO HS HREGS Pin Pin1 HB Hf.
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
  zhide. unfold PC_LEN_L.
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
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LEN_P) fc rv mm ro)) end).
  { intros y15 y16. unfold PC_LEN_P. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. zs. clear RD. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia.
      eapply IH; [ eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| symmetry; assumption..]| exact HA]
                 | unfold hhome; hred; rewrite E2, E5, E6, E4; repeat split; ireg
                 | hred; rewrite E22; ireg | hred; rewrite E22; ireg | hred; rewrite E6; ireg | hred; reflexivity | hred; rewrite E22; ireg
                 | exact XO | exact HS | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 32 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| symmetry; assumption..]| exact HA].
      -- unfold LNQ, hhome. hred. rewrite E22, E2, E5, E6, E4. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

(* [N6a] from any entry at PC_LENGTH with the home registers and next in s5: the arm's dispatch entry, and CHECK's
   fall-through into LENGTH (        ..        ) *)
Lemma lengthA_nbh : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LENGTH q ms -> hhome X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 5 <= is_wrap s <= 7 -> 0 < is_flags s < 65536 ->
  evt asegs (NBGk RT X Σ s c (NEEDBITS 32 (mkW s c r)) PC_LEN_J (LNQ X s)) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP WR FR.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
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
    + eapply ILOOPk_intro; try reflexivity; [exact (IMEMK_of_IMEM _ _ _ HMEM)| exact HA].
    + unfold LNQ, hhome. hred. repeat split; reflexivity.
  -
    zs. zs. zs.
    rewrite Zg_infl_defs.NB_top. unfold hide in RH.
    eapply (lengthA_loop 8%nat X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPk_intro; try reflexivity; [exact (IMEMK_of_IMEM _ _ _ HMEM)| exact HA]
      | unfold hhome; hred; repeat split; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity
      | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Lemma lengthA_gz_tail : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LEN_J q ms -> LNQ X s r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 5 <= is_wrap s <= 7 -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  32 <= ir_bits r ->
  evt asegs (fun ms' => IPOST RT X Σ (lgz_res s c r) ms' /\ PATG X (wof (lgz_res s c r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP WR GZ HB32.
  destruct HL as (m & -> & HMEM & HA).
  unfold LNQ, hhome in HQ. hred_in HQ. destruct HQ as (E12 & E26 & E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *. clear HMEM.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (left; right; exact GZ).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  assert (WL4m : Z.land (Z.land (is_wrap s) 18446744073709551615) 4 = 4) by (assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia; destruct Hw as [E|[E|E]]; rewrite E; reflexivity).
  assert (ET : bv_unsigned (wz (is_total s)) mod 2 ^ 32 = Z.land (is_total s) 4294967295).
  { rewrite Z_to_bv_unsigned. change (bv_wrap 64 (is_total s)) with (is_total s mod 2^64).
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
    rewrite (Z.mod_eq (is_total s) (2^64)) by lia.
    replace (is_total s - 2 ^ 64 * (is_total s / 2 ^ 64)) with (is_total s + (- (2^32 * (is_total s / 2^64))) * 2^32) by ring.
    rewrite Z.mod_add by lia. reflexivity. }
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear Rin Pfl PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  unfold lgz_res. rewrite WL4. change (negb (4 =? 0)) with true. cbn [andb].
  zhide.
  unfold PC_LEN_J.
  zs. rewrite ?WL4m, ?WL4. zs. br_true.
  zs. zs. zs. zs. zs. if_true.
  (* [A14] g-residue 11-11: state->total is at +48 at 1.4 (1.3.1 +40); the field map skipped rd_subA's offset *)
  rd_subA GA 48%nat 0%nat 4%nat. zs. clear RD.
  zs. br_cases K.
  -
    replace (ir_hold r =? Z.land (is_total s) 4294967295) with false by (symmetry; apply Z.eqb_neq; rewrite <- ET; exact K). cbn [negb].
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
    zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs.
    zs. zs. if_false. zs.
    zs. zs. zs. clear SEPNI SEPNO XOS XIS XSEP.
    apply evt_done. split.
    + cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      ma_close_imem RT AF m c.
    + cbn [wof]. unfold hide in Pisr. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.
  -
    replace (ir_hold r =? Z.land (is_total s) 4294967295) with true by (symmetry; apply Z.eqb_eq; rewrite <- ET; exact K). cbn [negb].
    unfold done_w, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.Z.RefInflateA_HDR.r00.
    zs. zs. zs.
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs. zs. zs. zs. if_true.
    apply evt_done. split.
    + cbn [IPOST]. eapply ILEAVE_intro; unfold iset_mode, irset_ret, irset_bits, irset_hold; ired; try reflexivity; try ireg.
      * eapply (IMEML_of_IMEMK X (iset_mode s DONE) c r); [| reflexivity..]. ma_close_imemk RT AF m c.   (* [N6a] the frame's next is r0's (IMEMK) *)
      * exact (AM _ MU WM).
    + cbn [wof]. unfold hide in Pisr. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.
Qed.

Lemma lengthA_gzh : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LENGTH q ms -> hhome X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 5 <= is_wrap s <= 7 -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HH E26 XO HS HREGS HP WR GZ.
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & _).
  rewrite (arm_LENGTH_gz s c r ltac:(lia) ltac:(lia)).
  eapply evt_cut; [exact (lengthA_nbh X s c r Σ q ms HL HH E26 XO HS HREGS HP WR GZ1)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c r r1 HP HPL). }
  rewrite EN.
  destruct (Zg_infl_defs.NBG_run_facts c 32 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB32 & _).
  assert (HP1 : PATG X (mkW s c r1)) by (exact (PATG_pulledA X s c r r1 HP HPL)).
  exact (lengthA_gz_tail X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 WR GZ HB32).
Qed.

Lemma lengthA_gz : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_LENGTH x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> PATG X (mkW s c r) ->
  is_mode s = LENGTH -> 5 <= is_wrap s <= 7 -> Zg_infl_defs.GZS (is_flags s) (is_check s) ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HW HP HM WR GZ.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  unfold arm_entry in HL.
  destruct (ILOOPh_of_ILOOP RT X (mkW s c r) Σ PC_LENGTH _ _ _ _ ms HL) as (q & HQ & _ & _ & _ & E26 & HH).
  exact (lengthA_gzh X s c r Σ q ms HQ HH E26 XO HS HREGS HP WR GZ).
Qed.

(** [N6a] LENGTH at every wrap / flags PATG allows: raw (wrap 0), zlib (flags 0) and gzip (GZF) *)
Lemma arm_LENGTH_okG : forall flush, arm_stmtg RT flush LENGTH PC_LENGTH arm_LENGTH.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HP as (Pw & _ & _ & Pfl & Pgz & _). cbn [w_s w_c w_r] in Pw, Pfl, Pgz.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  destruct Pw as [W0|WR].
  - exact (lengthA_skip X s c r Σ x11 x12 ms HL XO HS HW HP HM (or_introl W0)).
  - assert (WR' : 5 <= is_wrap s <= 7) by (destruct WR as [E|[E|E]]; lia).
    destruct Pf0 as [[F0|GZ]|(W0 & _)].
    + exact (lengthA_skip X s c r Σ x11 x12 ms HL XO HS HW HP HM (or_intror (conj WR' F0))).
    + exact (lengthA_gz X s c r Σ x11 x12 ms HL XO HS HW HP HM WR' GZ).
    + exfalso. lia.
Qed.
End A_LENGTH.
