(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lenlensA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lenlensA.v, source md5
  , mover md5                                  *)
(* reloc-w5rta f7fcb49222173d4a3b0302d0589a3bf4 *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.P.Z_infl_a_lenlens1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_c_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ItableModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_TABLE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENLENS2.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_matchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_tableA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_lenlens1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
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
Import Z_infl_c_pure Z_infl_c_tab.

Definition PC_LL2_B : Z := 0xa0634.
Definition PC_LL2_O : Z := 0xa0644.
Definition PC_LL2_X : Z := 0xa06a0.
Definition PC_LL_CALL : Z := 0xa06bc.
Definition PC_LL_RET : Z := 0xa073c.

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
Section A_LENLENS2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(* [A14] g-residue 11-11: the 1.4 registers of LL2 (       ) and the call set-up, read off the 1.4 code:
   LL2 loads a3 = &next (slot 96), t0 = codes (slot 80), a1 = &lencode (184), a0 = &distcode (192) once; the loop keeps
   the order pointer in a0 and a7, i + 1 in a4, the mask in a2; t2 = lens, t1 = &have, s7 = its shadow and s10 = next
   stay from LL1; the homes ra / t5 / t3 / t6 and bits / have / hold / left stay; a0 is not home here *)
Definition HC2 (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h13 q = wz (il_As (ix_L X) + 160) /\ h5 q = wz (il_As (ix_L X) + 1384) /\ h7 q = wz (il_As (ix_L X) + 168)
  /\ h6 q = wz (il_As (ix_L X) + 156) /\ h23 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB) /\ h26 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h1 q = wz (il_As (ix_L X) + 8) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) /\ h28 q = wz (il_As (ix_L X) + 28)
  /\ h31 q = wz (il_As (ix_L X) + 108)
  /\ h19 q = wz (ir_bits r) /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h29 q = wz (ir_left r).

Definition HC (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h10 q = wz (il_As (ix_L X) + 128) /\ h11 q = wz (il_As (ix_L X) + 120) /\ HC2 X r q.

Definition L2B (X : ictx) (r : iregs) (i : Z) (q : iscrh) : Prop :=
  h10 q = wz (ZA_ORDER + 2 * i) /\ h17 q = wz (ZA_ORDER + 2 * i) /\ h14 q = wz (i + 1) /\ h12 q = wz 4294967295
  /\ HC2 X r q.

Lemma llA2_pre : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL2 q ms -> LL2Q X s r q -> ix_ok X -> 0 <= is_have s <= 19 ->
  evt asegs (fun ms' => exists q',
     if is_have s <? 19 then ILOOPk RT X (mkW s c r) Σ PC_LL2_B q' ms' /\ L2B X r (is_have s) q'
     else ILOOPk RT X (mkW s c r) Σ PC_LL_CALL q' ms' /\ HC X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO RH.
  unfold LL2Q, hhome7 in HQ. hred_in HQ. destruct HQ as ((E1 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29) & E7 & E13 & E6 & E26 & E26n).
  subst. destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & _). unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_LL2.
  zs. zs. zs. zs. zs. zs. zs. br_cases K.
  - replace (is_have s <? 19) with false by (symmetry; apply Z.ltb_ge; lia).
    apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]|]. unfold HC, HC2. hred. repeat split; reflexivity.
  - replace (is_have s <? 19) with true by (symmetry; apply Z.ltb_lt; lia).
    zs. zs. zs. zs. zs. zs. zs. zs. zs.
    rewrite !(Z.shiftl_mul_pow2 (is_have s) 1) by lia. change (2 ^ 1) with 2.
    apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]|].
    unfold L2B, HC2. hred. unfold ZA_ORDER. repeat split; try reflexivity; ireg.
Qed.

Lemma llA2_body : forall X s c r Σ i q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL2_B q ms -> L2B X r i q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> arr_len (is_lens s) = 320 -> 0 <= i < 19 ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists q',
     if i + 1 =? 19
     then ILOOPk RT X (mkW (iset_lens s (arr_set (is_lens s) (arr_get order_a i) 0)) c r) Σ PC_LL2_X q' ms' /\ HC2 X r q'
     else ILOOPk RT X (mkW (iset_lens s (arr_set (is_lens s) (arr_get order_a i) 0)) c r) Σ PC_LL2_B q' ms' /\ L2B X r (i + 1) q') ms.
Proof.
  intros X s c r Σ i [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP LL Ri RPUT.
  unfold L2B, HC2 in HQ. hred_in HQ. destruct HQ as (E10 & E17 & E14 & E12 & (E13 & E5 & E7 & E6 & E23 & E26 & E1 & E30 & E28 & E31 & E19 & E27 & E20 & E29)).
  subst. destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ll_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ll_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ll_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_llW RT X Σ XO HS)]. }
  unfold ll_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold ilens, u16arr in Gl. pose proof (av16_zlength (is_lens s) 320 ltac:(lia)) as L16.
  pose proof (order_lt19 i ltac:(lia)) as ROR. set (od := arr_get order_a i) in *.
  zhide. unfold PC_LL2_B. unfold ZA_ORDER in *.
  destruct (order_granule RT AF Σ m i HA ltac:(lia)) as (b & RD & BB & SHOK). unfold ZA_ORDER in RD, SHOK.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y11 y15 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 x12 x13 x14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LL2_O) fc rv mm ro)) end).
  { intros y11 y15. unfold PC_LL2_O.
    pose proof (order_rdA m i (wa (ZA_ORDER + 2 * i)) MI ltac:(lia) eq_refl) as RD. fold od in RD. unfold ZA_ORDER in RD.
    zs. rewrite (zx16_small od) by lia. clear RD.
    zs. replace (od ≪ 1) with (2 * od) by (rewrite Z.shiftl_mul_pow2 by lia; lia). zs.
    zs. zs. zs. zs. if_false.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
    st16 Gl (is_lens s) 320 (il_As (ix_L X) + 168) od 0 ltac:(reflexivity).
    clear XOS XSEP.
    zs. rewrite (Z.land_ones (i + 1) 32 ltac:(lia)) || (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia). rewrite (Z.mod_small (i + 1)) by lia.
    zs. zs. zs. zs.
    assert (ARR' : iarrs (iset_lens s (arr_set (is_lens s) od 0))) by (unfold iarrs in *; ired; rewrite ?arr_len_set; exact ARR).
    clear ARR. rename ARR' into ARR.
    zs. br_cases K.
    - replace (i + 1 =? 19) with false by (symmetry; apply Z.eqb_neq; lia).
      apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
      2:{ unfold L2B, HC2, ZA_ORDER. hred. repeat split; try reflexivity; ireg. }
      unfold iset_lens; ired. ma_close_imemk RT AF m c.
    - replace (i + 1 =? 19) with true by (symmetry; apply Z.eqb_eq; lia).
      zs. apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
      2:{ unfold HC2. hred. repeat split; try reflexivity; ireg. }
      unfold iset_lens; ired. ma_close_imemk RT AF m c. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs. zs.
    replace (Z.land (146432 + 2 * i) 7) with ((146432 + 2 * i) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma zlens_19 : forall n a, zlens n a 19 = a.
Proof. intros [|n] a; reflexivity. Qed.

Lemma llA2_loop : forall n X s c r Σ i q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL2_B q ms -> L2B X r i q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> arr_len (is_lens s) = 320 -> 0 <= i < 19 -> 19 - i <= Z.of_nat n ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists q', ILOOPk RT X (mkW (iset_lens s (zlens n (is_lens s) i)) c r) Σ PC_LL2_X q' ms' /\ HC2 X r q') ms.
Proof.
  induction n as [|n IH]; intros X s c r Σ i q ms HL HQ XO HS HP LL Ri Rn RPUT; [cbn [Z.of_nat] in Rn; lia|].
  cbn [zlens]. replace (i <? 19) with true by (symmetry; apply Z.ltb_lt; lia).
  eapply evt_cut; [exact (llA2_body X s c r Σ i q ms HL HQ XO HS HP LL Ri RPUT)|].
  intros ms1 (q1 & H1).
  destruct (Z.eqb_spec (i + 1) 19) as [E|NE].
  - rewrite E, zlens_19. apply evt_done. exists q1. exact H1.
  - destruct H1 as (H1 & HQ1).
    refine (IH X (iset_lens s (arr_set (is_lens s) (arr_get order_a i) 0)) c r Σ (i + 1) q1 ms1 H1 HQ1 XO HS _ _ _ _ RPUT).
    + exact HP.
    + cbn [is_lens iset_lens]. rewrite arr_len_set. exact LL.
    + lia.
    + rewrite Nat2Z.inj_succ in Rn. lia.
Qed.

Lemma llA2_exit : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL2_X q ms -> HC2 X r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists q', ILOOPk RT X (mkW (iset_have s 19) c r) Σ PC_LL_CALL q' ms' /\ HC X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP RPUT.
  unfold HC2 in HQ. hred_in HQ. destruct HQ as (E13 & E5 & E7 & E6 & E23 & E26 & E1 & E30 & E28 & E31 & E19 & E27 & E20 & E29).
  subst. destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide. unfold PC_LL2_X.
  zs. zs. if_true. zs.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.
    clear XOS XSEP.
  (* [A14] 1.4 reloads both table pointers here: ld a1,184(s1); ld a0,192(s1) *)
  zs. zs.
  apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold HC, HC2. hred. repeat split; try reflexivity; ireg. }
  unfold iset_have; ired. ma_close_imemk RT AF m c.
Qed.

Lemma llA2_walk : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL2 q ms -> LL2Q X s r q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> arr_len (is_lens s) = 320 -> 0 <= is_have s <= 19 ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists q', ILOOPk RT X (mkW (ll2 19 s) c r) Σ PC_LL_CALL q' ms' /\ HC X r q') ms.
Proof.
  intros X s c r Σ q ms HL HQ XO HS HP LL RH RPUT.
  eapply evt_cut; [exact (llA2_pre X s c r Σ q ms HL HQ XO RH)|]. intros ms1 (q1 & H1).
  destruct (Z.ltb_spec (is_have s) 19) as [LT|GE].
  - destruct H1 as (H1 & HQ1).
    rewrite (ll2_zlens 19 s) by (cbn; lia).
    eapply evt_cut; [exact (llA2_loop 19 X s c r Σ (is_have s) q1 ms1 H1 HQ1 XO HS HP LL ltac:(lia) ltac:(cbn; lia) RPUT)|].
    intros ms2 (q2 & H2 & HQ2).
    exact (llA2_exit X _ c r Σ q2 ms2 H2 HQ2 XO HS HP RPUT).
  - rewrite ll2_stop by lia. apply evt_done. exists q1. exact H1.
Qed.

(* [A14] g-residue 11-11: zlib 1.4 sets state->distcode with lencode (                   ); the model's ll_tab has it *)
Definition ll_pre (s : inflate_state) : inflate_state := iset_lenbits (iset_lencode (iset_distcode (iset_next s 0) (CDyn 0)) (CDyn 0)) 7.

(* [A14] the 1.4 register file at inflate_table's entry (jal at        ): ra = the return pc, t0 = codes, t1 = &have,
   t2 = lens, a0..a5 the six arguments, s6 = left (mv s6,t4), s7 = shadow(&have), s10 = next, and the homes *)
Definition LLCALL_st (X : ictx) (r : iregs) (x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_LL_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (wz (il_As (ix_L X) + 1384)) (wz (il_As (ix_L X) + 156)) (wz (il_As (ix_L X) + 168))
          (ix_sp X) (wz (ix_spb X))
          (wz 0) (wz (il_As (ix_L X) + 168)) (wz 19) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 136)) (wz (il_As (ix_L X) + 808)) x16 x17
          (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB)
          (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (il_NI (ix_L X) + ir_next r))
          (wz (ir_have r))
          (wz (il_As (ix_L X) + 28)) (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) (wz (il_As (ix_L X) + 108)))
     F (wz ZA_INFLATE_TABLE) fc None m (seg_rom asegs).

Lemma llA_callpre : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL_CALL q ms -> HC X r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists x16 x17 F (fc : fcsr0) m', ms' = LLCALL_st X r x16 x17 F fc m' /\ IMEMK X (mkW (ll_pre s) c r) m' /\ ART RT Σ m') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP RPUT.
  unfold HC, HC2 in HQ. hred_in HQ. destruct HQ as (E10 & E11 & (E13 & E5 & E7 & E6 & E23 & E26 & E1 & E30 & E28 & E31 & E19 & E27 & E20 & E29)).
  subst. destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide. unfold PC_LL_CALL.
  (* [A14] 1.4: four checked stores, next / distcode / lencode / lenbits, then the six argument moves and the jal *)
  zs. zs. zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.
  zs. zs. zs. zs. if_true. zs.
  zs. zs. zs. zs. if_true. zs. zs.
  zs. zs. zs. zs. zs. if_true. zs. zs. clear XOS XSEP.
  zs. zs. zs. zs. zs.
  apply evt_done. do 5 eexists. split; [reflexivity|]. split; [| exact (AM _ MU WM)].
  unfold ll_pre. unfold iset_lenbits; ired. unfold iset_lencode; ired. unfold iset_distcode; ired. unfold iset_next; ired. ma_close_imemk RT AF m c.
  all: try (cbn [cp_addr]; f_equal; lia).
Qed.

(* [A14] at the return: the callee-saved s0..s11 of LLCALL_st, the rest whatever the callee left *)
Definition LLRET_st (X : ictx) (r : iregs) (v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_LL_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_sp X) (wz (ix_spb X)) v a1 a2 a3 a4 a5 a6 a7 (wz (il_S (ix_L X)))
          (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB) (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)) (wz (shad (ix_Fr X)))
          (wz (ix_Fr X)) (wz (il_NI (ix_L X) + ir_next r)) (wz (ir_have r)) t3 t4 t5 t6)
     F (wz PC_LL_RET) fc None m (seg_rom asegs).

Lemma llA_after : forall X s3 c r Σ ret t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (fc : fcsr0) m,
  ix_ok X -> IΣ RT X Σ -> IMEMK X (mkW s3 c r) m -> ART RT Σ m -> (is_window_blk s3 <> None -> ix_hasw X = true) ->
  (is_window_blk s3 <> None -> is_wbits s3 = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) -> (ret = 0 \/ ret = 1 \/ ret = -1) ->
  evt asegs (fun ms' =>
    if negb (ret =? 0)
    then exists x11 x12 x23 x26, ILOOP RT X (mkW (iset_mode s3 BAD) (icset_msg c MSG_invalid_code_lengths_set) (irset_ret r ret)) Σ PC_DISPATCH x11 x12 x23 x26 ms'
    else exists q', ILOOPk RT X (mkW (iset_mode (iset_have s3 0) CODELENS) c (irset_ret r ret)) Σ PC_CODELENS q' ms' /\ CLE X (irset_ret r ret) q')
   (LLRET_st X r (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros X s3 c r Σ ret t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m XO HS HMEM HA Pwin Pwbw RPUT RRET. unfold LLRET_st.
  pose proof HMEM as ((r9 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  assert (RM : 0 <= ret mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  zhide. unfold PC_LL_RET.
  zs. br_cases K.
  -
    assert (R0 : ret = 0) by (destruct RRET as [R|[R|R]]; rewrite R in K; [exact R| |]; exfalso; revert K; clear; intros K; cbv in K; lia).
    subst ret. cbn [Z.eqb negb].
    zs. zs. zs. zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.
    zs. zs. if_true. zs. zs. zs. zs. clear XOS XSEP.
    apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLE. hred. ired. repeat split; try reflexivity; ireg. }
    unfold iset_mode; ired. unfold iset_have; ired. unfold irset_ret; ired. ma_close_imemk RT AF m c.
  -
    assert (R1 : (ret =? 0) = false) by (apply Z.eqb_neq; intros R; rewrite R in K; apply K; reflexivity). rewrite R1. cbn [negb].
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true. zs. zs. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.
      clear XOS XSEP. zs.
    apply evt_done. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold irset_ret; ired. ma_close_imem RT AF m c.
Qed.
Section LLcall.
Variable flush : Z.
Hypothesis CLCORE : codelens_coreG RT flush.
Hypothesis ITAB : inflate_table_cpsA RT.

Local Ltac ul2 := unfold ZA_ITAB_STACK, RT_STACK, STACK_WIN, USTACK_TOP in *; lia.

Lemma llA_call : forall X s c r Σ PMc x16 x17 F (fc : fcsr0) m ret tbl nxt lb wk,
  vmgrow_stable PMc -> mat_stable PMc -> ix_ok X -> IΣ RT X Σ ->
  IMEMK X (mkW (ll_pre s) c r) m -> ART RT Σ m -> 0 <= rt_credit RT Σ ->
  (is_window_blk s <> None -> ix_hasw X = true) ->
  (is_window_blk s <> None -> is_wbits s = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) = (ret, tbl, nxt, lb, wk) ->
  it_safe CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) = true -> ATY s -> (forall i, 0 <= i < 19 -> arr_get (is_lens s) i <= 15) ->
  cps asegs (ASTA RT Σ PMc (eq (LLCALL_st X r x16 x17 F fc m)))
    (fun cf => exists Σ1, za_same RT Σ Σ1 0 /\ ASTA RT Σ1 PMc (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' (fc' : fcsr0) m',
         ms' = LLRET_st X r (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m'
         /\ IMEMK X (mkW (ll_tab s tbl nxt lb wk) c r) m' /\ ART RT Σ1 m') cf).
Proof.
  intros X s c r Σ PMc x16 x17 F fc m ret tbl nxt lb wk FDO MST XO HS HMEM HA CR Pwin Pwbw RPUT EIT SAFE HAT HL15 T cf Hcf Hk.
  pose proof HMEM as (_ & _ & _ & STK & [ZS ST] & ZSH & _ & _ & MI & _). cbn [w_s w_c w_r] in *.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as (As0 & As16 & AsLO & INs). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & _).
  pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; clear - XSt; ul2).
  assert (ER : it_result CODES false 0 19 (ll_pre s) = (ret, ll_tab s tbl nxt lb wk)).
  { unfold it_result, ll_pre. cbn [it_bits_get it_bits_set is_lens is_codes is_next is_work is_lenbits iset_lencode iset_distcode iset_next iset_lenbits].
    rewrite EIT. unfold ll_tab, it_bits_set.
    cbv [iset_work iset_lenbits iset_next iset_lencode iset_distcode iset_codes
      is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk
      is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next
      is_lens is_work is_codes is_sane is_back is_was is_self_blk]. reflexivity. }
  eapply (cps_realizes asegs _ _ T cf).
  { (* [A14] g-residue 11-11: the arguments in 1.4's register order, as LLCALL_st *)
    apply (ITAB Σ PMc (wz PC_LL_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (wz (il_As (ix_L X) + 1384)) (wz (il_As (ix_L X) + 156)) (wz (il_As (ix_L X) + 168))
             (ix_sp X) (wz (ix_spb X))
             (wz 0) (wz (il_As (ix_L X) + 168)) (wz 19) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 136)) (wz (il_As (ix_L X) + 808)) x16 x17
             (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB) (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB))
             (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (il_NI (ix_L X) + ir_next r)) (wz (ir_have r))
             (wz (il_As (ix_L X) + 28)) (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) (wz (il_As (ix_L X) + 108)) F fc m
             (ix_L X) (ll_pre s) CODES false 0 19 (ix_lo X) FDO MST (xo_tp _ XO) eq_refl ltac:(f_equal; lia) eq_refl eq_refl eq_refl eq_refl ST);
      rewrite ?EUB.
    - apply (ienvA_of_ix RT X Σ m (ll_pre s) XO HS HA MI STK ZSH); [exact Pwin| exact Pwbw].   (* [N4a] *)
    - clear - XSt. ul2.
    - unfold ZA_ITAB_COST. exact CR.
    - unfold ilay_below. cbn [is_window_blk ll_pre iset_lenbits iset_lencode iset_distcode iset_next].
      split; [clear - XSt; ul2|]. split; [clear - AsLO; lia|]. split; [| split; [exact SLO| clear - XSt; lia]].
      intros NE. pose proof (xo_win _ XO (Pwin NE)) as (_ & _ & W & _). unfold iwsz; cbn [is_wbits ll_pre iset_lenbits iset_lencode iset_distcode iset_next]; rewrite (Pwbw NE); exact W.   (* [N4a] *)
    - lia. - lia. - lia.
    - cbn. lia.
    - cbn. lia.
    - cbn [it_bits_get is_lens is_codes is_next is_work is_lenbits ll_pre iset_lencode iset_distcode iset_next iset_lenbits]. exact SAFE.
    - (* [A14] lext (B): a CODES table of 19 lengths, lenbits 7 *)
      split; [| split]; [intros E; discriminate E | intros _ | intros _];
        cbn [it_bits_get is_lenbits ll_pre iset_lencode iset_distcode iset_next iset_lenbits]; lia.
    - exact HAT.
    - cbn [is_lens ll_pre iset_lencode iset_distcode iset_next iset_lenbits]. intros i Hi. rewrite Z.add_0_l. exact (HL15 i Hi). }
  { exact Hcf. }
  intros cf2 (Σ1 & Hc2 & SAME). apply Hk. exists Σ1. split; [exact SAME|].
  apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms' (v & m' & RS & Returned).
  ReturnFrame.shadow_return Returned.
  destruct Returned as (RA & PRES & Table).
  rewrite EUB in RA, PRES. ReturnFrame.read_table Table ER. destruct Table as [EV ST'].
  destruct RS as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & ->).
  destruct (IMEMK_after_call RT AF X Σ Σ1 (ll_pre s) (ll_tab s tbl nxt lb wk) c r m m' XO HS HA HMEM RA PRES ST' RPUT) as [HM' HA'].
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m'.
  split; [| split; [exact HM'| exact HA']].
  unfold LLRET_st. rewrite EV. rewrite (ret_pc_even PC_LL_RET) by (unfold PC_LL_RET; lia). reflexivity.
Qed.

Lemma lenlensA_core : lenlens_coreG RT flush.
Proof.
  intros X [s c r] Σ PMc q ms0 FDO MST EF HL HH E26 XO HS HW HA HP HM CR. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (HCm & Hb8 & Hnc & Hnl & Hnd & Hh & HLs).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & _).
  assert (LL : arr_len (is_lens s) = 320) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & _); exact L).
  assert (HIN1 : arr_len (ic_input c) < 2^31) by (rewrite Pin; exact Pin1).
  pose proof (Zg_infl_c_kit.DREGSg_of_REGS c r HREGS HIN1) as DR.
  pose proof (put_rangeG X (mkW s c r) HW HP) as RPUT. cbn [w_r] in RPUT.
  rewrite arm_LENLENS_eq.
  intros T cf Hcf Hk.

  pose proof (llA_entry RT AF X s c r Σ q ms0 HL HH E26 XO HS HP Hh (proj2 Hnc) RPUT) as W0.
  to_cps RT AF W0 cf Hcf Σ MST. intros cf0 Hc0. destruct (ASTA_unpack RT Σ _ _ cf0 Hc0) as (ms1 & (q1 & H1 & HQ1) & Hc0'). clear Hc0.
  pose proof (llA1_loop (ALLOC := ALLOC) RT AF 19 X s c r Σ q1 ms1 H1 HQ1 XO HS DR Rin HP HM LL Hh (proj2 Hnc)
    ltac:(cbn; lia) RPUT) as W1.
  to_cps RT AF W1 cf0 Hc0' Σ MST. intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms2 & H2 & Hc1'). clear Hc1.
  pose proof (lenlens_facts s c r HW HA HM) as [_ F].
  pose proof (WINV_lenlens_okb s c r HW HA HM) as OKB. unfold lenlens_okb in OKB. cbn [w_s] in OKB.
  pose proof (lenlens_next_WINV s c r HW HA HM) as NXW. unfold lenlens_next in NXW.
  revert Hk. destruct (lenlens_while1 19 (mkW s c r)) as [[] [s1 c1 r1] | w' | rc w']; cbn [LL1POST w_s w_r] in H2; intros Hk.
  2:{ apply Hk. exists Σ. split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]|].
      apply (ASTA_conseq RT Σ _ _ _ cf1 Hc1'). intros ms' <-. cbn [IPOSTJ wof]. exact H2. }
  2:{ destruct H2. }
  destruct H2 as ((q2 & HL2 & HQ2) & HP1 & Hh1 & HM1).
  destruct F as (-> & lens19 & EL2 & HL19 & HLs19 & HT19 & HC1 & HR1 & HCm1 & Hb1 & Hnl1 & Hnd1 & HWF1 & HWB1 & HA1).
  apply andb_prop in OKB. destruct OKB as [_ OKB]. apply ll_call_ok_sound in OKB. destruct OKB as (CL15 & SAFE & _).
  assert (LL1 : arr_len (is_lens s1) = 320) by (destruct HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & _); exact L).
  pose proof HR1 as (Rn1 & Rh1 & Rnh1 & Rp1 & Rl1 & Rpl1 & _).
  pose proof HP1 as (_ & Pwb1 & _ & _ & _ & Pwin1 & Pin' & _ & Pout' & _ & Pisr1 & _).   (* [N4a] Pwb1 *)
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush Z_infl_defs.ix_wb] in Pwin1, Pin', Pout', Pisr1, Pwb1.
  assert (RPUT1 : 0 <= ir_put r1 <= Z.of_nat (length (ix_rest0 X))) by (rewrite <- Pout; lia).

  pose proof (llA2_walk X s1 c r1 Σ q2 ms2 HL2 HQ2 XO HS HP1 LL1 Hh1 RPUT1) as W2.
  to_cps RT AF W2 cf1 Hc1' Σ MST. intros cf2 Hc2. destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms3 & (q3 & H3 & HQ3) & Hc2'). clear Hc2.
  revert Hk. unfold ll_fin. rewrite EL2 in H3, CL15, SAFE, NXW |- *. cbv zeta in NXW.
  cbn [is_lens is_codes is_work iset_have iset_lens] in CL15, SAFE, NXW |- *.
  destruct (inflate_table CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)) as [[[[ret tbl] nxt] lb] wk] eqn:EIT. cbv zeta. intros Hk.
  assert (Pf1 : Zg_infl_defs.FLW (is_wrap s1) (is_flags s1) (is_check s1)).   (* [N4a] FLW *)
  { destruct HP1 as (_ & _ & _ & Pfl1 & _). cbn [w_s w_r] in Pfl1. destruct Pfl1 as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM1 in E; discriminate E. }
  assert (HPA : PATG X (mkW (iset_have (iset_lens s1 lens19) 19) c r1)).
  { eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf1| left; exact Pf1] | cbn [is_mode iset_have iset_lens]; rewrite HM1; unfold LENLENS, FLAGS, HCRC; lia| reflexivity..| |exact Pisr1].
    cbn [is_mode iset_have iset_lens]. rewrite HM1. reflexivity. }
  assert (HAA : ATY (iset_have (iset_lens s1 lens19) 19)).
  { unfold ATY. cbn [is_lens is_work is_codes iset_have iset_lens]. split; [exact HT19| destruct HA1 as [_ H]; exact H]. }

  pose proof (llA_callpre X (iset_have (iset_lens s1 lens19) 19) c r1 Σ q3 ms3 H3 HQ3 XO HS HPA RPUT1) as W3.
  to_cps RT AF W3 cf2 Hc2' Σ MST. intros cf3 Hc3. destruct (ASTA_unpack RT Σ _ _ cf3 Hc3) as (ms4 & (y16 & y17 & F4 & fc4 & m4 & -> & HM4 & HA4) & Hc3'). clear Hc3.

  pose proof (inflate_table_ret _ _ _ _ _ _ _ _ _ _ _ _ _ EIT) as RRET.
  apply (llA_call X (iset_have (iset_lens s1 lens19) 19) c r1 Σ PMc y16 y17 F4 fc4 m4 ret tbl nxt lb wk FDO MST XO HS HM4 HA4 ltac:(lia)
           ltac:(cbn [is_window_blk iset_have iset_lens]; exact Pwin1) (fun _ => Pwb1) RPUT1 ltac:(cbn [is_lens is_codes is_work iset_have iset_lens]; exact EIT)   (* [N4a] *)
           ltac:(cbn [is_lens is_codes is_work iset_have iset_lens]; exact SAFE) HAA ltac:(cbn [is_lens iset_have iset_lens]; exact CL15) T cf3 Hc3').
  intros cf4 (Σ1 & SAME & Hc4).
  destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms5 & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F5 & fc5 & m5 & -> & HM5 & HA5) & Hc4'). clear Hc4.
  pose proof (IΣ_same RT X Σ Σ1 _ HS SAME) as HS1. pose proof SAME as (_ & _ & _ & CR1).

  pose proof (llA_after X (ll_tab (iset_have (iset_lens s1 lens19) 19) tbl nxt lb wk) c r1 Σ1 ret t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F5 fc5 m5
                XO HS1 HM5 HA5 ltac:(cbn [is_window_blk ll_tab iset_work iset_lenbits iset_next iset_lencode iset_distcode iset_codes iset_have iset_lens]; exact Pwin1) (fun _ => Pwb1) RPUT1 RRET) as W5.   (* [N4a] *)
  to_cps RT AF W5 cf4 Hc4' Σ1 MST. intros cf5 Hc5. destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms6 & H6 & Hc5'). clear Hc5.
  destruct (Z.eqb_spec ret 0) as [R0|R1]; cbn [negb] in H6 |- *.
  -
    destruct H6 as (q6 & HL6 & HQ6).
    specialize (NXW _ eq_refl). destruct NXW as (HW2 & HA2 & HM2).
    assert (HP2 : PATG X (mkW (ll_s2 (ll_tab (iset_have (iset_lens s1 lens19) 19) tbl nxt lb wk)) c (irset_ret r1 ret))).
    { unfold ll_s2, ll_tab. eapply Zg_infl_defs.PATG_step; [exact HPA| reflexivity| reflexivity| reflexivity| exact Pf1 | cbn [is_mode iset_mode iset_have]; unfold CODELENS, FLAGS, HCRC; lia| reflexivity..| exact Pisr1]. }
    apply (CLCORE X _ Σ1 PMc q6 ms6 FDO MST EF HL6 HQ6 XO HS1 HW2 HA2 HP2 HM2 ltac:(lia) T cf5 Hc5').
    intros cf6 (Σ2 & SAME2 & Hc6). apply Hk. exists Σ2. split; [| exact Hc6].
    pose proof (za_same_trans RT _ _ _ _ _ SAME SAME2) as S3. eapply (za_same_le RT); [exact S3| lia].
  -
    apply Hk. exists Σ1. split; [eapply (za_same_le RT); [exact SAME| lia]|].
    (* [A14] the J core: LENLENS's own BAD exit (frame 504 pinned) is lifted to IHEAD *)
    apply (ASTA_conseq RT Σ1 _ _ _ cf5 Hc5'). intros ms' <-. cbn [negb IPOSTJ wof].
    split; [destruct H6 as (x11 & x12 & x23 & x26 & H6); exact (IHEAD_of_ILOOP RT _ _ _ _ _ _ _ _ H6)|].
    unfold ll_tab. eapply Zg_infl_defs.PATG_step; [exact HPA| reflexivity| reflexivity| reflexivity| exact Pf1 | cbn [is_mode iset_mode]; unfold BAD, FLAGS, HCRC; lia| reflexivity..| exact Pisr1].
Qed.

(* [A14] g-residue 11-11 (       note): the J arm (IPOSTJ), as lenlens_coreG *)
Lemma arm_LENLENS_okG : arm_cpsJg RT flush LENLENS PC_LENLENS (arm_LENLENS ivar_ref flush) 0.
Proof.
  intros X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM CR.
  destruct (ILOOPk_of_ILOOP RT X w Σ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & E26 & HH).
  exact (lenlensA_core X w Σ PMc q ms FDO MST EF HK HH E26 XO HS HW HT HP HM CR).
Qed.
End LLcall.
End A_LENLENS2.
