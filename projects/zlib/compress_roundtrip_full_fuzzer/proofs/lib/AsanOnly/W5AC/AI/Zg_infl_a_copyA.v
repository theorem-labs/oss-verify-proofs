(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_copyA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_copyA.v, source md5
  , mover md5                                  *)
(* reloc-w5rta 5fc1c8abb5c45b4f938a457047333970 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Frame.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.P.Z_infl_a_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_a_copy.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_COPY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_frame.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_checkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_storedA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_copyA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_storedA.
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
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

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
Lemma len_sub_cellA : forall L n, le4 (wz (bv_swrap 32 (Z.land (bv_swrap 32 L) 18446744073709551615 - n))) = le4 (wz (wrap32 (L - n))).
Proof.
  intros L n. rewrite bv_swrap32_sub_land, le4_swrap32. apply le4_wz_mod. rewrite Z_to_bv_unsigned, wrap32_mod.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. Z.div_mod_to_equations. lia.
Qed.

Lemma land32_id : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof. intros x Hx. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma PATG_copy_runG : forall (XP : Z_infl_defs.ictx) s c r n,
  Zg_infl_defs.PATG XP (mkW s c r) -> REGS c r -> is_mode s = COPY -> Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s) ->
  0 < n -> n <= ir_have r -> n <= ir_left r -> ir_out r = arr_len (ic_outbuf c) ->
  Zg_infl_defs.PATG XP (mkW (iset_length s (wrap32 (is_length s - n))) (cpy_c c r n) (cpy_r r n)).
Proof.
  intros XP s c r n HP HREGS HM Pf0 Hn0 Hnh Hnl HOUT.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (HISR : ISR s) by (split; assumption).
  assert (HAV : ir_have r < 2^31 /\ ir_left r < 2^31) by (rewrite Pin in Rnh; rewrite Pout in Rpl; lia).
  destruct POB as (POB1 & POW & POL & _ & PHW). unfold Zg_infl_defs.PATG, Z_infl_defs.OBYT, cpy_c, cpy_r. ired. rewrite arr_len_blit, HM.
  split; [exact Pw|]. split; [exact Pwb|]. split; [exact Phd|]. split; [left; exact Pf0|]. split; [unfold COPY, FLAGS, HCRC; lia|].
  split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|]. split; [exact HISR|].
  split; [apply Zg_infl_a_copy.blit_bytes; try lia; [exact POB1| exact Rin]|].
  split; [exact POW|]. split; [rewrite HOUT, wrap32_id by lia; lia|]. split; [reflexivity| exact PHW].
Qed.

(* [A14] the frame at the memcpy call (       ), read from the 1.4 arm (                    over        ..       ):
   the keystone's islots with left at +112 (                     ), the copy n at +488 (                     ) and
   the copy's shadow address (As + 108) >> 3 + SHB at +504 (        /                      ). *)
(* [A14] g-residue 11-11         frame slot +496 (NI + next) is STALE at the call: the arm entry's IMEMK holds it for
   some earlier r0, and 1.4 rewrites it only after the return (                      ).  So the call frame names it
   by its own next value nx, not ir_next r (build a12p1: the close left `NI + next r0 = NI + next r`). *)
Definition cpf_cellsG (X : ictx) (r : iregs) (n : Z) (nx : Z) (j0 j512 j520 : list byte) : list cell :=
  let st := il_As (ix_L X) in let sm := il_S (ix_L X) in let Fr := ix_Fr X in let flush := ix_flush X in
  [CB 8 j0; C8 (wz (sm + 32)); C8 (wz (st + 32)); C8 (wz (st + 68)); C8 (wz (st + 680)); C8 (wz (st + 88));
   C8 (wz (st + 80)); C8 (wz (Fr + 32)); C8 (wz (st + 7168)); C8 (wz st); C8 (wz (st + 1384)); C8 (wz (st + 808));
   C8 (wz (st + 160)); C8 (wz (st + 24)); C8 (wz (ir_left r)); C8 (wz (st + 140)); C8 (wz (st + 144)); C8 (wz (st + 152));
   C8 (wz (st + 148)); C8 (wz (st + 76)); C8 (wz (st + 7160)); C8 (wz (flush + -5)); C8 (wz (st + 136)); C8 (wz (st + 120));
   C8 (wz (st + 128)); C8 (wz (st + 112)); C8 (wz (st + 156)); C8 (wz (st + 116)); C8 (wz (sm + 48)); C8 (wz flush);
   C8 (wz (st + 7164)); C8 (wz (st + 72)); C8 (wz (sm + 40)); C8 (wz (st + 96)); C8 (wz (sm + 24)); C8 (wz (sm + 8));
   C8 (wz (ir_ret r)); C8 (wz (st + 48)); C8 (wz (Z.shiftr (sm + 32) 3 + SHB)); C8 (wz (Z.shiftr (sm + 8) 3 + SHB)); C8 (wz (Z.shiftr (st + 96) 3 + SHB)); C8 (wz (Z.shiftr sm 3 + SHB));
   C8 (wz (ir_in r)); C8 (wz (sm + 96)); C8 (wz (st + 12)); C8 (wz (Z.shiftr (sm + 24) 3 + SHB)); C8 (wz (Z.shiftr (st + 104) 3 + SHB)); C8 (wz (st + 104));
   C8 (wz (st + 16)); C8 (wz (st + 40)); C8 (wz (st + 168)); C8 (wz (st + 8)); C8 (wz Fr); C8 (wz (il_NO (ix_L X) + ir_put r));
   C8 (wz (ir_out r)); C8 (wz 18446744073709535436); C8 (wz (Z.shiftr (st + 8) 3 + SHB)); C8 (wz (st + 28)); C8 (wz (st + 108)); C8 (wz 16209);
   C8 (wz (st + 56)); C8 (wz n); C8 (wz (il_NI (ix_L X) + nx)); C8 (wz (Z.shiftr (st + 108) 3 + SHB)); CB 8 j512; CB 8 j520;
   C8 (wz Fr)].
Definition cframeG (n : Z) (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists nx j0 j512 j520, rw_cells asegs m (ix_spb X) (cpf_cellsG X r n nx j0 j512 j520).

Definition CPMG {ALLOC : allocator} (n : Z) := IMEMg (cframeG n).
Definition CPMG_intro {ALLOC : allocator} (n : Z) := IMEMg_intro (cframeG n).

Ltac cp_close_cpmG RT AF m c :=
  lazymatch goal with |- CPMG ?n ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA (CPMG_intro n)
    ltac:(idtac; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 4 eexists; unfold cpf_cellsG; cbv zeta; ired; close_cells FRM end)
  end end.

Ltac cp_close_imemjG RT AF m c n :=
  lazymatch goal with |- IMEMJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMJ_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ =>
            let F2 := fresh "FRM" in
            pose proof (rw_cells_C8_to_CB m1 _ _ 112%nat _ FRM eq_refl) as F2; clear FRM; cbn [cell_upd csize Nat.eqb Nat.sub] in F2;
            lazymatch type of F2 with context [CB 8 (le8 ?w)] => exists (Z_to_bv 64 n); do 2 eexists; exists (le8 w); do 2 eexists end;
            unfold iframe_cells, islots; cbv zeta; ired; close_cells F2 end)
  end end.

(* [A14] the leave from the copy arm: 1.4 stores the copy's shadow address at +504 (        /        ) before it
   tests the copy, so the leave's frame is iframeL with v504 open (the shape of Zg_infl_hdrJA.ma_close_imemlJ). *)
Ltac cp_close_imeml RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ck_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with |- iframeL _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 7 eexists; split; [ired; reflexivity| split; [ired; reflexivity| split; [ired; reflexivity| unfold islots; cbv zeta; ired; close_cells FRM]]] end end end)
  end end.

Section A_COPY.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.

(* [A14] the register file at the jal (        over        ..       ): a0 = s7 = NO + put (s7 loaded from +424 at
          ), a1 = s10 = NI + next, a2 = n (zero-extended), s6 = n, ra = the return point; the caller-saved homes (ra t2
   t3 t4 t5 t6, a3) are free here and reloaded from the frame after the call (        ..        ). *)
Definition CPCALLG_st (X : ictx) (r : iregs) (n : Z) (x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_COPY_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X))
          (wz (il_NO (ix_L X) + ir_put r)) (wz (il_NI (ix_L X) + ir_next r)) (wz n) x13 x14 x15 x16 x17
          (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB) (wz n) (wz (il_NO (ix_L X) + ir_put r)) (wz (shad (ix_Fr X))) (wz (ix_Fr X))
          (wz (il_NI (ix_L X) + ir_next r)) (wz (ir_have r)) x28 x29 x30 x31)
     F (wz e_asan_memcpy) fc None m (seg_rom asegs).

Definition CPRETG_st (X : ictx) (r : iregs) (n : Z) (v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_COPY_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_sp X) (wz (ix_spb X))
          v a1 a2 a3 a4 a5 a6 a7
          (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB) (wz n) (wz (il_NO (ix_L X) + ir_put r)) (wz (shad (ix_Fr X))) (wz (ix_Fr X))
          (wz (il_NI (ix_L X) + ir_next r)) (wz (ir_have r)) t3 t4 t5 t6)
     F (wz PC_COPY_RET) fc None m (seg_rom asegs).

Definition CPM5G (n : Z) (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (bs : list byte) (m : mem) : Prop :=
  cframeG n X r m /\ isaved X m /\ ifake X m /\ stk asegs m (ix_lo X) (ix_spb X)
  /\ IREP haII asegs m (ix_L X) s c /\ zsh asegs m (il_S (ix_L X)) 14 /\ iin m X
  /\ u8arr asegs m (il_NO (ix_L X)) bs
  /\ mem_inv asegs m /\ agree_on (CP X) (ix_m0 X) m /\ wmono asegs (ix_m0 X) m.

Lemma CPMG_after_call : forall X Σ s c r n (m m' : mem) mid,
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> CPMG n X (mkW s c r) m ->
  (is_window_blk s <> None -> ix_hasw X = true) ->
  (is_window_blk s <> None -> is_wbits s = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r -> 0 <= n -> ir_put r + n <= Z.of_nat (length (ix_rest0 X)) ->
  rt_after RT Σ (ix_spb X) (ix_lo X) m m' ->
  rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (ix_spb X) (il_NO (ix_L X) + ir_put r) n m m' ->
  bytes_at asegs m' (il_NO (ix_L X) + ir_put r) mid -> length mid = Z.to_nat n ->
  CPM5G n X s c r (firstn (Z.to_nat (ir_put r)) (iout_bytes (ix_rest0 X) c (ir_put r)) ++ mid
                   ++ skipn (Z.to_nat (ir_put r) + Z.to_nat n) (iout_bytes (ix_rest0 X) c (ir_put r))) m'
  /\ ART RT Σ m'.
Proof.
  intros X Σ s c r n m m' mid XO HS HA HM Pwin Pwbw RP0 RN0 RPN (ART' & MI' & WM' & STK') PRES BY LMID.
  pose proof HM as ((nx & j0 & j512 & j520 & FRM) & [SAV1 (jg & SAV2)] & (HDR & (hb & HB) & SHF) & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [w_s w_c w_r] in *.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_fr _ XO) as (F0 & F32 & FLO & FSEG & FAs & FS & _). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & STOP & SAs & SSH & _).
  pose proof (shad_range (ix_Fr X) ltac:(clear - F0 FLO XSt; ul)) as SRF. pose proof (shad_range (il_S (ix_L X)) ltac:(clear - S0 SLO XSt; ul)) as SRS. unfold SHB, K_HIGH_SHADOW_hi in SRF, SRS.
  pose proof (xo_state _ XO) as (As0 & As16 & AsLO & INs). pose proof (xo_no _ XO) as XNo. pose proof (xo_ni _ XO) as XNi.
  pose proof (xo_io _ XO) as XIO. pose proof (xo_os _ XO) as XOS. unfold apart in XIO, XOS.
  destruct (xo_sf _ XO) as (INf & G1 & G2). pose proof HS as (LV & FRS & SP0).
  unfold apart, sh_apart in FAs, FS, SAs, SSH.
  destruct (xo_nich _ XO) as (pi & ki & INpi & PI1 & PI2 & _). destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _).
  pose proof (shad_mono (ix_sf X) (il_S (ix_L X)) G1) as SM1.
  pose proof (shad_mono (il_S (ix_L X) + 8 * 14) (ix_sf X + fs_size (ix_sk X)) ltac:(clear - G2; lia)) as SM2. rewrite (shad_add8 (il_S (ix_L X)) 14 S8) in SM2.
  pose proof (fs_size_nonneg (ix_sk X)) as FSN.
  pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FL). destruct (ix_fr_apart_out RT AF X Σ m XO HS HA q l INq) as [FSLq FLq].   (* n = 0: chunk or frame slot *)
  pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. pose proof (proj2 (ix_zsh_apart RT AF X Σ m XO HS HA)) as ZSHNO.
  assert (AGC : forall P : Z -> Prop,
    (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (ix_spb X) x /\ ~ (il_NO (ix_L X) + ir_put r <= x < il_NO (ix_L X) + ir_put r + n)) -> agree_on P m m').
  { intros P HP. exact (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES HP). }
  rewrite LV, FRS in AGC. unfold ix_frames in AGC.
  assert (FRM' : rw_cells asegs m' (ix_spb X) (cpf_cellsG X r n nx j0 j512 j520)).
  { apply (D_kit.rw_cells_agree asegs m m' _ _ FRM); [| exact WM']. apply AGC.
    intros x Hx. unfold cpf_cellsG in Hx. cbn [cells_size csize Nat.add] in Hx. clear - Hx XSt XNo RP0 RN0 RPN. split; [left; ul| lia]. }
  assert (SAV' : isaved X m').
  { split; [| exists jg]; [apply (D_kit.rw_cells_agree asegs m m' _ _ SAV1); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ SAV2); [| exact WM']]; apply AGC; intros x Hx.
    - unfold isaved_cells, isaved_regs in Hx. cbn [cells_size csize Nat.add] in Hx. clear - Hx XSt XNo RP0 RN0 RPN. split; [left; ul| lia].
    - cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by (clear - XSt; lia). clear - Hx XSt XNo RP0 RN0 RPN. split; [left; ul| lia]. }
  assert (FAK' : ifake X m').
  { split; [| split; [exists hb|]];
    [apply (D_kit.rw_cells_agree asegs m m' _ _ HDR); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ HB); [| exact WM']| apply (D_kit.rw_cells_agree asegs m m' _ _ SHF); [| exact WM']];
    apply AGC; intros x Hx; cbn [cells_size csize Nat.add] in Hx.
    - clear - Hx FLq Q1 Q2 RP0 RN0 RPN FLO. split; [right; right; right; left; exists (ix_Fr X), 0%nat; split; [left; reflexivity| change (fs_size 0) with 64; lia]| lia].
    - clear - Hx FLq Q1 Q2 RP0 RN0 RPN FLO. split; [right; right; right; left; exists (ix_Fr X), 0%nat; split; [left; reflexivity| change (fs_size 0) with 64; lia]| lia].
    - unfold ifake_sh in Hx. cbn [cells_size csize Nat.add] in Hx.
      assert (E64 : shad (ix_Fr X + fs_size 0) = shad (ix_Fr X) + 8).
      { change (fs_size 0) with 64. rewrite (shad_add (ix_Fr X) 64) by (clear - F32; Z.div_mod_to_equations; lia). reflexivity. }
      clear - Hx FSLq Q1 Q2 RP0 RN0 RPN SRF E64 XSt. split; [right; right; right; right; exists (ix_Fr X), 0%nat; split; [left; reflexivity| rewrite E64; lia]| lia]. }
  assert (ZS' : izs haII asegs m' (ix_L X) c).
  { apply (izs_agree haII asegs m m' (ix_L X) c ZS). intros a Ha.
    apply (AGC (fun x => il_S (ix_L X) <= x < il_S (ix_L X) + 112)); [| unfold wa; rewrite unsigned_lit by (clear - Ha S0 SLO XSt; ul); exact Ha].
    intros x Hx. clear - Hx G1 G2 FSN INf SLO SEPNO RP0 RN0 RPN. split; [right; right; right; left; exists (ix_sf X), (ix_sk X); split; [right; exact INf| lia]| lia]. }
  assert (ST' : IST haII asegs m' (ix_L X) s).
  { apply (IST_agree haII asegs m m' (ix_L X) s ST).
    eapply (iag_blocks_of_pw haII); [exact (ist_lay _ _ _ _ _ ST)| apply AGC|]. 2:{ intros x Hx. exact Hx. }
    intros x [Hx|[NE Hx]].
    - clear - Hx INs XOS RP0 RN0 RPN. split; [right; right; left; exists (il_As (ix_L X)), 7176; split; [exact INs| lia]| lia].
    - pose proof (Pwin NE) as HW. pose proof (xo_win _ XO HW) as (_ & _ & _ & INw & _). pose proof (xo_ow _ XO HW) as OW. unfold apart in OW.
      unfold iwsz in Hx. rewrite (Pwbw NE) in Hx.   (* [N4a] *)
      clear - Hx INw OW RP0 RN0 RPN. split; [right; right; left; exists (il_Aw (ix_L X)), (2 ^ ix_wb X); split; [exact INw| lia]| lia]. }
  assert (ZSH' : zsh asegs m' (il_S (ix_L X)) 14).
  { apply (zsh_agree asegs m m' _ _ ZSH). intros a Ha. change (Z.of_nat 14) with 14 in Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha SRS; rewrite unsigned_lit by lia; reflexivity).
    apply (AGC (fun x => shad (il_S (ix_L X)) <= x < shad (il_S (ix_L X)) + 14)); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx SM1 SM2 G1 G2 FSN INf SSH SRS XSt ZSHNO RP0 RN0 RPN.
    split; [right; right; right; right; exists (ix_sf X), (ix_sk X); split; [right; exact INf| lia]| lia]. }
  assert (IN' : iin m' X).
  { unfold iin in *. apply (bytes_at_agree asegs m m' _ _ IN). rewrite av8_length, Z2Nat.id by (clear - XNi; lia). intros a Ha.
    assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNi XSt; rewrite unsigned_lit by ul; reflexivity).
    apply (AGC (fun x => il_NI (ix_L X) <= x < il_NI (ix_L X) + arr_len (ix_input X))); [| rewrite Ea; exact Ha]. intros x Hx. clear - Hx INpi PI1 PI2 XNi XIO RP0 RN0 RPN.
    split; [right; right; left; exists pi, ki; split; [exact INpi| lia]| lia]. }

  set (old := iout_bytes (ix_rest0 X) c (ir_put r)).
  assert (LOB : length old = length (ix_rest0 X)) by (subst old; apply Z_infl_defs.iout_bytes_length; clear - RP0 RN0 RPN; lia).
  unfold iout in OUT. fold old in OUT. pose proof (proj1 OUT) as OB. pose proof (proj2 OUT) as OW0. rewrite LOB in OW0.
  rewrite <- (firstn_skipn (Z.to_nat (ir_put r)) old) in OB. apply bytes_at_app in OB. destruct OB as [OB1 OB23].
  assert (LO1 : length (firstn (Z.to_nat (ir_put r)) old) = Z.to_nat (ir_put r)) by (apply firstn_length_le; clear - RP0 RN0 RPN LOB; lia).
  rewrite LO1 in OB23.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat (ir_put r)) old)) in OB23. apply bytes_at_app in OB23. destruct OB23 as [_ OB3].
  assert (LO2 : length (firstn (Z.to_nat n) (skipn (Z.to_nat (ir_put r)) old)) = Z.to_nat n) by (rewrite length_firstn, length_skipn; clear - RP0 RN0 RPN LOB; lia).
  rewrite LO2, skipn_skipn in OB3. replace (Z.to_nat n + Z.to_nat (ir_put r))%nat with (Z.to_nat (ir_put r) + Z.to_nat n)%nat in OB3 by lia.
  assert (LO3 : length (skipn (Z.to_nat (ir_put r) + Z.to_nat n) old) = (length (ix_rest0 X) - (Z.to_nat (ir_put r) + Z.to_nat n))%nat) by (rewrite length_skipn, LOB; reflexivity).
  assert (OUT' : u8arr asegs m' (il_NO (ix_L X)) (firstn (Z.to_nat (ir_put r)) old ++ mid ++ skipn (Z.to_nat (ir_put r) + Z.to_nat n) old)).
  { split.
    - apply bytes_at_app. rewrite LO1. split.
      + apply (bytes_at_agree asegs m m' _ _ OB1). rewrite LO1. intros a Ha.
        assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNo XSt RP0 RN0 RPN; rewrite unsigned_lit by ul; reflexivity).
        apply (AGC (fun x => il_NO (ix_L X) <= x < il_NO (ix_L X) + ir_put r)); [| rewrite Ea; clear - Ha RP0; lia]. intros x Hx. clear - Hx INq Q1 Q2 RP0 RN0 RPN.
        split; [destruct INq as [INq | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)];   (* n = 0: chunk or frame slot *)
                  [right; right; left; exists q, l; split; [exact INq| lia]| right; right; right; left; exists fq, kq; split; [right; exact INfq| lia]]| lia].
      + apply bytes_at_app. rewrite LMID. split; [rewrite Z2Nat.id by exact RP0; exact BY|].
        apply (bytes_at_agree asegs m m' _ _ OB3). rewrite LO3. intros a Ha.
        assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; clear - Ha XNo XSt RP0 RN0 RPN; rewrite unsigned_lit by ul; reflexivity).
        apply (AGC (fun x => il_NO (ix_L X) + ir_put r + n <= x < il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))); [| rewrite Ea; clear - Ha RP0 RN0 RPN; lia].
        intros x Hx. clear - Hx INq Q1 Q2 RP0 RN0 RPN. split; [destruct INq as [INq | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)];   (* n = 0: chunk or frame slot *)
                  [right; right; left; exists q, l; split; [exact INq| lia]| right; right; right; left; exists fq, kq; split; [right; exact INfq| lia]]| lia].
    - replace (Z.of_nat (length (firstn (Z.to_nat (ir_put r)) old ++ mid ++ skipn (Z.to_nat (ir_put r) + Z.to_nat n) old))) with (Z.of_nat (length (ix_rest0 X)))
        by (rewrite !length_app, LO1, LMID, LO3; clear - RP0 RN0 RPN; lia).
      apply (wr_at_wmono' m m'); [exact OW0| exact WM']. }
  assert (CPA' : agree_on (CP X) (ix_m0 X) m').
  { apply (agree_trans _ _ m m'); [exact CPA|]. apply AGC. intros x HCP. pose proof HCP as [HC HO]. split.
    - eapply (aclient_mono _ _ _ _ _ _ x HC); [intros e He; first [exact He| rewrite LV; exact He| rewrite <- LV; exact He]| intros e He; right; exact He| clear - XSt; lia].
    - unfold ix_W in HO. cbn [outside] in HO. pose proof (proj1 (proj2 (proj2 HO))) as HO3. clear - HO3 RP0 RN0 RPN. intros C. apply HO3. lia. }
  split; [| exact ART'].
  split; [exists nx, j0, j512, j520; exact FRM'|].
  split; [exact SAV'|]. split; [exact FAK'|]. split; [exact STK'|]. split; [split; [exact ZS'| exact ST']|].
  split; [exact ZSH'|]. split; [exact IN'|]. split; [exact OUT'|]. split; [exact MI'|]. split; [exact CPA'| exact (wmono_trans asegs _ m m' WM0 WM')].
Qed.

Definition CFPOSTG (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (ms' : machine_state) : Prop :=
  (is_length s = 0 /\ IHEAD RT X (mkW (iset_mode s TYPE) c r) Σ ms')
  \/ (is_length s <> 0 /\ cpy_n s r = 0 /\ ILEAVE RT X (mkW s c r) Σ ms')
  \/ (is_length s <> 0 /\ 0 < cpy_n s r /\
      exists x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 F (fc : fcsr0) m', ms' = CPCALLG_st X r (cpy_n s r) x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 F fc m'
                                                       /\ CPMG (cpy_n s r) X (mkW s c r) m' /\ ART RT Σ m').

Lemma copyG_back : forall X s c r n Σ v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (fc : fcsr0) m,
  ix_ok X -> IΣ RT X Σ -> CPM5G n X s c r (iout_bytes (ix_rest0 X) (cpy_c c r n) (ir_put r + n)) m -> ART RT Σ m ->
  REGS c r -> PATG X (mkW s c r) -> 0 <= is_length s < 2 ^ 32 ->
  0 < n -> n <= ir_have r -> n <= ir_left r -> n <= is_length s ->
  evt asegs (IHEAD RT X (mkW (iset_length s (wrap32 (is_length s - n))) (cpy_c c r n) (cpy_r r n)) Σ)
      (CPRETG_st X r n v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros X s c r n Σ v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m XO HS HM HA HREGS HP RLEN Hn0 Hnh Hnl HnL.
  pose proof HM as ((nx & j0 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HM.
  unfold cpf_cellsG in FRM. cbv zeta in FRM.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pw, Pwb, Phd, Pfl, Pgz, Pwin, Pin, Pin1, Pout, Pout1, Pisr, POB.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (ELEN : arr_len (ix_input X) = ir_next r + ir_have r) by (rewrite <- Pin; lia).
  assert (ELEN2 : Z.of_nat (length (ix_rest0 X)) = ir_put r + ir_left r) by (rewrite <- Pout; lia).
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in POB. clear Pfl Pgz Rin.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (cpy_c c r n) (ir_put r + n) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof (sx32_wz_u (is_length s)) as ESL.
  zhide.
  unfold CPRETG_st, PC_COPY_RET.

  (* [A14]                   / lb / beqz (the copy's shadow check, reloaded);                             / sd 496 /
     ld t6,464 / lw a0,0(t6) (length); add s7 / sd 424 (put stays in s7: no reload, one step less than 1.3.1);
     subw s11 / ld t4,112 / subw t4 / subw a0; sw a0,0(t6); the home reloads a0 ra t5 t3 t2 and j DISPATCH. *)
  zs. zs. zs. if_true. zs. zs. zs. zs. zs. rewrite ESL. zs. zs.

  zs. zs. zs. zs.
  pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold apart in XOS, XIS. ix_sepS XO. zs. clear XOS XIS XSEP.
  zs. zs. zs. zs. zs. zs.
  unfold hide in RH. unfold hide in POB.
  apply evt_done.
  eapply IHEAD_intro; unfold cpy_c, cpy_r; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
  cp_close_imemjG RT AF m c n.
  all: try apply len_sub_cellA.
Qed.

Lemma copyG_front : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_COPY q ms -> hhome X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 0 <= is_length s < 2 ^ 32 ->
  evt asegs (CFPOSTG X Σ s c r) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ E26 XO HS HREGS HP RLEN.
  destruct HL as (m & -> & HMEM & HA).
  unfold hhome in HQ. hred_in HQ. hred_in E26. destruct HQ as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pw, Pwb, Phd, Pfl, Pgz, Pwin, Pin, Pin1, Pout, Pout1, Pisr, POB.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31 /\ ir_left r < 2^31) by (rewrite Pin in Rnh; rewrite Pout in Rpl; lia).
  assert (ELEN : arr_len (ix_input X) = ir_next r + ir_have r) by (rewrite <- Pin; lia).
  assert (ELEN2 : Z.of_nat (length (ix_rest0 X)) = ir_put r + ir_left r) by (rewrite <- Pout; lia).
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in POB. clear Pfl Pgz.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof (sx32_wz_u (is_length s)) as ESL.
  zhide.
  unfold PC_COPY.

  (* [A14]                            / lb / beqz (1.4 keeps next in s10: no `sd s5,496` at the entry, one step less);
                         (length) *)
  zs. zs. zs. zs. if_true. zs. rewrite ESL. rewrite (wz_land64 (bv_swrap 32 (is_length s))).
  remember (Z.land (bv_swrap 32 (is_length s)) 18446744073709551615) as u eqn:EU.
  assert (KZ : u = 0 <-> is_length s = 0).
  { rewrite EU. rewrite land64_zero_iff by (pose proof (bv_swrap32_range (is_length s)); lia). apply bv_swrap32_zero_iff. exact RLEN. }
  assert (U64 : 0 <= u < 2 ^ 64).
  { rewrite EU. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  assert (U1 : is_length s < 2147483648 -> u = is_length s).
  { intros HL. rewrite EU, bv_swrap32_id by lia. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  assert (U2 : 2147483648 <= is_length s -> 2147483648 <= u).
  { intros HL. rewrite EU. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (4294967296 / 2) with 2147483648.
    clear - HL RLEN. Z.div_mod_to_equations. lia. }
  clear EU.

  zs. br_cases K0.
  -
    assert (EL0 : is_length s = 0) by (apply KZ; exact K0). clear K0.
    zs. zs. zs. if_false. zs. zs. zs.
    pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold apart in XOS, XIS. ix_sepS XO. zs. clear XOS XIS XSEP.
    zs.
    unfold hide in RH. unfold hide in POB.
    apply evt_done. left. split; [exact EL0|].
    eapply IHEAD_of_ILOOP. eapply ILOOP_intro; ired; try reflexivity; [| exact (AM _ MU WM)].
    unfold TYPE. ck_close_imem RT AF m c.
  - assert (NL0 : is_length s <> 0) by (intros E; apply K0; apply KZ; exact E).
    assert (NZ : 1 <= u) by lia.
    clear K0 KZ.

    (* [A14] every path to the call or the leave first stores the copy's shadow address at +504 (        /        ),
       so the two continuations are not asserted at one memory as in 1.3.1: they are spelled out at each of the 7
       sites (cp_doG / cp_leaveG below).  The copy register is s6 (x22), not 1.3.1's s5 (x21 -> x26 = next).
       Paths:                     (K1) ->                    (K2) ->         sd /                 (K3), or                  /
               sd /                 (K3); K1 false:                   /                     (K2) ->         .. or         ..;
       the call block                   / sll / srl / ld s7,424 / mv a0 / mv a1 / sd a2,488 / jal; the leave         /
                                                / lbu / beqz -> PC_LEAVE. *)
    zs. br_cases K1.
    +
      assert (EUL : u = is_length s) by (destruct (Z.lt_ge_cases (is_length s) 2147483648) as [HL|HL]; [exact (U1 HL)| pose proof (U2 HL); lia]).
      zs. br_cases K2.
      *
        zs. zs. br_cases K3; [| exfalso; clear - K3 NZ; lia].
        assert (Enn : u = cpy_n s r)
          by (unfold cpy_n; cbv zeta; destruct (Z.ltb_spec (ir_have r) (is_length s)); destruct (Z.ltb_spec (ir_left r) (ir_have r)); destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
        zs. zs. zs. rewrite (land32_id u) by lia. zs. zs. zs. zs. zs.
        unfold hide in RH. unfold hide in POB.
        apply evt_done. right. right. split; [exact NL0|]. split; [lia|].
        rewrite <- Enn.
        do 15 eexists. split; [unfold CPCALLG_st, PC_COPY_RET, e_asan_memcpy; reflexivity|]. split; [| exact (AM _ MU WM)].
        cp_close_cpmG RT AF m c.
      *
        zs. zs. zs. br_cases K3.
        -- assert (Enn : ir_left r = cpy_n s r)
             by (unfold cpy_n; cbv zeta; destruct (Z.ltb_spec (ir_have r) (is_length s)); destruct (Z.ltb_spec (ir_left r) (ir_have r)); destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
           zs. zs. zs. rewrite (land32_id (ir_left r)) by lia. zs. zs. zs. zs. zs.
           unfold hide in RH. unfold hide in POB.
           apply evt_done. right. right. split; [exact NL0|]. split; [lia|].
           rewrite <- Enn.
           do 15 eexists. split; [unfold CPCALLG_st, PC_COPY_RET, e_asan_memcpy; reflexivity|]. split; [| exact (AM _ MU WM)].
           cp_close_cpmG RT AF m c.
        -- assert (ECN : cpy_n s r = 0)
             by (unfold cpy_n; cbv zeta; destruct (Z.ltb_spec (ir_have r) (is_length s)); destruct (Z.ltb_spec (ir_left r) (ir_have r)); destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
           zs. zs. zs. zs. zs. if_true.
           unfold hide in RH. unfold hide in POB.
           apply evt_done. right. left. split; [exact NL0|]. split; [exact ECN|].
           eapply ILEAVE_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           cp_close_imeml RT AF m c.
    +
      assert (HUL : ir_have r <= is_length s) by (destruct (Z.lt_ge_cases (is_length s) 2147483648) as [HL|HL]; [pose proof (U1 HL); lia| lia]).
      zs. zs. br_cases K2.
      *
        zs. zs. zs. br_cases K3.
        -- assert (Enn : ir_left r = cpy_n s r)
             by (unfold cpy_n; cbv zeta; destruct (Z.ltb_spec (ir_have r) (is_length s)); destruct (Z.ltb_spec (ir_left r) (ir_have r)); destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
           zs. zs. zs. rewrite (land32_id (ir_left r)) by lia. zs. zs. zs. zs. zs.
           unfold hide in RH. unfold hide in POB.
           apply evt_done. right. right. split; [exact NL0|]. split; [lia|].
           rewrite <- Enn.
           do 15 eexists. split; [unfold CPCALLG_st, PC_COPY_RET, e_asan_memcpy; reflexivity|]. split; [| exact (AM _ MU WM)].
           cp_close_cpmG RT AF m c.
        -- assert (ECN : cpy_n s r = 0)
             by (unfold cpy_n; cbv zeta; destruct (Z.ltb_spec (ir_have r) (is_length s)); destruct (Z.ltb_spec (ir_left r) (ir_have r)); destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
           zs. zs. zs. zs. zs. if_true.
           unfold hide in RH. unfold hide in POB.
           apply evt_done. right. left. split; [exact NL0|]. split; [exact ECN|].
           eapply ILEAVE_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           cp_close_imeml RT AF m c.
      *
        zs. zs. br_cases K3.
        -- assert (Enn : ir_have r = cpy_n s r)
             by (unfold cpy_n; cbv zeta; destruct (Z.ltb_spec (ir_have r) (is_length s)); destruct (Z.ltb_spec (ir_left r) (ir_have r)); destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
           zs. zs. zs. rewrite (land32_id (ir_have r)) by lia. zs. zs. zs. zs. zs.
           unfold hide in RH. unfold hide in POB.
           apply evt_done. right. right. split; [exact NL0|]. split; [lia|].
           rewrite <- Enn.
           do 15 eexists. split; [unfold CPCALLG_st, PC_COPY_RET, e_asan_memcpy; reflexivity|]. split; [| exact (AM _ MU WM)].
           cp_close_cpmG RT AF m c.
        -- assert (ECN : cpy_n s r = 0)
             by (unfold cpy_n; cbv zeta; destruct (Z.ltb_spec (ir_have r) (is_length s)); destruct (Z.ltb_spec (ir_left r) (ir_have r)); destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
           zs. zs. zs. zs. zs. if_true.
           unfold hide in RH. unfold hide in POB.
           apply evt_done. right. left. split; [exact NL0|]. split; [exact ECN|].
           eapply ILEAVE_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           cp_close_imeml RT AF m c.
Qed.

Local Ltac ul2 := unfold RT_STACK, STACK_WIN, USTACK_TOP in *; lia.

Theorem copy_coreG_ok : forall flush, copy_coreG RT flush.
Proof.
  intros flush X s c r Σ PMc q ms0 FDO MST HK HH E26 XO HS HW HT HP HM EF.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in HCORE, HREGS, HMF, HWF, HWB.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in Pw, Pwb, Phd, Pfl, Pgz, Pwin, Pin, Pin1, Pout, Pout1, Pisr, POB.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&_&H); exact H).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  pose proof (put_rangeG X (mkW s c r) HW HP) as RPUT. cbn [w_r] in RPUT.
  assert (HAV : ir_have r < 2^31 /\ ir_left r < 2^31) by (rewrite Pin in Rnh; rewrite Pout in Rpl; lia).
  assert (ELEN : arr_len (ix_input X) = ir_next r + ir_have r) by (rewrite <- Pin; lia).
  assert (ELEN2 : Z.of_nat (length (ix_rest0 X)) = ir_put r + ir_left r) by (rewrite <- Pout; lia).
  pose proof (cpy_n_range s r ltac:(lia) ltac:(lia) ltac:(lia)) as CNR.
  intros T cf Hcf Hk.
  pose proof (copyG_front X s c r Σ q ms0 HK HH E26 XO HS HREGS HP RLEN) as W0.
  to_cps RT AF W0 cf Hcf Σ MST. intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & HF & Hc1'). clear Hc1.
  destruct HF as [[EL0 HI]|[(NL0 & ECN & HLV)|(NL0 & CNP & x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & F1 & fc1 & m1 & -> & HM1 & HA1)]].
  -
    rewrite (arm_COPY_zero s c r EL0) in Hk. apply Hk. exists Σ. split; [apply za_same_refl0|].
    eapply ASTA_conseq; [exact Hc1'|]. intros ms' <-. split; [exact HI|]. cbn [wof].
    eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.
  -
    rewrite (arm_COPY_leave s c r NL0 ECN) in Hk. apply Hk. exists Σ. split; [apply za_same_refl0|].
    eapply ASTA_conseq; [exact Hc1'|]. intros ms' <-. split; [exact HLV| exact HP].
  -
    set (n := cpy_n s r) in *.
    rewrite (arm_COPY_run s c r NL0 ltac:(lia)) in Hk. fold n in Hk.
    pose proof HM1 as (_ & _ & _ & STK1 & _ & _ & IN1 & OUT1 & MI1 & CPA1 & _). cbn [w_s w_c w_r] in IN1, OUT1.
    pose proof (xo_stack _ XO) as XSt. pose proof (xo_ni _ XO) as XNi. pose proof (xo_no _ XO) as XNo. pose proof (xo_io _ XO) as XIO. unfold apart in XIO.
    pose proof HS as (LV & FRS & SP0).
    assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; clear - XSt; ul2).
    destruct (xo_nich _ XO) as (pi & ki & INpi & PI1 & PI2 & _). destruct (ix_out_home RT AF X Σ m1 XO HS HA1 CPA1) as (qo & lo' & QO1 & QO2 & _ & ACo & _ & _ & INqo).   (* n = 0: chunk or frame slot *)
    rewrite <- LV in INpi, INqo.

    set (src := map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) n)).
    assert (LSRC : length src = Z.to_nat n) by (subst src; unfold arr_slice; rewrite length_map, arr_slice_nat_length; reflexivity).
    assert (SRC : bytes_at asegs m1 (il_NI (ix_L X) + ir_next r) src).
    { subst src. rewrite <- (Zg_infl_pure.av8_sub (ix_input X) (arr_len (ix_input X)) (ir_next r) n) by lia.
      unfold iin, u8ro in IN1. pose proof IN1 as IN2.
      rewrite <- (firstn_skipn (Z.to_nat (ir_next r)) (av8 (ix_input X) (arr_len (ix_input X)))) in IN2.
      apply bytes_at_app in IN2. destruct IN2 as [_ IN2]. rewrite length_firstn, av8_length, Nat.min_l in IN2 by lia.
      rewrite <- (firstn_skipn (Z.to_nat n) (skipn _ _)) in IN2. apply bytes_at_app in IN2. destruct IN2 as [IN2 _].
      replace (il_NI (ix_L X) + ir_next r) with (il_NI (ix_L X) + Z.of_nat (Z.to_nat (ir_next r))) by lia. exact IN2. }
    pose proof (f_equal Z.of_nat LSRC) as LBS. rewrite Z2Nat.id in LBS by lia.

    assert (WRD : wr_at asegs m1 (il_NO (ix_L X) + ir_put r) n).
    { unfold iout in OUT1. pose proof (proj2 OUT1) as WR. rewrite Z_infl_defs.iout_bytes_length in WR by exact RPUT.
      apply (Zh_kit.wr_at_sub m1 _ _ _ _ WR); lia. }
    eapply (cps_realizes asegs _ _ T cf1).
    { apply (MCPY Σ PMc (wz PC_COPY_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X))
               (wz (il_NO (ix_L X) + ir_put r)) (wz (il_NI (ix_L X) + ir_next r)) (wz n) x13 x14 x15 x16 x17
               (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB) (wz n) (wz (il_NO (ix_L X) + ir_put r)) (wz (shad (ix_Fr X))) (wz (ix_Fr X))
               (wz (il_NI (ix_L X) + ir_next r)) (wz (ir_have r)) x28 x29 x30 x31 F1 fc1 m1
               (il_NO (ix_L X) + ir_put r) (il_NI (ix_L X) + ir_next r) src (ix_lo X) FDO MST eq_refl eq_refl); rewrite ?LBS.
      - reflexivity.
      - clear - XNo XSt RPUT. lia.
      - clear - XNi XSt Rn Rh ELEN. lia.
      - clear - CNR HAV. lia.
      - exact SRC.
      -
        split; [| left; clear - XNi PI2 ELEN Rn Rh CNR; lia]. intros NPOS. split.   (* [NULL] keep 0 < n *)
        + apply (acc_sub asegs m1 pi ki); [exact (proj2 (af_acc_live RT AF Σ m1 pi ki HA1 INpi))| first [clear - PI1 Rn Rh ELEN CNR; lia | lia]| clear - PI2 ELEN Rn Rh CNR; lia].   (* [NULL] *)
        + left. exists pi, ki. split; [exact INpi| clear - PI1 PI2 ELEN Rn Rh CNR NPOS; lia].
      -
        split; [| split].
        + intros _. split; [apply (acc_sub asegs m1 qo lo'); [exact ACo| clear - QO1 RPUT; lia| clear - QO2 ELEN2 RPUT CNR; lia]|].
          destruct INqo as [INqo | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)];
            [left; exists qo, lo'; split; [exact INqo| clear - QO1 QO2 ELEN2 RPUT CNR; lia]
            | right; left; exists fq, kq; split; [rewrite FRS; right; exact INfq| clear - FQ1 FQ2 QO1 QO2 ELEN2 RPUT CNR; lia]].
        + intros i Hi. destruct INqo as [INqo | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)];
            [right; right; left; exists qo, lo'; split; [exact INqo| clear - QO1 QO2 ELEN2 RPUT CNR Hi; lia]
            | right; right; right; left; exists fq, kq; split; [rewrite FRS; right; exact INfq| clear - FQ1 FQ2 QO1 QO2 ELEN2 RPUT CNR Hi; lia]].
        + exact WRD.
      - clear - XIO ELEN ELEN2 Rn Rh RPUT CNR. lia.
      - exact HA1.
      - exact MI1.
      - unfold call_ok. rewrite EUB. split; [exact STK1|]. clear - XSt SP0. rewrite SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN in *. split; [lia|]. split; [lia|]. split; [lia|].
        Z.div_mod_to_equations. lia. }
    { exact Hc1'. }
    clear Hc1'. intros cf2 Hc2. unfold icpt_post in Hc2.
    destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & RA2 & PRES2 & BY2) & Hc2'). clear Hc2.
    destruct RS2 as (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EUB in RA2, PRES2. rewrite LBS in PRES2.
    destruct (CPMG_after_call X Σ s c r n m1 m2 src XO HS HA1 HM1 Pwin (fun _ => Pwb) ltac:(lia) ltac:(lia) ltac:(lia) RA2 PRES2 BY2 LSRC) as [HM2 HA2].   (* [N4a] *)

    subst src. rewrite <- Pin in HM2.
    rewrite <- (Zg_infl_pure.iout_bytes_blit (ix_rest0 X) c (ic_input c) (ir_next r) (ir_put r) n) in HM2 by lia.
    change (icset_outbuf c (arr_blit (ic_outbuf c) (ir_put r) (ic_input c) (ir_next r) n)) with (cpy_c c r n) in HM2.
    rewrite (ret_pc_even PC_COPY_RET) in Hc2' by (unfold PC_COPY_RET; lia).

    pose proof (copyG_back X s c r n Σ (wz (il_NO (ix_L X) + ir_put r)) u0 u1 u2 d1 d2 d3 d4 d5 d6 d7 u3 u4 u5 u6 F2 fc1 m2 XO HS HM2 HA2 HREGS HP RLEN
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as W2.
    unfold CPRETG_st in W2. to_cps RT AF W2 cf2 Hc2' Σ MST. intros cf3 Hc3.
    apply Hk. exists Σ. split; [apply za_same_refl0|].
    eapply ASTA_conseq; [exact Hc3|]. intros ms' HI. split; [exact HI|]. cbn [wof].
    exact (PATG_copy_runG (ixP X) s c r n HP HREGS HM Pf0 ltac:(lia) ltac:(lia) ltac:(lia) HWF).
Qed.
End A_COPY.
