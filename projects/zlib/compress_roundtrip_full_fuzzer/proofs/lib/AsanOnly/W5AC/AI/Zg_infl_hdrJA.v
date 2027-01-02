(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N6a]                          NEW. J-level machine states for the gzip header arms on the RT ASan image.
   COMMENT's header-crc path overwrites the frame slot spb + 504 (                     : shad(check) kept across
   crc32) and nothing restores it before the arm leaves (        -> PC_LEAVE) or falls into HCRC; the dispatch
   re-stores it (       ), and no code from PC_LEAVE on reads it.  Z_infl_defsA's iframe / iframeK fix the slot
   (v504 = (As + 92) >> 3);        's r9b ruling widened iframeL (IMEML / ILEAVE) and states the header arms'
   arm_stmtzA with IPOSTJ (IHEAD / ILEAVE) (                    ;               ). The states here:
   - iframeKJ / IMEMKJ / ILOOPkJ: ILOOPk with any v504 (and r0's next / in / out / put / ret in the frame);
   - IMEML_of_IMEMKJ, NBGkJ (ILOOPkJ or ILEAVE);
   - ma_close_imemJ / _imemkJ / _imemlJ and hb_close_imemJ / _imemkJ: the closes at IMEMJ / IMEMKJ / IMEML. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hbufA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition iframeKJ (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 v488 v504 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_put r0 = ir_put r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells asegs m (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) v488 v504 j0 j112 j512 j520).
Definition IMEMKJ {ALLOC : allocator} := IMEMg iframeKJ.
Definition IMEMKJ_intro {ALLOC : allocator} := IMEMg_intro iframeKJ.

Lemma IMEMKJ_of_IMEMK {ALLOC : allocator} : forall X w m, IMEMK X w m -> IMEMKJ X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR].
  destruct HF as (r0 & j0 & j112 & j512 & j520 & E & HF).
  exists r0, (wz (Z.shiftr (il_As (ix_L X) + 108) 3)), (wz (Z.shiftr (il_As (ix_L X) + 56) 3)), j0, j112, j512, j520. split; [exact E| exact HF].
Qed.
Lemma IMEMKJ_of_IMEM {ALLOC : allocator} : forall X w m, IMEM X w m -> IMEMKJ X w m.
Proof. intros X w m H. exact (IMEMKJ_of_IMEMK X w m (IMEMK_of_IMEM X w m H)). Qed.
Lemma IMEMKJ_of_IMEMJ {ALLOC : allocator} : forall X w m, IMEMJ X w m -> IMEMKJ X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR].
  destruct HF as (v488 & v504 & j0 & j112 & j512 & j520 & HF).
  exists (w_r w), v488, v504, j0, j112, j512, j520. split; [repeat split; reflexivity| exact HF].
Qed.

Lemma IMEMKJ_regs {ALLOC : allocator} : forall X s c r r' m, IMEMKJ X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> IMEMKJ X (mkW s c r') m.
Proof.
  intros X s c r r' m (HF & HR) E22 E2 E3 E4. unfold IMEMKJ, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & v488 & v504 & j0 & j112 & j512 & j520 & (F1 & F2 & F3 & F4) & HF). exists r0, v488, v504, j0, j112, j512, j520.
  rewrite E22, E2, E3, E4. split; [repeat split; assumption| exact HF].
Qed.

Lemma IMEML_of_IMEMKJ {ALLOC : allocator} : forall X s c r r' m, IMEMKJ X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> IMEML X (mkW s c r') m.
Proof.
  intros X s c r r' m (HF & HR) E22 E2 E4. unfold IMEMKJ, IMEML, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & v488 & v504 & j0 & j112 & j512 & j520 & (F1 & F2 & F3 & F4) & HF).
  exists r0, (wz (ir_ret r0)), v488, v504, j0, j112, j512, j520. rewrite E22, E2, E4. split; [exact F1| split; [exact F2| split; [exact F3| exact HF]]].
Qed.

Section J.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition ILOOPkJ (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (h26 q) (h27 q) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom asegs)
    /\ IMEMKJ X w m /\ ART RT Σ m.

Lemma ILOOPkJ_intro : forall X w Σ pc x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F (fc : fcsr0) m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) -> x21 = wz SHB ->
  IMEMKJ X w m -> ART RT Σ m ->
  ILOOPkJ X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILOOPkJ. eexists. split; [reflexivity| split; assumption]. Qed.

Lemma ILOOPkJ_of_ILOOPh : forall X w Σ pc q ms, ILOOPh RT X w Σ pc q ms -> ILOOPkJ X w Σ pc q ms.
Proof. intros X w Σ pc q ms (m & E & HM & HA). exists m. split; [exact E| split; [exact (IMEMKJ_of_IMEM _ _ _ HM)| exact HA]]. Qed.
Lemma ILOOPkJ_of_ILOOPk : forall X w Σ pc q ms, ILOOPk RT X w Σ pc q ms -> ILOOPkJ X w Σ pc q ms.
Proof. intros X w Σ pc q ms (m & E & HM & HA). exists m. split; [exact E| split; [exact (IMEMKJ_of_IMEMK _ _ _ HM)| exact HA]]. Qed.

Lemma ILOOPkJ_regs : forall X s c r r' Σ pc q ms, ILOOPkJ X (mkW s c r) Σ pc q ms ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ILOOPkJ X (mkW s c r') Σ pc q ms.
Proof.
  intros X s c r r' Σ pc q ms (m & E & HM & HA) E22 E2 E3 E4. exists m. split; [exact E|]. split; [| exact HA].
  eapply IMEMKJ_regs; [exact HM| assumption..].
Qed.

Definition NBGkJ (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPkJ X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').
End J.

(** the frame's junk slots (islots' CB 8 cells at spb + 0 and spb + 112) after a C8 store there, back to CB 8, so the
    J-level frames close.  [A14] 1.4 spills left (t4) at +112 before the header crc calls (EXTRA        , NAME        ,
    COMMENT        ) and a7 / a0 at +0 (       ,        ; NAME's shad(check) at        ); it does not spill ra (1.3.1's
    +16) since ra is reloaded from +408.  On a CB 8 cell they are harmless (CB 8 (j ++ [])) *)
Ltac frame_cb112 FRM :=
  lazymatch type of FRM with
  | rw_cells ?sg ?mm ?AA (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?c11 :: ?c12 :: ?c13
                           :: ?d :: ?rest) =>
      apply (rw_cells_merge sg mm AA [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13] [d] rest) in FRM;
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRM
  end.
Ltac frame_cb0 FRM :=
  lazymatch type of FRM with
  | rw_cells ?sg ?mm ?AA (?d :: ?rest) =>
      apply (rw_cells_merge sg mm AA [] [d] rest) in FRM; cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRM
  end.
Ltac frame_cbs FRM := try frame_cb112 FRM; try frame_cb0 FRM.

(** the closes at the J-level states (frame_tac of
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_c_kitA.ma_close_imem / _imemk with
  v504 left open, the
    junk slots merged back first) *)
Ltac ma_close_imemJ RT AF m c :=
  lazymatch goal with |- IMEMJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMJ_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 6 eexists; unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM end)
  end end.

Ltac ma_close_imemkJ RT AF m c :=
  lazymatch goal with |- IMEMKJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMKJ_intro
    ltac:(idtac; lazymatch goal with |- iframeKJ _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 6 eexists; split; [ired; repeat split; reflexivity | unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM] end end end)
  end end.

Ltac ma_close_imemlJ RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with |- iframeL _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 7 eexists; split; [ired; reflexivity| split; [ired; reflexivity| split; [ired; reflexivity| unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM]]] end end end)
  end end.

Ltac hb_close_imemJ RT AF m c :=
  lazymatch goal with |- IMEMJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  hb_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMJ_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 6 eexists; unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM end)
  end end.

Ltac hb_close_imemkJ RT AF m c :=
  lazymatch goal with |- IMEMKJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  hb_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMKJ_intro
    ltac:(idtac; lazymatch goal with |- iframeKJ _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 6 eexists; split; [ired; repeat split; reflexivity | unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM] end end end)
  end end.
