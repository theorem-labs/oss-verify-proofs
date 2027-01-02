(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [G1]                    DEV, NEW (          s2: slot 504 is fixed on the G1 side; hdrJA stays as it is).
   The 1.4 header arms' J states: Zg_infl_hdrJA's iframeKJ / IMEMKJ / ILOOPkJ / NBGkJ with the frame slot spb + 504
   FIXED at the dispatch's value v504 = (As + 56) >> 3, and spb + 488 still open.
   - At 1.4 the only stores to 504(s1) are the dispatch (       ), COPY (       ,        ) and CODELENS (       ).
     No path from a header-arm pc reaches one without passing the dispatch or PC_LEAVE (                          ,
            note), and the header arms reload 504 (       ,        ,        ,        ,         /        ,         /
            ,        : HCRC's tail).
   - At 1.4 COMMENT's crc path stores shad(check) to 488(s1) (       ), and it reaches HCRC; HCRC reads no 488. So
     488 stays open, as in hdrJA.
   The states here: iframeKJ5 / IMEMKJ5 / ILOOPkJ5 / NBGkJ5, the moves from IMEM / IMEMK / ILOOPh / ILOOPk, the
   weakening to hdrJA's J states (for the arms' IPOSTJ posts), and ma_close_imemkJ5 / hb_close_imemkJ5. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hdrJA.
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

Definition iframeKJ5 (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 v488 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_put r0 = ir_put r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells asegs m (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) v488
                                          (wz (Z.shiftr (il_As (ix_L X) + 56) 3)) j0 j112 j512 j520).
Definition IMEMKJ5 {ALLOC : allocator} := IMEMg iframeKJ5.
Definition IMEMKJ5_intro {ALLOC : allocator} := IMEMg_intro iframeKJ5.

Lemma IMEMKJ5_of_IMEMK {ALLOC : allocator} : forall X w m, IMEMK X w m -> IMEMKJ5 X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR].
  destruct HF as (r0 & j0 & j112 & j512 & j520 & E & HF).
  exists r0, (wz (Z.shiftr (il_As (ix_L X) + 108) 3)), j0, j112, j512, j520. split; [exact E| exact HF].
Qed.
Lemma IMEMKJ5_of_IMEM {ALLOC : allocator} : forall X w m, IMEM X w m -> IMEMKJ5 X w m.
Proof. intros X w m H. exact (IMEMKJ5_of_IMEMK X w m (IMEMK_of_IMEM X w m H)). Qed.

Lemma IMEMKJ_of_IMEMKJ5 {ALLOC : allocator} : forall X w m, IMEMKJ5 X w m -> IMEMKJ X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR].
  destruct HF as (r0 & v488 & j0 & j112 & j512 & j520 & E & HF).
  exists r0, v488, (wz (Z.shiftr (il_As (ix_L X) + 56) 3)), j0, j112, j512, j520. split; [exact E| exact HF].
Qed.

Lemma IMEMKJ5_regs {ALLOC : allocator} : forall X s c r r' m, IMEMKJ5 X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> IMEMKJ5 X (mkW s c r') m.
Proof.
  intros X s c r r' m (HF & HR) E22 E2 E3 E4. unfold IMEMKJ5, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & v488 & j0 & j112 & j512 & j520 & (F1 & F2 & F3 & F4) & HF). exists r0, v488, j0, j112, j512, j520.
  rewrite E22, E2, E3, E4. split; [repeat split; assumption| exact HF].
Qed.

Lemma IMEML_of_IMEMKJ5 {ALLOC : allocator} : forall X s c r r' m, IMEMKJ5 X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> IMEML X (mkW s c r') m.
Proof. intros X s c r r' m H. exact (IMEML_of_IMEMKJ X s c r r' m (IMEMKJ_of_IMEMKJ5 X (mkW s c r) m H)). Qed.

Section J5.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition ILOOPkJ5 (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (h26 q) (h27 q) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom asegs)
    /\ IMEMKJ5 X w m /\ ART RT Σ m.

Lemma ILOOPkJ5_intro : forall X w Σ pc x22 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x26 x30 x25 x27 x21 x20 x23 x31 x28 x29 x7 F (fc : fcsr0) m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) -> x21 = wz SHB ->
  IMEMKJ5 X w m -> ART RT Σ m ->
  ILOOPkJ5 X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILOOPkJ5. eexists. split; [reflexivity| split; assumption]. Qed.

Lemma ILOOPkJ5_of_ILOOPh : forall X w Σ pc q ms, ILOOPh RT X w Σ pc q ms -> ILOOPkJ5 X w Σ pc q ms.
Proof. intros X w Σ pc q ms (m & E & HM & HA). exists m. split; [exact E| split; [exact (IMEMKJ5_of_IMEM _ _ _ HM)| exact HA]]. Qed.
Lemma ILOOPkJ5_of_ILOOPk : forall X w Σ pc q ms, ILOOPk RT X w Σ pc q ms -> ILOOPkJ5 X w Σ pc q ms.
Proof. intros X w Σ pc q ms (m & E & HM & HA). exists m. split; [exact E| split; [exact (IMEMKJ5_of_IMEMK _ _ _ HM)| exact HA]]. Qed.
Lemma ILOOPkJ_of_ILOOPkJ5 : forall X w Σ pc q ms, ILOOPkJ5 X w Σ pc q ms -> ILOOPkJ RT X w Σ pc q ms.
Proof. intros X w Σ pc q ms (m & E & HM & HA). exists m. split; [exact E| split; [exact (IMEMKJ_of_IMEMKJ5 _ _ _ HM)| exact HA]]. Qed.

Lemma ILOOPkJ5_regs : forall X s c r r' Σ pc q ms, ILOOPkJ5 X (mkW s c r) Σ pc q ms ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ILOOPkJ5 X (mkW s c r') Σ pc q ms.
Proof.
  intros X s c r r' Σ pc q ms (m & E & HM & HA) E22 E2 E3 E4. exists m. split; [exact E|]. split; [| exact HA].
  eapply IMEMKJ5_regs; [exact HM| assumption..].
Qed.

Definition NBGkJ5 (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPkJ5 X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').
End J5.

(** the closes at IMEMKJ5 (hdrJA's ma_close_imemkJ / hb_close_imemkJ with v504 fixed: 5 open frame values, not 6) *)
Ltac ma_close_imemkJ5 RT AF m c :=
  lazymatch goal with |- IMEMKJ5 ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMKJ5_intro
    ltac:(idtac; lazymatch goal with |- iframeKJ5 _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 5 eexists; split; [ired; repeat split; reflexivity | unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM] end end end)
  end end.

Ltac hb_close_imemkJ5 RT AF m c :=
  lazymatch goal with |- IMEMKJ5 ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  hb_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMKJ5_intro
    ltac:(idtac; lazymatch goal with |- iframeKJ5 _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 5 eexists; split; [ired; repeat split; reflexivity | unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM] end end end)
  end end.
