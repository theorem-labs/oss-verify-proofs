(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_dkit.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (12) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_dkit.v, source md5
  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inffast_win.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastModel ubsan_halts.Z.InffastCtx ubsan_halts.Z.InffastSafe ubsan_halts.Z.InffastMem.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_inffastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).
Notation brk_s := Zg_inffast_exit.brk_s.
Notation brk_c := Zg_inffast_exit.brk_c.
Notation OBT := Zg_inffast_copy.OBT.

Section States.
Context {ALLOC : allocator}.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (F : bvmap 5 word) (fc : fcsr0).
Let L := ix_L X.
Let xx := ffx_of s c r.

Definition FFDA (f : ffs) (pc : Z) (x1 x6 x8 x10 x11 x13 x15 x16 x18 x21 : word) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ff_spA X)) (ix_gp X) (ix_tp X) (wz (-1)) x6 (wz (il_S L + 8))
          x8 (wz SHB) x10 x11 (wz (il_S L)) x13
          (wz (il_NI L + f_in f)) x15 x16 (wz (il_NO L + f_out f))
          x18 (wz (il_As L)) (wz (x_lmask xx)) x21
          (wz (f_hold f)) (wz (f_bits f)) (wz (cp_addr haII L (is_distcode s))) (wz (cp_addr haII L (is_lencode s)))
          (wz (il_NO L + x_end xx)) (wz (il_NI L + x_last xx)) (wz (il_S L + 32)) (wz (il_S L + 24))
          (wz (Z.shiftr (il_S L + 8) 3 + SHB)) (wz 2))
     F (wz pc) fc None m (seg_rom asegs).

Lemma FFDA_intro2 : forall f pc y1 y6 y8 y10 y11 y13 y15 y16 y18 y21
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m,
  x1 = y1 -> x6 = y6 -> x8 = y8 -> x10 = y10 -> x11 = y11 -> x13 = y13 -> x15 = y15 -> x16 = y16 -> x18 = y18 -> x21 = y21 ->
  x2 = wz (ff_spA X) -> x3 = ix_gp X -> x4 = ix_tp X -> x5 = wz (-1) -> x7 = wz (il_S L + 8) ->
  x9 = wz SHB -> x12 = wz (il_S L) ->
  x14 = wz (il_NI L + f_in f) -> x17 = wz (il_NO L + f_out f) -> x19 = wz (il_As L) ->
  x20 = wz (x_lmask xx) -> x22 = wz (f_hold f) -> x23 = wz (f_bits f) ->
  x24 = wz (cp_addr haII L (is_distcode s)) -> x25 = wz (cp_addr haII L (is_lencode s)) ->
  x26 = wz (il_NO L + x_end xx) -> x27 = wz (il_NI L + x_last xx) -> x28 = wz (il_S L + 32) -> x29 = wz (il_S L + 24) ->
  x30 = wz (Z.shiftr (il_S L + 8) 3 + SHB) -> x31 = wz 2 ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom asegs)
  = FFDA f pc y1 y6 y8 y10 y11 y13 y15 y16 y18 y21 m.
Proof. intros. subst. reflexivity. Qed.

Lemma FFLA_intro2 : forall f pc y1 y6 y10 y11 y13 y15 y16 y21
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m,
  x1 = y1 -> x6 = y6 -> x10 = y10 -> x11 = y11 -> x13 = y13 -> x15 = y15 -> x16 = y16 -> x21 = y21 ->
  x2 = wz (ff_spA X) -> x3 = ix_gp X -> x4 = ix_tp X -> x5 = wz (-1) -> x7 = wz (il_S L + 8) ->
  x8 = wz (Z.shiftr (il_S L + 32) 3 + SHB) -> x9 = wz SHB -> x12 = wz (il_S L) ->
  x14 = wz (il_NI L + f_in f) -> x17 = wz (il_NO L + f_out f) -> x18 = wz (Z.shiftr (il_S L) 3 + SHB) -> x19 = wz (il_As L) ->
  x20 = wz (x_lmask xx) -> x22 = wz (f_hold f) -> x23 = wz (f_bits f) ->
  x24 = wz (cp_addr haII L (is_distcode s)) -> x25 = wz (cp_addr haII L (is_lencode s)) ->
  x26 = wz (il_NO L + x_end xx) -> x27 = wz (il_NI L + x_last xx) -> x28 = wz (il_S L + 32) -> x29 = wz (il_S L + 24) ->
  x30 = wz (Z.shiftr (il_S L + 8) 3 + SHB) -> x31 = wz 2 ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom asegs)
  = FFLA X s c r F fc f pc y1 y6 y10 y11 y13 y15 y16 y21 m.
Proof. intros. subst. reflexivity. Qed.

Lemma FFXA_intro2 : forall f x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 pc m,
  x2 = wz (ff_spA X) -> x3 = ix_gp X -> x4 = ix_tp X -> x7 = wz (il_S L + 8) ->
  x8 = wz (Z.shiftr (il_S L + 32) 3 + SHB) -> x12 = wz (il_S L) ->
  x14 = wz (il_NI L + f_in f) -> x17 = wz (il_NO L + f_out f) -> x18 = wz (Z.shiftr (il_S L) 3 + SHB) ->
  x22 = wz (f_hold f) -> x23 = wz (f_bits f) ->
  x26 = wz (il_NO L + x_end xx) -> x27 = wz (il_NI L + x_last xx) -> x28 = wz (il_S L + 32) -> x29 = wz (il_S L + 24) ->
  x30 = wz (Z.shiftr (il_S L + 8) 3 + SHB) -> pc = PA_FF_EXIT ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom asegs)
  = FFXA X s c r F fc f x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 m.
Proof. intros. subst. reflexivity. Qed.
End States.

Section RTS.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Mem.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave).

Definition FRMA (v0 v24 v48 v56 : word) (m : mem) : Prop :=
  rw_cells asegs m (ff_spA X) (ff_frame_cellsA X s c r sv v0 v24 v48 v56).

Definition FOUT (ob : arr) (out : Z) (m : mem) : Prop :=
  u8arr asegs m (il_NO (ix_L X)) (Z_infl_defs.iout_bytes (ix_rest0 X) (icset_outbuf c ob) out).

Definition FFMsA (me : mem) : Prop :=
  isA haII asegs me (ix_L X) s /\ isT asegs me (ix_L X) s /\ izs haII asegs me (ix_L X) c
  /\ icodes asegs me (ix_L X) s /\ iwin asegs me (ix_L X) s /\ iin me X
  /\ iarrs s /\ ilay_okA haII (ix_L X) s
  /\ zsh asegs me (il_S (ix_L X)) 14.

Lemma FFMA_split : forall f m, FFMA X s c r sv f m ->
  FFMsA m /\ (exists v0 v24 v48 v56, FRMA v0 v24 v48 v56 m) /\ FOUT (f_ob f) (f_out f) m /\ mem_inv asegs m.
Proof.
  intros f m (FR & GA & GT & ZS & Gc & Gw & IN & OUT & MI & ARR & LAY & ZSH).
  split; [| split; [exact FR| split; [exact OUT| exact MI]]].
  split; [exact GA|]. split; [exact GT|]. split; [exact ZS|]. split; [exact Gc|]. split; [exact Gw|]. split; [exact IN|].
  split; [exact ARR|]. split; [exact LAY| exact ZSH].
Qed.

Lemma ffma_of_parts : forall f m v0 v24 v48 v56, FFMsA m -> FRMA v0 v24 v48 v56 m -> FOUT (f_ob f) (f_out f) m -> mem_inv asegs m ->
  FFMA X s c r sv f m.
Proof.
  intros f m v0 v24 v48 v56 (GA & GT & ZS & Gc & Gw & IN & ARR & LAY & ZSH) FR OUT MI.
  split; [exists v0, v24, v48, v56; exact FR|].
  split; [exact GA|]. split; [exact GT|]. split; [exact ZS|]. split; [exact Gc|]. split; [exact Gw|]. split; [exact IN|].
  split; [exact OUT|]. split; [exact MI|]. split; [exact ARR|]. split; [exact LAY| exact ZSH].
Qed.

Lemma ffmag_of_parts : forall s1 c1 f m v0 v24 v48 v56,
  isA haII asegs m (ix_L X) s1 -> isT asegs m (ix_L X) s -> izs haII asegs m (ix_L X) c1 -> icodes asegs m (ix_L X) s -> iwin asegs m (ix_L X) s -> iin m X ->
  iarrs s -> ilay_okA haII (ix_L X) s -> zsh asegs m (il_S (ix_L X)) 14 ->
  FRMA v0 v24 v48 v56 m -> FOUT (f_ob f) (f_out f) m -> mem_inv asegs m ->
  FFMAg X s c r sv s1 c1 f m.
Proof.
  intros s1 c1 f m v0 v24 v48 v56 GA GT ZS Gc Gw IN ARR LAY ZSH FR OUT MI.
  split; [exists v0, v24, v48, v56; exact FR|].
  split; [exact GA|]. split; [exact GT|]. split; [exact ZS|]. split; [exact Gc|]. split; [exact Gw|]. split; [exact IN|].
  split; [exact OUT|]. split; [exact MI|]. split; [exact ARR|]. split; [exact LAY| exact ZSH].
Qed.

Lemma FFMsA_transport : forall Σ (me m' : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> (is_window_blk s <> None -> ix_hasw X = true) ->
  is_wbits s = ix_wb X ->   (* [N4a] *)
  FFMsA me -> munch (ffWl X) me m' -> wmono asegs me m' -> FFMsA m'.
Proof.
  intros Σ me m' XO HSg HA Whas Fwb (GA & GT & ZS & Gc & Gw & IN & ARR & LAY & ZSH) MU WM.
  pose proof (proj2 (ix_strm_apart RT AF X Σ me XO HSg HA)) as SNO. pose proof (proj2 (ix_zsh_apart RT AF X Σ me XO HSg HA)) as ZNO. ix_open XO.
  destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). destruct XLay as (S0 & S8 & SLO & STOP & _). clear XFr.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  unfold ffWl, ff_spA in MU. zhide.
  itr_groupsA MU WM.
  lazymatch type of MU with munch ?W _ _ => apply (zsh_munch asegs W me m' (il_S (ix_L X)) 14) in ZSH; [| exact MU| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]; lia] end.
  split; [exact GA|]. split; [exact GT|]. split; [exact ZS|]. split; [exact Gc|]. split; [exact Gw|]. split; [exact IN|].
  split; [exact ARR|]. split; [exact LAY| exact ZSH].
Qed.

End Mem.

Definition ffWbA (X : ictx) : list ivl :=
  [(ff_spA X, ff_spA X + 240); (il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)));
   (il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)].

Lemma ffWl_sub_WbA : forall X, sub_fp (ffWl X) (ffWbA X).
Proof. intros X x. unfold ffWl, ffWbA. cbn [outside]. intros (A & B & C & D & _). split; [exact A| split; [exact B| exact I]]. Qed.
Lemma ffWbA_sub_WA : forall X, ix_lo X <= ff_spA X -> sub_fp (ffWbA X) (ffWA X).
Proof.
  intros X H x. unfold ffWbA, ffWA, ff_spA in *. cbn [outside]. intros (A & B & C & D & _). repeat split; try exact I; lia.
Qed.
Lemma munch_Wl_WbA : forall X (m m' : mem), munch (ffWl X) m m' -> munch (ffWbA X) m m'.
Proof. intros X m m' MU. eapply munch_weaken; [apply ffWl_sub_WbA| exact MU]. Qed.

Lemma FSTAT_munch : forall X Σ s r (m m' : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> FSTAT X s r m -> munch (ffWbA X) m m' -> wmono asegs m m' -> FSTAT X s r m'.
Proof.
  intros X Σ s r m m' XO HSg HA (FRK & SAV & FAK & STK & Gl & Gw) MU WM.
  pose proof (ix_fr_apart RT AF X Σ m XO HSg HA) as (FA1 & FA2 & FA3 & FA4). ix_open XO.
  destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8). destruct XLay as (S0 & S8 & SLO & STOP & SA & _).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in SA.
  destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _). destruct (ix_fr_apart_out RT AF X Σ m XO HSg HA q l INq) as [FA3q FA4q]. clear FA3 FA4.
  pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SRF.
  unfold ffWbA, ff_spA in MU. unfold FSTAT.
  split.
  { (* [A14] g-residue 11-11: at 1.4 iframeK quantifies 4 junk lists after r0 (j0 j112 j512 j520) *)
    destruct FRK as (r0 & j0 & j112 & j512 & j520 & EQS & FRK). exists r0, j0, j112, j512, j520. split; [exact EQS|].
    eapply rw_cells_transport; [exact FRK| exact MU| exact WM|]. unfold iframe_cells, islots.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ app length disjoint_from]. repeat split; try exact I; lia. }
  split; [eapply isaved_munch; [exact SAV| exact MU| exact WM| intros lo hi [E|[E|[E|[E|[]]]]]; injection E as <- <-; left; lia| lia]|].
  split.
  { eapply ifake_munch; [exact FAK| exact MU| exact WM|]. destruct XFr as (F0 & F32 & FLO & _ & FAs & FS & _). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in FAs, FS.
    intros lo hi [E|[E|[E|[E|[]]]]]; injection E as <- <-; split; lia. }
  split; [eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| unfold ff_spA; cbn [disjoint_from]; lia]|].
  clear FA1 FA2 FA3q FA4q XFr SRF FRK SAV FAK STK INq Q1 Q2. zhide.
  itr_groupsA MU WM. split; [exact Gl| exact Gw].
Qed.

Section TP.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).

Definition TPOSTA (me : mem) (res : fstep) : machine_state -> Prop :=
  match res with
  | FCont f' => fun ms' => exists x1 x6 x10 x11 x13 x15 x16 x21 m',
      ms' = FFLA X s c r F fc f' PA_FF_COND x1 x6 x10 x11 x13 x15 x16 x21 m'
      /\ munch (ffWbA X) me m' /\ wmono asegs me m' /\ mem_inv asegs m'
      /\ FFMA X s c r sv f' m' /\ FINV (ixP X) s c f'
  | FBreak f' md g => fun ms' => exists x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 m',
      ms' = FFXA X s c r F fc f' x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 m'
      /\ munch (ffWbA X) me m' /\ wmono asegs me m' /\ mem_inv asegs m'
      /\ FFMAg X s c r sv (brk_s s (Some (md, g))) (brk_c c (Some (md, g))) f' m' /\ FINV (ixP X) s c f'
  end.

Definition ff_brk_postA (f : ffs) (mm : option (Z * option Z)) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 m',
    ms' = FFXA X s c r F fc f x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 m'
    /\ munch (ffWbA X) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ FFMAg X s c r sv (brk_s s mm) (brk_c c mm) f m'.

Lemma tpostA_of_brk : forall f md g (me m : mem) ms',
  ff_brk_postA f (Some (md, g)) m ms' -> FINV (ixP X) s c f -> munch (ffWl X) me m -> wmono asegs me m ->
  TPOSTA me (FBreak f md g) ms'.
Proof.
  intros f md g me m ms' (y1 & y5 & y6 & y9 & y10 & y11 & y13 & y15 & y16 & y19 & y20 & y21 & y24 & y25 & y31 & m' & -> & MU & WM & MI' & HMg) FI MU0 WM0.
  cbn [TPOSTA]. do 16 eexists. split; [reflexivity|].
  split; [eapply munch_trans; [apply munch_Wl_WbA; exact MU0| exact MU]|].
  split; [eapply wmono_trans; [exact WM0| exact WM]|]. split; [exact MI'|]. split; [exact HMg| exact FI].
Qed.

Lemma tpostA_of_copy : forall g v0 v24 v48 v56 (me m' : mem) x1 x6 x10 x11 x13 x15 x16 x21,
  forall Σ, ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> (is_window_blk s <> None -> ix_hasw X = true) ->
  is_wbits s = ix_wb X ->   (* [N4a] *)
  FFMsA X s c me -> munch (ffWl X) me m' -> wmono asegs me m' -> mem_inv asegs m' ->
  FRMA X s c r sv v0 v24 v48 v56 m' -> FOUT X c (f_ob g) (f_out g) m' -> FINV (ixP X) s c g ->
  TPOSTA me (FCont g) (FFLA X s c r F fc g PA_FF_COND x1 x6 x10 x11 x13 x15 x16 x21 m').
Proof.
  intros g v0 v24 v48 v56 me m' x1 x6 x10 x11 x13 x15 x16 x21 Σ XO HSg HA Whas Fwb HS MU WM MI FR OUT FI.
  cbn [TPOSTA]. do 9 eexists. split; [reflexivity|].
  split; [apply munch_Wl_WbA; exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| exact FI].
  eapply ffma_of_parts; [eapply (FFMsA_transport X s c Σ); [exact XO| exact HSg| exact HA| exact Whas| exact Fwb| exact HS| exact MU| exact WM]| exact FR| exact OUT| exact MI].
Qed.

End TP.

Lemma ART_of_ffWl : forall X Σ (me m : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> munch (ffWl X) me m -> wmono asegs me m -> ART RT Σ m.
Proof.
  intros X Σ me m XO HS HA MU WM. apply (ART_ffWA RT AF X Σ me m XO HS HA); [| exact WM].
  eapply munch_weaken; [| exact MU]. intros x Hx. apply ffWl_sub; [| exact Hx]. pose proof (xo_stack _ XO). unfold ff_spA. lia.
Qed.
Lemma ART_of_ffWbA : forall X Σ (me m : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> munch (ffWbA X) me m -> wmono asegs me m -> ART RT Σ m.
Proof.
  intros X Σ me m XO HS HA MU WM. apply (ART_ffWA RT AF X Σ me m XO HS HA); [| exact WM].
  eapply munch_weaken; [| exact MU]. apply ffWbA_sub_WA. pose proof (xo_stack _ XO). unfold ff_spA. lia.
Qed.

Lemma in_acc1 : forall X Σ (m : mem) j, ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> 0 <= j < arr_len (ix_input X) ->
  acc asegs m (il_NI (ix_L X) + j) 1.
Proof.
  intros X Σ m j XO (LV & _) HA Hj. destruct (xo_nich _ XO) as (p & k & INp & P1 & P2 & _). rewrite <- LV in INp.
  apply (acc_sub asegs m p k); [exact (proj2 (af_acc_live RT AF Σ m p k HA INp))| lia| lia].
Qed.

(* n = 0: inflate_fast's room is a live chunk (out_live; a frame-slot room is shorter than its 258 bytes) *)
Lemma out_acc1A : forall X Σ (m : mem) o, out_live X -> IΣ RT X Σ -> ART RT Σ m -> 0 <= o < Z.of_nat (length (ix_rest0 X)) ->
  acc asegs m (il_NO (ix_L X) + o) 1.
Proof.
  intros X Σ m o (q & l & INq & Q1 & Q2) (LV & _) HA Ho. rewrite <- LV in INq.
  apply (acc_sub asegs m q l); [exact (proj2 (af_acc_live RT AF Σ m q l HA INq))| lia| lia].
Qed.

Section Rd.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs).

Lemma ff_in_readA : forall j (me m : mem) a, ix_ok X -> ff_typed (ixP X) s c r -> FFMsA X s c me -> munch (ffWl X) me m ->
  0 <= j < arr_len (ic_input c) -> a = wa (il_NI (ix_L X) + j) ->
  ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 (arr_get (ic_input c) j)] /\ 0 <= arr_get (ic_input c) j < 256.
Proof.
  intros j me m a XO HT HS MU Hj ->.
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & _).
  cbn [ixP Z_infl_defs.ix_input] in Pin, Bin.
  destruct HS as (GA & GT & ZS & Gc & Gwin & IN & ARRS & LAY & ZSH). ix_open XO. unfold iin in IN. unfold ffWl, ff_spA in MU.
  destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8).
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  assert (Hj' : 0 <= j < arr_len (ix_input X)) by (rewrite <- Pin; exact Hj).
  eapply u8ro_transport in IN; [| exact MU| cbn [disjoint_from]; rewrite av8_length; slia].
  split; [| apply Bin]. rewrite Pin.
  apply (u8ro_read asegs m (il_NI (ix_L X)) (av8 (ix_input X) (arr_len (ix_input X))) j); [exact IN| apply av8_nth; exact Hj'| lia| reflexivity].
Qed.

Lemma icodes_now : forall (me m : mem), ix_ok X -> FFMsA X s c me -> munch (ffWl X) me m -> icodes asegs m (ix_L X) s.
Proof.
  intros me m XO (GA & GT & ZS & Gc & _) MU. ix_open XO. destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5 & XS6 & XS7 & XS8).
  unfold ffWl, ff_spA in MU.
  lazymatch type of MU with munch ?W _ _ => apply (icodes_munch asegs me m (ix_L X) s W) in Gc; [| exact MU| cbn [disjoint_from]; slia] end. exact Gc.
Qed.
End Rd.
End RTS.
