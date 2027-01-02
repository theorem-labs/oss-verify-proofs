(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV draft (ASan 1.4 inflate rep), from the d10-asan stage copy: inflate_fast's frame keeps &state->sane, &state->bits, &state->hold and their shadows; by the field map they move 7144 / 88 / 80 -> 7160 / 104 / 96 (1.4 inflate_fast: addw t1,t1,-1032; add s4,s3,104; add a0,s3,96, at the same pcs; its 21 changed immediates are all field-map moves). Not built. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_defs.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_inffastA_defs.v, source md5
  , mover md5                                  *)
(* reloc-w5rta d0a972f530c7e970b842a6b9a1f88676 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastModel ubsan_halts.Z.InffastCtx ubsan_halts.Z.InffastSafe ubsan_halts.Z.InffastMem
  ubsan_halts.Z.RefInffast17 ubsan_halts.Z.RefInffast_run.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).

Definition PA_FF_LOOP : Z := 0xa64f4.
Definition PA_FF_DOLEN : Z := 0xa6578.
Definition PA_FF_LIT : Z := 0xa6620.
Definition PA_FF_COND : Z := 0xa6654.
Definition PA_FF_LEN : Z := 0xa6660.
Definition PA_FF_DLOOK : Z := 0xa66c8.
Definition PA_FF_DODIST : Z := 0xa6750.
Definition PA_FF_DIST : Z := 0xa67f0.
Definition PA_FF_DTAIL : Z := 0xa687c.
Definition PA_FF_WIN : Z := 0xa68c8.
Definition PA_FF_OUT : Z := 0xa6970.
Definition PA_FF_W3J : Z := 0xa6c4c.
Definition PA_FF_W3 : Z := 0xa6ce8.
Definition PA_FF_BRK1 : Z := 0xa6fd0.
Definition PA_FF_BRK2 : Z := 0xa70fc.
Definition PA_FF_BRK3 : Z := 0xa7128.
Definition PA_FF_EXIT : Z := 0xa7038.
Definition FFA_FRAME : Z := 240.

Definition ff_spA (X : ictx) : Z := ix_spb X + -240.

Section Frame.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs).
Let L := ix_L X.
Let xx := ffx_of s c r.

Definition ff_frame_cellsA (sv : ffsave) (v0 v24 v48 v56 : word) : list cell :=
  [C8 v0; C8 (wz (is_wnext s + is_wsize s)); C8 (wz (is_wsize s)); C8 v24; C8 (wz (is_whave s));
   C8 (wz (win_addr L (is_window_blk s))); C8 v48; C8 v56; C8 (wz (il_As L + 7160)); C8 (wz (il_NO L + x_beg xx));
   C8 (wz (x_dmask xx)); C8 (wz (Z.shiftr (il_As L + 104) 3 + SHB)); C8 (wz (Z.shiftr (il_As L + 96) 3 + SHB));
   C8 (wz (il_As L + 104)); C8 (wz (il_As L + 96)); C8 (wz (Z.shiftr (il_S L + 24) 3 + SHB)); C8 (wz (is_wnext s));
   C8 (fs_x27 sv); C8 (fs_x26 sv); C8 (fs_x25 sv); C8 (fs_x24 sv); C8 (fs_x23 sv); C8 (fs_x22 sv);
   C8 (fs_x21 sv); C8 (fs_x20 sv); C8 (fs_x19 sv); C8 (fs_x18 sv); C8 (fs_x9 sv); C8 (fs_x8 sv); C8 (fs_ra sv)].

Definition ff_frame_cellsJ (sv : ffsave) (j0 j24 j48 j56 : list byte) : list cell :=
  [CB 8 j0; C8 (wz (is_wnext s + is_wsize s)); C8 (wz (is_wsize s)); CB 8 j24; C8 (wz (is_whave s));
   C8 (wz (win_addr L (is_window_blk s))); CB 8 j48; CB 8 j56; C8 (wz (il_As L + 7160)); C8 (wz (il_NO L + x_beg xx));
   C8 (wz (x_dmask xx)); C8 (wz (Z.shiftr (il_As L + 104) 3 + SHB)); C8 (wz (Z.shiftr (il_As L + 96) 3 + SHB));
   C8 (wz (il_As L + 104)); C8 (wz (il_As L + 96)); C8 (wz (Z.shiftr (il_S L + 24) 3 + SHB)); C8 (wz (is_wnext s));
   C8 (fs_x27 sv); C8 (fs_x26 sv); C8 (fs_x25 sv); C8 (fs_x24 sv); C8 (fs_x23 sv); C8 (fs_x22 sv);
   C8 (fs_x21 sv); C8 (fs_x20 sv); C8 (fs_x19 sv); C8 (fs_x18 sv); C8 (fs_x9 sv); C8 (fs_x8 sv); C8 (fs_ra sv)].
Lemma ff_frame_J2A : forall (m : mem) A sv j0 j24 j48 j56, rw_cells asegs m A (ff_frame_cellsJ sv j0 j24 j48 j56) ->
  exists v0 v24 v48 v56, rw_cells asegs m A (ff_frame_cellsA sv v0 v24 v48 v56).
Proof.
  intros m A sv j0 j24 j48 j56 H. pose proof (proj1 (proj1 H)) as WF. unfold ff_frame_cellsJ in WF. cbn [cells_wf cell_wf] in WF.
  destruct WF as (L0 & _ & _ & L24 & _ & _ & L48 & L56 & _).
  destruct (le8_of_bytes j0 L0) as (z0 & _ & E0). destruct (le8_of_bytes j24 L24) as (z24 & _ & E24).
  destruct (le8_of_bytes j48 L48) as (z48 & _ & E48). destruct (le8_of_bytes j56 L56) as (z56 & _ & E56).
  exists (wz z0), (wz z24), (wz z48), (wz z56). apply (rw_cells_recast m A _ _ H).
  - unfold ff_frame_cellsA. cbn [cells_wf cell_wf]. repeat split; exact I.
  - unfold ff_frame_cellsA, ff_frame_cellsJ. cbn [cells_bytes cbytes]. rewrite E0, E24, E48, E56. reflexivity.
Qed.
End Frame.

Section States.
Context {ALLOC : allocator}.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (F : bvmap 5 word) (fc : fcsr0).
Let L := ix_L X.
Let xx := ffx_of s c r.

Definition FFLA (f : ffs) (pc : Z) (x1 x6 x10 x11 x13 x15 x16 x21 : word) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ff_spA X)) (ix_gp X) (ix_tp X) (wz (-1)) x6 (wz (il_S L + 8))
          (wz (Z.shiftr (il_S L + 32) 3 + SHB)) (wz SHB) x10 x11 (wz (il_S L)) x13
          (wz (il_NI L + f_in f)) x15 x16 (wz (il_NO L + f_out f))
          (wz (Z.shiftr (il_S L) 3 + SHB)) (wz (il_As L)) (wz (x_lmask xx)) x21
          (wz (f_hold f)) (wz (f_bits f)) (wz (cp_addr haII L (is_distcode s))) (wz (cp_addr haII L (is_lencode s)))
          (wz (il_NO L + x_end xx)) (wz (il_NI L + x_last xx)) (wz (il_S L + 32)) (wz (il_S L + 24))
          (wz (Z.shiftr (il_S L + 8) 3 + SHB)) (wz 2))
     F (wz pc) fc None m (seg_rom asegs).

Definition FFXA (f : ffs) (x1 x5 x6 x9 x10 x11 x13 x15 x16 x19 x20 x21 x24 x25 x31 : word) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ff_spA X)) (ix_gp X) (ix_tp X) x5 x6 (wz (il_S L + 8))
          (wz (Z.shiftr (il_S L + 32) 3 + SHB)) x9 x10 x11 (wz (il_S L)) x13
          (wz (il_NI L + f_in f)) x15 x16 (wz (il_NO L + f_out f))
          (wz (Z.shiftr (il_S L) 3 + SHB)) x19 x20 x21
          (wz (f_hold f)) (wz (f_bits f)) x24 x25
          (wz (il_NO L + x_end xx)) (wz (il_NI L + x_last xx)) (wz (il_S L + 32)) (wz (il_S L + 24))
          (wz (Z.shiftr (il_S L + 8) 3 + SHB)) x31)
     F (wz PA_FF_EXIT) fc None m (seg_rom asegs).

Lemma FFLA_intro : forall f pc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m,
  x2 = wz (ff_spA X) -> x3 = ix_gp X -> x4 = ix_tp X -> x5 = wz (-1) -> x7 = wz (il_S L + 8) ->
  x8 = wz (Z.shiftr (il_S L + 32) 3 + SHB) -> x9 = wz SHB -> x12 = wz (il_S L) ->
  x14 = wz (il_NI L + f_in f) -> x17 = wz (il_NO L + f_out f) -> x18 = wz (Z.shiftr (il_S L) 3 + SHB) -> x19 = wz (il_As L) ->
  x20 = wz (x_lmask xx) -> x22 = wz (f_hold f) -> x23 = wz (f_bits f) ->
  x24 = wz (cp_addr haII L (is_distcode s)) -> x25 = wz (cp_addr haII L (is_lencode s)) ->
  x26 = wz (il_NO L + x_end xx) -> x27 = wz (il_NI L + x_last xx) -> x28 = wz (il_S L + 32) -> x29 = wz (il_S L + 24) ->
  x30 = wz (Z.shiftr (il_S L + 8) 3 + SHB) -> x31 = wz 2 ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom asegs)
  = FFLA f pc x1 x6 x10 x11 x13 x15 x16 x21 m.
Proof. intros. subst. reflexivity. Qed.

End States.

Section Mem.
Context {ALLOC : allocator}.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave).
Let L := ix_L X.

Definition FFMAg (s1 : inflate_state) (c1 : icall) (f : ffs) (m : mem) : Prop :=
  (exists v0 v24 v48 v56, rw_cells asegs m (ff_spA X) (ff_frame_cellsA X s c r sv v0 v24 v48 v56))
  /\ isA haII asegs m L s1 /\ isT asegs m L s /\ izs haII asegs m L c1
  /\ icodes asegs m L s /\ iwin asegs m L s /\ iin m X
  /\ iout m L (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f)
  /\ mem_inv asegs m
  /\ iarrs s /\ ilay_okA haII L s
  /\ zsh asegs m (il_S L) 14.
Definition FFMA := FFMAg s c.

Definition FSTAT (m : mem) : Prop :=
  iframeK X r m /\ isaved X m /\ ifake X m /\ stk asegs m (ix_lo X) (ff_spA X)
  /\ ilens asegs m L s /\ iwork asegs m L s.
End Mem.

Definition ffWl (X : ictx) : list ivl := [(ff_spA X, ff_spA X + 240); (il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))].

Lemma ffWl_sub : forall X x, ix_lo X <= ff_spA X -> outside (ffWA X) x -> outside (ffWl X) x.
Proof. intros X x H O. unfold ffWA, ffWl, ff_spA in *. cbn [outside] in *. destruct O as (O1 & O2 & O3 & O4 & _). repeat split; try exact I; lia. Qed.

Section Rt.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma wclient_ffWA : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ffWA X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). ix_open XO. destruct XLay as (S0 & S8 & SLO & STOP & _). unfold ffWA.
  apply wclient_cons; [| apply wclient_cons; [| apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]]]; intros x Hx.
  - left. unfold USTACK_TOP. lia.
  - right; right; right; left. destruct (xo_sf _ XO) as (INf & F1 & F2). exists (ix_sf X), (ix_sk X). split; [rewrite FRS; right; exact INf| lia].
  - right; right; left. exists (il_As (ix_L X)), ZI_SIZE. split; [rewrite LV; exact (proj2 (proj2 (proj2 XAs)))| lia].
  - (* n = 0: the room's home is a live chunk or a caller's frame slot *)
    destruct (xo_noch _ XO) as (p & k & [INp | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)] & P1 & P2 & _).
    + right; right; left. exists p, k. split; [rewrite LV; exact INp| lia].
    + right; right; right; left. exists fq, kq. split; [rewrite FRS; right; exact INfq| lia].
Qed.

Lemma ART_ffWA : forall X Σ (m m' : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> munch (ffWA X) m m' -> wmono asegs m m' -> ART RT Σ m'.
Proof.
  intros X Σ m m' XO HS HA MU WM. apply (ART_of_munch RT AF Σ m m' (ffWA X) (ix_lo X) HA); [| exact MU| exact WM|].
  - destruct HS as (_ & _ & SP0). pose proof (xo_stack _ XO). lia.
  - apply wclient_ffWA; assumption.
Qed.

Lemma CP_agree_ffWA : forall X Σ (m0 m m' : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> agree_on (CP X) m0 m -> munch (ffWA X) m m' ->
  agree_on (CP X) m0 m'.
Proof.
  intros X Σ m0 m m' XO HS HA AG MU. apply (CP_agree RT AF X Σ m0 m m' (ffWA X) XO HS HA AG MU).
  pose proof (xo_stack _ XO) as XSt. unfold ffWA, ix_W. intros lo hi x [E|[E|[E|[E|[]]]]] R; injection E as <- <-.
  - left. lia.
  - right. cbn [outside]. intros (H & _). apply H. lia.
  - right. cbn [outside]. intros (_ & H & _). apply H. lia.
  - right. cbn [outside]. intros (_ & _ & H & _). apply H. lia.
Qed.
End Rt.
