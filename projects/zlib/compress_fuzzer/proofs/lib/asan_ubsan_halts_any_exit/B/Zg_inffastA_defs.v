(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_inffast_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 136 of its 159 lines of code are new or changed and 186 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_iface Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem RefInffast17 RefInffast_run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA Zg_infl_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).

Definition PB_FF_LOOP : Z := 0xa62e4.
Definition PB_FF_RECHK : Z := 0xa6368.
Definition PB_FF_DOLEN : Z := 0xa6394.
Definition PB_FF_LIT : Z := 0xa642c.
Definition PB_FF_COND : Z := 0xa6460.
Definition PB_FF_LEN : Z := 0xa6474.
Definition PB_FF_DREF : Z := 0xa64f0.
Definition PB_FF_DLOOK : Z := 0xa6540.
Definition PB_FF_DRECHK : Z := 0xa6570.
Definition PB_FF_DODIST : Z := 0xa659c.
Definition PB_FF_DIST : Z := 0xa6630.
Definition PB_FF_DTAIL : Z := 0xa66b0.
Definition PB_FF_WIN : Z := 0xa6704.
Definition PB_FF_OUT : Z := 0xa67d0.
Definition PB_FF_W3 : Z := 0xa6b00.
Definition PB_FF_W3T : Z := 0xa6c14.
Definition PB_FF_BRK1 : Z := 0xa6e34.
Definition PB_FF_BRK2 : Z := 0xa6e5c.
Definition PB_FF_BRK3 : Z := 0xa6ffc.
Definition PB_FF_EXIT : Z := 0xa6ec0.
Definition PB_FF_TRAP : Z := 0xa6f54.
Definition FFB_FRAME : Z := 272.

Definition ff_spB (X : ictx) : Z := ix_spb X + -272.

Section Frame.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs).
Let L := ix_L X.
Let xx := ffx_of s c r.

Definition ff_frame_cellsB (sv : ffsave) : list cell :=
  [C8 (wz (is_wsize s + is_wnext s)); C8 (wz (il_As L + 7160)); C8 (wz (is_whave s)); C8 (wz (il_NO L + x_beg xx));
   C8 (wz (win_addr L (is_window_blk s))); C8 (wz (x_dmask xx));
   C8 (wz (Z.shiftr (il_As L + 104) 3 + SHB)); C8 (wz (Z.shiftr (il_As L + 96) 3 + SHB)); C8 (wz (il_As L + 104)); C8 (wz (il_As L + 96));
   C8 (wz (Z.shiftr (il_S L + 32) 3 + SHB)); C8 (wz (il_S L + 32)); C8 (wz (Z.shiftr (il_S L + 24) 3 + SHB)); C8 (wz (il_S L + 24));
   C8 (wz (Z.shiftr (il_S L + 8) 3 + SHB)); C8 (wz (il_S L + 8)); C8 (wz (Z.shiftr (il_S L) 3 + SHB));
   C8 (wz (is_wsize s)); C8 (wz (is_wnext s)); C8 (wz 1); C8 (wz (x_lmask xx));
   C8 (fs_x27 sv); C8 (fs_x26 sv); C8 (fs_x25 sv); C8 (fs_x24 sv); C8 (fs_x23 sv); C8 (fs_x22 sv);
   C8 (fs_x21 sv); C8 (fs_x20 sv); C8 (fs_x19 sv); C8 (fs_x18 sv); C8 (fs_x9 sv); C8 (fs_x8 sv); C8 (fs_ra sv)].
End Frame.

Section States.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (F : bvmap 5 word) (fc : bv 32).
Let L := ix_L X.
Let xx := ffx_of s c r.

Definition FFLB (f : ffs) (pc : Z) (x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (m : mem) : machine_state :=
  MS (mkR (wz 31) (wz (ff_spB X)) (ix_gp X) (ix_tp X) x5 x6 x7
          (wz (18446744073709551615 - cp_addr haII L (is_lencode s))) (wz (18446744073709551615 - cp_addr haII L (is_distcode s))) x10 x11 (wz (il_S L))
          (wz (il_NI L + f_in f)) x14 x15 (wz (il_NO L + x_end xx))
          (wz (cp_addr haII L (is_lencode s))) (wz (il_NI L + x_last xx)) (wz (il_NO L + f_out f)) (wz SHB)
          (wz 2) (wz (il_As L)) (wz 63) x24
          (wz (f_hold f)) (wz (f_bits f)) (wz (cp_addr haII L (is_distcode s))) x28 x29 x30 (wz (-1)))
     F (wz pc) fc None m (seg_rom bsegs).

Definition FFCB (f : ffs) (x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 : word) (m : mem) : machine_state :=
  MS (mkR (wz 31) (wz (ff_spB X)) (ix_gp X) (ix_tp X) x5 (wz (il_NO L + f_out f)) x7
          (wz (18446744073709551615 - cp_addr haII L (is_lencode s))) (wz (18446744073709551615 - cp_addr haII L (is_distcode s))) x10 x11 (wz (il_S L))
          (wz (il_NI L + f_in f)) x14 x15 (wz (il_NO L + x_end xx))
          (wz (cp_addr haII L (is_lencode s))) (wz (il_NI L + x_last xx)) x19 (wz SHB)
          (wz 2) (wz (il_As L)) (wz 63) x24
          (wz (f_hold f)) (wz (f_bits f)) (wz (cp_addr haII L (is_distcode s))) x28 x29 x30 (wz (-1)))
     F (wz PB_FF_COND) fc None m (seg_rom bsegs).

Definition FFXB (f : ffs) (x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ff_spB X)) (ix_gp X) (ix_tp X) x5 (wz (il_NO L + f_out f)) x7 x8 x9 x10 x11 (wz (il_S L))
          (wz (il_NI L + f_in f)) x14 x15 (wz (il_NO L + x_end xx)) x17 (wz (il_NI L + x_last xx)) x19 (wz SHB)
          x21 x22 x23 x24 (wz (f_hold f)) (wz (f_bits f)) x27 x28 x29 x30 x31)
     F (wz PB_FF_EXIT) fc None m (seg_rom bsegs).

Lemma FFLB_intro : forall f pc y5 y6 y7 y10 y11 y14 y15 y24 y28 y29 y30
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m,
  x5 = y5 -> x6 = y6 -> x7 = y7 -> x10 = y10 -> x11 = y11 -> x14 = y14 -> x15 = y15 -> x24 = y24 -> x28 = y28 -> x29 = y29 -> x30 = y30 ->
  x1 = wz 31 -> x2 = wz (ff_spB X) -> x3 = ix_gp X -> x4 = ix_tp X ->
  x8 = wz (18446744073709551615 - cp_addr haII L (is_lencode s)) -> x9 = wz (18446744073709551615 - cp_addr haII L (is_distcode s)) -> x12 = wz (il_S L) ->
  x13 = wz (il_NI L + f_in f) -> x16 = wz (il_NO L + x_end xx) -> x17 = wz (cp_addr haII L (is_lencode s)) -> x18 = wz (il_NI L + x_last xx) ->
  x19 = wz (il_NO L + f_out f) -> x20 = wz SHB -> x21 = wz 2 -> x22 = wz (il_As L) -> x23 = wz 63 ->
  x25 = wz (f_hold f) -> x26 = wz (f_bits f) -> x27 = wz (cp_addr haII L (is_distcode s)) -> x31 = wz (-1) ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bsegs)
  = FFLB f pc y5 y6 y7 y10 y11 y14 y15 y24 y28 y29 y30 m.
Proof. intros. subst. reflexivity. Qed.

Lemma FFCB_intro : forall f y5 y7 y10 y11 y14 y15 y19 y24 y28 y29 y30
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 pc m,
  x5 = y5 -> x7 = y7 -> x10 = y10 -> x11 = y11 -> x14 = y14 -> x15 = y15 -> x19 = y19 -> x24 = y24 -> x28 = y28 -> x29 = y29 -> x30 = y30 ->
  x1 = wz 31 -> x2 = wz (ff_spB X) -> x3 = ix_gp X -> x4 = ix_tp X -> x6 = wz (il_NO L + f_out f) ->
  x8 = wz (18446744073709551615 - cp_addr haII L (is_lencode s)) -> x9 = wz (18446744073709551615 - cp_addr haII L (is_distcode s)) -> x12 = wz (il_S L) ->
  x13 = wz (il_NI L + f_in f) -> x16 = wz (il_NO L + x_end xx) -> x17 = wz (cp_addr haII L (is_lencode s)) -> x18 = wz (il_NI L + x_last xx) ->
  x20 = wz SHB -> x21 = wz 2 -> x22 = wz (il_As L) -> x23 = wz 63 ->
  x25 = wz (f_hold f) -> x26 = wz (f_bits f) -> x27 = wz (cp_addr haII L (is_distcode s)) -> x31 = wz (-1) -> pc = PB_FF_COND ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bsegs)
  = FFCB f y5 y7 y10 y11 y14 y15 y19 y24 y28 y29 y30 m.
Proof. intros. subst. reflexivity. Qed.

Lemma FFXB_intro : forall f x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 pc m,
  x2 = wz (ff_spB X) -> x3 = ix_gp X -> x4 = ix_tp X -> x6 = wz (il_NO L + f_out f) -> x12 = wz (il_S L) ->
  x13 = wz (il_NI L + f_in f) -> x16 = wz (il_NO L + x_end xx) -> x18 = wz (il_NI L + x_last xx) -> x20 = wz SHB ->
  x25 = wz (f_hold f) -> x26 = wz (f_bits f) -> pc = PB_FF_EXIT ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bsegs)
  = FFXB f x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 m.
Proof. intros. subst. reflexivity. Qed.
End States.

Section Mem.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave).

Definition FFMsBg (s1 : inflate_state) (c1 : icall) (me : mem) : Prop :=
  rw_cells bsegs me (ff_spB X) (ff_frame_cellsB X s c r sv)
  /\ isA haII bsegs me (ix_L X) s1 /\ isT bsegs me (ix_L X) s /\ izs haII bsegs me (ix_L X) c1
  /\ icodes bsegs me (ix_L X) s /\ iwin bsegs me (ix_L X) s /\ iin me X
  /\ iarrs s /\ ilay_okA haII (ix_L X) s
  /\ zsh bsegs me (il_S (ix_L X)) 14.
Definition FFMsB := FFMsBg s c.

Definition FOUTB (ob : arr) (out : Z) (m : mem) : Prop :=
  u8arr bsegs m (il_NO (ix_L X)) (Z_infl_defs.iout_bytes (ix_rest0 X) (icset_outbuf c ob) out).

Definition FFMBg (s1 : inflate_state) (c1 : icall) (f : ffs) (m : mem) : Prop :=
  FFMsBg s1 c1 m /\ FOUTB (f_ob f) (f_out f) m /\ mem_inv bsegs m.
Definition FFMB := FFMBg s c.

Definition FSTATB (m : mem) : Prop :=
  iframeK X r m /\ isaved X m /\ ifake X m /\ stk bsegs m (ix_lo X) (ff_spB X)
  /\ ilens bsegs m (ix_L X) s /\ iwork bsegs m (ix_L X) s.
End Mem.

Definition ffWlB (X : ictx) : list ivl := [(il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))].
Definition ffWbB (X : ictx) : list ivl :=
  [(il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X))); (il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)].

Lemma ffWlB_sub_WbB : forall X, sub_fp (ffWlB X) (ffWbB X).
Proof. intros X x. unfold ffWlB, ffWbB. cbn [outside]. intros (A & _). split; [exact A| exact I]. Qed.
Lemma ffWbB_sub_WA : forall X, sub_fp (ffWbB X) (ffWA X).
Proof. intros X x. unfold ffWbB, ffWA. cbn [outside]. intros (A & B & C & D & _). repeat split; try exact I; lia. Qed.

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
  - destruct (xo_noch _ XO) as (p & k & INp & P1 & P2 & _). right; right; left. exists p, k. split; [rewrite LV; exact INp| lia].
Qed.

Lemma ART_ffWA : forall X Σ (m m' : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> munch (ffWA X) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof.
  intros X Σ m m' XO HS HA MU WM. apply (ART_of_munch RT AF Σ m m' (ffWA X) (ix_lo X) HA); [| exact MU| exact WM|].
  - destruct HS as (_ & _ & SP0). pose proof (xo_stack _ XO). lia.
  - apply wclient_ffWA; assumption.
Qed.

Lemma ART_of_ffWlB : forall X Σ (me m : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> munch (ffWlB X) me m -> wmono bsegs me m -> ART RT Σ m.
Proof.
  intros X Σ me m XO HS HA MU WM. apply (ART_ffWA X Σ me m XO HS HA); [| exact WM].
  eapply munch_weaken; [| exact MU]. intros x Hx. apply ffWlB_sub_WbB. apply ffWbB_sub_WA. exact Hx.
Qed.
End Rt.
