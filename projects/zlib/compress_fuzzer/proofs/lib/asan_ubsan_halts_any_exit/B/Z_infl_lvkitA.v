(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 127 of its 143 lines of code are new or changed and 1721 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_leave Z_adler32.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface ZChecksum AdlerModel DeflateLz InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib
  RefInflateArms RefInflateSafeS2 RefInflateSafeOK3 RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit Z_adler32.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA Z_iimgA Z_bkit Z_infl_defsA Z_infl_c_kitA.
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
Local Notation wz := (Z_to_bv 64).
Notation lv_w := Z_infl_leave.lv_w.
Notation iout_byte := Z_infl_defs2.iout_bytes_nth.

Definition PC_LV_WIN : Z := 0xa390c.
Definition PC_LV_CALL : Z := 0xa3910.
Definition PC_LV_BACK : Z := 0xa3934.
Definition PC_LV_TAIL : Z := 0xa3990.
Definition ZA_ADLER32_RA : Z := 0xa37ec.
Definition PC_LV_J : Z := 0xa3830.
Definition ZA_UPDATEWINDOW : Z := 0xa47bc.   (* 1.4 B updatewindow (0xa3938 jal ra,0xa47c4) *)

Section States.
Variable RT : rt_sig.

Definition IMEMT (X : ictx) (L' : ilay) (K : Z -> Prop) (w : iw) (m : mem) : Prop :=
  iframeL X (w_r w) m
  /\ isaved X m /\ ifake X m
  /\ stk bsegs m (ix_lo X) (ix_spb X)
  /\ IREP haII bsegs m L' (w_s w) (w_c w) /\ zsh bsegs m (il_S L') 14
  /\ iin m X
  /\ iout m (ix_L X) (ix_rest0 X) (w_c w) (ir_put (w_r w))
  /\ mem_inv bsegs m /\ agree_on K (ix_m0 X) m /\ wmono bsegs (ix_m0 X) m.

Definition IMEMFA (X : ictx) (L' : ilay) (K : Z -> Prop) (w : iw) (m : mem) : Prop :=
  stk bsegs m (ix_lo X) (bv_unsigned (ix_sp X))
  /\ IREP haII bsegs m L' (w_s w) (w_c w) /\ zsh bsegs m (il_S L') 14
  /\ iin m X /\ iout m (ix_L X) (ix_rest0 X) (w_c w) (ir_put (w_r w))
  /\ mem_inv bsegs m /\ agree_on K (ix_m0 X) m /\ wmono bsegs (ix_m0 X) m.

Definition ILVA (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (x10 x12 : word) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x11 x13 x14 x15 x16 x25 x22 x28 x29 x30 x31 F fc m,
    ms = MS (mkR (wz (ix_Fr X)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10
                 x11 x12 x13 x14 x15 x16 (wz (ir_have (w_r w))) (wz (il_S (ix_L X))) (wz (ix_flush X)) (wz (ir_out (w_r w) - ir_left (w_r w)))
                 (wz SHB) x22 (wz (ir_hold (w_r w))) (wz (shad (ix_Fr X))) x25 (wz (ir_ret (w_r w))) (wz (ix_Fr X)) x28 x29 x30 x31)
            F (wz pc) fc None m (seg_rom bsegs)
    /\ IMEML X w m /\ ART RT Σ m.

Lemma ILVA_intro : forall X w Σ pc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F fc m,
  x1 = wz (ix_Fr X) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x17 = wz (ir_have (w_r w)) -> x18 = wz (il_S (ix_L X)) -> x19 = wz (ix_flush X) -> x24 = wz (shad (ix_Fr X)) -> x20 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x26 = wz (ir_ret (w_r w)) -> x23 = wz (ir_hold (w_r w)) -> x21 = wz SHB -> x27 = wz (ix_Fr X) ->
  IMEML X w m -> ART RT Σ m ->
  ILVA X w Σ pc x10 x12 (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                          F (wz pc) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILVA. do 17 eexists. split; [reflexivity| split; assumption]. Qed.

(* x13 (a3) is FREE at 1.4 B: st + 28 on the no-check exits (0xa3660 ld a3,448(s1)), strm + 96 on the check path (0xa3808 ld a3,328(s1)); a3 is dead from PC_LV_J on (0xa3844 ld a3,336(s1)) *)
Definition ILVJ (X : ictx) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x19 x25 x22 x28 x29 x30 x31 F fc m,
    ms = MS (mkR (wz (ix_Fr X)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10
                 x11 x12 x13 x14 x15 x16 (wz (ir_have (w_r w))) (wz (il_S (ix_L X))) x19 (wz (ir_out (w_r w) - ir_left (w_r w)))
                 (wz SHB) x22 (wz (ir_hold (w_r w))) (wz (shad (ix_Fr X))) x25 (wz (ir_ret (w_r w))) (wz (ix_Fr X)) x28 x29 x30 x31)
            F (wz PC_LV_J) fc None m (seg_rom bsegs)
    /\ IMEML X w m /\ ART RT Σ m.

Lemma ILVJ_intro : forall X w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F fc m,
  x1 = wz (ix_Fr X) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x17 = wz (ir_have (w_r w)) -> x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) ->
  x20 = wz (ir_out (w_r w) - ir_left (w_r w)) -> x26 = wz (ir_ret (w_r w)) -> x23 = wz (ir_hold (w_r w)) -> x21 = wz SHB -> x27 = wz (ix_Fr X) ->
  IMEML X w m -> ART RT Σ m ->
  ILVJ X w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (wz PC_LV_J) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILVJ. do 20 eexists. split; [reflexivity| split; assumption]. Qed.

Definition ILTA (X : ictx) (L' : ilay) (K : Z -> Prop) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x20 x21 x25 x23 x22 x28 x29 x30 x31 F fc m,
    ms = MS (mkR (wz (ix_Fr X)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10
                 x11 x12 x13 x14 x15 x16 (wz (ir_have (w_r w))) (wz (il_S (ix_L X))) (wz (ix_flush X)) x20
                 x21 x22 x23 (wz (shad (ix_Fr X))) x25 (wz (ir_ret (w_r w))) (wz (ix_Fr X)) x28 x29 x30 x31)
            F (wz PC_LV_TAIL) fc None m (seg_rom bsegs)
    /\ IMEMT X L' K w m /\ ART RT Σ m.

Lemma ILTA_intro : forall X L' K w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F fc m,
  x1 = wz (ix_Fr X) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x17 = wz (ir_have (w_r w)) -> x18 = wz (il_S (ix_L X)) -> x19 = wz (ix_flush X) -> x24 = wz (shad (ix_Fr X)) ->
  x26 = wz (ir_ret (w_r w)) -> x27 = wz (ix_Fr X) ->
  IMEMT X L' K w m -> ART RT Σ m ->
  ILTA X L' K w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz PC_LV_TAIL) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILTA. do 22 eexists. split; [reflexivity| split; assumption]. Qed.

Definition IRETT (X : ictx) (L' : ilay) (K : Z -> Prop) (rc : Z) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x25 x23 x22 x28 x29 x30 x31 F fc m,
    ms = MS (mkR (wz (ix_Fr X)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10
                 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz (shad (ix_Fr X))) x25 (wz rc)
                 (wz (ix_Fr X)) x28 x29 x30 x31)
            F (wz PC_EPILOGUE) fc None m (seg_rom bsegs)
    /\ IMEMT X L' K w m /\ ART RT Σ m.

Lemma IRETT_intro : forall X L' K rc w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F fc m,
  x1 = wz (ix_Fr X) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x24 = wz (shad (ix_Fr X)) -> x26 = wz rc -> x27 = wz (ix_Fr X) ->
  IMEMT X L' K w m -> ART RT Σ m ->
  IRETT X L' K rc w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz PC_EPILOGUE) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold IRETT. do 25 eexists. split; [reflexivity| split; assumption]. Qed.

Lemma IRETT_of_IRET : forall X rc w Σ ms, IRET RT X rc w Σ ms -> IRETT X (ix_L X) (CP X) rc w Σ ms.
Proof.
  intros X rc w Σ ms (x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x25 & x23 & x22 & x28 & x29 & x30 & x31 & F & fc & m & E & HM & HA & _).
  unfold IRETT. do 25 eexists. split; [exact E| split; [exact HM| exact HA]].
Qed.

(* at 1.4 B the window call saves have in s5 (0xa3928 addi s5,a7 / 0xa3940 addi a7,s5), SHB's home: so ILVC has x21 = have and x25 free, and ILTA / IRETT leave x21 free (the tail and the epilogue never read SHB) *)
Definition ILVC (X : ictx) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x13 x14 x15 x16 x22 x25 x28 x29 x30 x31 F fc m,
    ms = MS (mkR (wz PC_LV_BACK) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) (wz (il_S (ix_L X)))
                 (wz (il_NO (ix_L X) + ir_put (w_r w))) (wz (ir_out (w_r w) - ir_left (w_r w))) x13 x14 x15 x16 (wz (ir_have (w_r w))) (wz (il_S (ix_L X)))
                 (wz (ix_flush X)) (wz (ir_out (w_r w) - ir_left (w_r w)))
                 (wz (ir_have (w_r w))) x22 (wz (ir_hold (w_r w))) (wz (shad (ix_Fr X))) x25
                 (wz (ir_ret (w_r w))) (wz (ix_Fr X)) x28 x29 x30 x31)
            F (wz ZA_UPDATEWINDOW) fc None m (seg_rom bsegs)
    /\ IMEML X w m /\ ART RT Σ m.

Lemma ILVC_intro : forall X w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F fc m,
  x1 = wz PC_LV_BACK -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (il_S (ix_L X)) ->
  x11 = wz (il_NO (ix_L X) + ir_put (w_r w)) -> x12 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x17 = wz (ir_have (w_r w)) -> x18 = wz (il_S (ix_L X)) -> x19 = wz (ix_flush X) -> x24 = wz (shad (ix_Fr X)) -> x20 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x26 = wz (ir_ret (w_r w)) -> x23 = wz (ir_hold (w_r w)) -> x21 = wz (ir_have (w_r w)) -> x27 = wz (ix_Fr X) ->
  IMEML X w m -> ART RT Σ m ->
  ILVC X w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (wz ZA_UPDATEWINDOW) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILVC. do 16 eexists. split; [reflexivity| split; assumption]. Qed.
End States.

Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= islia.

Ltac lvW_cases := let lo := fresh "lo" in let hi := fresh "hi" in let Hin := fresh "Hin" in
  intros lo hi Hin; cbn [In] in Hin; repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-|]); [ .. | destruct Hin ].

Ltac lv_close_imeml RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 10 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.
