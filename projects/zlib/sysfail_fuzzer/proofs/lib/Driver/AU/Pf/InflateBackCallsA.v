(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation pc off := (wz (addr! (AddrAUS.f_dsl_step + off))).

Section Calls.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
        (fr : bvmap 5 word) (fc : bv 32) (fb : Z).
Variables (x2 x3 x4 x5 x6 x7 x8 x9 x17 x19 x20 x27 x28 x29 x30 x31 : word).
Variables (ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global : word).
Let regs r1 r10 r11 r12 r13 r14 r15 r16 rstream rbits rflag rstaged rctx rglobal :=
  mkR r1 x2 x3 x4 x5 x6 x7 x8 x9 r10 r11 r12 r13 r14 r15 r16 x17 (wz fb) x19
      x20 rbits rflag rstream rstaged rctx rglobal x27 x28 x29 x30 x31.
Local Notation ev address reg := (evtF psegsAUS R Q (MS reg fr address fc None m (seg_rom psegsAUS))).
Hypothesis image_range : rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

Lemma stage_call raw input window :
  0 <= raw < 256 ->  0 < input < 2^64 -> 0 < window < 2^64 ->
  mem_inv psegsAUS m ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz input)] ->
  rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz window)] ->
  ev (wz AddrAUS.f_stage_bytes)
     (regs (pc 0x13f4) x27 (wz input) (wz 8192) (wz 2) a4 a5 a6 (wz (fb + 544)) (wz (Z.land raw 7 + 8)) a0
           (wz raw) (wz (AddrAUS.d_sc_win - 2036)) (wz (AddrAUS.d_sc_in - 1964))) ->
  ev (pc 0x13b0) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag (wz raw) ctx global).
Proof.
  intros byte ip wp inv input_cell window_cell next. unfold regs in *.
  do 4 zstep. brF_t b1. do 4 zstep. brF_t b2. do 7 zstep. exact next.
Qed.

Lemma zero_stream :
  ev (wz AddrAUS.f___asan_memset)
     (regs (pc 0x1408) stream (wz 0) (wz 112) a3 a4 a5 a6 stream bits flag a0 ctx global) ->
  ev (pc 0x13f4) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof. intros next. unfold regs in *. do 5 zstep. exact next. Qed.

Lemma init_failed ret : -(2^31) <= ret < 2^31 -> ret <> 0 ->
  ev (wz AddrAUS.f_dsl_note)
     (regs (pc 0x1470) x27 (wz AddrAUS.d___str__69) bits (wz ret) a4 a5 a6
           stream bits flag staged ctx global) ->
  ev (pc 0x1450) (regs ra (wz ret) a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof. intros range nz next. unfold regs in *. zstep. brF_t b. do 6 zstep. exact next. Qed.

Lemma failure_exit :
  ev (pc 0x3e24) (regs ra a0 a1 a2 a3 a4 a5 a6 stream (wz 1) flag staged ctx global) ->
  ev (pc 0x1470) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof. intros next. unfold regs in *. do 2 zstep. exact next. Qed.

Lemma init_succeeded :
  ev (wz AddrAUS.f___asan_memset)
     (regs (pc 0x35a8) (wz (fb+696)) (wz 0) (wz 32) a3 a4 a5 a6 stream bits flag staged (wz (fb+688)) global) ->
  ev (pc 0x1450) (regs ra (wz 0) a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof.
  intros next. unfold regs in *. zstep. brF_f b. zstep. do 5 zstep.
  replace (fb + 688 + 8) with (fb + 696) by ring. exact next.
Qed.

Lemma end_call :
  ev (wz AddrAUS.f_inflateBackEnd)
     (regs (pc 0x3dd8) stream a1 a2 a3 a4 a5 a6 stream bits flag staged ctx a0) ->
  ev (pc 0x3dcc) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof. intros next. unfold regs in *. do 3 zstep. exact next. Qed.

Lemma result_note :
  ev (wz AddrAUS.f_dsl_note)
     (regs (pc 0x3dfc) x27 (wz AddrAUS.d___str__70) bits staged flag global a0
           stream bits flag staged ctx global) ->
  ev (pc 0x3dd8) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof. intros next. unfold regs in *. do 9 zstep. exact next. Qed.

Lemma install_hooks st window j0 j1 z64 z72 z80 :
  0 < window < 2^64 -> AddrAUS.img_hi <= st -> st + 112 <= 2^47 ->
  mem_inv psegsAUS m ->
  rw_cells psegsAUS m AddrAUS.d_fa_ready [C1 (Z_to_bv 8 1)] ->
  rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz window)] ->
  rw_cells psegsAUS m st [CB 64 j0; C8 z64; C8 z72; C8 z80; CB 24 j1] -> rng R st 112 ->
  (forall m', munch [(st+64,st+80)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
   rw_cells psegsAUS m' st [CB 64 j0; C8 (wz AddrAUS.f_fa_zalloc_hook); C8 (wz AddrAUS.f_fa_zfree_hook); C8 z80; CB 24 j1] ->
   evtF psegsAUS R Q (MS (regs (pc 0x1450) (wz st) bits (wz window) (wz AddrAUS.d___str__44) (wz 112)
       a5 a6 (wz st) bits flag staged (wz (AddrAUS.d_sc_win - 2036)) global)
       fr (wz AddrAUS.f_inflateBackInit_) fc None m' (seg_rom psegsAUS))) ->
  ev (pc 0x1408) (regs ra a0 a1 a2 a3 a4 a5 a6 (wz st) bits flag staged (wz (AddrAUS.d_sc_win - 2036)) global).
Proof.
  intros wp low high inv ready win cells room next. unfold regs in *.
  pose proof (munch_refl [(st+64,st+80)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  do 18 zstep. eapply next; eassumption.
Qed.

Lemma prepare_callbacks st c input fl w0 w8 w12 w40 s0 s8 j16 jr :
  0 < input < 2^64 -> 0 <= fl <= 1 -> AddrAUS.img_hi <= st -> st + 112 <= c -> c + 48 <= 2^47 ->
  mem_inv psegsAUS m -> rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz input)] ->
  rw_cells psegsAUS m c [C8 w0; C4 w8; C4 w12; CB 24 j16; C8 w40] ->
  rw_cells psegsAUS m st [C8 s0; C4 s8; CB 100 jr] -> rng R c 48 -> rng R st 112 ->
  (forall m', munch [(c,c+16);(c+40,c+48);(st,st+12)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
   rw_cells psegsAUS m' c [C8 (wz input); C4 staged; C4 (if fl =? 0 then w12 else wz 1); CB 24 j16; C8 (wz 1469598103934665603)] ->
   rw_cells psegsAUS m' st [C8 (wz (if fl =? 0 then 0 else input)); C4 (if fl =? 0 then wz 0 else staged); CB 100 jr] ->
   evtF psegsAUS R Q (MS (regs (pc 0x3dcc) (wz st) (wz AddrAUS.f_ib_in) (wz c) (wz AddrAUS.f_ib_out)
         (wz c) a5 a6 (wz st) bits (wz fl) staged (wz c) (wz (AddrAUS.d_sc_in - 1964)))
         fr (wz AddrAUS.f_inflateBack) fc None m' (seg_rom psegsAUS))) ->
  ev (pc 0x35a8) (regs ra a0 a1 a2 a3 a4 a5 a6 (wz st) bits (wz fl) staged (wz c) (wz (AddrAUS.d_sc_in - 1964))).
Proof.
  intros ip frange low apart high inv input_cell ctx_cells stream_cells room_ctx room_st next. unfold regs in *.
  pose proof (munch_refl [(c,c+16);(c+40,c+48);(st,st+12)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  do 7 zstep.
  destruct (Z.eq_dec fl 0) as [zero|nz].
  - subst fl. cbn [Z.eqb] in next. brF_t b. do 12 zstep. eapply next; eassumption.
  - assert (fl = 1) as one by lia. subst fl. cbn [Z.eqb] in next. brF_f b. do 14 zstep. eapply next; eassumption.
Qed.

Lemma count_note c outn calls stopped hash padding :
  0 <= c -> c + 48 <= 2^47 -> 0 <= stopped < 2^31 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (c+16) [C8 outn; C8 calls; C4 (wz stopped); CB 4 padding; C8 hash] ->
  rng R c 48 ->
  ev (wz AddrAUS.f_dsl_note)
     (regs (pc 0x3e1c) x27 (wz AddrAUS.d___str__71) outn calls (wz stopped) hash a6
           stream bits flag staged (wz c) global) ->
  ev (pc 0x3dfc) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged (wz c) global).
Proof. intros low high stop inv cells room next. unfold regs in *. do 3 zstep. rewrite sx32_small by lia. do 5 zstep. exact next. Qed.


Lemma finish ret : -(2^31) <= ret < 2^31 ->
  ev (pc 0x3e24) (regs ra a0 a1 a2 a3 a4 a5 a6 stream (wz (if ret =? 1 then 0 else 1)) flag staged ctx (wz (ret-1))) ->
  ev (pc 0x3e1c) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx (wz ret)).
Proof.
  intros ret_range next. unfold regs in *. do 2 zstep.
  replace (ret + -1) with (ret - 1) by ring.
  destruct (Z.eq_dec ret 1) as [same|diff].
  - subst ret. exact next.
  - replace (ret =? 1) with false in next by (symmetry; apply Z.eqb_neq; exact diff).
    change (Z.ones 64) with (2^64-1) in *.
    lazymatch goal with
    | |- context[Z.land ?v ?mask] => replace (Z.land v mask) with (v mod 2^64) by (change mask with (Z.ones 64);rewrite Z.land_ones by lia;reflexivity)
    | _ => idtac
    end.
    assert (0 < (ret-1) mod 2^64) as positive.
    { destruct (Z_lt_ge_dec ret 1).
      - rewrite <- (Z.mod_unique (ret-1) (2^64) (-1) (ret-1+2^64)) by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    lazymatch goal with |- context[0 <? (ret-1) mod ?modulus] =>
      replace (0 <? (ret-1) mod modulus) with true by (symmetry; apply Z.ltb_lt; exact positive) end.
    exact next.
Qed.
End Calls.
