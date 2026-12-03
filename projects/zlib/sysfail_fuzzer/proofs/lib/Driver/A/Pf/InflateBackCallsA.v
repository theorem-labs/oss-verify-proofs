(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation pc off := (wz (addr! (AddrAS.f_dsl_step + off))).

Section Calls.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
        (fr : bvmap 5 word) (fc : bv 32) (fb : Z).
Variables (x2 x3 x4 x5 x6 x7 x8 x9 x17 x19 x20 x27 x28 x29 x30 x31 : word).
Variables (ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global : word).
Let regs r1 r10 r11 r12 r13 r14 r15 r16 rstream rbits rflag rstaged rctx rglobal :=
  mkR r1 x2 x3 x4 x5 x6 x7 x8 x9 r10 r11 r12 r13 r14 r15 r16 x17 (wz fb) x19
      x20 rstream rbits rflag rstaged rctx rglobal x27 x28 x29 x30 x31.
Local Notation ev address reg := (evtF psegsAS R Q (MS reg fr address fc None m (seg_rom psegsAS))).
Hypothesis image_range : rng R AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo).

Lemma stage_call input window :
   0 < input < 2^64 -> 0 < window < 2^64 ->
  mem_inv psegsAS m ->
  rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz input)] ->
  rw_cells psegsAS m AddrAS.d_sc_win [C8 (wz window)] ->
  ev (wz AddrAS.f_stage_bytes)
     (regs (pc 0x3284) x20 (wz input) (wz 8192) (wz 2) a4 a5 a6 (wz (fb + 544)) bits a0
           staged (wz (AddrAS.d_sc_win - 148)) (wz (AddrAS.d_sc_in - 76))) ->
  ev (pc 0x3248) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof.
  intros ip wp inv input_cell window_cell next. unfold regs in *.
  do 4 zstep. brF_t b1. do 4 zstep. brF_t b2. do 5 zstep. exact next.
Qed.

Lemma zero_stream :
  ev (wz AddrAS.f___asan_memset)
     (regs (pc 0x3298) stream (wz 0) (wz 112) a3 a4 a5 a6 stream bits flag a0 ctx global) ->
  ev (pc 0x3284) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof. intros next. unfold regs in *. do 5 zstep. exact next. Qed.

Lemma init_failed ret : -(2^31) <= ret < 2^31 -> ret <> 0 ->
  ev (wz AddrAS.f_dsl_note)
     (regs (pc 0x32fc) x20 (wz AddrAS.d___str__68) bits (wz ret) a4 a5 a6
           stream bits flag staged ctx global) ->
  ev (pc 0x32e0) (regs ra (wz ret) a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof. intros range nz next. unfold regs in *. zstep. brF_f b. do 6 zstep. exact next. Qed.

Lemma failure_exit :
  ev (pc 0x5308) (regs ra a0 a1 a2 a3 a4 a5 a6 (wz 1) bits flag staged ctx global) ->
  ev (pc 0x32fc) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof. intros next. unfold regs in *. do 2 zstep. exact next. Qed.

Lemma init_succeeded :
  ev (wz AddrAS.f___asan_memset)
     (regs (pc 0x4118) (wz (fb+696)) (wz 0) (wz 32) a3 a4 a5 a6 stream bits flag staged (wz (fb+688)) global) ->
  ev (pc 0x32e0) (regs ra (wz 0) a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof.
  intros next. unfold regs in *. zstep. brF_t b. do 5 zstep.
  replace (fb + 688 + 8) with (fb + 696) by ring. exact next.
Qed.

Lemma end_call :
  ev (wz AddrAS.f_inflateBackEnd)
     (regs (pc 0x52bc) stream a1 a2 a3 a4 a5 a6 stream bits flag staged ctx a0) ->
  ev (pc 0x52b0) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof. intros next. unfold regs in *. do 3 zstep. exact next. Qed.

Lemma result_note :
  ev (wz AddrAS.f_dsl_note)
     (regs (pc 0x52e0) x20 (wz AddrAS.d___str__69) bits staged flag global a0
           stream bits flag staged ctx global) ->
  ev (pc 0x52bc) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx global).
Proof. intros next. unfold regs in *. do 9 zstep. exact next. Qed.

Lemma install_hooks st window j0 j1 z64 z72 z80 :
  0 < window < 2^64 -> AddrAS.img_hi <= st -> st + 112 <= 2^47 ->
  mem_inv psegsAS m ->
  rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 1)] ->
  rw_cells psegsAS m AddrAS.d_sc_win [C8 (wz window)] ->
  rw_cells psegsAS m st [CB 64 j0; C8 z64; C8 z72; C8 z80; CB 24 j1] -> rng R st 112 ->
  (forall m', munch [(st+64,st+80)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
   rw_cells psegsAS m' st [CB 64 j0; C8 (wz AddrAS.f_fa_zalloc_hook); C8 (wz AddrAS.f_fa_zfree_hook); C8 z80; CB 24 j1] ->
   evtF psegsAS R Q (MS (regs (pc 0x32e0) (wz st) bits (wz window) (wz AddrAS.d___str__43) (wz 112)
       a5 a6 (wz st) bits flag staged (wz (AddrAS.d_sc_win - 148)) global)
       fr (wz AddrAS.f_inflateBackInit_) fc None m' (seg_rom psegsAS))) ->
  ev (pc 0x3298) (regs ra a0 a1 a2 a3 a4 a5 a6 (wz st) bits flag staged (wz (AddrAS.d_sc_win - 148)) global).
Proof.
  intros wp low high inv ready win cells room next. unfold regs in *.
  pose proof (munch_refl [(st+64,st+80)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  do 18 zstep. eapply next; eassumption.
Qed.

Lemma prepare_callbacks st c input fl w0 w8 w12 w40 s0 s8 j16 jr :
  0 < input < 2^64 -> 0 <= fl <= 1 -> AddrAS.img_hi <= st -> st + 112 <= c -> c + 48 <= 2^47 ->
  mem_inv psegsAS m -> rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz input)] ->
  rw_cells psegsAS m c [C8 w0; C4 w8; C4 w12; CB 24 j16; C8 w40] ->
  rw_cells psegsAS m st [C8 s0; C4 s8; CB 100 jr] -> rng R c 48 -> rng R st 112 ->
  (forall m', munch [(c,c+16);(c+40,c+48);(st,st+12)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
   rw_cells psegsAS m' c [C8 (wz input); C4 staged; C4 (if fl =? 0 then w12 else wz 1); CB 24 j16; C8 (wz 1469598103934665603)] ->
   rw_cells psegsAS m' st [C8 (wz (if fl =? 0 then 0 else input)); C4 (if fl =? 0 then wz 0 else staged); CB 100 jr] ->
   evtF psegsAS R Q (MS (regs (pc 0x52b0) (wz st) (wz AddrAS.f_ib_in) (wz c) (wz AddrAS.f_ib_out)
         (wz c) a5 a6 (wz st) bits (wz fl) staged (wz c) (wz (AddrAS.d_sc_in - 76)))
         fr (wz AddrAS.f_inflateBack) fc None m' (seg_rom psegsAS))) ->
  ev (pc 0x4118) (regs ra a0 a1 a2 a3 a4 a5 a6 (wz st) bits (wz fl) staged (wz c) (wz (AddrAS.d_sc_in - 76))).
Proof.
  intros ip frange low apart high inv input_cell ctx_cells stream_cells room_ctx room_st next. unfold regs in *.
  pose proof (munch_refl [(c,c+16);(c+40,c+48);(st,st+12)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  do 7 zstep.
  destruct (Z.eq_dec fl 0) as [zero|nz].
  - subst fl. cbn [Z.eqb] in next. brF_f b. zstep. do 12 zstep. eapply next; eassumption.
  - assert (fl = 1) as one by lia. subst fl. cbn [Z.eqb] in next. brF_t b. do 14 zstep. eapply next; eassumption.
Qed.

Lemma count_note c outn calls stopped hash padding :
  0 <= c -> c + 48 <= 2^47 -> 0 <= stopped < 2^31 -> mem_inv psegsAS m ->
  rw_cells psegsAS m (c+16) [C8 outn; C8 calls; C4 (wz stopped); CB 4 padding; C8 hash] ->
  rng R c 48 ->
  ev (wz AddrAS.f_dsl_note)
     (regs (pc 0x5300) x20 (wz AddrAS.d___str__70) outn calls (wz stopped) hash a6
           stream bits flag staged (wz c) global) ->
  ev (pc 0x52e0) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged (wz c) global).
Proof. intros low high stop inv cells room next. unfold regs in *. do 3 zstep. rewrite sx32_small by lia. do 5 zstep. exact next. Qed.


Lemma finish ret : -(2^31) <= ret < 2^31 ->
  ev (pc 0x5308) (regs ra a0 a1 a2 a3 a4 a5 a6 (wz (if ret =? 1 then 0 else 1)) bits flag staged ctx (wz (ret-1))) ->
  ev (pc 0x5300) (regs ra a0 a1 a2 a3 a4 a5 a6 stream bits flag staged ctx (wz ret)).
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
