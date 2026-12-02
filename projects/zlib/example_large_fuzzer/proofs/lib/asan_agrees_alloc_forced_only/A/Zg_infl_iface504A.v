(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: written or adapted for zlib/example_large_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_updwin_pure.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_updwin Zg_infl_iface Zg_zlib_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastSafe RefUpdWin1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_updwA Z_updwA2 Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_infl_ifaceA Zg_infl_t_kitA Zg_infl_hdrJA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the post's frame: iframeF with slot 504 open, slot 488 at home *)
Definition iframeF504 (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 v504 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells asegs m (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) (wz (Z.shiftr (il_As (ix_L X) + 108) 3)) v504 j0 j112 j512 j520).
Definition IMEMF504 := IMEMg iframeF504.
Definition IMEMF504_intro := IMEMg_intro iframeF504.

Lemma IMEMF504_of_IMEMF : forall X w m, IMEMF X w m -> IMEMF504 X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR].
  destruct HF as (r0 & j0 & j112 & j512 & j520 & E & HF).
  exists r0, (wz (Z.shiftr (il_As (ix_L X) + 56) 3)), j0, j112, j512, j520. split; [exact E| exact HF].
Qed.

Section Stmts504.
Variable RT : rt_sig.

(** Zg_infl_ifaceA's inflate_fast_postA / inflate_fast_specA, word for word, at IMEMF504 / IMEMK504 *)
Definition inflate_fast_postA504 (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs)
    (ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F' fc' m',
    ms' = MS (mkR ra (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F' (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ IMEMF504 X (LOAD (inflate_fast (mkW s c r))) m' /\ ART RT Σ m'
    /\ munch (ffWA X) m m' /\ wmono asegs m m'
    /\ (let c2 := w_c (inflate_fast (mkW s c r)) in
        ic_input c2 = ic_input c /\ arr_len (ic_outbuf c2) = arr_len (ic_outbuf c)
        /\ ic_next_out c <= ic_next_out c2 <= arr_len (ic_outbuf c)
        /\ (forall i, 0 <= i < ic_next_out c2 -> 0 <= arr_get (ic_outbuf c2) i < 256)).

Definition inflate_fast_specA504 : Prop :=
  forall (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs)
         (ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    IMEMK504 X (mkW s c r) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ ->
    ff_restored s c r -> ff_typed (ixP X) s c r -> ff_ok s c r = true ->
    evt asegs (inflate_fast_postA504 X Σ s c r ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 m)
      (MS (mkR ra (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S (ix_L X))) (wz (ir_out r)) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz ZA_INFFAST) fc None m (seg_rom asegs)).

(** the K forms imply the 504 forms (for any caller holding the K frame) *)
Lemma inflate_fast_postA504_of_postA : forall X Σ s c r ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 m ms,
  inflate_fast_postA RT X Σ s c r ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 m ms ->
  inflate_fast_postA504 X Σ s c r ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 m ms.
Proof.
  intros X Σ s c r ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 m ms
    (x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & F' & fc' & m' & E & HM & R).
  exists x5, x6, x7, x10, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, F', fc', m'.
  split; [exact E|]. split; [exact (IMEMF504_of_IMEMF _ _ _ HM)| exact R].
Qed.

End Stmts504.
