(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Use the shared inflate_fast return contract. *)
(* [K504]                     the W5AR tree twin of                             md5                                  (AgentSubmission.W5AD. -> .W5AR., 10 times; by                     ). *)
(** * W5AC.AI.Zg_infl_iface504A — inflate_fast's spec at the 504-only frame (                  ,           s3: option A,
      the K504 chain from LEN_).  NEW.

    [inflate_fast_specA504] is Zg_infl_ifaceA's [inflate_fast_specA] with the caller's frame at g-residue's
    [iframeK504] (Zg_infl_t_kitA: slot 504 open, slot 488 at its home (As + 108) >> 3) and the post's frame at
    [iframeF504] (iframeF with slot 504 open, 488 at home).  inflate_fast never touches the caller's frame; LEN's fast
    path calls it with CODELENS's dirty 504 (note-0155).               proves it in Zg_inffastA.  It is kept out of
    Zg_infl_ifaceA (frozen in          ) so that text and its citers do not change. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.FastEvent.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.InflateFast
  ubsan_halts.Z.InffastSafe ubsan_halts.Z.RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_updwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_updwA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export AsanOnly.W5A.A.Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Notation ff_restored := Zg_infl_iface.ff_restored.
Notation ff_typed := Zg_infl_iface.ff_typed.
Notation zi_wantsG := Zg_zlib_iface.zi_wantsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hdrJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.

(** the post's frame: iframeF with slot 504 open, slot 488 at home *)
Definition iframeF504 (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 v504 j0 j112 j512 j520, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_ret r0 = ir_ret r)
    /\ rw_cells asegs m (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r0 (wz (ir_ret r0)) (wz (Z.shiftr (il_As (ix_L X) + 108) 3)) v504 j0 j112 j512 j520).
Definition IMEMF504 {ALLOC : allocator} := IMEMg iframeF504.
Definition IMEMF504_intro {ALLOC : allocator} := IMEMg_intro iframeF504.

Lemma IMEMF504_of_IMEMF {ALLOC : allocator} : forall X w m, IMEMF X w m -> IMEMF504 X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR].
  destruct HF as (r0 & j0 & j112 & j512 & j520 & E & HF).
  exists r0, (wz (Z.shiftr (il_As (ix_L X) + 56) 3)), j0, j112, j512, j520. split; [exact E| exact HF].
Qed.

Section Stmts504.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

(** Zg_infl_ifaceA's inflate_fast_postA / inflate_fast_specA, word for word, at IMEMF504 / IMEMK504 (                        ) *)
Definition inflate_fast_postA504 (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs)
    (ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F' (fc' : fcsr0) m',
    ms' = MS (mkR ra (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F' (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ FastEvent.post
       (FastEvent.shadow (IMEMF504 X) m (outside (ffWA X))
         (ART RT Σ) (wmono asegs m))
       LOAD w_c (FastEvent.progress ic_input ic_outbuf ic_next_out arr_len arr_get)
       c (inflate_fast (mkW s c r)) m'.

Definition inflate_fast_specA504 : Prop :=
  forall (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs)
         (ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem),
    IMEMK504 X (mkW s c r) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ ->
    out_live X ->   (* n = 0: the room is a live chunk (inflate calls inflate_fast with 258 bytes of room) *)
    ff_restored s c r -> ff_typed (ixP X) s c r -> ff_ok s c r = true ->
    evt asegs (inflate_fast_postA504 X Σ s c r ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 m)
      (MS (mkR ra (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S (ix_L X))) (wz (ir_out r)) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz ZA_INFFAST) fc None m (seg_rom asegs)).

(** the K forms imply the 504 forms (for             's proof and for any caller holding the K frame) *)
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
