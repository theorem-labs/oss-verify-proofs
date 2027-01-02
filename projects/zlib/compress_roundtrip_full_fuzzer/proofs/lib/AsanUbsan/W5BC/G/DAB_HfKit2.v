(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_HfKit2.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_HfKit2.v from live:BOBGzDAB/DAB_HfKit2.v, source md5                                  *)
(** * GzDAB.DAB_HfKit2 — deflate_huff's continuation shapes on gzio's combined image B (port-design-2,           )

    Walk side (an [evt] at a site, under [DAB_HfKit.WINVHB]): [EHB] a site with the loop-head registers ([hufRB]:
    the head, the literal, the tail's FLUSH_BLOCK(s, 1)), [EHBa] the loop's FLUSH_BLOCK site (a5 = strstart), [EHT]
    the tail (a3 = flush), [EHUD] the tail's FLUSH_BLOCK(s, 0) (a0 = &block_start), [EHE] the epilogue (a0 = the
    code).  Run side (a [realizes], under [DAB_HfKit.HINVB]): [HKBa], [HKT], [HKUD], the same sites ([HKB] and
    [HKBret] are DAB_HfKit's).  As GzDAB.DAB_RlKit2 for deflate_rle. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section EK.
Context {ALLOC : allocator}.
Variables (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (rest0 : list byte) (lo sp : Z) (gp tp : word)
  (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Local Notation WI := (WINVHB L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

Definition EHB (Q : machine_state -> Prop) (mb : mem) (pc : Z) (Y : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (hufRB L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bosegs)).

(** the loop's FLUSH_BLOCK site        : a5 = strstart (the literal's strstart + 1) *)
Definition EHBa (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (hufRB L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 (wz (ds_strstart Y)) x16 x17 x26 x28 x29 x30 x31) F (wz HB_FBA) fc None m
                    (seg_rom bosegs)).

(** the             : a3 = flush (non-zero), loaded at         *)
Definition EHT (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (hufRB L sp gp tp x1 x5 x6 x7 x10 x11 x12 (wz flush) x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_TAIL) fc None m
                    (seg_rom bosegs)).

(** FLUSH_BLOCK(s, 0) of the tail (       ): a0 = &block_start, loaded by the sym_next test *)
Definition EHUD (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (hufRB L sp gp tp x1 x5 x6 x7 (wz (dl_As L + 152)) x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_FBD) fc None m
                    (seg_rom bosegs)).

(** the epilogue        , the code in a0 *)
Definition EHE (Q : machine_state -> Prop) (mb : mem) (code : Z) (Y : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word)
         (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (mkR x1 (wz (sp + -208)) gp tp x5 x6 x7 x8 x9 (wz code) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                         x29 x30 x31) F (wz HB_EPI) fc None m (seg_rom bosegs)).
End EK.
Arguments EHB : clear implicits. Arguments EHB {ALLOC}.
Arguments EHBa : clear implicits. Arguments EHBa {ALLOC}.
Arguments EHT : clear implicits. Arguments EHT {ALLOC}.
Arguments EHUD : clear implicits. Arguments EHUD {ALLOC}.
Arguments EHE : clear implicits. Arguments EHE {ALLOC}.

Section RK.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Local Notation HI := (HINVB RT Σ0 L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).

Definition HKBa (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    HI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (hufRB L sp_ gp (wz TP_A) x1 x5 x6 x7 x10 x11 x12 x13 x14 (wz (ds_strstart X)) x16 x17 x26 x28 x29 x30 x31) F
                           (wz HB_FBA) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition HKT (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    HI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (hufRB L sp_ gp (wz TP_A) x1 x5 x6 x7 x10 x11 x12 (wz flush) x14 x15 x16 x17 x26 x28 x29 x30 x31) F
                           (wz HB_TAIL) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Definition HKUD (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    HI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (hufRB L sp_ gp (wz TP_A) x1 x5 x6 x7 (wz (dl_As L + 152)) x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F
                           (wz HB_FBD) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.
End RK.
Arguments HKBa : clear implicits. Arguments HKBa {ALLOC}.
Arguments HKT : clear implicits. Arguments HKT {ALLOC}.
Arguments HKUD : clear implicits. Arguments HKUD {ALLOC}.
