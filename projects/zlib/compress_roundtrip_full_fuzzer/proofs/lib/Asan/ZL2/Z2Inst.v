(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [14] pc-inflate            (          s2        (a),        s1; unit-d          ): zo2 is the RT zops at zlib
   1.4's deflate model, DhRt14.zo14RT (mmap-port's: the deflate call at g-residue's 1.4 twin, rt_dcall14 deflate14c;
   every other field is DhRt.zoRT's), with the same inflate half. Was DhRt.zoRT, whose DH64 instance (DOut64.dh64_rt)
   is cut at 1.4. No other line changes; zo2_i_call / zo2_i_init read only the inflate half. *)
(** * ZL2.Z2Inst — the inflate half of       's RT zops, as our zmodel's calls (pc-inflate,           ;          
      s2). NEW. DRAFT r1: to be co-signed with            (W7), because the inflate walks the composition uses must
      be proved against this same model.

    DhRt.zoRT takes the inflate half as parameters (IS, ii, ic, ie, iti, ito, cu). Here:
    - IS := IRealS.istate ptr, the handle Z1 is stated over;
    - [z2_ii iwb]: inflateInit2(iwb) on a state block [p] whose malloc junk is [junk]: I3Init.iW, answering Z_OK at
      every windowBits I3Init.iwb_ok admits (zlib, gzip, auto-detect, raw) and Z_STREAM_ERROR otherwise;
    - [z2_ic s inb ao fl]: one inflate call, I4bRun.zstep at the reference variant with the call's flush, the window
      block answered by [grant] (pointer and junk) when the first leave asks for one;
    - [z2_iti] / [z2_ito]: total_in / total_out;
    - ie (inflateEnd) and cu (uncompress2) stay parameters here: IH7 and IH6 are stated about them, and their
      models (spec/zmodel Inflate.inflateEnd_m, Uncompr.uncompress2_m) are monadic over the allocator, which is
      exactly what the co-sign with W7 has to fix. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtGlueIface
  Core.ZL2.DhRt Core.ZL2.I3Init Core.ZL2.I4bRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.DhRt14.   (* [14] *)
Import ListNotations.
Local Open Scope Z_scope.

(** I3Init.iwb_ok as a test. *)
Definition iwb_okb (iwb : Z) : bool :=
  (iwb =? 0) || ((8 <=? iwb) && (iwb <=? 15)) || (iwb =? 16) || ((24 <=? iwb) && (iwb <=? 31))
  || ((-15 <=? iwb) && (iwb <=? -8)) || (iwb =? 32) || ((40 <=? iwb) && (iwb <=? 47)).

Lemma iwb_okb_spec : forall iwb, iwb_okb iwb = true <-> iwb_ok iwb.
Proof.
  intros iwb. unfold iwb_okb, iwb_ok, iwb_zg, iwb_raw, iwb_auto.
  rewrite !orb_true_iff, !andb_true_iff, !Z.eqb_eq, !Z.leb_le. lia.
Qed.

Section Inst.
Context {ptr : Type}.
Variable p : ptr.
Variable junk : list Z.
Variable grant : ptr * list Z.
Variable ie : istate ptr -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.

Definition z2_ii (iwb : Z) : Z * istate ptr :=
  (if iwb_okb iwb then RZ_OK else Z_STREAM_ERROR, iW junk p iwb).

Definition z2_ic (s : istate ptr) (inb : list Z) (ao fl : Z) : Z * istate ptr * Z * list Z :=
  let '(i1, used, outb, rc, _) := zstep ivar_ref s inb ao (Some grant) fl in (rc, i1, used, outb).

Definition z2_iti (s : istate ptr) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.i_tin
  s.
Definition z2_ito (s : istate ptr) : Z :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.i_tout s.

(**       's RT zops at zlib 1.4's deflate model (DhRt14.zo14RT) with this inflate half. [14] *)
Definition zo2 : zops := DhRt14.zo14RT (istate ptr) z2_ii z2_ic ie z2_iti z2_ito cu.

Lemma zo2_i_call : forall s inb ao fl,
  i_call zo2 s inb ao fl
  = let '(i1, used, outb, rc, _) := zstep ivar_ref s inb ao (Some grant) fl in (rc, i1, used, outb).
Proof. reflexivity. Qed.

Lemma zo2_i_init : forall iwb, iwb_ok iwb -> i_init zo2 iwb = (RZ_OK, iW junk p iwb).
Proof.
  intros iwb H. change (i_init zo2 iwb) with (z2_ii iwb). unfold z2_ii.
  apply iwb_okb_spec in H. rewrite H. reflexivity.
Qed.

End Inst.
