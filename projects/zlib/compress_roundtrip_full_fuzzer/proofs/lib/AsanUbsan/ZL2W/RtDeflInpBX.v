(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtDeflInpBX.v from ZL2W/RtDeflInpAX.v, stage md5                                  *)
(** * ZL2W.RtDeflInpBX — the deflate input's placement at AX, NARROWED (            ,           ;           s1,
      the AX deflate fit gap's ruling (a)).  NEW.

    The K pres let deflate's input P sit wherever [clientAX] allows: (1) on the stack, (2) in a caller live chunk,
    (3) in the caller's fake-frame slot, (4) empty in the image.  The donor [W5BR.G.DAA_Stmt4.deflate_in_cpsG4] takes
    it only empty or in a live chunk (or on the stack below USTACK_TOP - 16).  Case 1 cannot meet the K pre's own
    bound [P + n <= sp - zstk ZDeflate] (                     ); case 3 is the gap.         's census (      ): every
    real deflate call takes its input from a live heap chunk or with n = 0 (        in deflate_step: data + off or
    the heap rbuf;         /         in compress2: source = rest, inside data), never from a fake-frame slot.

    - [cinpAX c A n]: case 2 or case 4 of [clientAX], stack- and state-free;
    - [cinpAX_client]: it is a [clientAX] fact (so every client use of the K pre stays as it is);
    - [cinpAX_sub]: closed under sub-ranges (a deflate call takes a piece of its caller's buffer);
    - [cinpAX_donor]: with the caller's live chunks live in the runtime (envAX's [incl (map oblk O ++ rcX_live c)
      (rt_live Σ)]), it is the donor's placement [inp = [] \/ in_chunk (rt_live Σ) P (zlength inp)];
    - the per-site lemmas: [site_dstep_867f0] (deflate_step's piece of data), [site_compress2_875d0] /
      [site_compress2_87618] (compress2's slices of its source), [site_top_data] / [site_top_empty] (the driver's
      buffer: a chunk of the caller, or the image's empty buffer with n = 0).  stream_file's rbuf is an OWNED block,
      which rta_deflate_spec_fileJK's second disjunct already takes; it needs no lemma here. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation in_chunk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Zlib_iface.in_chunk.
Local Notation zlength := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zlength.

(** the narrowed placement: a caller live chunk, or an empty range in the image *)
Definition cinpAX (c : rcX) (A n : Z) : Prop :=
  in_chunk (rcX_live c) A n \/ (n = 0 /\ 0x10000 <= A < RTA_SEGTOP).

Lemma cinpAX_client : forall {St : Type} (c : rcX) (s : St) (sp : word) (A n : Z),
  cinpAX c A n -> 0 <= A -> A + n <= UTOP -> clientAX c s sp A n.
Proof.
  intros St c s sp A n [(p & k & HI & H1 & H2) | (H0 & H1)] L1 L2; unfold clientAX.
  - split; [right; left; exists p, k; split; [exact HI | lia] | lia].
  - split; [right; right; right; split; [exact H0 | lia] | lia].
Qed.

Lemma cinpAX_sub : forall (c : rcX) (A n A2 n2 : Z),
  cinpAX c A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 -> cinpAX c A2 n2.
Proof.
  intros c A n A2 n2 [(p & k & HI & H1 & H2) | (H0 & H1)] L1 L2 L3.
  - left. exists p, k. split; [exact HI | lia].
  - right. split; lia.
Qed.

Lemma cinpAX_donor : forall (c : rcX) (live : list (Z * Z)) (P : Z) (inp : list Z),
  incl (rcX_live c) live -> cinpAX c P (zlength inp) -> inp = [] \/ in_chunk live P (zlength inp).
Proof.
  intros c live P inp INC [(p & k & HI & H1 & H2) | (H0 & _)].
  - right. exists p, k. split; [apply INC; exact HI | lia].
  - left. destruct inp as [|x xs]; [reflexivity|]. exfalso.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zlength in H0. cbn [length] in
      H0. lia.
Qed.

(** envAX's link: the caller's chunks are live runtime blocks *)
Lemma cinpAX_incl_env : forall (O : list (Z * Z)) (C live : list (Z * Z)), incl (O ++ C) live -> incl C live.
Proof. intros O C live H x Hx. apply H. apply in_or_app. right. exact Hx. Qed.

(** ** the per-site lemmas (       's census,       ) *)

(**        , deflate_step's call: the piece [Q, Q + rlen p) of the step's input [PE, PE + rlen exp) *)
Lemma site_dstep_867f0 : forall (c : rcX) (PE ne Q np : Z),
  cinpAX c PE ne -> PE <= Q -> Q + np <= PE + ne -> 0 <= np -> cinpAX c Q np.
Proof. intros. eapply cinpAX_sub; eassumption. Qed.

(**         /        , compress2's two calls: a slice [src + used, src + used + avail) of compress2's source *)
Lemma site_compress2_875d0 : forall (c : rcX) (src len used avail : Z),
  cinpAX c src len -> 0 <= used -> 0 <= avail -> used + avail <= len -> cinpAX c (src + used) avail.
Proof. intros. eapply cinpAX_sub; [eassumption | lia | lia | lia]. Qed.

Lemma site_compress2_87618 : forall (c : rcX) (src len used avail : Z),
  cinpAX c src len -> 0 <= used -> 0 <= avail -> used + avail <= len -> cinpAX c (src + used) avail.
Proof. exact site_compress2_875d0. Qed.

(** the top: the driver's input buffer is a chunk of the harness's caller, or the image's empty buffer *)
Lemma site_top_data : forall (c : rcX) (p k : Z), In (p, k) (rcX_live c) -> cinpAX c p k.
Proof. intros c p k HI. left. exists p, k. split; [exact HI | lia]. Qed.

Lemma site_top_empty : forall (c : rcX) (A : Z), 0x10000 <= A < RTA_SEGTOP -> cinpAX c A 0.
Proof. intros c A H. right. split; [reflexivity | exact H]. Qed.
