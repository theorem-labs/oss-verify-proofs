(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.IBrProgU - the U twin (UBSan round-trip image RtImageU) of plain live               (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(*                    (the iinit re-point,           s3, part C): REPLACE of live M0J/IBrProg.v md5                                 ; the inflate arm over W5N (zlib windowBits 0 and 9..15, every window size); edits marked [C]. *)
(* unit-d            (M0 inflate bridge, rt_inflate): rzc_spec's inflate arm IS W5R's program (Zr_infl_iface's window
   grant infl_allocR when the call asks, else none) followed by the model's answer, when the ask is 32768 bytes or
   none; and implM over such a bind. NEW file. *)
From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Exec ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog
  ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.TrLeave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5W.U.Zr_infl_fl.   (* [C] *)
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Lemma ebind_assoc_u : forall {X Y W} (t : itree node (exc X)) (f : X -> itree node (exc Y)) (g : Y -> itree node (exc W)),
  ebind (ebind t f) g = ebind t (fun x => ebind (f x) g).
Proof.
  intros X Y W t f g. unfold ebind. induction t as [r0|n k IH|k IH]; cbn [bind].
  - destruct r0 as [|x]; reflexivity.
  - f_equal. apply functional_extensionality. intros x. exact (IH x).
  - f_equal. apply functional_extensionality. intros x. exact (IH x).
Qed.

Lemma mbind_assoc_u : forall {St A B C} (m : @M St A) (f : A -> @M St B) (g : B -> @M St C),
  mbind (mbind m f) g = mbind m (fun a => mbind (f a) g).
Proof.
  intros St A B C m f g. apply functional_extensionality. intros s. unfold mbind. rewrite ebind_assoc_u. reflexivity.
Qed.

(** implM over a bind whose continuation only returns a function of the result *)
Lemma implM_bind_ret : forall {St A B} segs (m : @M St A) (f : A -> B) s (Q : B -> St -> machine_state -> Prop) ms,
  implM segs m s (fun a s' ms' => Q (f a) s' ms') ms -> implM segs (mbind m (fun a => mret (f a))) s Q ms.
Proof.
  intros St A B segs m f s Q ms H. eapply implM_bind; [exact H|].
  intros a s' ms' Hq. apply implM_ret. apply evt_done. exact Hq.
Qed.

Section Prog.
Context {CE__ : Ceiling}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

(** the arm, when the call asks for 32768 bytes (b = true) or for nothing (b = false) *)
Lemma icall_prog : forall (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) (inb : list Z) (ao fl : Z) (b : bool),
  NoAsan.ZL2.RtMSpec.iask i inb ao fl = (if b then Some 32768 else None) ->
  zc_icall (NoAsan.ZL2.RtMSpec.rzc_spec cu u2win) i inb ao fl
  = mbind (if b then infl_allocR else mret None) (fun r => mret (NoAsan.ZL2.RtMSpec.ic_at i inb ao r fl)).
Proof.
  intros i inb ao fl b H. unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_icall]. rewrite H. destruct b.
  - unfold infl_allocR.
    transitivity (mbind (zalloc_s' 32768) (fun g : zgptr => mbind (mpick 32768) (fun wj => mret
      (NoAsan.ZL2.RtMSpec.ic_at i inb ao (Some (g, wj)) fl)))).
    + reflexivity.
    + rewrite (mbind_assoc_u (zalloc_s' 32768)). apply f_equal.
      apply functional_extensionality. intros g. rewrite (mbind_assoc_u (mpick 32768)). reflexivity.
  - reflexivity.
Qed.

(** the asking arm, with a continuation that reads only W5R's grant (infl_allocR always answers Some) *)
Lemma icall_prog_ask : forall (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) (inb : list Z) (ao fl : Z),
  NoAsan.ZL2.RtMSpec.iask i inb ao fl = Some 32768 ->
  zc_icall (NoAsan.ZL2.RtMSpec.rzc_spec cu u2win) i inb ao fl
  = mbind infl_allocR (fun r => match r with Some p => mret (NoAsan.ZL2.RtMSpec.ic_at i inb ao (Some p) fl) | None =>
    munr end).
Proof.
  intros i inb ao fl H. unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_icall]. rewrite H. unfold infl_allocR.
  transitivity (mbind (zalloc_s' 32768) (fun g : zgptr => mbind (mpick 32768) (fun wj => mret (NoAsan.ZL2.RtMSpec.ic_at
    i inb ao (Some (g, wj)) fl)))).
  - reflexivity.
  - rewrite (mbind_assoc_u (zalloc_s' 32768)). apply f_equal.
    apply functional_extensionality. intros g. rewrite (mbind_assoc_u (mpick 32768)). reflexivity.
Qed.

(** [C] the asking arm at any ask size n: W5N's grant infl_allocN n (Zr_infl_fl; = infl_allocR at 32768) *)
Lemma icall_prog_askN : forall (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) (inb : list Z) (ao fl n : Z),
  NoAsan.ZL2.RtMSpec.iask i inb ao fl = Some n ->
  zc_icall (NoAsan.ZL2.RtMSpec.rzc_spec cu u2win) i inb ao fl
  = mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zr_infl_fl.infl_allocN n) (fun r =>
    match r with Some p => mret (NoAsan.ZL2.RtMSpec.ic_at i inb ao (Some p) fl) | None => munr end).
Proof.
  intros i inb ao fl n H. unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_icall]. rewrite H. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zr_infl_fl.infl_allocN.
  transitivity (mbind (zalloc_s' n) (fun g : zgptr => mbind (mpick n) (fun wj => mret (NoAsan.ZL2.RtMSpec.ic_at i inb ao
    (Some (g, wj)) fl)))).
  - reflexivity.
  - rewrite (mbind_assoc_u (zalloc_s' n)). apply f_equal.
    apply functional_extensionality. intros g. rewrite (mbind_assoc_u (mpick n)). reflexivity.
Qed.

Lemma icall_prog_noask : forall (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) (inb : list Z) (ao fl : Z),
  NoAsan.ZL2.RtMSpec.iask i inb ao fl = None ->
  zc_icall (NoAsan.ZL2.RtMSpec.rzc_spec cu u2win) i inb ao fl
  = mbind (mret (@None (zgptr * list Z)))
      (fun r => match r with None => mret (NoAsan.ZL2.RtMSpec.ic_at i inb ao None fl) | Some _ => munr end).
Proof. intros i inb ao fl H. unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_icall]. rewrite H. reflexivity. Qed.
End Prog.
