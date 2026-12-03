(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI ErrnoNIKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DSA := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).

 
Definition gz_stalledA (d : DSA) : Prop :=
  exists i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g)
              /\ GzStateS.gz_mode g = GzStateS.GZ_READ /\ GzStateS.gz_again g <> 0.

 
Definition derrA (d1 d2 : DSA) : Prop := d2 = sd_t d1 (zt_set_errno (d_t d1) (zt_errno (d_t d2))).
Definition eqeA (d1 d2 : DSA) : Prop := zt_errno (d_t d1) = zt_errno (d_t d2).
Definition nstA (d : DSA) : Prop := ~ gz_stalledA d.

 
Definition mdleafA {A B : Type} (RA : A -> B -> Prop) (Q : A -> DSA -> Prop)
    (x : (A * DSA) * ModelA.PStateA) (y : (B * DSA) * ModelA.PStateA) : Prop :=
  RA (fst (fst x)) (fst (fst y)) /\ snd x = snd y /\ derrA (snd (fst x)) (snd (fst y))
  /\ (eqeA (snd (fst x)) (snd (fst y)) \/ Q (fst (fst x)) (snd (fst x))).

Definition md_rel2A {A B : Type} (RA : A -> B -> Prop) (P : DSA -> Prop) (Q : A -> DSA -> Prop) (c1 : MDA A) (c2 : MDA B)
    : Prop :=
  forall d1 d2 s, derrA d1 d2 -> (eqeA d1 d2 \/ P d1) ->
    ErrnoNIKit.teqR (ErrnoNIKit.excR (mdleafA RA Q)) (c1 d1 s) (c2 d2 s).

 
Definition md_errno_okA {A : Type} (c : MDA A) : Prop := md_rel2A eq nstA (fun _ => nstA) c c.

Section StmtA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

  

  Definition runD_zlibSA_errno_ni_stmt (zstep : N -> MDA Z)
      (zkill_def : zstrm -> deflate_state -> MDA unit) (zkill_inf : zstrm -> inflate_state -> MDA unit)
      (zkill_gz : GzStateS.gzst -> MDA unit) : Prop :=
    forall (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
           (zser_gz : zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : zt -> Z -> list Z),
    (forall t e n z ds, zser_def (zt_set_errno t e) n z ds = zser_def t n z ds) ->
    (forall t e n z st, zser_inf (zt_set_errno t e) n z st = zser_inf t n z st) ->
    (forall t e n g, zser_gz (zt_set_errno t e) n g = zser_gz t n g) ->
    (forall t e n, zser_fd (zt_set_errno t e) n = zser_fd t n) ->
    forall (e0 e0' bitmap : Z) (config payload : list Z) (s : ModelA.PStateA),
      ErrnoNI.teq (DslZlibDSA.runD_zlibSA_e RESV zstep zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
                     e0 bitmap config payload s)
                  (DslZlibDSA.runD_zlibSA_e RESV zstep zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
                     e0' bitmap config payload s).

  

  Definition runD_errno_ni_of_stepsA_stmt : Prop :=
    forall (zstep : N -> MDA Z) (zkill_def : zstrm -> deflate_state -> MDA unit)
           (zkill_inf : zstrm -> inflate_state -> MDA unit) (zkill_gz : GzStateS.gzst -> MDA unit),
      (forall k : N, (k < 59)%N -> k <> 27%N -> md_errno_okA (zstep k)) ->
      (forall z ds, md_errno_okA (zkill_def z ds)) ->
      (forall z st, md_errno_okA (zkill_inf z st)) ->
      (forall g, md_errno_okA (zkill_gz g)) ->
      runD_zlibSA_errno_ni_stmt zstep zkill_def zkill_inf zkill_gz.
End StmtA.
