(** * ZL2W.RtPlainTop (unit-d,           ;           s2 /        s1). NEW.
    PLAIN without its no-stop conjunct (the PLAIN_NS slot, ruled out of PLAIN at        s1), in       's r2 shape
    (A4EHypA r2), PROVED at one fixed plain partner and the canonical trace set [Tdef]:
    - the partner: [sP0 := ps_init (reservedZ psegs)] and [moP inp t] (ZL2W/RtPlainP1: lps's initial model of the
      plain image at the shipped budget, after set_tid), at the plain read stage [DR.pstage];
    - [Tdef cu u2win inp t]: the plain whole program's trace set at SOME fuel at which its main never reaches Unr;
    - [plain_core]: ps_so, HPl [], and at EVERY unr-free fuel, [t_eq (Tdef ..) (tsem .. whole ..)] (by
      ZL2W/RtPlainFuel's fuel stability);
    - [plain_core_ex]: the same in r2's existential form (exists sP rP bP mbP spP limP stP, ..).
    Generic in [cu] / [u2win] (A4EHypA's Section parameters) and in the Ceiling. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import ITree Nodes Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtPairSim RtPairA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtPairPlain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainFuel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage expanded *)
(* kitfix4 alias stage: Module P1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1 expanded *)
(* kitfix4 alias stage: Module PF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainFuel expanded *)
(* kitfix4 alias stage: Module PP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtPairPlain expanded *)
(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA expanded *)

Local Notation psegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage.rt_psegs.
Local Notation knil := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.kexc (fun (_ : Empty_set) (_ : Prog.PState) (_ : Model) => t_nil)).

Section Top.
Context {CE__ : Ceiling}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

(** the plain partner's program state *)
Definition sP0 : Prog.PState := Prog.ps_init (Prog.reservedZ psegs).

(** the plain main / whole program at the partner's stage *)
Definition mainP (fuel : nat) (inp : ProcInput) := rt_main_g alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)).
Definition wholeP (fuel : nat) (inp : ProcInput) := rt_whole_g alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)).

(** the main never reaches Unr at this fuel, from the partner *)
Definition unrP (fuel : nat) (inp : ProcInput) (t : word) : Prop :=
  forall tr mo', ~ tpath nstep_ok (mainP fuel inp sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.moP inp t) tr Unr mo'.

(** THE canonical trace set: the plain whole's tsem at some unr-free fuel *)
Definition Tdef (inp : ProcInput) (t : word) : TSet :=
  fun tr => exists fuel, unrP fuel inp t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit (wholeP fuel inp sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.moP inp t) knil tr.

Lemma Tdef_at : forall fuel inp t, unrP fuel inp t ->
  t_eq (Tdef inp t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit (wholeP fuel inp sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.moP inp t) knil).
Proof.
  intros fuel inp t HU tr. split.
  - intros (f' & HU' & Ht).
    exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainFuel.rt_whole_g_fuel_stable alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.pstage nstep_ok nexit f' fuel (Prog.argv_Z (in_argv inp)) sP0
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.moP inp t) knil HU' HU tr) Ht).
  - intros Ht. exists fuel. split; [exact HU| exact Ht].
Qed.

(** PLAIN without its no-stop conjunct, at the fixed partner *)
Theorem plain_core : forall (inp : ProcInput) (t : word) (r : list (Z * Z)), 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  in_channel_reader inp = true -> valid_image inp ->
  Prog.ps_so sP0 = Prog.ps_so (Prog.ps_init r)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtPairPlain.HPl [] sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.moP inp t)
  /\ forall fuel, unrP fuel inp t ->
       t_eq (Tdef inp t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit (wholeP fuel inp sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.moP inp t) knil).
Proof.
  intros inp t r Ht Hcr Hvi. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.plain_p1 inp t r Ht Hcr Hvi) as (H1 & H2 & _ & _).
  split; [exact H1|]. split; [exact H2|]. intros fuel HU. exact (Tdef_at fuel inp t HU).
Qed.

(** the same in A4EHypA r2's existential form (              section 2), minus the no-stop conjunct *)
Theorem plain_core_ex : forall (inp : ProcInput) (t : word) (r : list (Z * Z)), 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  in_channel_reader inp = true -> valid_image inp ->
  exists (sP : Prog.PState) (rP : list (word * word)) (bP mbP spP : word) (limP stP : Z),
    Prog.ps_so sP = Prog.ps_so (Prog.ps_init r)
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtPairPlain.HPl [] sP (with_tid t (init_model rP bP mbP spP limP inp))
    /\ forall fuel,
         (forall tr mo', ~ tpath nstep_ok (rt_main_g alP cu u2win stP fuel (Prog.argv_Z (in_argv inp)) sP)
                             (with_tid t (init_model rP bP mbP spP limP inp)) tr Unr mo') ->
         t_eq (Tdef inp t)
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit (rt_whole_g alP cu u2win stP fuel (Prog.argv_Z (in_argv inp)) sP)
                       (with_tid t (init_model rP bP mbP spP limP inp)) knil).
Proof.
  intros inp t r Ht Hcr Hvi.
  exists sP0, (segments_reserved psegs), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.brkP, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.mbP, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.spP, Equivalence.ShippedBudgets.lim_source, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.pstage.
  exact (plain_core inp t r Ht Hcr Hvi).
Qed.

End Top.
