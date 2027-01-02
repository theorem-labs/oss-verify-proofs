(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtPairAN — A4 r5 (         ,           ;                 ,               ): the P-vs-A trace statement
      with NO CUT in the ASan-into-plain clause. NEW; A4 r4's ZL2.RtPairA is unchanged. Proofs: ZL2.RtPairADrvN.

    A4 r4 ([RtPairA.rt_pairA_traces_stmt]) gives, both ways, "a complete trace of one side is a complete trace of the
    other, OR the other is cut" (stops at a memory request it is refused). For the ASan-into-plain clause the plain
    run only has to EXHIBIT a run, so its kernel choices are the proof's to make: if, from a plain heap invariant,
    SOME granted path of each allocator call is silent and ends in the invariant (ANGELIC, [alloc_laws_ang]), the cut
    goes. Here:
    - [sspecA P m Q]: from [P], SOME granted path of [m] has no event and ends [Ok] in [Q], the stdout buffer and every
      model part but the address space unchanged (no "every path");
    - [alloc_laws_ang Phi H al]: [alloc_laws] with its four allocator fields [sspecA] instead of [sspec] (the same
      posts), and its three frame fields word for word;
    - [rt_pairAN_stmt]: the main programs are [rsimN]-related (ZL2.RtPairSimN: ASan followed, plain matched, no cut),
      [rt_pairA_stmt] with the plain side's [alloc_laws] replaced by [alloc_laws_ang];
    - [rt_pairA_tracesAP_stmt]: so every complete ASan trace of the whole program IS a plain one;
    - [rt_pairA_tracesN_stmt]: r4's two-way statement with the ASan-into-plain cut removed. Its premises are r4's
      word for word, then APPENDED (r4's binders keep their positions): a second plain invariant [HPa], its angelic
      laws, and [HPa []] at the plain start. Two invariants, because the angelic one may carry a placement fact
      (where the plain maps go) that some granted path keeps but not every one, which r4's demonic [HP] must be.
    The plain-into-ASan clause stays r4's, as               's rider (      ) asks; the ASan side stays demonic. The
    angelic plain law at RtPairPlain's heap and [RtPairA.alP] is unit-d's to prove (the cut-cover).
    r5b (                ; unit-d's        finding,           s2): r5's law had no budget, and an angelic malloc law
    with none holds for NO invariant that holds at the start (iterated from [H []] it asks for unbounded granted
    memory; lps's limit never moves). The two malloc fields now take r1 / r2's kind of budget: the live bytes after
    the call within [PAIR_BUDGETA] (2^31) and fewer than [PAIR_NLIVE] (64) live blocks before it (unit-d         LB's
    invariant needs the count). ZL2.RtPairADrvN discharges both from the program's own bounds. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Core.ZL2.RtPairSimN UbsanAgrees.ZL2.RtPairA.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

Section PairAN.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.
Local Notation MP := (@Monad.M St).

(** ** 1. One side's allocator, ANGELIC *)

(** a silent step that SOME granted path takes: no event, [Ok] in [Q], nothing observable moved *)
Definition sspecA {A} (P : St -> Model -> Prop) (m : MP A) (Q : A -> St -> Model -> Prop) : Prop :=
  forall s mo, P s mo ->
    exists r s' mo', tpath nstep_ok (m s) mo [] (Ok (r, s')) mo'
                /\ Q r s' mo' /\ Prog.ps_so s' = Prog.ps_so s /\ obs_eq mo mo'.

(** r5b (unit-d's        finding): an angelic malloc law with no budget is unsatisfiable (iterated from [H []] it asks
    for unbounded granted memory, and lps's limit never moves). So the two malloc fields take a budget, as r1 / r2's
    laws did: the live bytes after the call at most [PAIR_BUDGETA], and fewer than [PAIR_NLIVE] live blocks before
    it. The program meets both on every run (ZL2.RtPairADrvN threads them from the driver's own caps). *)
Definition hsumP (X : list (Prog.bptr * Z)) : Z := fold_right (fun t acc => snd t + acc) 0 X.
Definition PAIR_BUDGETA : Z := 2 ^ 31.
Definition PAIR_NLIVE : Z := 64.

(** [alloc_laws] with the four allocator calls angelic (the same posts) and the three frame laws word for word *)
Record alloc_laws_ang (Phi : node -> Model -> Prop) (H : list (Prog.bptr * Z) -> St -> Model -> Prop)
    (al : rt_alloc) : Prop := {
  lawA_dm : forall X n, 1 <= n <= PAIR_NMAX -> hsumP X + n <= PAIR_BUDGETA -> Z.of_nat (length X) < PAIR_NLIVE ->
    sspecA (H X) (al_dm al n) (fun r s mo => exists b, r = Some b /\ H ((b, n) :: X) s mo);
  lawA_df : forall X b n, sspecA (H ((b, n) :: X)) (al_df al b) (fun _ => H X);
  lawA_gm : forall X n, 1 <= n <= PAIR_NMAX -> hsumP X + n <= PAIR_BUDGETA -> Z.of_nat (length X) < PAIR_NLIVE ->
    sspecA (H X) (al_gm al n) (fun r s mo => exists p, r = Some p /\ H ((fst p, n) :: X) s mo);
  lawA_gf : forall X p n, sspecA (H ((fst p, n) :: X)) (al_gf al p) (fun _ => H X);
  lawA_perm : forall X Y s mo, Permutation X Y -> H X s mo -> H Y s mo;
  lawA_so : forall X s mo so, H X s mo -> H X (Prog.set_so_ps so s) mo;
  lawA_obs : forall X s mo n rsp mo' evs, H X s mo -> obs_node n -> Phi n mo -> nstep_ok n mo rsp mo' evs -> H X s mo'
}.

(** ** 2. THE STATEMENTS *)

(** the two main programs: from every ASan path, a plain path with the same events and the same exit code *)
Definition rt_pairAN_stmt : Prop :=
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (Prog.bptr * Z) -> St -> Model -> Prop)
         (alP' alA : rt_alloc),
    alloc_laws_ang PhiP HP alP' -> alloc_laws PhiA HA alA ->
    forall cu u2win (stageP stageA : Z) (fuel : nat) (argv : list (list Z)),
      rsimN nstep_ok nstep_ok nexit nexit PhiP PhiA
        (fun s1 mo1 s2 mo2 => HP [] s1 mo1 /\ HA [] s2 mo2 /\ OBS s1 mo1 s2 mo2)
        (rt_main_g alP' cu u2win stageP fuel argv) (rt_main_g alA cu u2win stageA fuel argv)
        (fun c1 c2 s1 mo1 s2 mo2 => c1 = c2 /\ OBS s1 mo1 s2 mo2).

(** the whole programs, ASan into plain: every complete ASan trace IS a plain trace *)
Definition rt_pairA_tracesAP_stmt : Prop :=
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (Prog.bptr * Z) -> St -> Model -> Prop)
         (alP' alA : rt_alloc),
    alloc_laws_ang PhiP HP alP' -> alloc_laws PhiA HA alA ->
    forall cu u2win (stageP stageA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : St) (mo1 mo2 : Model),
      HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stageP fuel argv s1) mo1 ->
      tglob nstep_ok PhiA (rt_whole_g alA cu u2win stageA fuel argv s2) mo2 ->
      forall tr,
        ttrace nstep_ok nexit (rt_whole_g alA cu u2win stageA fuel argv s2) mo2 tr ->
        ttrace nstep_ok nexit (rt_whole_g alP' cu u2win stageP fuel argv s1) mo1 tr.

(** r4's two-way statement with the ASan-into-plain cut removed; r4's premises, then the appended three *)
Definition rt_pairA_tracesN_stmt : Prop :=
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (Prog.bptr * Z) -> St -> Model -> Prop)
         (alP' alA : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA alA ->
    forall cu u2win (stageP stageA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : St) (mo1 mo2 : Model),
      HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stageP fuel argv s1) mo1 ->
      tglob nstep_ok PhiA (rt_whole_g alA cu u2win stageA fuel argv s2) mo2 ->
      forall (HPa : list (Prog.bptr * Z) -> St -> Model -> Prop),
      alloc_laws_ang PhiP HPa alP' -> HPa [] s1 mo1 ->
      forall tr,
        (ttrace nstep_ok nexit (rt_whole_g alP' cu u2win stageP fuel argv s1) mo1 tr ->
           ttrace nstep_ok nexit (rt_whole_g alA cu u2win stageA fuel argv s2) mo2 tr
           \/ tcut nstep_ok (rt_whole_g alA cu u2win stageA fuel argv s2) mo2 tr)
        /\ (ttrace nstep_ok nexit (rt_whole_g alA cu u2win stageA fuel argv s2) mo2 tr ->
           ttrace nstep_ok nexit (rt_whole_g alP' cu u2win stageP fuel argv s1) mo1 tr).

End PairAN.
