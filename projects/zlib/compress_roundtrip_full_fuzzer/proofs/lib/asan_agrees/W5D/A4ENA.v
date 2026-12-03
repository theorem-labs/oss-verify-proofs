(** * W5D.A4ENA — A4E in A4 r5's NO-CUT form (      ,           ;            "a4e_main takes A4 r5's no-cut form
      when it lands").  NEW; it only adds (the r4 chain A4EA / A4EAw / A4EInstA / A4EMainA is unchanged).
    A4 r5 (         , ZL2/RtPairADrvN.rt_pairA_tracesN, stage-a4r5b-1109                  ) removes the
    ASan-into-plain cut.  So the PLAIN no-stop premise of the r4 chain is gone.  In its place: a second plain invariant
    [HPa] with its ANGELIC laws ([alloc_laws_ang], unit-d's to prove) and [HPa []] at the plain start.  The
    plain-into-ASan clause is r4's word for word (              's rider), and its ASan-side cut is still ruled out by
    the ASan no-stop ([nr_wm], closed, from main's facts).
    - [ttrace_eq_of_pairN]: one cut only (the second tree's), so one no-stop fact;
    - [a4e_coreN] / [a4e_wmN] / [a4e_instN] / [a4e_mainN]: the r4 chain's four steps at r5. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct AsanPlacement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes NodesRt Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtMSpec RtPairSim RtPairA RtPairAN.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EAw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A5PartnerA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EMainA.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RMSAP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair expanded *)
(* kitfix4 alias stage: Module DIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA expanded *)
Import ListNotations.
Import ITree.Exc.

Local Notation knil := (kexc (fun (_ : Empty_set) (_ : PState) (_ : Model) => t_nil)).

(** ** 1. A4 r5's trace relation (one cut, the second tree's) and no stop of the second tree: the same traces *)
Lemma ttrace_eq_of_pairN : forall {A B} (t1 : itree node A) mo1 (t2 : itree node B) mo2,
  (forall tr, (ttrace nstep_ok nexit t1 mo1 tr -> ttrace nstep_ok nexit t2 mo2 tr \/ tcut nstep_ok t2 mo2 tr)
              /\ (ttrace nstep_ok nexit t2 mo2 tr -> ttrace nstep_ok nexit t1 mo1 tr)) ->
  (forall tr, ~ tstuck nstep_ok t2 mo2 tr) ->
  forall tr, ttrace nstep_ok nexit t1 mo1 tr <-> ttrace nstep_ok nexit t2 mo2 tr.
Proof.
  intros A B t1 mo1 t2 mo2 HP N2 tr. destruct (HP tr) as [H12 H21]. split.
  - intros H. destruct (H12 H) as [H'|(tr0 & tr1 & _ & Hs)]; [exact H'|]. exfalso. exact (N2 tr0 Hs).
  - exact H21.
Qed.

Section A4EN.
Context {CE__ : Ceiling}.

(** ** 2. THE CORE at r5: the ASan program's tsem is the plain one's, from the ASan no-stop alone *)
Theorem a4e_coreN : rt_pairA_tracesN_stmt ->
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (bptr * Z) -> PState -> Model -> Prop)
         (alP' alA' : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA alA' ->
    forall cu u2win (stP stA : Z) (fuel : nat) (argv : list (list Z)) (s1 s2 : PState) (mo1 mo2 : Model),
      HP [] s1 mo1 -> HA [] s2 mo2 -> OBS s1 mo1 s2 mo2 ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 ->
      tglob nstep_ok PhiA (rt_whole_g alA' cu u2win stA fuel argv s2) mo2 ->
      forall (HPa : list (bptr * Z) -> PState -> Model -> Prop),
      alloc_laws_ang PhiP HPa alP' -> HPa [] s1 mo1 ->
      (forall tr, ~ tstuck nstep_ok (rt_whole_g alA' cu u2win stA fuel argv s2) mo2 tr) ->
      t_eq (tsem nstep_ok nexit (rt_whole_g alA' cu u2win stA fuel argv s2) mo2 knil)
           (tsem nstep_ok nexit (rt_whole_g alP' cu u2win stP fuel argv s1) mo1 knil).
Proof.
  intros PAIR PhiP PhiA HP HA alP' alA' LP LA cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 G2
    HPa LPa H1a N2.
  apply tsem_whole_eq. intros tr. apply iff_sym.
  apply (ttrace_eq_of_pairN _ mo1 _ mo2); [| exact N2].
  exact (PAIR PhiP PhiA HP HA alP' alA' LP LA cu u2win stP stA fuel argv s1 s2 mo1 mo2 H1 H2 HO G1 G2 HPa LPa H1a).
Qed.
End A4EN.

Section A4ENW.
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.

(** ** 3. at A5's program (A4EAw.a4e_wm at r5) *)
Theorem a4e_wmN : rt_pairA_tracesN_stmt ->
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (bptr * Z) -> PState -> Model -> Prop) (alP' : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.alA ->
    forall cu u2win (stP : Z) (fuel : nat) (argv : list (list byte)) (s0 s1 : PState) (mo1 mo2 : Model) (T : TSet),
      HP [] s1 mo1 -> HA [] s0 mo2 -> OBS s1 mo1 s0 mo2 ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) s1) mo1 ->
      tglob nstep_ok PhiA (WmA cu u2win fuel argv s0) mo2 ->
      forall (HPa : list (bptr * Z) -> PState -> Model -> Prop),
      alloc_laws_ang PhiP HPa alP' -> HPa [] s1 mo1 ->
      (forall tr, ~ tstuck nstep_ok (WmA cu u2win fuel argv s0) mo2 tr) ->
      t_eq T (tsem nstep_ok nexit (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) s1) mo1 knil) ->
      t_eq (tsem nstep_ok nexit (WmA cu u2win fuel argv s0) mo2 knil) T.
Proof.
  intros PAIR PhiP PhiA HP HA alP' LP LA cu u2win stP fuel argv s0 s1 mo1 mo2 T H1 H2 HO G1 G2 HPa LPa H1a N2 HT.
  rewrite (WmA_whole cu u2win fuel argv) in G2, N2 |- *.
  eapply t_eq_trans;
    [exact (a4e_coreN PAIR PhiP PhiA HP HA alP' OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.alA LP LA cu u2win stP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.pstageA fuel (argv_Z argv)
              s1 s0 mo1 mo2 H1 H2 HO G1 G2 HPa LPa H1a N2)|].
  apply t_eq_sym. exact HT.
Qed.

(** ** 4. at the hole, the partner from the frame (A4EInstA.a4e_inst at r5) *)
Theorem a4e_instN : rt_pairA_tracesN_stmt ->
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (bptr * Z) -> PState -> Model -> Prop) (alP' : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.alA ->
    forall cu u2win (stP : Z) (fuel : nat) (argv : list (list byte))
           (rP : list (word * word)) (bP mbP spP : word) (limP : Z)
           (rA : list (word * word)) (bA mbA spA : word) (limA : Z)
           (sP s0 : PState) (inp : ProcInput) (t : word) (mo : Model) (T : TSet),
      strip_eq mo (with_tid t (init_model rA bA mbA spA limA inp)) ->
      ps_so sP = ps_so s0 ->
      HP [] sP (with_tid t (init_model rP bP mbP spP limP inp)) -> HA [] s0 (clear_mat mo) ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
        (with_tid t (init_model rP bP mbP spP limP inp)) ->
      tglob nstep_ok PhiA (WmA cu u2win fuel argv s0) (clear_mat mo) ->
      forall (HPa : list (bptr * Z) -> PState -> Model -> Prop),
      alloc_laws_ang PhiP HPa alP' -> HPa [] sP (with_tid t (init_model rP bP mbP spP limP inp)) ->
      (forall tr, ~ tstuck nstep_ok (WmA cu u2win fuel argv s0) (clear_mat mo) tr) ->
      t_eq T (tsem nstep_ok nexit (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
                (with_tid t (init_model rP bP mbP spP limP inp)) knil) ->
      t_eq (tsem nstep_ok nexit (WmA cu u2win fuel argv s0) (clear_mat mo) knil) T.
Proof.
  intros PAIR PhiP PhiA HP HA alP' LP LA cu u2win stP fuel argv rP bP mbP spP limP rA bA mbA spA limA sP s0 inp t mo T
    HF Hso H1 H2 G1 G2 HPa LPa H1a N2 HT.
  exact (a4e_wmN PAIR PhiP PhiA HP HA alP' LP LA cu u2win stP fuel argv s0 sP
           (with_tid t (init_model rP bP mbP spP limP inp)) (clear_mat mo) T H1 H2
           (OBS_of_strip sP s0 _ _ Hso (hole_partner_strip mo rA bA mbA spA limA rP bP mbP spP limP inp t HF))
           G1 G2 HPa LPa H1a N2 HT).
Qed.

(** ** 5. at the hole with the ASan no-stop discharged from main's facts (A4EMainA.a4e_main at r5): no plain no-stop *)
Theorem a4e_mainN : rt_pairA_tracesN_stmt ->
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (bptr * Z) -> PState -> Model -> Prop) (alP' : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.alA ->
    forall cu u2win (stP : Z) (fuel : nat) (argv : list (list byte))
           (rP : list (word * word)) (bP mbP spP : word) (limP : Z)
           (rA : list (word * word)) (bA mbA spA : word) (limA : Z)
           (sP s0 : PState) (inp : ProcInput) (t : word) (mo : Model) (T : TSet) (PRB RTOP : Z),
      strip_eq mo (with_tid t (init_model rA bA mbA spA limA inp)) ->
      ps_so sP = ps_so s0 ->
      HP [] sP (with_tid t (init_model rP bP mbP spP limP inp)) -> HA [] s0 (clear_mat mo) ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
        (with_tid t (init_model rP bP mbP spP limP inp)) ->
      tglob nstep_ok PhiA (WmA cu u2win fuel argv s0) (clear_mat mo) ->
      forall (HPa : list (bptr * Z) -> PState -> Model -> Prop),
      alloc_laws_ang PhiP HPa alP' -> HPa [] sP (with_tid t (init_model rP bP mbP spP limP inp)) ->
      MainFacts (clear_mat mo) PRB RTOP ->
      t_eq T (tsem nstep_ok nexit (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
                (with_tid t (init_model rP bP mbP spP limP inp)) knil) ->
      t_eq (tsem nstep_ok nexit (WmA cu u2win fuel argv s0) (clear_mat mo) knil) T.
Proof.
  intros PAIR PhiP PhiA HP HA alP' LP LA cu u2win stP fuel argv rP bP mbP spP limP rA bA mbA spA limA sP s0 inp t mo T
    PRB RTOP HF Hso H1 H2 G1 G2 HPa LPa H1a HMF HT.
  exact (a4e_instN PAIR PhiP PhiA HP HA alP' LP LA cu u2win stP fuel argv rP bP mbP spP limP rA bA mbA spA limA sP s0
           inp t mo T HF Hso H1 H2 G1 G2 HPa LPa H1a (nr_wm (clear_mat mo) PRB RTOP HMF cu u2win fuel argv s0) HT).
Qed.
End A4ENW.
