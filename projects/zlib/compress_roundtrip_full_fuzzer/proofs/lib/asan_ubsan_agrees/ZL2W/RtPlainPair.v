(** * ZL2W.RtPlainPair (unit-d,           ;           s3,                step 2 of row 1's back half). NEW.
    The plain whole program from two plain starts, compared by A4 r5b's no-cut form (ZL2.RtPairAN, proved in
    ZL2.RtPairADrvN) with the plain allocator on BOTH sides, each side angelic once:
    - A4 takes no Ceiling: its sides are any allocators with laws. So the two sides may sit at two ceilings, side P at
      (@alP CE1, @HPl CE1, @HPa CE1) and side A at (@alP CE2, @HPl CE2) (ZL2.RtPairPlain.plain_laws,
      ZL2W.RtPlainAngR.plain_laws_ang at each ceiling).
    - [plain_pair]: from two starts with the demonic and the angelic plain heap at their ceilings and the same
      observable part (OBS: lps's init_model puts brk, mmap base, stack top and budget in the vm record only), the
      whole programs have the SAME complete traces and their mains reach Unr on the same condition (rsimN_unr).
    - [Tdef_ceiling]:       's FINDING for step 3: RtPlainTop's Tdef is the same at any two ceilings.
    - [plain_entry_tdef]: STEP 2: the plain run's start (lps's initial model of the plain image at lim_source, after
      set_tid t, at ANY valid break, ANY mmap base, and a stack top at its own ceiling CEE) has the trace set Tdef at
      ANY ceiling CE', at every fuel where its main never reaches Unr; and that no-Unr fact is the partner's.
    - [plain_entry_tdef_sp]: the same at CEE := ceiling_of_sp (bv_unsigned sp), from lps's valid_sp. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtPairSim RtPairSimN RtPairA RtPairAN RtHeapKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtHeapInst2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairADrvN.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngI.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJAProofs.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage expanded *)
(* kitfix4 alias stage: Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop expanded *)
(* kitfix4 alias stage: Module P1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1 expanded *)
(* kitfix4 alias stage: Module PP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain expanded *)
(* kitfix4 alias stage: Module DN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairADrvN expanded *)
(* kitfix4 alias stage: Module AV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngV expanded *)
(* kitfix4 alias stage: Module AR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR expanded *)
(* kitfix4 alias stage: Module AI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngI expanded *)
(* kitfix4 alias stage: Module RPT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop expanded *)
(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA expanded *)
(* kitfix4 alias stage: Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJAProofs expanded *)

Local Notation psegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.rt_psegs.
Local Notation knil := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.kexc (fun (_ : Empty_set) (_ : Prog.PState) (_ : Model) => t_nil)).

(** the plain entry model: lps's initial model of the plain image at lim_source, after set_tid t, at ANY break,
    mmap base and stack top *)
Definition moE (b mb sp : word) (inp : ProcInput) (t : word) : Model :=
  with_tid t (init_model (segments_reserved psegs) b mb sp Equivalence.ShippedBudgets.lim_source inp).

(**         (lps 7706): the REAL entry model, as the run builds it (TopLevel.mo0 installs the entry's vDSO draw
    on init_model), after set_tid t *)
Definition moEv v (b mb sp : word) (inp : ProcInput) (t : word) : Model :=
  with_tid t (with_vdso v (init_model (segments_reserved psegs) b mb sp Equivalence.ShippedBudgets.lim_source inp)).

(**          (team-lead R6' / R6-iv):        's premise PLA3 (alloc_top <= mb, OPEN at real entries) is gone.
    PLA's third conjunct is now mmap_base_min <= vm_mmap_base (RtPlainAngV.PLA), which every valid entry meets:
    heaps_entry gets it from its premise mmap_base_min <= bv_unsigned mb *)

(** ** 1. Generic facts *)

(** with the empty continuation (on either leaf), tsem is the prefix closure of the complete traces *)
Lemma tsem_knil_ttrace : forall (t : itree node (exc (Empty_set * Prog.PState))) mo,
  t_eq (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit t mo knil)
       (fun tr => exists full, ttrace nstep_ok nexit t mo full /\ is_prefix tr full).
Proof.
  intros t mo tr.
  assert (HK : forall (r : exc (Empty_set * Prog.PState)) mo', t_eq (knil r mo') ((fun _ _ => t_nil) r mo')).
  { intros r mo' tr'. destruct r; cbn; tauto. }
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJAProofs.tsem_ext nstep_ok nexit t mo _ _ HK tr).
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJAProofs.tsem_ttrace nstep_ok nexit _ t mo tr).
Qed.

Lemma tsem_knil_eq : forall (t1 t2 : itree node (exc (Empty_set * Prog.PState))) mo1 mo2,
  (forall tr, ttrace nstep_ok nexit t1 mo1 tr <-> ttrace nstep_ok nexit t2 mo2 tr) ->
  t_eq (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit t1 mo1 knil) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit t2 mo2 knil).
Proof.
  intros t1 t2 mo1 mo2 H tr.
  rewrite (tsem_knil_ttrace t1 mo1 tr), (tsem_knil_ttrace t2 mo2 tr).
  split; intros (full & Hf & Hp); exists full; split; [apply H; exact Hf| exact Hp| apply H; exact Hf| exact Hp].
Qed.

Lemma OBS_sym : forall s1 mo1 s2 mo2, OBS s1 mo1 s2 mo2 -> OBS s2 mo2 s1 mo1.
Proof. intros s1 mo1 s2 mo2 [Hs Ho]. split; [symmetry; exact Hs| exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairADrvN.obs_eq_sym _ _ Ho)]. Qed.

(** two lps initial models of the plain image at one budget and one tid differ only in the vm record *)
Lemma obs_eq_init : forall b1 mb1 sp1 b2 mb2 sp2 inp t, obs_eq (moE b1 mb1 sp1 inp t) (moE b2 mb2 sp2 inp t).
Proof. intros. unfold obs_eq, moE. repeat split; reflexivity. Qed.

(**          the real entry and the partner differ in the vm record only (the vDSO draw is in it too) *)
Lemma obs_eq_initv : forall (CE : Ceiling) v b mb sp inp t, obs_eq (moEv v b mb sp inp t) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP CE inp t).
Proof. intros. unfold obs_eq, moEv, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP. repeat split; reflexivity. Qed.

Section Pair.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

(** ** 2. THE PAIR: A4 twice, each side angelic once; the two sides at two ceilings *)
Theorem plain_pair : forall (CE1 CE2 : Ceiling) (s1 s2 : Prog.PState) (mo1 mo2 : Model) (stage : Z) (fuel : nat)
    (argv : list (list Z)),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE1 [] s1 mo1 -> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.HPa CE1 [] s1 mo1 -> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE2 [] s2 mo2 -> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.HPa CE2 [] s2 mo2 ->
  OBS s1 mo1 s2 mo2 ->
  (forall tr, ttrace nstep_ok nexit (rt_whole_g (@alP CE1) cu u2win stage fuel argv s1) mo1 tr
          <-> ttrace nstep_ok nexit (rt_whole_g (@alP CE2) cu u2win stage fuel argv s2) mo2 tr)
  /\ ((exists tr mo', tpath nstep_ok (rt_main_g (@alP CE1) cu u2win stage fuel argv s1) mo1 tr Unr mo')
      <-> (exists tr mo', tpath nstep_ok (rt_main_g (@alP CE2) cu u2win stage fuel argv s2) mo2 tr Unr mo')).
Proof.
  intros CE1 CE2 s1 s2 mo1 mo2 stage fuel argv L1 A1 L2 A2 O.
  pose proof (OBS_sym _ _ _ _ O) as O'.
  split.
  - intros tr. split.
    + intros H1.
      exact (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairADrvN.rt_pairA_tracesN OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE2) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE1) (@alP CE2) (@alP CE1)
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.plain_laws CE2) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.plain_laws CE1) cu u2win stage stage fuel argv s2 s1 mo2 mo1 L2 L1 O'
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.tglob_PhiPl _ _) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.tglob_PhiPl _ _) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.HPa CE2) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.plain_laws_ang CE2) A2 tr) H1).
    + intros H2.
      exact (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairADrvN.rt_pairA_tracesN OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE1) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE2) (@alP CE1) (@alP CE2)
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.plain_laws CE1) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.plain_laws CE2) cu u2win stage stage fuel argv s1 s2 mo1 mo2 L1 L2 O
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.tglob_PhiPl _ _) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.tglob_PhiPl _ _) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.HPa CE1) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.plain_laws_ang CE1) A1 tr) H2).
  - split.
    + intros (tr & mo' & Hp).
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairADrvN.rt_pairAN OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.HPa CE2) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE1) (@alP CE2) (@alP CE1)
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.plain_laws_ang CE2) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.plain_laws CE1) cu u2win stage stage fuel argv) as R.
      destruct (rsimN_unr nstep_ok nstep_ok nexit nexit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl _ _ _ _ s2 mo2 s1 mo1 R
                  (conj A2 (conj L1 O')) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.tglob_PhiPl _ _) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.tglob_PhiPl _ _) tr (ex_intro _ mo' Hp))
        as (mo2' & Hp2).
      exists tr, mo2'. exact Hp2.
    + intros (tr & mo' & Hp).
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairADrvN.rt_pairAN OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.HPa CE1) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE2) (@alP CE1) (@alP CE2)
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.plain_laws_ang CE1) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.plain_laws CE2) cu u2win stage stage fuel argv) as R.
      destruct (rsimN_unr nstep_ok nstep_ok nexit nexit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl _ _ _ _ s1 mo1 s2 mo2 R
                  (conj A1 (conj L2 O)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.tglob_PhiPl _ _) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.tglob_PhiPl _ _) tr (ex_intro _ mo' Hp))
        as (mo1' & Hp1).
      exists tr, mo1'. exact Hp1.
Qed.

(** the pair at the whole / main of RtPlainTop: the same tsem at every fuel, and the same no-Unr fact *)
Lemma plain_pair_top : forall (CE1 CE2 : Ceiling) (mo1 mo2 : Model) (fuel : nat) (inp : ProcInput),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE1 [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 mo1 -> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.HPa CE1 [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 mo1 -> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE2 [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 mo2 -> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.HPa CE2 [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 mo2 ->
  obs_eq mo1 mo2 ->
  t_eq (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP CE1 cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) mo1 knil)
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP CE2 cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) mo2 knil)
  /\ ((forall tr mo', ~ tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.mainP CE1 cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) mo1 tr Unr mo')
      <-> (forall tr mo', ~ tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.mainP CE2 cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) mo2 tr Unr mo')).
Proof.
  intros CE1 CE2 mo1 mo2 fuel inp L1 A1 L2 A2 Ho.
  destruct (plain_pair CE1 CE2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 mo1 mo2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)) L1 A1 L2 A2
              (conj eq_refl Ho)) as (HT & HU).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.mainP. split.
  - exact (tsem_knil_eq _ _ mo1 mo2 HT).
  - split.
    + intros N1 tr mo' Hp. apply (N1 tr mo'). destruct (proj2 HU (ex_intro _ tr (ex_intro _ mo' Hp))) as (tr1 & mo1' & H1).
      exfalso. exact (N1 tr1 mo1' H1).
    + intros N2 tr mo' Hp. destruct (proj1 HU (ex_intro _ tr (ex_intro _ mo' Hp))) as (tr2 & mo2' & H2).
      exact (N2 tr2 mo2' H2).
Qed.

(** ** 3. The partner at each ceiling *)
Lemma partner_heaps : forall (CE : Ceiling) inp t, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  in_channel_reader inp = true -> valid_image inp ->
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP CE inp t) /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.HPa CE [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP CE inp t).
Proof.
  intros CE inp t Ht Hcr Hvi. split.
  - exact (proj1 (proj2 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.plain_p1 CE inp t [] Ht Hcr Hvi))).
  - exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngI.HPa_start CE inp t Ht Hcr Hvi).
Qed.

Lemma obs_eq_moP : forall (CE1 CE2 : Ceiling) inp t, obs_eq (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP CE1 inp t) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP CE2 inp t).
Proof. intros. exact (obs_eq_init _ _ _ _ _ _ inp t). Qed.

(** ** 4.       's FINDING: Tdef is the same at any two ceilings *)
Theorem Tdef_ceiling : forall (CE1 CE2 : Ceiling) inp t, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  in_channel_reader inp = true -> valid_image inp ->
  t_eq (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef CE1 cu u2win inp t) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef CE2 cu u2win inp t).
Proof.
  intros CE1 CE2 inp t Ht Hcr Hvi.
  destruct (partner_heaps CE1 inp t Ht Hcr Hvi) as (L1 & A1). destruct (partner_heaps CE2 inp t Ht Hcr Hvi) as (L2 & A2).
  intros tr. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.unrP. split.
  - intros (fuel & HU & HT).
    destruct (plain_pair_top CE1 CE2 _ _ fuel inp L1 A1 L2 A2 (obs_eq_moP CE1 CE2 inp t)) as (E & U).
    exists fuel. split; [exact (proj1 U HU)| exact (proj1 (E tr) HT)].
  - intros (fuel & HU & HT).
    destruct (plain_pair_top CE1 CE2 _ _ fuel inp L1 A1 L2 A2 (obs_eq_moP CE1 CE2 inp t)) as (E & U).
    exists fuel. split; [exact (proj2 U HU)| exact (proj2 (E tr) HT)].
Qed.

(** ** 5. STEP 2: the plain run's start, against Tdef at ANY ceiling *)

Lemma heaps_entry : forall (CE : Ceiling) v inp t b mb sp, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  valid_brk psegs b -> bv_unsigned sp - stack_max_size = @alloc_ceiling CE ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.HPl CE [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 (moEv v b mb sp inp t) /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngR.HPa CE [] OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 (moEv v b mb sp inp t).
Proof.
  intros CE v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi. destruct (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.entry_common CE) as (E1 & E2 & E3).
  (*         (lps 7706): kit2's entry (heap_entry2 has the vDSO draw; kit1's heap_entry has none) *)
  assert (H2 : @heap_entry2 CE psegs (moEv v b mb sp inp t)).
  { exists b, mb, sp, Equivalence.ShippedBudgets.lim_source, inp, t, v.
    split; [reflexivity|]. split; [exact Ht|]. split; [exact Hb|]. split; [exact E1|].
    split; [exact E2|]. split; [exact Hsp|]. split; [exact E3|]. split; [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.lim2_source_ok|].
    split; [exact Hmb| split; [exact Hcr| exact Hvi]]. }
  pose proof (@hH2_init CE psegs _ (fun _ _ => True) H2 I) as HH.
  split.
  - (* RtPairPlain.HPl X = OWN (map fst X) (fun _ _ => True): hH2's first conjunct *)
    exact (proj1 HH).
  - split.
    + exact HH.
    + unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngV.PLA, moEv. rewrite m_vmmaps_with_tid, m_vmmaps_with_vdso, m_vmmaps_init_model.
      cbn [vm_maps vm_start_brk vm_init_sp vm_mmap_base].
      split; [intros a sz []|]. split.
      * unfold valid_brk in Hb. destruct Hb as (B1 & B2 & B3). lia.
      * cbn [vm_mmap_base]. exact Hmb.
Qed.

Theorem plain_entry_tdef : forall (CEE CE' : Ceiling) v (inp : ProcInput) (t b mb sp : word),
  0 < bv_unsigned t < PID_MAX_ENVELOPE -> valid_brk psegs b -> bv_unsigned sp - stack_max_size = @alloc_ceiling CEE ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  (forall fuel, (forall tr mo', ~ tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.mainP CEE cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) (moEv v b mb sp inp t) tr Unr mo')
                <-> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.unrP CE' cu u2win fuel inp t)
  /\ (forall fuel,
        (forall tr mo', ~ tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.mainP CEE cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) (moEv v b mb sp inp t) tr Unr mo') ->
        t_eq (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef CE' cu u2win inp t)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP CEE cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) (moEv v b mb sp inp t) knil)).
Proof.
  intros CEE CE' v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi.
  destruct (heaps_entry CEE v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi) as (L1 & A1).
  destruct (partner_heaps CE' inp t Ht Hcr Hvi) as (L2 & A2).
  assert (Ho : obs_eq (moEv v b mb sp inp t) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP CE' inp t)) by exact (obs_eq_initv CE' v b mb sp inp t).
  split.
  - intros fuel. destruct (plain_pair_top CEE CE' _ _ fuel inp L1 A1 L2 A2 Ho) as (_ & U). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.unrP. exact U.
  - intros fuel HU. destruct (plain_pair_top CEE CE' _ _ fuel inp L1 A1 L2 A2 Ho) as (E & U).
    intros tr. rewrite (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef_at CE' cu u2win fuel inp t (proj1 U HU) tr).
    symmetry. exact (E tr).
Qed.

(** the same at the entry's own ceiling, ceiling_of_sp (bv_unsigned sp), from lps's valid_sp *)
Corollary plain_entry_tdef_sp : forall (CE' : Ceiling) v (inp : ProcInput) (t b mb sp : word),
  0 < bv_unsigned t < PID_MAX_ENVELOPE -> valid_brk psegs b -> valid_sp sp ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  (forall fuel,
     (forall tr mo', ~ tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.mainP (ceiling_of_sp (bv_unsigned sp)) cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0)
                         (moEv v b mb sp inp t) tr Unr mo')
     <-> @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.unrP CE' cu u2win fuel inp t)
  /\ (forall fuel,
        (forall tr mo', ~ tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.mainP (ceiling_of_sp (bv_unsigned sp)) cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0)
                            (moEv v b mb sp inp t) tr Unr mo') ->
        t_eq (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef CE' cu u2win inp t)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP (ceiling_of_sp (bv_unsigned sp)) cu u2win fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0)
                      (moEv v b mb sp inp t) knil)).
Proof.
  intros CE' v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi.
  refine (plain_entry_tdef (ceiling_of_sp (bv_unsigned sp)) CE' v inp t b mb sp Ht Hb _ Hmb Hcr Hvi).
  destruct Hsp as (SPL & SPH & SP16). unfold sp_window_lo, sp_window_hi in *.
  rewrite (ceiling_of_sp_eq (bv_unsigned sp)) by lia. unfold stack_max_size. lia.
Qed.

End Pair.
