(*              (J1's top,           ): the plain DSL tree against ITSELF, at two entries and two limits (each at
   least 2^31). This is EquivD.equivD's proof with the U side replaced by a second P side: the same lockstep
   (prog_withD_pair over PREAD_STAGE on both sides), the same start (RXP_init), the same globals (tglob_tree at each
   limit) and side 1's leaves (model_okD_P). The ASan top uses it for EQVA: its trace family is the plain traces at
   the ASan entry, and EQVA compares them with the plain traces at the plain entry. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP MPaths STree Malloc Stdio Driver
  PState Prog StepB KLink KEv KEvP ModelInv EquivShared EquivProg RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg DPImgFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZTopDsl. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ModelOKD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section EquivPP.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
  Hypothesis AR : arm_rsim zstepD zkill_def zkill_inf.
  Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).

  #[local] Notation PROG := (prog_withD zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation TP := (tP zstepD zkill_def zkill_inf zser_def zser_inf).

  (** the plain tree's traces do not depend on the entry or the limit *)
  Theorem equivPP : forall lim1 lim2 en1 en2 inp, 2^31 <= lim1 -> 2^31 <= lim2 ->
    valid_entry (mkImage DPImg.psegs DPImg.p_init_pc DPImg.p_phdrs) en1 inp ->
    valid_entry (mkImage DPImg.psegs DPImg.p_init_pc DPImg.p_phdrs) en2 inp ->
    valid_input_either inp ->
    trace_equiv (tree_traces (TP inp en1) (mo0 DPImg.psegs lim1 en1 inp))
                (tree_traces (TP inp en2) (mo0 DPImg.psegs lim2 en2 inp)).
  Proof.
    intros lim1 lim2 enS enT inp L1 L2 HeS HeT Hi. apply trees_equiv_of_ttrace. intros tr.
    unfold tP, progDsl, progD_itree. rewrite !ttrace_after_empty.
    pose proof Hi as (Hargv & _).
    pose proof (tglob_tree zstepD zkill_def zkill_inf zser_def zser_inf libinv AM DPImg.psegs DPImg.p_init_pc
                  DPImg.p_phdrs DPImg.PREAD_STAGE lim1 enS inp
                  DPImgFacts.top_pos_dslP DPImgFacts.ceil_dslP DPImgFacts.floor_dslP DPImgFacts.resv_dslP L1 HeS Hi
                  DPImgFacts.low_dslP) as G1.   (*            u2: tglob_tree's appended launch bound (EquivD              ) *)
    pose proof (tglob_tree zstepD zkill_def zkill_inf zser_def zser_inf libinv AM DPImg.psegs DPImg.p_init_pc
                  DPImg.p_phdrs DPImg.PREAD_STAGE lim2 enT inp
                  DPImgFacts.top_pos_dslP DPImgFacts.ceil_dslP DPImgFacts.floor_dslP DPImgFacts.resv_dslP L2 HeT Hi
                  DPImgFacts.low_dslP) as G2.
    pose proof (proj1 (model_okD_P zstepD zkill_def zkill_inf zser_def zser_inf libinv AM lim1 enS inp L1 HeS Hi)) as NL.
    unfold progDsl, progD_itree in G1, G2, NL. apply tglob_after_empty in G1. apply tglob_after_empty in G2.
    (*            u2 (as       's EquivD.equivD_gen, or2): RXP_init takes the two launch bounds and gives the pair;
       prog_withD_pair asks argv[1]'s name facts and side 1's free descriptor at the launch *)
    pose proof (RXP_init _ _ lim1 lim2 enS enT inp _ _ _ _ HeS HeT Hi DPImgFacts.top_pos_dslP DPImgFacts.ceil_dslP
                  DPImgFacts.top_pos_dslP DPImgFacts.ceil_dslP DPImgFacts.low_dslP DPImgFacts.low_dslP) as [HX0 HG0].
    assert (Hfd0 : lowest_fd_none (m_fds (mo0 DPImg.psegs lim1 enS inp)) = false) by (vm_compute; reflexivity).
    destruct (rsim_ttrace nstep nstep nexit nexit PhiP PhiP
                (fun s1 mo1 s2 mo2 => RXP [] s1 mo1 s2 mo2 /\ GI [] s1 mo1 /\ lowest_fd_none (m_fds mo1) = false)
                (PROG DPImg.PREAD_STAGE (argv_Z (in_argv inp))) (PROG DPImg.PREAD_STAGE (argv_Z (in_argv inp)))
                (fun _ _ _ _ _ _ => False) (ps_init (reservedZ DPImg.psegs) (entry_atop enS)) (mo0 DPImg.psegs lim1 enS inp)
                (ps_init (reservedZ DPImg.psegs) (entry_atop enT)) (mo0 DPImg.psegs lim2 enT inp)
                (prog_withD_pair zstepD zkill_def zkill_inf zser_def zser_inf libinv AM AR LIBINV_OKH _ _ _ _
                   (argv_Z_short _ Hargv) (argok_argv_Z _ Hargv))
                (conj HX0 (conj HG0 Hfd0))
                G1 G2) as [EQ _].
    - intros tr' r mo' Hp. destruct r as [|[[] ?]]. apply (NL tr' Unr mo'). apply tpath_ebind. left. split; [exact Hp| reflexivity].
    - exact (EQ tr).
  Qed.
End EquivPP.
