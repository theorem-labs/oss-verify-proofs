(* g-residue            (C2 / J3, DEV): J3 FOR THE ASan TOP, PER START, in             's form (       item 2, with
   ITreeAU2.ptraces' implicit node, and          's MODEL-OK limit premise of MokA r3 / r5): J3TopA.j3_per_start at
   every start, its side-2 global facts from MokA.ROOM_A (projected: PhiA NMAX -> PhiNR PhiPA), its program pair and
   start from the start-indexed J3-B (MAINX / EXITX) and J3-D (STARTX) facts. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio Driver PState Prog StepB ModelInv RSim
  RSimProg PTotal AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZTopDsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require NodesA ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA PairA OwnA J3CapSites J3NstepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mainStmt A_j2pBase A_j2pHeap AsanTopDefs ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.J3 Require Import PhiPA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require Import RunDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require Import J3TopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** MODEL-OK's side-2 guard gives J3's: minvA's first conjunct, nsafeA's first, NF and noNR verbatim *)
Lemma PhiA_PhiNR : forall NMAX n mo, MokA.PhiA NMAX n mo -> PhiNR PhiPA n mo.
Proof.
  intros NMAX n mo (Hm & Hh & Hs & Hnf & Hnr & _). split; [| exact Hnr].
  split; [exact (NodesA.minvA_minv _ Hm)|]. split; [exact Hh|]. split; [| exact Hnf].
  destruct n; exact (proj1 Hs).
Qed.

#[local] Abbreviation PSEGS := DPImg.psegs.  #[local] Abbreviation PPC := DPImg.p_init_pc.  #[local] Abbreviation PPH := DPImg.p_phdrs.
#[local] Abbreviation PRS := DPImg.PREAD_STAGE.
#[local] Abbreviation ASEGS := AImg.asegs.   #[local] Abbreviation APC := AImg.a_init_pc.   #[local] Abbreviation APH := AImg.a_phdrs.
#[local] Abbreviation LIM := SanitizerBudgets.lim_source.

Section J3A. Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.

  #[local] Notation RESV en V := (A_j2pHeap.RESV_of (AsanTopDefs.L_start en V)).
  #[local] Notation RXA en V := (RXP_A (OWN_A (RESV en V) PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  #[local] Notation RUNP := (runDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Notation RUNA en V := (DslZlibDA.runD_zlibA (RESV en V) (z_stepD_all (amallocD (RESV en V)) afreeD psa_so set_so_psa)
                                   (zkillD_def (amallocD (RESV en V)) afreeD) (zkillD_inf (amallocD (RESV en V)) afreeD)
                                   ZArmsModel.ZSD ZArmsModel.ZSI).

  (** J3-B (pc-inflate's EquivDA), at every start *)
  Hypothesis MAINX : forall en inp V,
    rsimeq nstep nstep PhiP PhiPA (fun s1 mo1 s2 mo2 => RXA en V [] s1 mo1 s2 mo2 /\ GI [] s1 mo1 /\ lowest_fd_none (m_fds mo1) = false)
      (main_modelD Prog.io raw_malloc raw_free PRS RUNP (argv_Z (in_argv inp)))
      (main_modelD (Driver.io_S psa_so set_so_psa) (amallocD (RESV en V)) afreeD A_mainStmt.A_READ_STAGE (RUNA en V)
         (argv_Z (in_argv inp)))
      (fun _ s1 mo1 s2 mo2 => exists X, RXA en V X s1 mo1 s2 mo2).
  Hypothesis EXITX : forall en V code (Q : Empty_set -> Empty_set -> rel PState PStateA),
    rsim nstep nstep nexit nexit PhiP PhiPA (fun s1 mo1 s2 mo2 => exists X, RXA en V X s1 mo1 s2 mo2)
      (exit_model Prog.io code) (Driver.exit_model (Driver.io_S psa_so set_so_psa) code) Q.
  (** J3-D (       ), at every start *)
  Hypothesis STARTX : forall en inp w V m mo enS,
    A_j2pBase.j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
    valid_entry (mkImage PSEGS PPC PPH) enS inp -> valid_entry (mkImage ASEGS APC APH) en inp -> valid_input_either inp ->
    OWN_A (RESV en V) PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A [] (AsanTopDefs.s0A (AsanTopDefs.L_start en V)) (AsanTopDefs.demat mo)
    /\ m_fds (mo0 PSEGS LIM enS inp) = m_fds (AsanTopDefs.demat mo) /\ m_fsys (mo0 PSEGS LIM enS inp) = m_fsys (AsanTopDefs.demat mo).
  (**          's MODEL-OK room, at every start *)
  Hypothesis ROOM : forall en inp w V m mo, MokA.ROOM_A en inp w V m mo.

  (** J3 FOR THE ASan TOP, PER START *)
  Theorem j3_asan : forall en inp w V m mo enS,
    A_j2pBase.j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
    valid_entry (mkImage PSEGS PPC PPH) enS inp -> valid_entry (mkImage ASEGS APC APH) en inp ->
    valid_input_either inp -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    trace_equiv (tree_traces (tP zstepD zkill_def zkill_inf zser_def zser_inf inp enS) (mo0 PSEGS LIM enS inp))
                (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (AsanTopDefs.t_start en inp V) (AsanTopDefs.demat mo))
    /\ leaves_unreachable_m NodesA.nstepA (AsanTopDefs.t_start en inp V) (AsanTopDefs.demat mo).
  Proof using ROOM STARTX EXITX MAINX AM libinv.
    intros en inp w V m mo enS J HAT HSEC HeS HeA Hi HLIM.
    pose proof Hi as (Hargv & _).
    destruct (ROOM en inp w V m mo J HAT HSEC Hargv Hi HLIM) as [NMAX G].   (*                 item 1 *)
    apply (j3_per_start zstepD zkill_def zkill_inf zser_def zser_inf libinv AM en inp V mo enS HeS Hi
             (MAINX en inp V) (EXITX en V) (STARTX en inp w V m mo enS J HAT HSEC HeS HeA Hi)).
    eapply tglob_conseqS; [intros n0 mo1 rsp mo1' evs H; exact H| intros n0 mo1 H; exact (PhiA_PhiNR NMAX n0 mo1 H)| exact G].
  Qed.
End J3A.
