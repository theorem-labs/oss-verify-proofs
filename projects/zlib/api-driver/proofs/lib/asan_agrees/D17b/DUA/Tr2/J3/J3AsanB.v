(* g-residue            (C2 / J3, DEV): J3 FOR THE ASan TOP, PER START, with J3-B's driver half DISCHARGED: J3AsanA's
   statement at the zlib model's serializers (ZArmsModel.ZSD / ZSI; ASpMachI3.ZSDA / ZSIA are the same bodies), its
   program pair from DUA/J3/EquivDA (main_modelD_pairA / exit_modelD_pairA). What is left are J3-B's arm facts (pc-inflate's
   ZArmsA, here ZHA / ZHKd / ZHKi at every RESV), J3-D (STARTX), MODEL-OK's ROOM_A (ROOM), and side 1's library facts
   (AM, LIBINV_CAP, LIBINV_OKH). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZTopDsl. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require CapsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require NodesA ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA PairA OwnA J3CapSites J3CapLaws J3NstepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mainStmt A_j2pBase A_j2pHeap AsanTopDefs ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.J3 Require Import PhiPA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require Import RunDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require Import J3TopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require Import J3AsanA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require Import EquivDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation PSEGS := DPImg.psegs.  #[local] Abbreviation PPC := DPImg.p_init_pc.  #[local] Abbreviation PPH := DPImg.p_phdrs.
#[local] Abbreviation PRS := DPImg.PREAD_STAGE.
#[local] Abbreviation ASEGS := AImg.asegs.   #[local] Abbreviation APC := AImg.a_init_pc.   #[local] Abbreviation APH := AImg.a_phdrs.
#[local] Abbreviation LIM := SanitizerBudgets.lim_source.
#[local] Abbreviation ZSD := ZArmsModel.ZSD.  #[local] Abbreviation ZSI := ZArmsModel.ZSI.

Section J3B. Context {rc : runConstT}.
  (** side 1's library and its facts *)
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
  Hypothesis LIBINV_CAP : forall d, dinv d -> libinv d -> Z.of_nat (length (d_blocks d)) <= CapsD.LIB_CAP.
  Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).

  (** J3-B's arm half (pc-inflate's ZArmsA), at every RESV: side 2's library is AsanTopDefs.progA's *)
  Hypothesis ZHA : forall RESV k, (k < 28)%N -> k <> 27%N ->
    forall E w, LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
      RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA (RXP_A (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)) E w
            (zstepD k) (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa k) eqA.
  Hypothesis ZHKd : forall RESV z ds, RSDA RESV (zkill_def z ds) (zkillD_def (amallocD RESV) afreeD z ds).
  Hypothesis ZHKi : forall RESV z st, RSDA RESV (zkill_inf z st) (zkillD_inf (amallocD RESV) afreeD z st).

  #[local] Notation RESVS en V := (A_j2pHeap.RESV_of (AsanTopDefs.L_start en V)).

  (** J3-D (       ), at every start *)
  Hypothesis STARTX : forall en inp w V m mo enS,
    A_j2pBase.j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
    valid_entry (mkImage PSEGS PPC PPH) enS inp -> valid_entry (mkImage ASEGS APC APH) en inp -> valid_input_either inp ->
    OWN_A (RESVS en V) PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A [] (AsanTopDefs.s0A (AsanTopDefs.L_start en V)) (AsanTopDefs.demat mo)
    /\ m_fds (mo0 PSEGS LIM enS inp) = m_fds (AsanTopDefs.demat mo) /\ m_fsys (mo0 PSEGS LIM enS inp) = m_fsys (AsanTopDefs.demat mo).
  (**          's MODEL-OK room, at every start *)
  Hypothesis ROOM : forall en inp w V m mo, MokA.ROOM_A en inp w V m mo.

  (** J3 FOR THE ASan TOP, PER START *)
  Theorem j3_asanB : forall en inp w V m mo enS,
    A_j2pBase.j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
    valid_entry (mkImage PSEGS PPC PPH) enS inp -> valid_entry (mkImage ASEGS APC APH) en inp ->
    valid_input_either inp -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    trace_equiv (tree_traces (tP zstepD zkill_def zkill_inf ZSD ZSI inp enS) (mo0 PSEGS LIM enS inp))
                (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (AsanTopDefs.t_start en inp V) (AsanTopDefs.demat mo))
    /\ leaves_unreachable_m NodesA.nstepA (AsanTopDefs.t_start en inp V) (AsanTopDefs.demat mo).
  Proof using ROOM STARTX ZHKi ZHKd ZHA LIBINV_OKH LIBINV_CAP AM libinv.
    intros en inp w V m mo enS J HAT HSEC HeS HeA Hi HLIM.
    pose proof Hi as (Hargv & _).
    destruct (ROOM en inp w V m mo J HAT HSEC Hargv Hi HLIM) as [NMAX G].   (*                 item 1 *)
    apply (j3_per_start zstepD zkill_def zkill_inf ZSD ZSI libinv AM en inp V mo enS HeS Hi
             (main_modelD_pairA (RESVS en V) zstepD zkill_def zkill_inf ZSD ZSI libinv AM LIBINV_CAP LIBINV_OKH
                (z_stepD_all (amallocD (RESVS en V)) afreeD psa_so set_so_psa)
                (zkillD_def (amallocD (RESVS en V)) afreeD) (zkillD_inf (amallocD (RESVS en V)) afreeD)
                (ZHA (RESVS en V)) (ZHKd (RESVS en V)) (ZHKi (RESVS en V))
                PRS A_mainStmt.A_READ_STAGE (argv_Z (in_argv inp)) (argv_Z_short _ Hargv) (argok_argv_Z _ Hargv))
             (exit_modelD_pairA (RESVS en V))
             (STARTX en inp w V m mo enS J HAT HSEC HeS HeA Hi)).
    eapply tglob_conseqS; [intros n0 mo1 rsp mo1' evs H; exact H| intros n0 mo1 H; exact (PhiA_PhiNR NMAX n0 mo1 H)| exact G].
  Qed.
End J3B.
