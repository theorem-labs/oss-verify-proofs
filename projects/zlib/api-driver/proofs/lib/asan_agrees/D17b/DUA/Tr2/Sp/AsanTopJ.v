(* The ASan top's start, main and whole-program lemmas at THE instance, the r2 edition of the earlier tree's j1_main /
   j1_impl / j1_start (the earlier AsanTopI's last three lemmas), over r2's AsanTopI.j1_spine (the frozen hand-off
   A_TopSpine.A_TopSpine_stmt) and r2's A_mnTopA.amain_okA. j1_start's glue is AsanTopJS.j1_start_of_impl, which also
   holds MS0 and the shared Section J1 header (word for word here).
   - j1_main: amain_okA's 18 premises: TR by j1_spine, EK / GSF by ASpMainI's EK_I / GSF_I, the two stderr calls by the
     DUA diag lemmas, the 13 client-range facts ACI_* by ASpMachTac.discJ, one sentence per goal (no raw image numbers);
   - j1_impl: A_j2pMain.j2p_amain_pre gives main's pre at the start-up layout LL, j1_main runs main, then exit by
     UnregA.exit_specU (stdio_exit_proofA); main's entry registers are bound from MS0 itself (no literal restated);
   - j1_start := AsanTopJS.j1_start_of_impl .. j1_impl. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF AcctCore ITreeAU2 ITreeAU2s NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface AProto AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require SpineStmtA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require SpinAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
(* AsanTopI's closure, one module per sentence (plain Require: binds no names; as r2's AsanTopI loads it in parts) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LibRepANoWin13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require SpineA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S01_T.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S02_R.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S03_L.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S04_FL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S05_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S06_VOP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S07_U0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S08_TD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S09_E.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S10_SRE.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S11_X.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_TopSpine.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdReset2A4 ZdSetHeaderA3 ZdPrimeA5 ZdGetDictA2 ZdReadPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdParamsA14 ZdParamsStmtA A_dbStmt A_dbA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdTuneA3 ZdSetDictA14 ZdResetA7 ZdRead17A ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdSetDictA15 ZdParamsA9 ZdDeflW4A ZdDeflW4TopGA ZdParamsAv0I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI4b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI4c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpSegI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AsanTopI.
(* A_mnTopA's closure and main's start-up, one module per sentence *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnDiagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnDiagFwP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnDiagFpC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnLoopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnRdAllA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnXitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnMainA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnRunA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMainI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ExitA UnregA A_stdioExitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pBase A_j2pHeap A_j2pFldC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA MokAstepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AsanTopJS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpMachTac.
Import ListNotations.
Open Scope Z_scope.

Section J1.
  (* the shared header, word for word as AsanTopJS's Section J1 *)
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : A_j2pBase.j2at en inp w V m mo.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (A_j2pBase.jL (bv_unsigned (en_sp en)) V A_j2pHeap.A_J2P_U).
  #[local] Abbreviation RESV := (A_j2pHeap.RESV_of LL).
  #[local] Abbreviation T0 := (AsanTopDefs.t_start en inp V).
  Variables (RNG0 : ExecF.footprint) (A0 : ITreeAU2.alw) (NMAX : nat).
  Hypothesis MAT_A0 : forall p, In p (m_vm_materialized mo) -> A0 p.
  Hypothesis LEAVES_A : leaves_unreachable_m NodesA.nstepA T0 (AsanTopDefs.demat mo).
  Hypothesis TSAFE_A : ITreeAU2s.tsafeA2 node NodesA.nstepA (NodesA.nsafeA NMAX) AProto.fstepS NMAX MokA.alw_stepA
    RNG0 A0 T0 (AsanTopDefs.demat mo).
  Hypothesis MINV_A : NodesA.minvA (AsanTopDefs.demat mo).
  (* j1_impl's start-up premises, as A_j2pMain's Section JMAIN takes them *)
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Hypothesis HSP : valid_sp (en_sp en).
  Hypothesis HVE : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.
  Hypothesis HVA : valid_argv (in_argv inp).
  Hypothesis HSEC : SECRET = entry_secret en.
  Hypothesis FP_J : A_j2pMain.j2p_fp RNG0 usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).
  #[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.
  #[local] Abbreviation EKA := ASpMachI3.EKA.

  (** main at the instance *)
  Lemma j1_main : A_mainStmt.amain_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof.
    eapply A_mnTopA.amain_okA.
    all: try (first [ exact A_mnDiagFpC.afprintf_diag_closedA | exact A_mnDiagFwP.afwrite_diag_okA
                    | exact (AsanTopI.j1_spine RESV) | exact ASpMainI.EK_I
                    | exact ASpMainI.GSF_I ]).
    13: solve [discJ].
    12: solve [discJ].
    11: solve [discJ].
    10: solve [discJ].
    9: solve [discJ].
    8: solve [discJ].
    7: solve [discJ].
    6: solve [discJ].
    5: solve [discJ].
    4: solve [discJ].
    3: solve [discJ].
    2: solve [discJ].
    1: solve [discJ].
  Qed.

  (** the whole program from main's entry, as one implMDA *)
  Lemma j1_impl : ImplA.implMDA RNG0 (AsanTopDefs.progA RESV (map (map bv_unsigned) (in_argv inp))) (AsanTopDefs.s0A LL)
    (fun (e : Empty_set) _ _ _ => match e with end) (AsanTopJS.MS0 en inp V m).
  Proof.
    assert (PRE : A_mainStmt.amain_preA RESV AI GSZ EKA LL RNG0 (AsanTopDefs.s0A LL) [] m usp usp (A_j2pFldC.j_lo en)
                    (in_argv inp)).
    { eapply A_j2pMain.j2p_amain_pre; try eassumption; try reflexivity. apply incl_refl. }
    unfold AsanTopDefs.progA. eapply ImplAKit.implMDA_bind.
    - unfold AsanTopJS.MS0.
      lazymatch goal with
      | |- ImplA.implMDA _ _ _ _ (MS (mkR _ _ _ _ ?t0 ?t1 ?t2 _ ?s1 _ _ _ ?a3 ?a4 ?a5 ?a6 ?a7 _ _
                                         ?s4 ?s5 ?s6 ?s7 ?s8 ?s9 ?s10 ?s11 ?t3 ?t4 ?t5 ?t6) ?FR _ ?fc _ _ _) =>
          pose proof (j1_main LL RNG0 (AsanTopDefs.s0A LL) [] m usp usp (A_j2pFldC.j_lo en) (in_argv inp)
                        t0 t1 t2 a3 a4 a5 a6 a7 s1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc PRE) as MAIN
      end.
      cbv zeta in MAIN. exact (MAIN ltac:(first [reflexivity | exact eq_refl | cbv; reflexivity])).
    - intros code s' RNG' ms' POST.
      destruct POST as (ra & sp & gp & t0 & t1 & t2 & s0 & s1 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6
                        & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & CODE & EK & ART & SOF
                        & RELRO & MI & STK & LO & SP47 & RLO & RIMG & RSH).
      eapply (UnregA.exit_specU A_stdioExitA.stdio_exit_proofA); try eassumption; try reflexivity.
      (* exit's floor: main's j_lo = usp - A_STKW is above ASan's high memory start (A_j2pFldC.j_amp_usp) *)
      pose proof (A_j2pFldC.j_amp_usp en inp w V m mo J) as (_ & HLO).
      first [ exact HLO
            | unfold A_j2pFldC.j_lo, LayoutA.HIGHMEM_LO in *; lia
            | unfold A_j2pFldC.j_lo, LayoutA.HIGHMEM_LO, MainEntry.A_STKW in *; lia ].
  Qed.

  (** THE START: the machine at main's entry realizes the model program's traces (by AsanTopJS) *)
  Theorem j1_start :
    SpinAlgU2.srealizes AImg.asegs (mkCfg (AsanTopJS.MS0 en inp V m) mo)
      (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA T0 (AsanTopDefs.demat mo)).
  Proof.
    exact (AsanTopJS.j1_start_of_impl en inp w V m mo J RNG0 A0 NMAX MAT_A0 LEAVES_A TSAFE_A MINV_A j1_impl).
  Qed.
End J1.
