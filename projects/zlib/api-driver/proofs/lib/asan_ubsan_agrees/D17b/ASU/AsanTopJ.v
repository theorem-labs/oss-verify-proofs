(* The AU ASan top's start, main and whole-program lemmas at THE instance: the AU twin of the A side's j1_main / j1_impl
   / j1_start, over the AU top spine (AsanTopI.j1_spine) and the AU main lemma A_mnTopA.amain_okA. j1_start's glue is
   AsanTopJS.j1_start_of_impl, which also holds MS0 and the shared Section J1 header (the same here).
   The Section also takes the AU top spine's open premises, typed exactly as that text types them (the K-th premise of
   the arm lemma or wiring export each one feeds), and j1_main hands them to j1_spine.
   Every reference to a D17b module is written with its D17b.DUAU / D17b.ASU prefix: this file's closure also loads
   the A side's twins of several of these modules, and a bare short name could bind to one of them.
   - j1_main: amain_okA's premises: TR by j1_spine, EK / GSF by the main instance facts, the two stderr calls by the
     diag lemmas, the client-range facts by discJ, one sentence per goal (no raw image numbers);
   - j1_impl: A_j2pMain.j2p_amain_pre gives main's pre at the start-up layout LL, j1_main runs main, then exit by
     UnregA.exit_specU; main's entry registers are bound from MS0 itself;
   - j1_start := AsanTopJS.j1_start_of_impl .. j1_impl. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF AcctCore ITreeAU2 ITreeAU2s NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface AProto AImg ABase ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require SpineStmtA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require SpinAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
(* the AU top spine's closure, one module per sentence (as the AU top spine loads it) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMach.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require SpineA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpSegI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A04_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsA14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA15.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitTopA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsAv0I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require MutI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A05_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A06_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A07_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A08_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A01_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A02_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A03_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_TopSpine.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AsanTopI.
(* the main lemma's closure and main's start-up, one module per sentence *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnDiagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnDiagFwP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnDiagFpC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnLoopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnRdAllA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnXitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnMainA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnRunA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMainI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA UnregA A_stdioExitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pBase A_j2pHeap A_j2pFldC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopJS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpMachTac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac prem1 T := lazymatch T with ?P -> _ => exact P end.
Local Ltac prem2 T := lazymatch T with _ -> ?P -> _ => exact P end.
Module I4a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4a.
Module I4c := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4c.
Module I5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI5.

(* a client cell of the instance's client ranges: the two bounds are computed ONCE, the covering row is picked by a
   computed check of the numbers, and only that row is proved (no backtracking over the rows) *)
Local Ltac aciJ :=
  lazymatch goal with
  | |- exists iv, In iv _ /\ fst iv <= ?lo /\ ?hi <= snd iv =>
      let lov := eval vm_compute in lo in
      let hiv := eval vm_compute in hi in
      rewrite D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq; unfold D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges;
      lazymatch goal with
      | |- exists iv, In iv ?l /\ _ =>
          let rec go l :=
            lazymatch l with
            | ?x :: ?r =>
                let c := eval vm_compute in (andb (Z.leb (fst x) lov) (Z.leb hiv (snd x))) in
                lazymatch c with
                | true => exists x; split; [cbn [List.In]; repeat (first [left; reflexivity | right])
                                           | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity]
                | _ => go r
                end
            end in
          go l
      end
  end.

Section J1.
  (* the shared header, word for word as AsanTopJS's Section J1 *)
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : D17b.ASU.A_j2pBase.j2at en inp w V m mo.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (D17b.ASU.A_j2pBase.jL (bv_unsigned (en_sp en)) V D17b.ASU.A_j2pHeap.A_J2P_U).
  #[local] Abbreviation RESV := (D17b.ASU.A_j2pHeap.RESV_of LL).
  #[local] Abbreviation T0 := (D17b.ASU.AsanTopDefs.t_start en inp V).
  Variables (RNG0 : ExecF.footprint) (A0 : ITreeAU2.alw) (NMAX : nat).
  Hypothesis MAT_A0 : forall p, In p (m_vm_materialized mo) -> A0 p.
  Hypothesis LEAVES_A : leaves_unreachable_m NodesA.nstepA T0 (D17b.ASU.AsanTopDefs.demat mo).
  Hypothesis TSAFE_A : ITreeAU2s.tsafeA2 node NodesA.nstepA (NodesA.nsafeA NMAX) D17b.DUAU.Tr2.AsanW.AProto.fstepS NMAX D17b.ASU.MokA.MokA.alw_stepA
    RNG0 A0 T0 (D17b.ASU.AsanTopDefs.demat mo).
  Hypothesis MINV_A : NodesA.minvA (D17b.ASU.AsanTopDefs.demat mo).
  (* j1_impl's start-up premises, as A_j2pMain's Section JMAIN takes them *)
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Hypothesis HSP : valid_sp (en_sp en).
  Hypothesis HVE : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.
  Hypothesis HVA : valid_argv (in_argv inp).
  Hypothesis HSEC : SECRET = entry_secret en.
  Hypothesis FP_J : D17b.ASU.A_j2pMain.j2p_fp RNG0 usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp).
  (* the AU top spine's open premises, typed as the top spine types them *)
  Hypothesis PS_zc_libDA : ltac:(let T := type of (@I4a.arm1_I rc RESV) in prem1 T).
  Hypothesis DRUN : ltac:(let T := type of (@I5.HKG_I rc RESV) in prem1 T).
  Hypothesis SMFK1 : ltac:(let T := type of (@I5.HKG_I rc RESV) in prem2 T).
  Hypothesis PS_inflate_stmtA : ltac:(let T := type of (@I4c.arm20_I rc RESV) in prem1 T).
  Hypothesis ISYNC : ltac:(let T := type of (@I5.ST_A22_I rc RESV) in prem1 T).
  Hypothesis MCPYM : ltac:(let T := type of (@I5.PS_zib_I rc RESV) in prem1 T).
  Hypothesis SMFK2 : ltac:(let T := type of (@I5.PS_zib_I rc RESV) in prem2 T).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.AI_I rc).
  #[local] Abbreviation GSZ := D17b.DUAU.Tr2.Sp.GlobShzTopA.glob_shzTopA.
  #[local] Abbreviation EKA := D17b.DUAU.Tr2.Sp.ASpMachI3.EKA.

  (** main at the instance *)
  Lemma j1_main :
    D17b.DUAU.Tr2.Sp.A_mainStmt.amain_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof.
    eapply D17b.DUAU.Tr2.Sp.A_mnTopA.amain_okA.
    all: try (first [ exact D17b.DUAU.Tr2.Sp.A_mnDiagFpC.afprintf_diag_closedA
                    | exact D17b.DUAU.Tr2.Sp.A_mnDiagFwP.afwrite_diag_okA
                    | exact (@D17b.DUAU.Tr2.Sp.AsanTopI.j1_spine rc RESV PS_zc_libDA DRUN SMFK1 PS_inflate_stmtA ISYNC MCPYM
                               SMFK2)
                    | exact D17b.DUAU.Tr2.Sp.ASpMainI.EK_I | exact D17b.DUAU.Tr2.Sp.ASpMainI.GSF_I ]).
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
    2: solve [first [aciJ | discJ]].
    1: solve [discJ].
  Qed.

  (** the whole program from main's entry, as one implMDA *)
  Lemma j1_impl :
    D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG0
      (D17b.ASU.AsanTopDefs.progA RESV (map (map bv_unsigned) (in_argv inp))) (D17b.ASU.AsanTopDefs.s0A LL)
      (fun (e : Empty_set) _ _ _ => match e with end) (D17b.ASU.AsanTopJS.MS0 en inp V m).
  Proof.
    assert (PRE : D17b.DUAU.Tr2.Sp.A_mainStmt.amain_preA RESV AI GSZ EKA LL RNG0 (D17b.ASU.AsanTopDefs.s0A LL) [] m usp
                    usp (D17b.ASU.A_j2pFldC.j_lo en) (in_argv inp)).
    { eapply D17b.ASU.A_j2pMain.j2p_amain_pre; try eassumption; try reflexivity. apply incl_refl. }
    unfold D17b.ASU.AsanTopDefs.progA. eapply D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
    - unfold D17b.ASU.AsanTopJS.MS0.
      lazymatch goal with
      | |- D17b.DUAU.Tr2.D6A.ImplA.implMDA _ _ _ _ (MS (mkR _ _ _ _ ?t0 ?t1 ?t2 _ ?s1 _ _ _ ?a3 ?a4 ?a5 ?a6 ?a7 _ _
                                         ?s4 ?s5 ?s6 ?s7 ?s8 ?s9 ?s10 ?s11 ?t3 ?t4 ?t5 ?t6) ?FR _ ?fc _ _ _) =>
          pose proof (j1_main LL RNG0 (D17b.ASU.AsanTopDefs.s0A LL) [] m usp usp (D17b.ASU.A_j2pFldC.j_lo en)
                        (in_argv inp) t0 t1 t2 a3 a4 a5 a6 a7 s1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc PRE) as MAIN
      end.
      cbv zeta in MAIN. exact (MAIN ltac:(first [reflexivity | exact eq_refl | cbv; reflexivity])).
    - intros code s' RNG' ms' POST.
      destruct POST as (ra & sp & gp & t0 & t1 & t2 & s0 & s1 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6
                        & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & CODE & EK & ART & SOF
                        & RELRO & MI & STK & LO & SP47 & RLO & RIMG & RSH).
      eapply (D17b.DUAU.Tr2.Sp.UnregA.exit_specU D17b.DUAU.Tr2.Sp.A_stdioExitA.stdio_exit_proofA);
        try eassumption; try reflexivity.
      (* exit's floor: main's j_lo = usp - A_STKW is above ASan's high memory start (A_j2pFldC.j_amp_usp) *)
      pose proof (D17b.ASU.A_j2pFldC.j_amp_usp en inp w V m mo J) as (_ & HLO).
      first [ exact HLO
            | unfold D17b.ASU.A_j2pFldC.j_lo, D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia
            | unfold D17b.ASU.A_j2pFldC.j_lo, D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, D17b.ASU.MainEntry.A_STKW in *; lia ].
  Qed.

  (** THE START: the machine at main's entry realizes the model program's traces (by AsanTopJS) *)
  Theorem j1_start :
    SpinAlgU2.srealizes D17b.DUAU.Tr2.AsanW.AImg.asegs (mkCfg (D17b.ASU.AsanTopJS.MS0 en inp V m) mo)
      (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA T0 (D17b.ASU.AsanTopDefs.demat mo)).
  Proof.
    exact (D17b.ASU.AsanTopJS.j1_start_of_impl en inp w V m mo J RNG0 A0 NMAX MAT_A0 LEAVES_A TSAFE_A MINV_A j1_impl).
  Qed.
End J1.
