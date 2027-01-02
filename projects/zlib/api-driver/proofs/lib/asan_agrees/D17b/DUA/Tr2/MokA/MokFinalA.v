(*           (side-2 MODEL-OK, piece (C): the top's composition; r0           , NEW, DEV). MOK_A and ROOM_A for one
   start, from the driver walk (g-residue's MokDrvA.DRV_T), the start's INV (          's MokInvStartA halves) and
   MOK_A_of_tsafe (          's MokStartA), each a named Section hypothesis here at the instance's OWNA (MokRulesA.OWNA_A).
   The final splice discharges them with those lemmas, after DRV_T's own hypotheses (the rules: MokRulesA / MokIoA;
   replay: MokLogicA.replay_rule with MokCapsA's LZA/LZD/LZF; flaws:        's flaws_CAPS; the 28 arms; REQ_DRV / HK:
   piece (B)) are discharged in its section.
   - mok_top: MOK_A, from DRV_T at (RNG0, A0) and MokTopA.tsafeA2_of_walk.
   - room_top: ROOM_A, from DRV_T at the EMPTY footprint / allowed set (no HFIT) and MokTopA.tglob_of_walk. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require RSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA TsafeQA TsafeQG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AsanTopDefs A_j2pBase A_j2pHeap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokTopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokRulesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicFdsA.   (*                 item 2 *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section MokFinalA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Variable NMAX : nat.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z) (LIM : Z).
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (AsanTopDefs.L_start en V).
  Local Notation RESV := (A_j2pHeap.RESV_of LL).
  Local Notation argv := (map (map bv_unsigned) (in_argv inp)).
  Local Notation s0 := (AsanTopDefs.s0A LL).
  Local Notation mo0 := (AsanTopDefs.demat mo).
  Local Notation OWNA := (MokRulesA.OWNA_A LIM).
  Local Notation INV := (MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).

  (** ROOM_A's premises (MOK_A's are these plus HFIT) *)
  Definition PREM : Prop :=
    A_j2pBase.j2at en inp w V m mo /\ ATOP = usp - stack_max_size /\ SECRET = entry_secret en /\ valid_argv (in_argv inp)
    /\ target_alloc_limit <= vm_limit (m_vmmaps mo).
  (*                       (K2, as MokA.MOK_A at         ): the name is kept; it now states A_j2pStack's launch facts
     (valid_sp, valid_envp, entry_launch_ok_va), in place of 11-15's stack-fit bound under 2^47 *)
  Definition HFIT : Prop := valid_sp (en_sp en) /\ valid_envp (in_envp inp) /\
    entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.

  (** g-residue's DRV_T at the instance (MokDrvA, its own hypotheses discharged in its section). r1: under PREM, since
      the instance's malloc rule takes        's start bounds HB, and N0 / Y0's bounds read the start (start_n0y0: J) *)
  Hypothesis DRV : PREM -> forall (Q : Empty_set -> MokLogicA.tassn),
    MokLogicA.mspecT NMAX (fun s mo RNG A k => (s = s0 /\ INV [] s mo RNG A k /\ k = 0) /\ MokLogicFdsA.OPENG (nth 1 argv []) mo) (AsanTopDefs.progA RESV argv) Q.
  (**                        (              item 2): NEW hypothesis, the open of argv[1] at the start
      (MokLogicFdsA.OPENG: the model's run invariant MX, minvA, argv[1]'s argok, a free descriptor), which DRV's pre
      now takes; the splice gives it from J's amodel (am_fds / am_fs / am_cwd) and the input's launch facts *)
  Hypothesis OPEN0 : PREM -> MokLogicFdsA.OPENG (nth 1 argv []) mo0.

  (**           's halves of INV [] at the start (MokInvStartA): the core (no footprint, no HFIT) ... *)
  Hypothesis INV_CORE : PREM ->
    OWNA [] s0 mo0 /\ MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s0) mo0
    /\ HighWaterA.ahw (psa_m s0) /\ HighWaterA.hw_ok H (psa_m s0)
    /\ MokInvA.secs (psa_m s0) [] = [] /\ 0 <= MokInvA.carved_total (psa_m s0) /\ 0 <= a_nres (psa_m s0)
    /\ 0 <= NA0 /\ 0 <= K_SEC /\ nonlazy_bytes mo0 + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo0).
  (** ... and the footprint half at J1's start (RNG0, A0), with HFIT *)
  Variables (RNG0 : footprint) (A0 : alw).
  Hypothesis INV_FP : PREM -> HFIT ->
    MokInvA.mok_finvy NA0 0 (psa_m s0) [] mo0 RNG0 A0 /\ acct_ok NMAX RNG0 A0 mo0.
  (**           's MokStartA.MOK_A_of_tsafe, at (RNG0, A0) *)
  Hypothesis MOK_OF : (PREM -> HFIT -> MokA.tsafeA2 NMAX RNG0 A0 (AsanTopDefs.t_start en inp V) mo0) ->
    MokA.MOK_A en inp w V m mo.

  Lemma walk_at : PREM -> forall RNG A, INV [] s0 mo0 RNG A 0 ->
    tsafeQ node nstepA (MokA.PhiA NMAX) MokA.fstepS2 MokA.alw_stepA (acct_ok NMAX) RNG A
      (AsanTopDefs.t_start en inp V) mo0
      (eQ (fun p RNG' A' mo' => exists k', 0 <= k' /\ (fun _ _ _ _ _ _ => True) (fst p) (snd p) mo' RNG' A' k')).
  Proof. intros HP RNG A HI. exact (DRV HP (fun _ _ _ _ _ _ => True) s0 mo0 RNG A 0 (conj (conj eq_refl (conj HI eq_refl)) (OPEN0 HP))). Qed.

  Theorem mok_top : MokA.MOK_A en inp w V m mo.
  Proof.
    apply MOK_OF. intros HP HF.
    destruct (INV_CORE HP) as (HO & HK & Hhw & Hhk & _).
    destruct (INV_FP HP HF) as (Hfv & Ha).
    eapply MokTopA.tsafeA2_of_walk. apply (walk_at HP).
    split; [exact HO|]. split; [exact HK|]. split; [exact Hfv|]. split; [exact Ha|]. split; [exact Hhw|].
    split; [exact Hhk|]. destruct (INV_CORE HP) as (_ & _ & _ & _ & _ & _ & _ & _ & HKs & _). lia.
  Qed.

  Theorem room_top : MokA.ROOM_A en inp w V m mo.
  Proof using INV_CORE OPEN0 DRV LIM H K_SEC Y0 N0 NA0 NL0 B8 L6 B6 NMAX.
    intros J HAT HSEC Hargv _ HLIM. exists NMAX.   (*                 item 1: ROOM_A's valid_input_either *)
    assert (HP : PREM) by exact (conj J (conj HAT (conj HSEC (conj Hargv HLIM)))).
    destruct (INV_CORE HP) as (HO & HK & Hhw & Hhk & Hs & Hc & Hn & HNA & HKs & Hroom).
    eapply MokTopA.tglob_of_walk. apply (walk_at HP).
    split; [exact HO|]. split; [exact HK|].
    split; [exact (MokTopA.fp_empty_finvy NA0 _ mo0 HNA Hs Hc Hn)|].
    split; [exact (MokTopA.fp_empty_acct NMAX mo0 Hroom)|]. split; [exact Hhw|]. split; [exact Hhk| clear - HKs Hroom HNA Hs Hc Hn; lia].
  Qed.
End MokFinalA.
