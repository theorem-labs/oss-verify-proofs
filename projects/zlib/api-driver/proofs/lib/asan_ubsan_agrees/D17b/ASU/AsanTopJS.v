(* The start of j1 at the AU image: the machine at main's entry realizes the model program's traces, given the whole
   program from main's entry as one implMDA (premise IMPL). MS0 is the register state that MainEntry.amain_at fixes at
   main's entry. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF AcctCore ITreeAU2 ITreeAU2s NodesA.
(* heavy imports first, one module per sentence (plain Require: no name is bound), then MokA / MokAstepA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require StepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require MmXfer.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require MadvStepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokAstepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require SpinAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pBase A_j2pHeap AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
Import ListNotations.
Open Scope Z_scope.

Section J1.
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

  (** main's entry registers, as MainEntry.amain_at fixes them (its start-up variables V (MainEntry.rvar i)) *)
  Local Notation argc := (Z.of_nat (length (in_argv inp))).
  Definition MS0 : machine_state :=
    MS (mkR (Z_to_bv 64 D17b.DUAU.Tr2.Sp.A_mnPcA.ARA) (Z_to_bv 64 (usp - 48)) (Z_to_bv 64 D17b.DUAU.Tr2.Sp.A_mnPcA.AGP) (Z_to_bv 64 D17b.DUAU.Tr2.AsanW.ABase.ATP)
            (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 5))) (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 6))) (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 7)))
            (Z_to_bv 64 (usp + 8)) (Z_to_bv 64 argc) (Z_to_bv 64 argc) (Z_to_bv 64 (usp + 8))
            (Z_to_bv 64 (usp + 8 * argc + 16)) (Z_to_bv 64 0x6000000000000000)
            (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 14))) (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 15)))
            (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 16))) (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 17)))
            (Z_to_bv 64 D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN) (Z_to_bv 64 (usp + 8 * argc + 16))
            (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
            (Z_to_bv 64 0)
            (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 28))) (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 29)))
            (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 30))) (Z_to_bv 64 (V (D17b.ASU.MainEntry.rvar 31))))
       bvmap_empty (Z_to_bv 64 D17b.DUAU.Tr2.Sp.A_mnPcA.AMAIN) (Z_to_bv 32 0) None m (seg_rom D17b.DUAU.Tr2.AsanW.AImg.asegs).

  (** THE START, given the whole program from main's entry as one implMDA (IMPL) *)
  Theorem j1_start_of_impl
    (IMPL : D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG0 (D17b.ASU.AsanTopDefs.progA RESV (map (map bv_unsigned) (in_argv inp))) (D17b.ASU.AsanTopDefs.s0A LL)
              (fun (e : Empty_set) _ _ _ => match e with end) MS0) :
    SpinAlgU2.srealizes D17b.DUAU.Tr2.AsanW.AImg.asegs (mkCfg MS0 mo) (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA T0 (D17b.ASU.AsanTopDefs.demat mo)).
  Proof using J LEAVES_A MAT_A0 MINV_A TSAFE_A.
    pose proof (D17b.ASU.MainEntry.am_halted _ _ _ _ (D17b.ASU.A_j2pBase.j_mod _ _ _ _ _ _ J)) as HH.
    pose proof (D17b.ASU.MainEntry.am_mat_nodup _ _ _ _ (D17b.ASU.A_j2pBase.j_mod _ _ _ _ _ _ J)) as HND.
    assert (SB : AcctCore.same_but_mat (D17b.ASU.AsanTopDefs.demat mo) mo).
    { unfold AcctCore.same_but_mat, D17b.ASU.AsanTopDefs.demat. destruct mo as [fd [mp lzz mt] io fs pr lm tm]; reflexivity. }
    eapply (@ITreeAU2s.implF_srealizes2 node D17b.DUAU.Tr2.AsanW.AImg.asegs (NodesA.at_nodeA D17b.DUAU.Tr2.AsanW.AImg.asegs) NodesA.nstepA NodesA.nexitA
              NodesA.minvA (NodesA.nsafeA NMAX) D17b.DUAU.Tr2.AsanW.AProto.fstepS NMAX D17b.ASU.MokA.MokA.alw_stepA (NodesA.nodesA_sound D17b.DUAU.Tr2.AsanW.AImg.asegs NMAX)
              (D17b.ASU.MokA.MokAstepA.astepA_ok D17b.DUAU.Tr2.AsanW.AImg.asegs)).
    unfold ITreeAU2s.tree_atA2.
    split; [exact IMPL|].
    split; [exact LEAVES_A|].
    split; [rewrite <- (AcctCore.same_but_mat_halted _ _ SB); exact HH|].
    split; [exact MINV_A|].
    split; [exact TSAFE_A|].
    unfold ITreeAU2.mrel. split; [exact SB|].
    split; [unfold D17b.ASU.AsanTopDefs.demat; destruct mo as [fd [mp lzz mt] io fs pr lm tm]; reflexivity|].
    split; [exact HND| exact MAT_A0].
  Qed.
End J1.
