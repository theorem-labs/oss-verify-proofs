(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem PropExec RunConst Cells Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg LayoutA ArmStmtSAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry MainExport.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pBase A_j2pFldC A_j2pHeap A_j2pMain SysfailMainStmtAU
  MainCliA DriverRuntimeKitA ExitAS UnregAS A_stdioExitAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require AsanTopDefsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Open Scope Z_scope.

Section Machine.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (V : nat -> Z) (m : word -> option byte).
  #[local] Abbreviation usp := (bv_unsigned (en_sp en)).
  #[local] Abbreviation argc := (Z.of_nat (length (in_argv inp))).
  #[local] Abbreviation L := (AsanTopDefsSA.L_startSA en V).
  #[local] Abbreviation RESV := (A_j2pHeap.RESV_of L).
  #[local] Abbreviation wz := (Z_to_bv 64).
  #[local] Abbreviation reg i := (wz (V (MainEntry.rvar i))).

  Definition entry_machine :=
    MS (mkR (wz MainEntry.ARA) (wz (usp - 48)) (wz MainEntry.AGP) (wz MainEntry.ATP)
         (reg 5) (reg 6) (reg 7) (wz (usp + 8)) (wz argc) (wz argc) (wz (usp + 8))
         (wz (usp + 8*argc + 16)) (wz (MainEntry.rlit 13)) (reg 14) (reg 15) (reg 16) (reg 17)
         (wz MainEntry.AMAIN) (wz (usp + 8*argc+16))
         (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)
         (reg 28) (reg 29) (reg 30) (reg 31))
       bvmap_empty (wz MainEntry.AMAIN) (Z_to_bv 32 0) None m (seg_rom DAUSImg.psegsAUS).

  Theorem main_machine (w : bool) mo RNG
    (J : A_j2pBase.j2at en inp w V m mo)
    (HAT : ATOP = usp - 8388608) (SP : valid_sp (en_sp en))
    (VA : valid_argv (in_argv inp)) (VE : valid_envp (in_envp inp))
    (launch : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp)
    (secret : SECRET = entry_secret en)
    (FP : A_j2pMain.j2p_fp RNG usp L (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp))
    (run : MainCliA.driver_with_slot RESV (AsanTopDefsSA.RUN_SA RESV)) :
    ImplA.implMDA RNG (AsanTopDefsSA.progSA RESV (map (map bv_unsigned) (in_argv inp))) (AsanTopDefsSA.s0SA L)
      (fun (e : Empty_set) _ _ _ => match e with end) entry_machine.
  Proof.
    pose proof (A_j2pMain.j2p_amain_pre en inp w V m mo J HAT SP VA VE launch secret RESV RNG
      (AsanTopDefsSA.s0SA L) (incl_refl _) FP eq_refl eq_refl) as PRE.
    pose proof (MainCliA.main_cli_for true RESV (AsanTopDefsSA.RUN_SA RESV) run
      L RNG (AsanTopDefsSA.s0SA L) [] m usp usp (A_j2pFldC.j_lo en) (in_argv inp)
      (reg 5) (reg 6) (reg 7) (wz (MainEntry.rlit 13)) (reg 14) (reg 15) (reg 16) (reg 17) (wz argc)
      (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)
      (reg 28) (reg 29) (reg 30) (reg 31) bvmap_empty (Z_to_bv 32 0) (conj PRE (DriverSlotsA.startup L)) ltac:(reflexivity)) as MAIN.
    unfold AsanTopDefsSA.progSA. eapply ImplAKit.implMDA_bind.
    - exact MAIN.
    - intros code s' RNG' ms' POST.
      destruct POST as (ra & sp & gp & t0 & t1 & t2 & s0 & s1 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6
         & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & CODE & KIT & ART & SOF
         & RELRO & MI & STK & LO & SP47 & RLO & RIMG & RSH).
      destruct (DriverRuntimeKitA.original _ KIT) as [EK pin].
      eapply (ExitAS.exit_specSAU UnregAS.UPRE_SAU UnregAS.UADDR_SAU UnregAS.UADDR_SAU_ok
        UnregAS.UPRE_SAU_frame UnregAS.unreg_specSAU A_stdioExitAS.stdio_exit_proofSAU);
        try eassumption; try reflexivity.
      unfold A_j2pFldC.j_lo, LayoutA.HIGHMEM_LO.
      pose proof (@ATOP_lo rc). unfold MainEntry.A_STKW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.STKW.
      lia.
  Qed.
End Machine.
