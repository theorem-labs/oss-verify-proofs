(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require FrameFreeOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ArmStmtA RTlsA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require RelroLawsA.    
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section AsanLaws.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).

   
  Definition stack_free_lawA_r2 : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameFreeOccA.stack_free_occ6a
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI) 5.

   
  Definition fake_flag_lawA_r2 : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.

  

  Definition gs_frame_lawA_r2 : Prop :=
    forall m m', glob_shzA m ->
      (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
         m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
         /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
      glob_shzA m'.

   
  Definition aci_file_lawA_r2 : Prop := exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Definition aci_buf_lawA_r2 : Prop := exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Definition aci_rseg_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ addr! (AddrA.seg1_lo + 0x1000) <= snd iv.
  Definition aci_bufh_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ addr! (AddrA.d_stdin__buf + 0x20) <= snd iv.
   
  Definition aci_dslc_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= ArmStmtA.A_DSLC_LO /\ ArmStmtA.A_DSLC_HI <= snd iv.
  Definition aci_errno_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= RTlsA.RERRNO_A /\ RTlsA.RERRNO_A + 4 <= snd iv.
   
  Definition aci_gotstd_lawA_r2 : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Definition aci_stdc_lawA_r2 : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Definition aci_auxv_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Definition aci_ssp_lawA_r2 : Prop :=
    exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.

  Record asan_lawsA_r2 : Prop := mkAsanLawsA_r2 {
    al_stack_free : stack_free_lawA_r2;
    al_fake_flag : fake_flag_lawA_r2;
    al_gs_frame : gs_frame_lawA_r2;
    al_aci_file : aci_file_lawA_r2;
    al_aci_buf : aci_buf_lawA_r2;
    al_aci_rseg : aci_rseg_lawA_r2;
    al_aci_bufh : aci_bufh_lawA_r2;
    al_aci_dslc : aci_dslc_lawA_r2;
    al_aci_errno : aci_errno_lawA_r2;
    al_aci_gotstd : aci_gotstd_lawA_r2;
    al_aci_stdc : aci_stdc_lawA_r2;
    al_aci_auxv : aci_auxv_lawA_r2;
    al_aci_ssp : aci_ssp_lawA_r2 }.
End AsanLaws.
