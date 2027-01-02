(*                      (           ,                       ; api r2         , ASAN+UBSAN pin                     , lps         ):
                                ,                 11-15 ASan+UBSan text                               (            unreplayed edition, md5                                 ) by
                       module paths only (           's              rules, kits keeping their sub-folder: D17b/Both/DUA/Sp/X ->
   D17b/DUAU/Tr2/Sp/X; AddrA -> AddrAU, DAImg -> DAUImg), 11-15 addresses in comments shown as [a1115].
   RETARGET r1: no literal in the code. The RELRO bounds are AsanW/ABase's ARELRO_LO / ARELRO_HI, the cells ArmStmtA's
   A_GOT_STDOUT / A_STDOUT_CONST, the FILE StdioFilesA.RSTDOUT: all r2 AU vocabulary (      D17b/DUAU, round l0x), so the
   statements take the r2 AU values with no edit. Statements only. *)
(* b6 DRAFT, UNBUILT: both twin of                     (template md5         ); made by                         *)
(* reloc14 0bb50f95fa7fc90cd74e322428bd3df3 *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(*           (ASan layer, r1           , defect relro2       ,            H35): the true forms of ACI_GOTSTD / ACI_STDC.
   The .got slot [a1115] (holding &stdout) and musl's `stdout` const [a1115] (holding &__stdout_FILE) lie in the RELRO
   page, which the heap interface's client image ranges (aci) leave out by design, so "they are in aci" is false at the
   instance. What holds is: at any memory with no byte in the RELRO page (AHEAP's AI_relro gives that at every heap
   state, word for word the premise below) both cells read and write through the rw- segment. Every file that took the
   image-range form now takes these, under the SAME names:
     Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.RelroLawsA.got_std_lawA.
     Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.RelroLawsA.stdc_lawA.
   (DUA/Sp/RelroCellsA proves both.)
   r1: the premise is written out (it is DeflPremA.relro_noneA's body) so that this file needs nothing beyond what the
   citing files already load: requiring DeflPremA pulled E1/STower into A_sitesA's closure and changed lia there.
   Statements only. NEW. *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StdioFilesA.
Import ListNotations.
Open Scope Z_scope.

Definition got_std_lawA : Prop :=
  forall m : word -> option byte,
    (forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI ->
       m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa i) = None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_GOT_STDOUT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_STDOUT_CONST)].
Definition stdc_lawA : Prop :=
  forall m : word -> option byte,
    (forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI ->
       m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa i) = None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_STDOUT_CONST [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT)].
