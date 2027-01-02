(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_updwinFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwFromWinF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_updwinFW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookFW.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.


Local Ltac hide_ors := repeat match goal with H : ?A \/ ?B |- _ => change (id (A \/ B)) in H end.
Local Ltac unhide_ors := repeat match goal with H : id (?A \/ ?B) |- _ => change (A \/ B) in H end.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
Local Notation mem := (word -> option byte).
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).
Local Notation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
Local Notation fp_le := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le.

 
 
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_uwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflCtx6a InflMem6a GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require UncompressShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
Lemma aef_cells_protected : forall (m m' : mem) (d : DS), aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d ->
  (forall a, AddrAUS.img_lo <= a < AddrAUS.img_hi -> (a<AddrAUS.d_sc_io \/ AddrAUS.d_sc_io+32769<=a) -> eqonU m m' a) -> aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros m m' d (A1 & A2 & A3 & rest & RL & A4) E.
  split; [|split; [|split]].
  - eapply rw_cells_eqonU; [exact A1|]. intros a Ha. apply E; cbn [cells_size csize] in Ha;
    unfold PAEF_BLOCK in *;lia.
  - eapply rw_cells_eqonU; [exact A2|]. intros a Ha. apply E; cbn [cells_size csize] in Ha;
    unfold PAEF_BLOCK in *;lia.
  - eapply rw_cells_eqonU; [exact A3|]. intros a Ha. apply E; cbn [cells_size csize] in Ha;
    unfold PAEF_BLOCK in *;lia.
  - exists rest. split; [exact RL|]. eapply rw_cells_eqonU; [exact A4|]. intros a Ha. apply E;
    cbn [cells_size csize] in Ha; unfold PAEF_EXT in *;lia.
Qed.
Lemma image_frame : forall (L : ABase.alayout) (sp S pv outp put W WN lo a cap : Z),
  AddrAUS.img_lo <= a < AddrAUS.img_hi -> HIGHMEM_LO <= lo -> lo + 17152 <= sp ->
  ABase.AIMG_HI <= ABase.al_fake L ->
  AddrAUS.img_hi <= S -> AddrAUS.img_hi <= pv -> GzipOutputLayoutAU.location outp cap -> put<=cap -> (a<AddrAUS.d_sc_io \/ AddrAUS.d_sc_io+32769<=a) -> (0 < WN -> AddrAUS.img_hi <= W) ->
  ~ MemRel.in_franges (A_infwX1.xbigA L sp (InflCtx6a.fa_ofA sp) S pv outp put W WN) a.
Proof.
  intros L sp S pv outp put W WN lo a cap Ha HL LS AF IS IP IO fit excluded IW D.
  unfold GzipOutputLayoutAU.location,GzipDecompStaticOutputAU.inside in IO.
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & _). unfold InflCtx6a.IA_SAVE in Fa1.
  pose proof (UncompressShadowA.sh_rng (InflCtx6a.fa_ofA sp - 16384)) as RA.
  pose proof (UncompressShadowA.sh_rng (ABase.al_fake L)) as RK.
  unfold A_infwX1.xbigA in D. cbn [MemRel.in_franges] in D. unfold ABase.AIMG_HI, HIGHMEM_LO in *.
  destruct (Z_lt_le_dec 0 WN) as [HW|HW]; [pose proof (IW HW) |]; lia.
Qed.
