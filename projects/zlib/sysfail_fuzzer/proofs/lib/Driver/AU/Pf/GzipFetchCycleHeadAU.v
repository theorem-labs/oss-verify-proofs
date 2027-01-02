(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Frame Step Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadRun GzReadM GzReadFuelSPf GzBoundS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchCycleStateAU.
Import ListNotations. Local Open Scope Z_scope.
Module S:=GzipFetchCycleStateAU. Module F:=S.F. Module Loop:=S.Loop. Module Base:=S.Base.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Section Cycle.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:Base.alayout) (lb:list block) (fk:list Base.ablock) (lo B p:Z)
 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (pad:list byte)
 (R0:footprint) (m0:word->option byte) (d0:DS) (st0:ModelA.PStateA) (lib0:list block) (g0:gzst) (fc0:bv 32).
Local Notation trace:=(S.Chain.chain D L lb fk lo B p sp tp R0 m0 d0 lib0 g0).
Local Notation ready:=(S.ready D L lb fk lo B p ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 lib0 g0).
Local Notation output:=(S.result D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R0 m0 d0 lib0 g0).
Local Notation final:=(fun '(v,dx) sx Rx last=>output v dx sx Rx last).
Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Variable fuel:nat.
Definition head n (mode:gzst->Prop) := forall R m st d lib g fc previous t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
     a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
  ready n R m st d lib g fc -> mode g -> Loop.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ->
  impl R (lift (GzFetchModelP.floop fuel n g) d) st final
    (MS (mkR previous (wz (bv_unsigned sp-192)) gp tp t0 t1 t2 (wz p) c1 a0 a1 a2 a3 a4 a5 a6 a7
      c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) fr (wz (AddrAUS.f_gz_fetch+324)) fc None m (seg_rom img)).
Definition branch_in allowed mode:=forall n,head n allowed -> head (Datatypes.S n) mode.
Definition branch:=branch_in (fun _=>True).
End Cycle.
