(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcMidC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcKit2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dcKitC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).
Section Ctx.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Definition dc_ctxC (L : alayout) (RNG0 : footprint) (d : DS) (ps0 : PStateA) (LB LBL : list ablk3) (FK : list ablock)
      (m : mem) (HA : Z -> option Z) (z : zstrm) (ds dt : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z)
      (src : dcs) (z0 z1 wsrc psrc hsrc bsrc : list byte) (lo sp pv pd : Z) (bz kv : ablk3) (fc : bv 32) : Prop :=
    (0 <= d_alloc_n d /\ d_alloc_n d + 5 < 2^31 /\ ids_ok (d_blocks d) (d_alloc_n d)
     /\ LibRepA.lbl_relA (d_blocks d) LBL /\ 0 <= d_sched32 d < 2^32 /\ Forall (fun b => 0 <= b < 256) (d_cfg d))
    /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV /\ A_hookStmt.hook_ciA CI
        /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (al_U L)
        /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (al_U L)
        /\ Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; r] (al_U L)) A_dcKit2C.dc_frasC)
    /\ (AHEAPa L RNG0 (psa_m ps0) (map to_ablock (LB ++ LBL) ++ FK) m
        /\ ZdDeqU.DEQs ds dt
        /\ ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m (LibRepA.bmapA (d_blocks d) LBL) HA pv z dt S p gh
        /\ ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds /\ ZdRdiDefU.dsk_rdi ds z)
    /\ (srcC m pv S src z0 z1 (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt) wsrc psrc hsrc bsrc
        /\ Forall (fun iv => (exists k, In k (LB ++ LBL) /\ ab3_addr k <= fst iv
                                        /\ fst iv + snd iv <= ab3_addr k + ab3_size k)
                             /\ (pd + 112 <= fst iv \/ fst iv + snd iv <= pd) /\ AddrAUS.img_hi <= fst iv)
             (srcC_ivls pv S src (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt))
        /\ 512 <= ds_w_size dt <= 2^15 /\ 256 <= ds_hash_size dt <= 2^16 /\ 128 <= ds_lit_bufsize dt <= 2^15)
    /\ (A_dcStmt.adcA_geo sp lo pv pd
        /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + A_dcMidC.DC_STACK_C <= sp /\ sp <= al_top L /\ frm0 fc
        /\ rng RNG0 lo (al_top L - lo) /\ rng RNG0 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo))
    /\ (In bz LB /\ ab3_addr bz <= pd /\ pd + 112 <= ab3_addr bz + ab3_size bz)
    /\ (In kv LB /\ ab3_addr kv <= pv /\ pv + 112 <= ab3_addr kv + ab3_size kv).
End Ctx.
