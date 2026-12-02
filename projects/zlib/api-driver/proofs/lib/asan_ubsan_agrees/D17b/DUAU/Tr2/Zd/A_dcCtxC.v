(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (zlib 1.4,           ; NEW): the premises deflateCopy's layer C carries unchanged from the call's entry to
   its two tails, as ONE proposition [dc_ctxC]. At 1.3.1 each of the five stage texts (A_dcAfterSC .. A_dcAfterBC)
   repeated them in its statement and in its call of the next stage; the 1.4 rewrite states them once:
   - the D-state's counters, the hooks' side conditions and the unwinder's traces (malloc's two, and the five frees
     of 1.4's failure path, A_dcKit2C.dc_frasC);
   - the heap at the entry memory, the source's twin and its srep_defA_at_hz there, the model state's four facts;
   - the source's cells (A_dcKitC.srcC) and where its six runs lie; the three sizes' ranges;
   - the call's geometry and footprint; dest's and the source z_stream's blocks in the caller's arena.
   Definition only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcMidC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcKit2C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).

Section Ctx.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition dc_ctxC (L : alayout) (RNG0 : footprint) (d : DS) (ps0 : PStateA) (LB LBL : list ablk3) (FK : list ablock)
      (m : mem) (HA : Z -> option Z) (z : zstrm) (ds dt : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z)
      (src : dcs) (z0 z1 wsrc psrc hsrc bsrc : list byte) (lo sp pv pd : Z) (bz kv : ablk3) (fc : bv 32) : Prop :=
    (0 <= d_alloc_n d /\ d_alloc_n d + 5 < 2^31 /\ ids_ok (d_blocks d) (d_alloc_n d)
     /\ LibRepA.lbl_relA (d_blocks d) LBL /\ 0 <= d_sched32 d < 2^32 /\ Forall (fun b => 0 <= b < 256) (d_cfg d))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV /\ A_hookStmt.hook_ciA CI
        /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (al_U L)
        /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (al_U L)
        /\ Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r] (al_U L)) A_dcKit2C.dc_frasC)
    /\ (AHEAPa L RNG0 (psa_m ps0) (map to_ablock (LB ++ LBL) ++ FK) m
        /\ ZdDeqU.DEQs ds dt
        /\ ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m (LibRepA.bmapA (d_blocks d) LBL) HA pv z dt S p gh
        /\ ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds /\ ZdRdiDefU.dsk_rdi ds z)
    /\ (srcC m pv S src z0 z1 (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt) wsrc psrc hsrc bsrc
        /\ Forall (fun iv => (exists k, In k (LB ++ LBL) /\ ab3_addr k <= fst iv
                                        /\ fst iv + snd iv <= ab3_addr k + ab3_size k)
                             /\ (pd + 112 <= fst iv \/ fst iv + snd iv <= pd) /\ AddrAU.img_hi <= fst iv)
             (srcC_ivls pv S src (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt))
        /\ 512 <= ds_w_size dt <= 2^15 /\ 256 <= ds_hash_size dt <= 2^16 /\ 128 <= ds_lit_bufsize dt <= 2^15)
    /\ (A_dcStmt.adcA_geo sp lo pv pd
        /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + A_dcMidC.DC_STACK_C <= sp /\ sp <= al_top L /\ frm0 fc
        /\ rng RNG0 lo (al_top L - lo) /\ rng RNG0 AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
    /\ (In bz LB /\ ab3_addr bz <= pd /\ pd + 112 <= ab3_addr bz + ab3_size bz)
    /\ (In kv LB /\ ab3_addr kv <= pv /\ pv + 112 <= ab3_addr kv + ab3_size kv).
End Ctx.
