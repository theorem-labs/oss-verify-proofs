(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require RDriverBaseSA AstrOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RDriver_ifaceSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation ablockA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayoutA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.

Section CANSEC1. Context {rc : runConstT}.
Section TargetRunStmtXSAU.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA (Z * Z).

  

  Definition aclient_callerA (LB : list ablk3) (LF : list ablockA) (SP a : Z) : Prop :=
    (SP <= a < 2^47)
    \/ (exists b, In b LB /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
    \/ (exists b, In b LF /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= a
                   < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b)
    \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a /\ ~ alib_w a)
    \/ (exists a', ((SP <= a' < 2^47)
                    \/ (exists b, In b LF /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= a'
                         < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                           + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b))
                   /\ a = shadow_of a').

   
  Definition pdrv_presA (LB : list ablk3) (LF : list ablockA) (SP : Z) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> aclient_callerA LB LF SP a ->
      m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)
      /\ (wview psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None ->
          wview psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None).

  

  Definition target_result (extra : mem -> mem -> Prop) (L : alayoutA) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (st : PStateA) (LB : list ablk3) (LF : list ablockA) (AB lo : Z) (m : mem)
      (r : Z * Z) (st' : PStateA) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => let '(status, n) := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (errv' : word) (LF' : list ablockA),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz status) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ 0 <= status <= 3 /\ 0 <= n < 2^31
      /\ mem_inv psegsAUS m' /\ frm0 fc' /\ stk psegsAUS m' lo (bv_unsigned sp)
      /\ rw_cells psegsAUS m' RERRNO_A [C4 errv']
      /\ rauxv_okA m' AB
      /\ pdrv_presA LB LF (bv_unsigned sp) m m'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG' (psa_m st') (map to_ablock LB ++ LF') m'
      /\ stdout_file m' (psa_so st')
      /\ (exists bits, rw_cells psegsAUS m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)])
      /\ stk_shz0 psegsAUS m' (bv_unsigned sp) TR_STACK_SAU
      /\ stk_shw psegsAUS m' (bv_unsigned sp) TR_STACK_SAU
      /\ glob_shzSAU m'
      /\ (exists S' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' S')
      /\ extra m m'.

  Definition image_preserved (m m' : mem) : Prop :=
    (forall A n, Mem.wr_at psegsAUS m A n -> addr! (ShadowA.shadow_of AddrAUS.img_lo) <= A ->
            A + n <= addr! (ShadowA.shadow_of AddrAUS.img_hi) -> Mem.wr_at psegsAUS m' A n)
      /\ (forall a, 0 <= a < 2^64 ->
            In a [AddrAUS.d___odr_asan_gen_fa_n; AddrAUS.d___odr_asan_gen__dist_code;
                  AddrAUS.d___odr_asan_gen__length_code; AddrAUS.d___odr_asan_gen_z_errmsg] ->
            m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)
            /\ (wview psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None ->
                wview psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)).

  Definition atarget_run_postSAU := target_result image_preserved.

   
  Definition target_call (extra : mem -> mem -> Prop) : Prop :=
    forall (L : alayoutA) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (st : PStateA) (LB : list ablk3) (LF : list ablockA) (p : aptrA)
           (A cap Lc : Z) (content : list Z) (AB lo : Z) (errv : word) (bitmap : Z),
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st) (map to_ablock LB ++ LF) m -> In (p, A, cap) LB ->
      (forall b, In b LF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) SAU_TR_FKC ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) SAU_DS_FKC ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 0 ->
      sm_free2A L (map to_ablock LB ++ LF) 3 -> atraces_okA L ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) SAU_TR_FKC ->
      (exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv) ->
      (forall a n, ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_DS_FKC) a n) LF) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV ->
       
      bytes_at psegsAUS m A (map (Z_to_bv 8) content) -> Forall (fun c => 0 <= c < 256) content ->
      zlength content <= cap -> cap <= 2^26 -> 0 <= Lc -> 6 + Lc <= zlength content -> cap mod 8 = 0 ->
      bitmap = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_bitmap Lc content ->
       
      trun_cells1SAU m bitmap -> SYSZ_SAU m -> sbufs_cellsA m ->
      (exists sa, rw_cells psegsAUS m AddrAUS.d_sc_astr [CB 40001 sa] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.AstrOk.astr_ok sa) ->
      rauxv_okA m AB -> bv_unsigned sp <= AB -> AB <= 2^47 ->
      stk psegsAUS m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - PTARGET_RUN_STACK_SAU ->
      bv_unsigned sp + SAU_START_OFF = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_sp0 L ->
      rw_cells psegsAUS m RERRNO_A [C4 errv] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.RDriverBaseSA.errno0_ok errv ->
      mem_inv psegsAUS m -> frm0 fc -> stdout_file m (psa_so st) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
      stk_shz0 psegsAUS m (bv_unsigned sp) PTARGET_RUN_STACK_SAU ->
      stk_shw psegsAUS m (bv_unsigned sp) PTARGET_RUN_STACK_SAU ->
      glob_shzSAU m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (bv_unsigned sp - lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - shadow_of lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
       
      4096 <= bv_unsigned ra -> bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC -> bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC ->
      atr_cstopSAU L sp s0 ->
      In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC :: SAU_TR_FREE_RA :: atr_unwSAU L sp ra) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
      (forall r, In r SAU_TR_MALLOC_RAS ->
         In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC :: r :: atr_unwSAU L sp ra) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; (AddrAUS.f_dsl_zalloc + 0x98)] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
      tp = wz RATP_A -> bv_unsigned sp mod 16 = 0 ->
      a0 = wz (A + 2) -> a1 = wz Lc -> a2 = wz (A + 6 + Lc) -> a3 = wz (zlength content - 6 - Lc) ->
       
      exit_kitA m ->
      implMDA RNG (runD bitmap (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload Lc content)) st
        (fun r st' RNG' ms' => fpk L RNG RNG'
           /\ target_result extra L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB LF AB lo m r st' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz ptarget_run_entry) fc None m (seg_rom psegsAUS)).
  Definition atarget_run_stmtxSAU := target_call image_preserved.
End TargetRunStmtXSAU.
End CANSEC1.
