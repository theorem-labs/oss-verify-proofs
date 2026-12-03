(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require RDriverBaseSA AstrOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RDriver_ifaceSA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation ablockA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayoutA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.

Section CANSEC1. Context {rc : runConstT}.
Section TargetRunStmtXSA.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA (Z * Z).

  

  Definition aclient_callerA (LB : list ablk3) (LF : list ablockA) (SP a : Z) : Prop :=
    (SP <= a < 2^47)
    \/ (exists b, In b LB /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
    \/ (exists b, In b LF /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= a
                   < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b)
    \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a /\ ~ alib_w a)
    \/ (exists a', ((SP <= a' < 2^47)
                    \/ (exists b, In b LF /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= a'
                         < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                           + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b))
                   /\ a = shadow_of a').

   
  Definition pdrv_presA (LB : list ablk3) (LF : list ablockA) (SP : Z) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> aclient_callerA LB LF SP a ->
      m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)
      /\ (wview psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None ->
          wview psegsAS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None).

  

  Definition target_result (extra : mem -> mem -> Prop) (L : alayoutA) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (st : PStateA) (LB : list ablk3) (LF : list ablockA) (AB lo : Z) (m : mem)
      (r : Z * Z) (st' : PStateA) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => let '(status, n) := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (errv' : word) (LF' : list ablockA),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz status) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsAS)
      /\ 0 <= status <= 3 /\ 0 <= n < 2^31
      /\ mem_inv psegsAS m' /\ frm0 fc' /\ stk psegsAS m' lo (bv_unsigned sp)
      /\ rw_cells psegsAS m' RERRNO_A [C4 errv']
      /\ rauxv_okA m' AB
      /\ pdrv_presA LB LF (bv_unsigned sp) m m'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG' (psa_m st') (map to_ablock LB ++ LF') m'
      /\ stdout_file m' (psa_so st')
      /\ (exists bits, rw_cells psegsAS m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)])
      /\ stk_shz0 psegsAS m' (bv_unsigned sp) TR_STACK_SA
      /\ stk_shw psegsAS m' (bv_unsigned sp) TR_STACK_SA
      /\ glob_shzSA m'
      /\ (exists S' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' S')
      /\ extra m m'.

  Definition image_preserved (m m' : mem) : Prop :=
    (forall A n, Mem.wr_at psegsAS m A n -> addr! (ShadowA.shadow_of AddrAS.img_lo) <= A ->
            A + n <= addr! (ShadowA.shadow_of AddrAS.img_hi) -> Mem.wr_at psegsAS m' A n)
      /\ (forall a, 0 <= a < 2^64 ->
            In a [AddrAS.d___odr_asan_gen_fa_n; AddrAS.d___odr_asan_gen__dist_code;
                  AddrAS.d___odr_asan_gen__length_code; AddrAS.d___odr_asan_gen_z_errmsg] ->
            m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)
            /\ (wview psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None ->
                wview psegsAS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)).

  Definition atarget_run_postSA := target_result image_preserved.

   
  Definition target_call (extra : mem -> mem -> Prop) : Prop :=
    forall (L : alayoutA) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (st : PStateA) (LB : list ablk3) (LF : list ablockA) (p : aptrA)
           (A cap Lc : Z) (content : list Z) (AB lo : Z) (errv : word) (bitmap : Z),
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st) (map to_ablock LB ++ LF) m -> In (p, A, cap) LB ->
      (forall b, In b LF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) SA_TR_FKC ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) SA_DS_FKC ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 0 ->
      sm_free2A L (map to_ablock LB ++ LF) 3 -> atraces_okA L ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.stack_malloc_occ6a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) SA_TR_FKC ->
      (exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv) ->
      (forall a n, ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_DS_FKC) a n) LF) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV ->
       
      bytes_at psegsAS m A (map (Z_to_bv 8) content) -> Forall (fun c => 0 <= c < 256) content ->
      zlength content <= cap -> cap <= 2^26 -> 0 <= Lc -> 6 + Lc <= zlength content -> cap mod 8 = 0 ->
      bitmap = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_bitmap Lc content ->
       
      trun_cells1SA m bitmap -> SYSZ_SA m -> sbufs_cellsA m ->
      (exists sa, rw_cells psegsAS m AddrAS.d_sc_astr [CB 40001 sa] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.AstrOk.astr_ok sa) ->
      rauxv_okA m AB -> bv_unsigned sp <= AB -> AB <= 2^47 ->
      stk psegsAS m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - PTARGET_RUN_STACK_SA ->
      bv_unsigned sp + SA_START_OFF = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_sp0 L ->
      rw_cells psegsAS m RERRNO_A [C4 errv] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.RDriverBaseSA.errno0_ok errv ->
      mem_inv psegsAS m -> frm0 fc -> stdout_file m (psa_so st) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m ->
      stk_shz0 psegsAS m (bv_unsigned sp) PTARGET_RUN_STACK_SA ->
      stk_shw psegsAS m (bv_unsigned sp) PTARGET_RUN_STACK_SA ->
      glob_shzSA m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (bv_unsigned sp - lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L) - shadow_of lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.afake_rng L RNG ->
       
      4096 <= bv_unsigned ra -> bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC -> bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC ->
      atr_cstopSA L sp s0 ->
      In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC :: SA_TR_FREE_RA :: atr_unwSA L sp ra) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
      (forall r, In r SA_TR_MALLOC_RAS ->
         In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC :: r :: atr_unwSA L sp ra) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; (AddrAS.f_dsl_zalloc + 0x68)] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
      tp = wz RATP_A -> bv_unsigned sp mod 16 = 0 ->
      a0 = wz (A + 2) -> a1 = wz Lc -> a2 = wz (A + 6 + Lc) -> a3 = wz (zlength content - 6 - Lc) ->
       
      exit_kitA m ->
      implMDA RNG (runD bitmap (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload Lc content)) st
        (fun r st' RNG' ms' => fpk L RNG RNG'
           /\ target_result extra L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB LF AB lo m r st' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz ptarget_run_entry) fc None m (seg_rom psegsAS)).
  Definition atarget_run_stmtxSA := target_call image_preserved.
End TargetRunStmtXSA.
End CANSEC1.
