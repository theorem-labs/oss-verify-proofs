(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateSync InflateInvW InflateCarDef InflateCarReq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA FrameOccA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA A_irStmtS A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_INFLATESYNC : Z := AddrAS.f_inflateSync.
 
Definition A_ISYNC_RA_ZF : Z := AddrAS.f_inflateSync + 0x5dc.


Definition ISYNC_STACK_A : Z := 224 + 32 + A_irwStmt.IR_STACK_A.

 
Definition zi_cursorsA (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegsAS m (pv + AddrAS.o_z_stream__next_in) [C8 (wz ni)]
  /\ rw_cells psegsAS m (pv + AddrAS.o_z_stream__avail_in) [C4 (wz ai)]
  /\ rw_cells psegsAS m (pv + AddrAS.o_z_stream__next_out) [C8 (wz no)]
  /\ rw_cells psegsAS m (pv + AddrAS.o_z_stream__avail_out) [C4 (wz ao)].

 
Definition in_heap_listIA (LBk : list ablock) (P n : Z) : Prop :=
  exists b, In b LBk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= P
            /\ P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b.

 
Definition isyncX (L : N -> option ablk3) (pv : Z) (ist : inflate_state) (a : Z) : Prop :=
  LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA L (LibRepA.inf_blksA ist) a.




Section IsyncStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  

  Definition isync_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z)
      (lo pv inp no ao : Z) (inb : list Z) (z : zstrm) (ist : inflate_state) (m : mem)
      (r : (inflate_state * ZRet) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ist', zr) := res in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk L RNG RNG' /\    
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc'
       
      /\ d' = sd_blocks d (LibRepA.bremsA (A_irwStmt.ir2_frA ist ist') (d_blocks d))
      /\ AHEAPa L RNG' (psa_m s')
           (map to_ablock (LB ++ LibRepA.lremsA (A_irwStmt.ir2_frA ist ist') (d_blocks d) LBL) ++ FK) m'
      /\ psa_so s' = psa_so s
      /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d'
       
      /\ mem_inv psegsAS m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m' /\ stk psegsAS m' lo (bv_unsigned sp)
      /\ stk_shz0 psegsAS m' (bv_unsigned sp) ISYNC_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI
              (map to_ablock (LB ++ LibRepA.lremsA (A_irwStmt.ir2_frA ist ist') (d_blocks d) LBL) ++ FK)
              (bv_unsigned sp) a ->
            ~ isyncX (LibRepA.bmapA (d_blocks d) LBL) pv ist a ->
            m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None))
       
      /\ -2^31 <= zr_rc zr < 2^31 /\ 0 <= zr_consumed zr <= zlength inb
      /\ Permutation (LibRepA.inf_blksA ist) (A_irwStmt.ir2_frA ist ist' ++ LibRepA.inf_blksA ist')
      /\ ZiRepA.srep_infA m'
           (LibRepA.bmapA (d_blocks d') (LibRepA.lremsA (A_irwStmt.ir2_frA ist ist') (d_blocks d) LBL))
           HA pv (zr_strm zr) ist'
      /\ zi_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) no ao
       
      /\ (InflateCarDef.CAR ist -> InflateCarDef.CAR ist') /\ InflateCarReq.CARq ist'.

  

  Definition inflateSync_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv inp no ao : Z) (inb : list Z) (z : zstrm) (ist : inflate_state),
       
      A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo ISYNC_STACK_A ->
       
      uar_on psegsAS m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) ->
      

      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; A_irStmtS.A_IR_RA_ZF]
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
      

      bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC -> 4096 <= bv_unsigned ra ->
      bv_unsigned sp + 16 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L ->
      (bv_unsigned sp < bv_unsigned s0 -> bv_unsigned sp + 16 <= bv_unsigned s0) ->
      (exists CT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L)
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC (bv_unsigned sp) (bv_unsigned s0)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.UDEPTH - 1) CT
         /\ In ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; A_ISYNC_RA_ZF; bv_unsigned ra] ++ CT)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)) ->
      

      ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->    
      InflateCarReq.CARw ist ->    
      (is_wrap ist = 0 -> is_flags ist = -1) ->    
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      InflateInvW.WCL ist -> is_bits ist < 40 ->
      

      zi_cursorsA m pv inp (zlength inb) no ao ->
      bytes_at psegsAS m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^32 ->
      amem_rng inp (zlength inb) -> (inp + zlength inb <= lo \/ bv_unsigned sp <= inp) ->
      (0 < zlength inb ->
         shz psegsAS m inp (zlength inb) /\ in_heap_listIA (map to_ablock (LB ++ LBL) ++ FK) inp (zlength inb)) ->
      (forall a, inp <= a < inp + zlength inb -> ~ isyncX (LibRepA.bmapA (d_blocks d) LBL) pv ist a) ->
      (0 < zlength inb -> rng RNG inp (zlength inb) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength inb)))) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0
           (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d) s
        (isync_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp no ao inb z ist m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_INFLATESYNC) fc None m (seg_rom psegsAS)).
End IsyncStmt.
