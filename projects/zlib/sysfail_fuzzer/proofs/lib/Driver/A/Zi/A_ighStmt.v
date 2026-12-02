(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InflateApi2 GzHeader.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_INFLATEGETHEADER : Z := AddrAS.f_inflateGetHeader.
 
Definition IGH_STACK_A : Z := 16.



Definition ighX (L : N -> option ablk3) (pv : Z) (ist : inflate_state) (hp a : Z) : Prop :=
  LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA L (LibRepA.inf_blksA ist) a \/ (hp + 72 <= a < hp + 76).

Section IghStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).

  

  Definition igh_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (s : PStateA) (LB : list ablk3) (FK : list ablock) (Lm : N -> option ablk3) (HA : Z -> option Z) (lo pv hp hid : Z)
      (z : zstrm) (ist : inflate_state) (h : GzHeader.gz_header) (dn : word) (m : mem) (ms' : machine_state) : Prop :=
    let '(ist', rcv, h') := InflateApi2.inflateGetHeader_m ist hid h in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc'
       
      /\ AHEAPa L RNG (psa_m s) (map to_ablock LB ++ FK) m'
       
      /\ mem_inv psegsAS m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m' /\ stk psegsAS m' lo (bv_unsigned sp)
      /\ stk_shz0 psegsAS m' (bv_unsigned sp) IGH_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock LB ++ FK)
              (bv_unsigned sp) a -> ~ ighX Lm pv ist hp a ->
            m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None))
       
      /\ -2^31 <= rcv < 2^31
      /\ ZiRepA.srep_infA m' Lm HA pv z ist'
      /\ LibRepA.inf_blksA ist' = LibRepA.inf_blksA ist
      /\ (rcv = Z_OK -> rw_cells psegsAS m' (hp + 72) [C4 (wz (GzHeader.gzh_done h'))])
      /\ (rcv <> Z_OK -> h' = h /\ rw_cells psegsAS m' (hp + 72) [C4 dn]).

  

  Definition inflateGetHeader_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (s : PStateA) (LB : list ablk3) (FK : list ablock) (Lm : N -> option ablk3)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv hp hid : Z) (z : zstrm) (ist : inflate_state) (h : GzHeader.gz_header)
           (dn : word),
       
      AHEAPa L RNG (psa_m s) (map to_ablock LB ++ FK) m ->
       
      mem_inv psegsAS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m ->
      stk psegsAS m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + IGH_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegsAS m (bv_unsigned sp) IGH_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      ZiRepA.srep_infA m Lm HA pv z ist ->
       
      (forall b blk, Lm b = Some blk -> In blk LB) ->
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      (pv + 112 <= lo \/ bv_unsigned sp <= pv) ->
      

      0 < hid -> HA hid = Some hp -> 0 < hp ->
      rw_cells psegsAS m (hp + 72) [C4 dn] -> u8ro psegsAS m (shadow_of (hp + 72)) [Z_to_bv 8 0] ->
      amem_rng (hp + 72) 4 -> AddrAS.img_hi <= hp + 72 -> (hp + 76 <= lo \/ bv_unsigned sp <= hp + 72) ->
      (exists b, In b LB /\ ab3_addr b <= hp /\ hp + 80 <= ab3_addr b + ab3_size b) ->
      (forall a, hp + 72 <= a < hp + 76 -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) a) ->
       
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
      rng RNG pv 112 -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112)) ->
      (forall a, LibRepA.fp_blksA Lm (LibRepA.inf_blksA ist) a -> rng RNG a 1 /\ rng RNG (shadow_of a) 1) ->
      rng RNG (hp + 72) 4 -> rng RNG (shadow_of (hp + 72)) 1 ->
      evtF psegsAS RNG
        (igh_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG s LB FK Lm HA lo pv hp hid z ist h dn m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz hp) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_INFLATEGETHEADER) fc None m (seg_rom psegsAS)).
End IghStmt.
