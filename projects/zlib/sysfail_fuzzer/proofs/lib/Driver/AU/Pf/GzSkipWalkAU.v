(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzReadSkipNx LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
 
 
 
Record sregsA : Type := mk_sregsA {
  r_s0 : word; r_s1 : word; r_s2 : word; r_s3 : word; r_s4 : word; r_s5 : word;
  r_s6 : word; r_s7 : word; r_s8 : word; r_s9 : word; r_s10 : word; r_s11 : word }.

Record skip_siteA : Type := mk_skip_siteA {
   
  ss_fs : Z;
   
  ss_loop : Z -> word -> word -> sregsA;
  ss_tail : Z -> word -> word -> sregsA;
  

  ss_head : Z; ss_retf : Z; ss_eof : Z; ss_rete : Z; ss_done : Z;
   
  ss_str : Z;
   
  ss_fail : Z -> word -> word -> word -> word -> mem -> Z -> machine_state -> Prop;
   
  ss_fr : Z -> list cell -> Prop }.

 
Definition sk_msA (FS : Z) (R : sregsA) (pc : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (SP : Z) : machine_state :=
  MS (mkR ra (wz (SP + - FS)) gp tp t0 t1 t2 (r_s0 R) (r_s1 R) a0 a1 a2 a3 a4 a5 a6 a7 (r_s2 R) (r_s3 R) (r_s4 R)
          (r_s5 R) (r_s6 R) (r_s7 R) (r_s8 R) (r_s9 R) (r_s10 R) (r_s11 R) t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAUS).



Definition sk_midA (FS : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAUS m (SP + - FS) fr /\ stk psegsAUS m lo (SP + - FS) /\ mem_inv psegsAUS m
  /\ nrl_geoA FS SP lo /\ nrl_fpA RNG FS SP.



Definition sk_st_preA (FS p : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  gz_blkA m p /\ sk_midA FS m RNG SP lo fr /\ (p + 248 <= SP - FS \/ SP <= p) /\ gz_fpA RNG p.

 
Definition sk_st_postA (FS : Z) (m m' : mem) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAUS m' (SP + - FS) fr /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (SP + - FS)
  /\ Frame.wmono psegsAUS m m'.

 
 
 
Section Pieces.
  Variable S : skip_siteA.
  #[local] Abbreviation FS := (ss_fs S).
  #[local] Abbreviation RL p x1 x2 := (ss_loop S p x1 x2).
  #[local] Abbreviation RT p x1 x2 := (ss_tail S p x1 x2).

   
  Definition buffered_bounds (cursor position count : Z) : Prop :=
    0 < cursor /\ cursor+count < 2^63 /\ -2^31 <= position /\ position+count < 2^63.

   
  Definition skp_partA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p hv sk nx ps : Z) (RNG : footprint) (SP lo : Z) (fr : list cell),
      ss_fr S p fr -> sk_st_preA FS p m RNG SP lo fr ->
      rw_cells psegsAUS m p [C4 (wz hv)] -> rw_cells psegsAUS m (p + 112) [C8 (wz sk)] ->
      rw_cells psegsAUS m (p + 8) [C8 (wz nx)] -> rw_cells psegsAUS m (p + 16) [C8 (wz ps)] ->
      buffered_bounds nx ps hv -> 0 < hv < 2 ^ 31 -> hv < sk < 2 ^ 63 ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
           ms' = sk_msA FS (RL p x1 x2) (ss_head S) ra gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   F fc m' SP
           /\ rw_cells psegsAUS m' p [C4 (wz 0)] /\ rw_cells psegsAUS m' (p + 8) [C8 (wz (nx + hv))]
           /\ rw_cells psegsAUS m' (p + 16) [C8 (wz (ps + hv))] /\ rw_cells psegsAUS m' (p + 112) [C8 (wz (sk - hv))]
           /\ Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m m'
           /\ sk_st_postA FS m m' SP lo fr)
        (sk_msA FS (RL p x1 x2) (ss_head S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skp_done_ltA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p hv sk nx ps : Z) (RNG : footprint) (SP lo : Z) (fr : list cell),
      ss_fr S p fr -> sk_st_preA FS p m RNG SP lo fr ->
      rw_cells psegsAUS m p [C4 (wz hv)] -> rw_cells psegsAUS m (p + 112) [C8 (wz sk)] ->
      rw_cells psegsAUS m (p + 8) [C8 (wz nx)] -> rw_cells psegsAUS m (p + 16) [C8 (wz ps)] ->
      buffered_bounds nx ps hv -> 0 < sk -> sk < hv < 2 ^ 31 ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
           ms' = sk_msA FS (RL p x1 x2) (ss_done S) ra gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   F fc m' SP
           /\ rw_cells psegsAUS m' p [C4 (wz (hv - sk))] /\ rw_cells psegsAUS m' (p + 8) [C8 (wz (nx + sk))]
           /\ rw_cells psegsAUS m' (p + 16) [C8 (wz (ps + sk))] /\ rw_cells psegsAUS m' (p + 112) [C8 (wz 0)]
           /\ Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m m'
           /\ sk_st_postA FS m m' SP lo fr)
        (sk_msA FS (RL p x1 x2) (ss_head S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skp_done_eqA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p sk nx ps : Z) (RNG : footprint) (SP lo : Z) (fr : list cell),
      ss_fr S p fr -> sk_st_preA FS p m RNG SP lo fr ->
      rw_cells psegsAUS m p [C4 (wz sk)] -> rw_cells psegsAUS m (p + 112) [C8 (wz sk)] ->
      rw_cells psegsAUS m (p + 8) [C8 (wz nx)] -> rw_cells psegsAUS m (p + 16) [C8 (wz ps)] ->
      buffered_bounds nx ps sk -> 0 < sk < 2 ^ 31 ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
           ms' = sk_msA FS (RL p x1 x2) (ss_done S) ra gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   F fc m' SP
           /\ rw_cells psegsAUS m' p [C4 (wz 0)] /\ rw_cells psegsAUS m' (p + 8) [C8 (wz (nx + sk))]
           /\ rw_cells psegsAUS m' (p + 16) [C8 (wz (ps + sk))] /\ rw_cells psegsAUS m' (p + 112) [C8 (wz 0)]
           /\ Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m m'
           /\ sk_st_postA FS m m' SP lo fr)
        (sk_msA FS (RL p x1 x2) (ss_head S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skp_fetch_noeofA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p : Z) (RNG : footprint) (SP lo : Z) (fr : list cell),
      ss_fr S p fr -> sk_st_preA FS p m RNG SP lo fr ->
      rw_cells psegsAUS m p [C4 (wz 0)] -> rw_cells psegsAUS m (p + 88) [C4 (wz 0)] ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
           ms' = sk_msA FS (RL p x1 x2) AddrAUS.f_gz_fetch (wz (ss_retf S)) gp tp t0' t1' t2' (wz p) a1' a2' a3' a4'
                   a5' a6' a7' t3' t4' t5' t6' F fc m SP)
        (sk_msA FS (RL p x1 x2) (ss_head S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skp_fetch_pendA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p ef ain : Z) (RNG : footprint) (SP lo : Z) (fr : list cell),
      ss_fr S p fr -> sk_st_preA FS p m RNG SP lo fr ->
      rw_cells psegsAUS m p [C4 (wz 0)] -> rw_cells psegsAUS m (p + 88) [C4 (wz ef)] ->
      rw_cells psegsAUS m (p + 144) [C4 (wz ain)] ->
      - 2 ^ 31 <= ef < 2 ^ 31 -> ef <> 0 -> 0 < ain < 2 ^ 31 ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
           ms' = sk_msA FS (RL p x1 x2) AddrAUS.f_gz_fetch (wz (ss_retf S)) gp tp t0' t1' t2' (wz p) a1' a2' a3' a4'
                   a5' a6' a7' t3' t4' t5' t6' F fc m SP)
        (sk_msA FS (RL p x1 x2) (ss_head S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skp_endA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p ef : Z) (RNG : footprint) (SP lo : Z) (fr : list cell),
      ss_fr S p fr -> sk_st_preA FS p m RNG SP lo fr ->
      rw_cells psegsAUS m p [C4 (wz 0)] -> rw_cells psegsAUS m (p + 88) [C4 (wz ef)] ->
      rw_cells psegsAUS m (p + 144) [C4 (wz 0)] ->
      - 2 ^ 31 <= ef < 2 ^ 31 -> ef <> 0 ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
           ms' = sk_msA FS (RL p x1 x2) (ss_eof S) ra gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   F fc m SP)
        (sk_msA FS (RL p x1 x2) (ss_head S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skp_ret_okA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p sk : Z) (RNG : footprint) (SP : Z),
      gz_blkA m p -> nrl_fpA RNG FS SP -> gz_fpA RNG p ->
      rw_cells psegsAUS m (p + 112) [C8 (wz sk)] -> 0 < sk < 2 ^ 63 ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
           ms' = sk_msA FS (RL p x1 x2) (ss_head S) ra gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   F fc m SP)
        (sk_msA FS (RL p x1 x2) (ss_retf S) ra gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skp_ret_haveA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p hv sk : Z) (RNG : footprint) (SP : Z),
      gz_blkA m p -> nrl_fpA RNG FS SP -> gz_fpA RNG p ->
      rw_cells psegsAUS m p [C4 (wz hv)] -> rw_cells psegsAUS m (p + 112) [C8 (wz sk)] ->
      0 < hv < 2 ^ 31 -> 0 < sk < 2 ^ 63 ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
           ms' = sk_msA FS (RL p x1 x2) (ss_head S) ra gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   F fc m SP)
        (sk_msA FS (RL p x1 x2) (ss_retf S) ra gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skp_ret_noneA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p : Z) (RNG : footprint) (SP : Z),
      gz_blkA m p -> nrl_fpA RNG FS SP -> gz_fpA RNG p ->
      rw_cells psegsAUS m p [C4 (wz 0)] ->
      evtF psegsAUS RNG (fun last => ss_fail S p x1 x2 gp tp m SP last /\ ms_fcsr last = fc)
        (sk_msA FS (RL p x1 x2) (ss_retf S) ra gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

  

  Definition skp_eof_errA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p : Z) (RNG : footprint) (SP lo : Z) (fr : list cell),
      ss_fr S p fr -> sk_st_preA FS p m RNG SP lo fr ->
      rw_cells psegsAUS m (p + 72) [C4 (wz 2)] -> rw_cells psegsAUS m (p + 120) [C4 (wz 0)] ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
           ms' = sk_msA FS (RT p x1 x2) AddrAUS.f_gz_error (wz (ss_rete S)) gp tp t0' t1' t2' (wz p) (wz (-5))
                   (wz (ss_str S)) a3' a4' a5' a6' a7' t3' t4' t5' t6' F fc m SP)
        (sk_msA FS (RL p x1 x2) (ss_eof S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skp_eof_plain_howA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p hw : Z) (RNG : footprint) (SP lo : Z) (fr : list cell),
      ss_fr S p fr -> sk_st_preA FS p m RNG SP lo fr ->
      rw_cells psegsAUS m (p + 72) [C4 (wz hw)] -> - 2 ^ 31 <= hw < 2 ^ 31 -> hw <> 2 ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
           ms' = sk_msA FS (RT p x1 x2) (ss_rete S) ra gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   F fc m SP)
        (sk_msA FS (RL p x1 x2) (ss_eof S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skp_eof_plain_errA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
           (m : mem) (p er : Z) (RNG : footprint) (SP lo : Z) (fr : list cell),
      ss_fr S p fr -> sk_st_preA FS p m RNG SP lo fr ->
      rw_cells psegsAUS m (p + 72) [C4 (wz 2)] -> rw_cells psegsAUS m (p + 120) [C4 (wz er)] ->
      - 2 ^ 31 <= er < 2 ^ 31 -> er <> 0 ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
           ms' = sk_msA FS (RT p x1 x2) (ss_rete S) ra gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   F fc m SP)
        (sk_msA FS (RL p x1 x2) (ss_eof S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

  

  Definition skp_eof_endA : Prop :=
    forall (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (sk : word) (F : bvmap 5 word)
           (fc : bv 32) (m : mem) (p pa : Z) (RNG : footprint) (SP lo : Z) (fr : list cell),
      ss_fr S p fr -> sk_st_preA FS p m RNG SP lo fr ->
      rw_cells psegsAUS m (p + 112) [C8 sk] -> rw_cells psegsAUS m (p + 92) [C4 (wz pa)] ->
      evtF psegsAUS RNG
        (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
           ms' = sk_msA FS (RT p x1 x2) (ss_done S) ra gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                   F fc m' SP
           /\ rw_cells psegsAUS m' (p + 112) [C8 (wz 0)] /\ rw_cells psegsAUS m' (p + 92) [C4 (wz 1)]
           /\ Frame.munch [(p + 112, p + 120); (p + 92, p + 96)] m m'
           /\ sk_st_postA FS m m' SP lo fr)
        (sk_msA FS (RT p x1 x2) (ss_rete S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).

   
  Definition skip_piecesA : Prop :=
    skp_partA /\ skp_done_ltA /\ skp_done_eqA /\ skp_fetch_noeofA /\ skp_fetch_pendA /\ skp_endA
    /\ skp_ret_okA /\ skp_ret_haveA /\ skp_ret_noneA
    /\ skp_eof_errA /\ skp_eof_plain_howA /\ skp_eof_plain_errA /\ skp_eof_endA.
End Pieces.

 
 
 
 
Definition in_blksA (LB : list ablk3) (a : Z) : Prop :=
  exists k, In k LB /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.

Section Loop.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variables GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU : Z.
   
  Variable LOCPS : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzReadSAU.repA gz_defrep gz_infrep).
   
  #[local] Abbreviation DSK := (Z.max GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU).
  #[local] Abbreviation TSK := (6 + GzReadPW2.GZFETCH_TICKS_W).

  

  Definition accA (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock)
      (lo B p : Z) (W : Z -> Prop) (m0 : mem) (d : DSA) (g : gzst)
      (st1 : PStateA) (d1 : DSA) (m1 : mem) (LBL1 : list ablk3) (fc1 : bv 32) (RNG1 : footprint) (g1 : gzst) : Prop :=
    call_postA DSK sp tp L RNG LB LBL FK
      (fun a => GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ W a) lo m0 st1 d1 m1 LBL1 fc1 B RNG1
    /\ GzCallAU.gz_lkeepA d d1 LBL LBL1
    /\ GzReadSAUW2.blk_mkeepA g g1 (bmapA (DState.d_blocks d) LBL) (bmapA (DState.d_blocks d1) LBL1)
    /\ (forall a, GzStateBlkA.gzfpA (bmapA (DState.d_blocks d1) LBL1) p g1 a ->
                  GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ ~ in_blksA (LB ++ LBL) a)
    /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
    /\ DState.d_alloc_n d <= DState.d_alloc_n d1.

   
  Definition skip_hinvA (g : gzst) (d : DSA) : Prop :=
    GzUngetcInvP.INV g /\ (GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP) /\ GzReadSAUW2.rd_f2sA g d.

   
  Definition skip_postA (FS SP : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock)
      (lo B p : Z) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst)
      (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32) (RNG' : footprint) (g' : gzst) : Prop :=
    accA (wz (SP - FS)) tp L RNG LB LBL FK lo B p (fun _ => False) m0 d0 g0 st' d' m' LBL' fc' RNG' g'
    /\ repA m' (bmapA (DState.d_blocks d') LBL') p g'
    /\ GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d') LBL') g' (LB ++ LBL')
    /\ GzUngetcInvP.INV g' /\ GzBoundS.gz_lowU g' /\ gz_pos g' + gz_skip g' <= gz_pos g0 + gz_skip g0
    /\ GzReadSAUW2.rd_f2sA g' d'
    /\ sk_midA FS m' RNG' SP lo fr /\ gz_blkA m' p /\ gz_fpA RNG' p
    /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m' tp
    /\ DState.d_alloc_n d' <= DState.d_alloc_n d0 + 6.

  

  Definition skip_loop_stmtA (S : skip_siteA) : Prop :=
    forall (n f : nat) (p SP lo B : Z) (g : gzst) (d : DSA) (st : PStateA) (L : alayout) (RNG : footprint)
           (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 raC : word) (F : bvmap 5 word) (fc : bv 32)
           (fr : list cell) (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop),
      skip_piecesA S ->
       
      bv_unsigned (wz (ss_retf S)) mod 2 = 0 -> bv_unsigned (wz (ss_rete S)) mod 2 = 0 ->
      (GzReadM.GZ_RD_FUEL <= f)%nat -> GzReadSkipNx.skip_nx f n g (ZHooksS.gs0 d) -> 0 < gz_skip g ->
      ss_fr S p fr -> Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size fr) <= ss_fs S ->
      call_preA DSK TSK L RNG m st d LB LBL FK raC (wz (SP - ss_fs S)) tp fc lo B ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      skip_hinvA g d ->
      sk_st_preA (ss_fs S) p m RNG SP lo fr ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      In (ss_str S, GzReadM.msg_unexpected_eof) RoLitSAU.gz_ro_lits ->
       
      (forall (R : sregsA) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32) (RNG' : footprint)
              (g' : gzst) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
         R = ss_loop S p x1 x2 \/ R = ss_tail S p x1 x2 ->
         skip_postA (ss_fs S) SP tp L RNG LB LBL FK lo B p fr m d g st' d' m' LBL' fc' RNG' g' -> gz_skip g' = 0 ->
         evtF psegsAUS RNG' (Q ((0, g'), d') st' RNG')
           (sk_msA (ss_fs S) R (ss_done S) ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc'
              m' SP)) ->
       
      (forall (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32) (RNG' : footprint) (g' : gzst)
              (ms' : machine_state),
         skip_postA (ss_fs S) SP tp L RNG LB LBL FK lo B p fr m d g st' d' m' LBL' fc' RNG' g' -> gz_have g' = 0 ->
         (ss_fail S p x1 x2 gp tp m' SP ms' /\ ms_fcsr ms' = fc') ->
         evtF psegsAUS RNG' (Q ((-1, g'), d') st' RNG') ms') ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
           (fun hk => GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                        n f g) d) st Q
        (sk_msA (ss_fs S) (ss_loop S p x1 x2) (ss_head S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
           SP).
End Loop.
