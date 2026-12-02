(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzWriteSAU ShadowA GzHandleSAU GzVprintfSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzWriteDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_pop_arg F_printf_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation GZ_OFF_MAX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_OFF_MAX.
#[local] Abbreviation va_areaA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_pop_arg.va_area.
#[local] Abbreviation STATIC_SPLIT_A := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_iface.STATIC_SPLIT.
#[local] Abbreviation ssp_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells.
#[local] Abbreviation pargA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg.

 
Definition gzv_bodyA {G} (hk : ZHooksS.gzhooks G) (g0 : gzst) (out : list Z) (r : Z) : ZIface.SM G (Z * gzst) :=
  let g := if gz_avail_in g0 =? 0 then gz_set_next_in (GpBuf 0) g0 else g0 in
  let off := gzv_off (gz_next_in g) + gz_avail_in g in
  let n := gz_size g in
  let bs1 := gzv_splice (gzv_inb g) (off + n - 1) [0] in
  let k := Z.min r (n - 1) in
  let bs2 := gzv_splice bs1 off (firstn (Z.to_nat k) out ++ [0]) in
  let g := gzv_set_inb bs2 g in
  if (r =? 0) || (r <? 0) || (n <=? r) || negb (nth (Z.to_nat (off + n - 1)) bs2 0 =? 0)
  then ZIface.sret (0, g)
  else gzv_tail hk g r.



Definition gzv_msA (off p : Z) (rax sp gp tp t0 t1 t2 w1 a0 a1 a2 a3 a4 a5 a6 a7 w2 w3 s4 s6 s7 s11 t3 t4 t5 t6 : word)
    (F1 : bvmap 5 word) (fc1 : bv 32) (m1 : mem) : machine_state :=
  MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp t0 t1 t2 (Z_to_bv 64 (ShadowA.shadow_of (p + 120))) w1 a0 a1 a2 a3 a4 a5 a6 a7 w2 w3
          s4 (Z_to_bv 64 (p + 40)) s6 s7 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 ShadowA.SHB)
          (Z_to_bv 64 (ShadowA.shadow_of (p + 40))) s11 t3 t4 t5 t6)
     F1 (Z_to_bv 64 (AddrAUS.f_gzvprintf + off)) fc1 None m1 (seg_rom psegsAUS).

Section GzVprintfPhasesA.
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
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
  Variable str_out : Z -> Z -> Prop.
  Variables (GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A : Z).
   
  Variable FOK : list Z -> list pargA -> list Z -> Z -> Prop.

  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Notation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Notation ahandleA := (GzWriteSAU.gz_ahandleAU gz_defrep gz_infrep gz_rhinv).
  #[local] Notation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Notation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Notation lpinA := (GzCallAU.gz_locale_pinA psegsAUS LOCPS).
  #[local] Notation liftA := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).
  #[local] Notation gzfpA := GzStateBlkA.gzfpA.
  #[local] Notation STK := (GzVprintfSAU.GZVPRINTF_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                              GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A GZVACATE_DEPTH_A
                              AMEMMOVE_DEPTH_A ICVSN_DEPTH_A).
  #[local] Notation TICKS := GzVprintfSAU.GZVPRINTF_TICKS_A.
  #[local] Notation T_REST := (GzVprintfSAU.GZVACATE_TICKS_A + GzOpenS.GZERROR_TICKS).
  #[local] Notation args_vpA := (GzVprintfSAU.args_vpA sched_fp errno_addrA sys_fpA aclientS).
  #[local] Notation POST := (GzVprintfSAU.gzv_postA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
                              sys_fpA rt_cellsS glob_shzS gz_defrep gz_infrep gz_rhinv STK).

   
  Definition gzv_preA (ra sp tp a0 a1 a2 : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B A VA : Z)
      (fmt : list Z) (slots : list word) (args : list pargA) (ps : list (list Z)) (r : Z) (canary : word) : Prop :=
    GzVprintfSAU.GZV_SHZ_A AHEAPS glob_shzS
    /\ bv_unsigned a0 = p /\ 0 < p /\ a1 = Z_to_bv 64 A /\ a2 = Z_to_bv 64 VA
    /\ ahandleA m d LBL p g
    /\ (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX)
    /\ lpinA m tp
    /\ call_preA STK TICKS AL RNG m st d LB LBL FK ra sp tp fc lo B
    /\ bytes_at psegsAUS m A (F_fmt_fp_lib.zb fmt ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) fmt
    /\ 65536 <= A /\ A + Prelim.zlength fmt + 1 <= STATIC_SPLIT_A
    /\ (forall i, 0 <= i <= Prelim.zlength fmt -> seg_rom psegsAUS (Mem.wa (A + i)) <> None)
    /\ GzVprintfSAU.gzv_globA A (Prelim.zlength fmt + 1)
    /\ (forall x, A <= x < A + Prelim.zlength fmt + 1 -> ~ gzfpA (Lof d LBL) p g x)
    /\ va_areaA m VA slots /\ bv_unsigned sp <= VA
    /\ VA + 8 * Prelim.zlength slots <= ABase.al_top AL /\ VA + 8 * Prelim.zlength slots <= 2^47
    /\ (forall x, VA <= x < VA + 8 * Prelim.zlength slots -> ~ xsysA tp x)
    /\ args_vpA m (Lof d LBL) p g (GzCallAU.gz_blocksA LB LBL FK) sp tp slots args
    /\ FOK fmt args (concat ps) r
    /\ gz_pos g + gz_skip g + gz_have g + r <= GZ_OFF_MAX
    /\ ssp_cellsA m canary
    /\ str_out GzVprintfSAU.STALL_SA (Prelim.zlength STALL_MSG + 1).

  

  Definition gzv_midA (ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (AL : alayout) (RNG : footprint)
      (m : mem) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B A VA : Z)
      (fmt : list Z) (slots : list word) (args : list pargA) (r : Z) (T1 : Z)
      (m1 : mem) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32) (RNG1 : footprint) : Prop :=
    let X1 := fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d1 LBL1) p g1 a in
     
    (exists j : list byte, rw_cells psegsAUS m1 (bv_unsigned sp - 128)
        [CB 24%nat j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    /\ stk psegsAUS m1 lo (bv_unsigned sp - 128)
     
    /\ whandleA m1 d1 LBL1 p g1 /\ gz_size g1 <> 0
     
    /\ call_postA STK sp tp AL RNG LB LBL FK X1 lo m st1 d1 m1 LBL1 fc1 B RNG1
    /\ GzCallAU.gz_bkeepA d d1 LBL X1 /\ GzCallAU.gz_lkeepA d d1 LBL LBL1
     
    /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
    /\ call_preA STK T1 AL RNG1 m1 st1 d1 LB LBL1 FK ra sp tp fc1 lo B
    /\ lpinA m1 tp
     
    /\ bytes_at psegsAUS m1 A (F_fmt_fp_lib.zb fmt ++ [Z_to_bv 8 0])
    /\ va_areaA m1 VA slots
    /\ args_vpA m1 (Lof d1 LBL1) p g1 (GzCallAU.gz_blocksA LB LBL FK) sp tp slots args
    /\ (exists canary' : word, ssp_cellsA m1 canary')
     
    /\ gz_pos g1 + gz_skip g1 + gz_have g1 + r <= GZ_OFF_MAX
     
    /\ (forall a, gzfpA (Lof d1 LBL1) p g1 a ->
          gzfpA (Lof d LBL) p g a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp) a)
     
    /\ DState.d_alloc_n d <= DState.d_alloc_n d1
     
    /\ GzHandleSAU.gz_blkA m1 p.

   
  Definition gzv_saved_avail (m : mem) (sp : word) (p : Z) : Prop :=
    rw_cells psegsAUS m (bv_unsigned sp - 112) [C8 (Z_to_bv 64 (p + 144))].

   
  Definition gzv_head_stmtA : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
           (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list pargA) (ps : list (list Z)) (r : Z)
           (canary : word),
      gzv_preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary ->
      (forall (rax u0 u1 u2 c0 c1 c2 c3 c4 c7 w4 w11 u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m1 : mem)
              (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (RNG1 : footprint),
         gzv_midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
           T_REST m1 st1 d1 LBL1 g1 fc1 RNG1 ->
         gzv_saved_avail m1 sp p ->
         (gz_err g1 = 0 \/ gz_again g1 <> 0) ->
         ImplA.implMDA RNG1 (liftA (fun hk => gzv_bodyA hk g1 (concat ps) r) d1) st1
           (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
           (gzv_msA 0x2ec p rax sp gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 (Z_to_bv 64 (p + 144))
              w11 c7 a2 a1 w4 (Z_to_bv 64 (p + 136)) (Z_to_bv 64 (p + 48)) (Z_to_bv 64 (ShadowA.shadow_of (p + 136)))
              u3 u4 u5 u6 F1 fc1 m1)) ->
      ImplA.implMDA RNG (liftA (fun hk => gzvprintf_x hk g (concat ps) r) d) st
        (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzvprintf) fc None m (seg_rom psegsAUS)).

   
  Definition gzv_inlive (m2 : mem) (d2 : DSA) (LBL2 : list ablk3) (g2 : gzst) (r : Z) : Prop :=
    exists q, gz_next_in g2 = GpBuf q /\ 0 <= q /\ q + gz_avail_in g2 <= gz_size g2
      /\ q + gz_avail_in g2 + r <= 2 * gz_want g2
      /\ (forall b s k, gz_in g2 = Some (b, s) -> Lof d2 LBL2 b = Some k ->
            exists j1 j2, rw_cells psegsAUS m2 (LibBlkMapA.ab3_addr k)
              [CB (Z.to_nat q) j1;
               CB (Z.to_nat (gz_avail_in g2 + r)) (GzStateP.zbytes (gz_slice s q (q + gz_avail_in g2 + r)));
               CB (length s - Z.to_nat (q + gz_avail_in g2 + r)) j2]).

   
  Definition gzv_printf_stmtA : Prop :=
    forall (ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
           (FK : list ablock) (p : Z) (g : gzst)
           (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list pargA) (ps : list (list Z)) (r : Z)
           (canary : word)
           (rax u0 u1 u2 c0 c1 c2 c3 c4 c7 w4 w11 u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m1 : mem)
           (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (RNG1 : footprint),
      gzv_preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary ->
      gzv_midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
        T_REST m1 st1 d1 LBL1 g1 fc1 RNG1 ->
      gzv_saved_avail m1 sp p ->
      (gz_err g1 = 0 \/ gz_again g1 <> 0) ->
      (forall (rax' v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 x4 x6 v3 v4 v5 v6 : word) (F2 : bvmap 5 word) (fc2 : bv 32)
              (m2 : mem) (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (g2 : gzst) (RNG2 : footprint),
         gzv_midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
           T_REST m2 st2 d2 LBL2 g2 fc2 RNG2 ->
         gzv_saved_avail m2 sp p ->
         bv_unsigned e0 = r -> 0 < r -> r < gz_size g2 ->
         gzv_inlive m2 d2 LBL2 g2 r ->
         ImplA.implMDA RNG2 (liftA (fun hk => gzv_tail hk g2 r) d2) st2
           (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
           (gzv_msA 0x470 p rax' sp gp tp v0 v1 v2 a0 e0 e1 e2 e3 e4 e5 e6 e7 a2 a1 (Z_to_bv 64 (ShadowA.shadow_of (p + 144))) x6 x4 (Z_to_bv 64 (ShadowA.shadow_of (p + 136))) v3 v4 v5 v6 F2 fc2 m2)) ->
      ImplA.implMDA RNG1 (liftA (fun hk => gzv_bodyA hk g1 (concat ps) r) d1) st1
        (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (gzv_msA 0x2ec p rax sp gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 (Z_to_bv 64 (p + 144))
           w11 c7 a2 a1 w4 (Z_to_bv 64 (p + 136)) (Z_to_bv 64 (p + 48)) (Z_to_bv 64 (ShadowA.shadow_of (p + 136)))
           u3 u4 u5 u6 F1 fc1 m1).

   
  Definition gzv_tail_stmtA : Prop :=
    forall (ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
           (FK : list ablock) (p : Z) (g : gzst)
           (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list pargA) (ps : list (list Z)) (r : Z)
           (canary : word)
           (rax' v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 x4 x6 v3 v4 v5 v6 : word) (F2 : bvmap 5 word) (fc2 : bv 32)
           (m2 : mem) (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (g2 : gzst) (RNG2 : footprint),
      gzv_preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary ->
      gzv_midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
        T_REST m2 st2 d2 LBL2 g2 fc2 RNG2 ->
      gzv_saved_avail m2 sp p ->
      bv_unsigned e0 = r -> 0 < r -> r < gz_size g2 ->
      gzv_inlive m2 d2 LBL2 g2 r ->
      ImplA.implMDA RNG2 (liftA (fun hk => gzv_tail hk g2 r) d2) st2
        (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (gzv_msA 0x470 p rax' sp gp tp v0 v1 v2 a0 e0 e1 e2 e3 e4 e5 e6 e7 a2 a1 (Z_to_bv 64 (ShadowA.shadow_of (p + 144))) x6 x4 (Z_to_bv 64 (ShadowA.shadow_of (p + 136))) v3 v4 v5 v6 F2 fc2 m2).
End GzVprintfPhasesA.
