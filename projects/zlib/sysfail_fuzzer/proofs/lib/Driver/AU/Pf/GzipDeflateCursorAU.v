(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
Import -(notations) DeflateApi2 GzHeader DeflateGz.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA FrameA.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDeflCallSAU.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation def_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks.
Local Notation gzd_cursorsA := GzDeflCallSAU.gzd_cursorsA.
Local Notation gzd_strm_rngsA := GzDeflCallSAU.gzd_strm_rngsA.
Local Notation gzd_slice_okA := GzDeflCallSAU.gzd_slice_okA.

 
Definition gzd_cv_winA (BL : N -> option ablk3) (pv : Z) (ds : deflate_state) (outp out_cap : Z) (a : Z) : Prop :=
  in_franges (gzd_strm_rngsA BL pv ds ++ [(outp, out_cap)]) a.
 
Definition gzd_cv_rwinA (BL : N -> option ablk3) (pv : Z) (ds : deflate_state) (a : Z) : Prop :=
  in_franges (gzd_strm_rngsA BL pv ds) a.

Section GzDeflCvSAU.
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
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
   
  Variables GZ_DEFLATE_STACK_SAU GZ_DEFLATERESET_STACK_SAU : Z.
   
  Local Notation fake_outS := FrameA.fake_out.

   
  Definition cpreA (D TICKS : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) : Prop :=
    @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
      errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B.
  Definition cpostA (D : Z) (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock)
      (X : Z -> Prop) (lo : Z) (m : mem) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32)
      (B : Z) (RNG' : footprint) : Prop :=
    @GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
      rt_cellsS glob_shzS D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.

  

  Definition gzd_cv_strmA (m : mem) (d : DSA) (LB LBL : list ablk3) (pv : Z) (z : zstrm) (ds : deflate_state)
      : Prop :=
    gz_defrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) pv z ds
    /\ (forall b blk, In b (def_blksS ds) -> LibBlkMapA.bmapA (DState.d_blocks d) LBL b = Some blk ->
          In blk (LB ++ LBL))
    /\ (exists k, In k (LB ++ LBL) /\ LibBlkMapA.ab3_addr k <= pv
                  /\ pv + 112 <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).

  

  Definition gz_deflate_cv_stmtSAU : Prop :=
    forall (L : alayout) (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
           (m : mem) (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo B TICKS pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state)
           (junk : list byte),
      let BL := LibBlkMapA.bmapA (DState.d_blocks d) LBL in
       
      gzd_cv_strmA m d LB LBL pv z ds -> GzDinvFacts.gz_dinv z ds -> ds_gzhead ds = 0 ->
       
      cpreA GZ_DEFLATE_STACK_SAU TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
       
      gzd_cursorsA m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsAUS m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegsAUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp ->
      (inb <> [] -> 0 < inp /\ AddrAUS.img_hi <= inp - 1) -> (inb <> [] -> 0 <= inp) ->
      AddrAUS.img_hi <= outp - 1 ->
      (inb <> [] -> inp + zlength inb <= 2^47) -> outp + out_cap <= 2^47 ->
      (inb <> [] -> (bv_unsigned sp <= inp - 1 \/ inp + zlength inb <= lo)) -> (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) ->
      (inb <> [] -> (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (gzd_strm_rngsA BL pv ds) a)) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ in_franges (gzd_strm_rngsA BL pv ds) a /\ (inb <> [] -> ~ (inp - 1 <= a < inp + zlength inb))) ->
      (inb <> [] -> (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (fake_outS L) a)) ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ in_franges (fake_outS L) a) ->
      (0 < zlength inb -> gzd_slice_okA RNG m inp (zlength inb)) -> (0 < out_cap -> gzd_slice_okA RNG m outp out_cap) ->
       
      (0 < out_cap -> exists k, In k (LB ++ LBL) /\ LibBlkMapA.ab3_addr k <= outp
                                /\ outp + out_cap <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
       
      Z_NO_FLUSH <= flush <= Z_BLOCK ->
      evtF psegsAUS RNG
        (fun ms' => let '(ds', zr) := deflate_gm gz_header_zero ds (mkZCall inb out_cap z) flush in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (junk' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
             /\ -2^31 <= zr_rc zr < 2^31
              
             /\ cpostA GZ_DEFLATE_STACK_SAU sp tp L RNG LB LBL FK (gzd_cv_winA BL pv ds outp out_cap) lo m st d m' LBL
                  fc' B RNG
              
             /\ gz_defrep m' BL pv (zr_strm zr) ds'
             /\ ds_gzhead ds' = 0
             /\ gzd_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                  (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
             /\ rw_cells psegsAUS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                          CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrAUS.f_deflate) fc None m (seg_rom psegsAUS)).

  

  Definition gz_deflateReset_cv_stmtSAU : Prop :=
    forall (L : alayout) (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
           (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo B TICKS pv ni ai no ao : Z) (z : zstrm) (ds : deflate_state),
      let BL := LibBlkMapA.bmapA (DState.d_blocks d) LBL in
      gzd_cv_strmA m d LB LBL pv z ds ->
      cpreA GZ_DEFLATERESET_STACK_SAU TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      gzd_cursorsA m pv ni ai no ao ->
      evtF psegsAUS RNG
        (fun ms' => let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegsAUS)
             /\ -2^31 <= zr_rc zr < 2^31
             /\ cpostA GZ_DEFLATERESET_STACK_SAU sp tp L RNG LB LBL FK (gzd_cv_rwinA BL pv ds) lo m st d m' LBL fc' B RNG
             /\ gz_defrep m' BL pv (zr_strm zr) ds' /\ gzd_cursorsA m' pv ni ai no ao)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS)).
End GzDeflCvSAU.
