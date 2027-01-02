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

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation def_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks.

 
Definition gzd_cursorsA (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegsAUS m (pv + AddrAUS.o_z_stream__next_in) [C8 (wz ni)]
  /\ rw_cells psegsAUS m (pv + AddrAUS.o_z_stream__avail_in) [C4 (wz ai)]
  /\ rw_cells psegsAUS m (pv + AddrAUS.o_z_stream__next_out) [C8 (wz no)]
  /\ rw_cells psegsAUS m (pv + AddrAUS.o_z_stream__avail_out) [C4 (wz ao)].

 
Definition gzd_strm_rngsA (BL : N -> option ablk3) (pv : Z) (ds : deflate_state) : list (Z * Z) :=
  (pv, 112) :: flat_map (fun b => match BL b with Some blk => [(LibBlkMapA.ab3_addr blk, LibBlkMapA.ab3_size blk)] | None => [] end)
                         (def_blksS ds).
Definition gzd_strm_ivlsA (BL : N -> option ablk3) (pv : Z) (ds : deflate_state) : list (Z * Z) :=
  map (fun r => (fst r, fst r + snd r)) (gzd_strm_rngsA BL pv ds).

 
Definition gzd_slice_okA (RNG : footprint) (m : mem) (A k : Z) : Prop :=
  forall P n, A <= P -> P + n <= A + k -> 0 < n ->
    shz psegsAUS m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.

Section GzDeflCallSAU.
  Context {rc : runConstT}.
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable RATPA : Z.
  

  Variable trees_tab_shzS : mem -> Prop.
  Local Notation dcfg_okS := DeflPremA.dcfg_okA.
  Variable ck_tabs_shz0S : mem -> Prop.
   
  Local Notation fake_outS := FrameA.fake_out.
  Local Notation fk_keep_outS := FrameA.fk_keep_out.
   
  Variables GZ_DEFLATE_STACK_SAU GZ_DEFLATERESET_STACK_SAU : Z.

  

  Definition gz_deflate_stmtSAU : Prop :=
    forall (L : alayout) (RNG : footprint) (st : astateA) (LBk : list ablock) (m : mem)
           (BL : N -> option ablk3) (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
       
      gz_defrep m BL pv z ds -> GzDinvFacts.gz_dinv z ds -> ds_gzhead ds = 0 ->
      (forall b blk, In b (def_blksS ds) -> BL b = Some blk -> In (GzCallAU.to_ablockS blk) LBk) ->
      (exists b, In b LBk /\ ab_addr b <= pv /\ pv + 112 <= ab_addr b + ab_size b) ->
       
      AHEAPS L RNG st LBk m -> AFake_iface.afake_rng L RNG ->
      amem_rng (al_fake L) AFake_iface.FAKESZ -> al_fake L mod 8 = 0 ->
       
      Mem.mem_inv psegsAUS m -> rt_cellsA m ->
      stk psegsAUS m lo (bv_unsigned sp) -> ATOP + GzCallAU.GZA_PAGE <= lo -> lo + GZ_DEFLATE_STACK_SAU <= bv_unsigned sp ->
      bv_unsigned sp <= al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegsAUS m (bv_unsigned sp) GZ_DEFLATE_STACK_SAU -> ShadowWrA.stk_shw psegsAUS m (bv_unsigned sp) GZ_DEFLATE_STACK_SAU ->
      tp = wz RATPA -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      trees_tab_shzS m -> dcfg_okS m -> ck_tabs_shz0S m ->
       
      AddrAUS.img_hi <= pv -> pv + 112 <= lo ->
      Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r) (gzd_strm_rngsA BL pv ds) ->
       
      gzd_cursorsA m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsAUS m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegsAUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp ->
       
      (inb <> [] -> 0 < inp /\ AddrAUS.img_hi <= inp - 1) -> 0 <= inp ->
      AddrAUS.img_hi <= outp - 1 ->
      inp + zlength inb <= 2^47 -> outp + out_cap <= 2^47 ->
      (bv_unsigned sp <= inp - 1 \/ inp + zlength inb <= lo) -> (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) ->
      (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (gzd_strm_rngsA BL pv ds) a) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ in_franges (gzd_strm_rngsA BL pv ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
      (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (fake_outS L) a) ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ in_franges (fake_outS L) a) ->
      (0 < zlength inb -> gzd_slice_okA RNG m inp (zlength inb)) -> (0 < out_cap -> gzd_slice_okA RNG m outp out_cap) ->
       
      rng RNG lo (al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (al_top L) - shadow_of lo) ->
      rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
       
      Z_NO_FLUSH <= flush <= Z_BLOCK ->
      evtF psegsAUS RNG
        (fun ms' => let '(ds', zr) := deflate_gm gz_header_zero ds (mkZCall inb out_cap z) flush in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (junk' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
              
             /\ agree_out (gzd_strm_rngsA BL pv ds ++ [(outp, out_cap); (bv_unsigned sp - GZ_DEFLATE_STACK_SAU, GZ_DEFLATE_STACK_SAU)]
                           ++ fake_outS L) m m'
             /\ fk_keep_outS (gzd_strm_rngsA BL pv ds ++ [(outp, out_cap)]) LBk m m'
             /\ (forall x : word, m x <> None -> m' x <> None)
             /\ Mem.mem_inv psegsAUS m' /\ rt_cellsA m' /\ stk psegsAUS m' lo (bv_unsigned sp)
             /\ stk_shz0 psegsAUS m' (bv_unsigned sp) GZ_DEFLATE_STACK_SAU /\ AHEAPS L RNG st LBk m'
              
             /\ trees_tab_shzS m' /\ dcfg_okS m' /\ ck_tabs_shz0S m'
              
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

  

  Definition gzd_preA (m : mem) (lo : Z) (sp ra : word) (fc : bv 32) (STK : Z) : Prop :=
    Mem.mem_inv psegsAUS m /\ rt_cellsA m /\ stk psegsAUS m lo (bv_unsigned sp) /\ lo + STK <= bv_unsigned sp
    /\ AddrAUS.img_hi <= lo /\ HIGHMEM_LO <= lo /\ bv_unsigned sp <= 2 ^ 47 /\ bv_unsigned sp mod 16 = 0
    /\ stk_shz0 psegsAUS m (bv_unsigned sp) STK
    /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc.
   
  Definition gzd_stk_apartA (BL : N -> option ablk3) (pv : Z) (ds : deflate_state) (lo : Z) (sp : word) : Prop :=
    Forall (fun iv => fst iv >= bv_unsigned sp \/ snd iv <= lo) (gzd_strm_ivlsA BL pv ds).
   
  Definition gzd_fpA (RNG : footprint) (m : mem) (BL : N -> option ablk3) (pv : Z) (ds : deflate_state) (sp : word)
      (STK : Z) : Prop :=
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo)
    /\ rng RNG (bv_unsigned sp - STK) STK
    /\ gzd_slice_okA RNG m pv 112
    /\ (forall b blk, In b (def_blksS ds) -> BL b = Some blk ->
          gzd_slice_okA RNG m (LibBlkMapA.ab3_addr blk) (LibBlkMapA.ab3_size blk)).
  

  Definition gzd_retA (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
      (W : list (Z * Z)) (STK : Z) (m : mem) (rcv : Z) (P : mem -> Prop) (ms' : machine_state) : Prop :=
    exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ munch (W ++ [(lo, bv_unsigned sp)]) m m' /\ wmono psegsAUS m m' /\ Mem.mem_inv psegsAUS m' /\ rt_cellsA m'
      /\ stk psegsAUS m' lo (bv_unsigned sp) /\ stk_shz0 psegsAUS m' (bv_unsigned sp) STK
      /\ P m'.

  

  Definition gz_deflateReset_stmtSAU : Prop :=
    forall (RNG : footprint) (BL : N -> option ablk3) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv ni ai no ao : Z) (z : zstrm) (ds : deflate_state),
      gz_defrep m BL pv z ds -> gzd_preA m lo sp ra fc GZ_DEFLATERESET_STACK_SAU ->
      gzd_stk_apartA BL pv ds lo sp -> gzd_fpA RNG m BL pv ds sp GZ_DEFLATERESET_STACK_SAU ->
      dcfg_okS m ->
      gzd_cursorsA m pv ni ai no ao ->
      evtF psegsAUS RNG
        (fun ms' => let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
           gzd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (gzd_strm_ivlsA BL pv ds)
             GZ_DEFLATERESET_STACK_SAU m (zr_rc zr)
             (fun m' => gz_defrep m' BL pv (zr_strm zr) ds' /\ gzd_cursorsA m' pv ni ai no ao) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS)).
End GzDeflCallSAU.
