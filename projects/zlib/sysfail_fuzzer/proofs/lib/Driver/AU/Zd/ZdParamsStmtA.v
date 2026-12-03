(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
#[local] Abbreviation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
Definition A_DEFLATEPARAMS : Z := AddrAUS.f_deflateParams.
Definition PARAMS_STACK_A : Z := 112 + 45056.
Definition fake_ivlsA (AL : alayout) : list (Z * Z) :=
  [(al_fake AL, al_fake AL + FAKESZ); (shadow_of (al_fake AL), shadow_of (al_fake AL) + FAKESZ / 8)].
Definition fake_apartA (AL : alayout) (A n : Z) : Prop := A + n <= al_fake AL \/ al_fake AL + FAKESZ <= A.
Definition strm_rngsA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) : list (Z * Z) :=
  (pv, 112) :: flat_map (fun b => match L b with Some blk => [(snd (fst blk), snd blk)] | None => [] end)
                         (LibRepA.def_blksA ds).
Section ZdParamsStmtA.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
#[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
Definition deflateParams_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (LA : list ablk3) (t : DslZlibS.zt) (m : mem)
         (AL : alayout) (st : AsanCtrl.astate) (LBk : list ablock)
         (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv level strategy outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
    ZdRepA.srep_defA m L HA pv z ds -> ZtRepA.trepA m t LA HA ->
    ZdStmtA.zd_preA m lo sp ra fc PARAMS_STACK_A -> ZdStmtA.stk_apartA L pv ds lo sp ->
    ZdStmtA.zd_fpA RNG m L pv ds sp PARAMS_STACK_A -> DeflPremA.dcfg_okA m ->
    ZdDeflRepA.zs_cursorsA m pv 0 0 outp out_cap ->
    rw_cells psegsAUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp ->
    AddrAUS.img_hi <= outp -> (outp + out_cap <= lo \/ bv_unsigned sp <= outp) ->
    amem_rng outp (Z.max 1 out_cap) ->
    (forall a, outp - 1 <= a < outp + out_cap ->
               ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) ->
    ZdStmtA.slice_okA RNG m outp (Z.max 1 out_cap) ->
    -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
    (ZArmsD.dslp_params_flush ds level strategy = false
     \/ ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds 0 out_cap Z_BLOCK = false) ->
    ZArmsD.dslp_params_d2 ds level strategy = false ->
    ZArmsD.dslp_params_c1 ds level strategy = false ->
    (forall m' : mem, munch (ZdStmtA.strm_ivlsA L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
       wmono psegsAUS m m' -> ZtRepA.trepA m' t LA HA) ->
    DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ->
    (ds_gzhead ds <> 0 ->
       (forall l, gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
       /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
       /\ (forall l, gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l ->
                     Z.land (gzh_extra_len (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds))) 65535
                     <= ZIface.zlength l)) ->
    (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
    AHEAPa AL RNG st LBk m ->
    (forall b, In b LBk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab_addr b) (ab_addr b + ab_size b)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng AL RNG ->
    amem_rng (al_fake AL) FAKESZ -> al_fake AL mod 8 = 0 ->
    bv_unsigned sp <= al_top AL -> ATOP + 4096 <= lo -> tp = Z_to_bv 64 RTlsA.RATP_A ->
    rng RNG lo (al_top AL - lo) -> rng RNG (shadow_of lo) (shadow_of (al_top AL) - shadow_of lo) ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
    ShadowWrA.stk_shw psegsAUS m (bv_unsigned sp) PARAMS_STACK_A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.trees_tab_shz m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
    (exists b, In b LBk /\ ab_addr b <= pv /\ pv + 112 <= ab_addr b + ab_size b) ->
    (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk ->
       In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock blk) LBk) ->
    fake_apartA AL pv 112 ->
    (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> fake_apartA AL (snd (fst blk)) (snd blk)) ->
    (out_cap = 0 \/ exists b, In b LBk /\ ab_addr b <= outp /\ outp + out_cap <= ab_addr b + ab_size b) ->
    (forall a, outp - 1 <= a < outp + out_cap ->
               ~ MemRel.in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out AL) a) ->
    (forall blk, In blk LA -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock blk) LBk) ->
    (forall blk, In blk LA -> fake_apartA AL (snd (fst blk)) (snd blk)) ->
    (ds_gzhead ds <> 0 -> In (ds_gzhead ds) (map fst (DslZlibS.zt_heads t))) ->
    evtF psegsAUS RNG
      (fun ms' => let '(ds', zr) := DeflateGz.deflateParams_pm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds
                                      {| zc_input := []; zc_avail_out := out_cap; zc_strm := z |} level strategy in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (ZdStmtA.strm_ivlsA L pv ds ++ [(outp, outp + out_cap)] ++ fake_ivlsA AL) PARAMS_STACK_A m (zr_rc zr)
           (fun m' => ZdRepA.srep_defA m' L HA pv (zr_strm zr) ds'
                      /\ ZdDeflRepA.zs_cursorsA m' pv 0 0 (outp + Z.of_nat (length (zr_output zr)))
                                                (out_cap - Z.of_nat (length (zr_output zr)))
                      /\ (exists junk', rw_cells psegsAUS m' outp
                                          [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                           CB (Z.to_nat (out_cap - Z.of_nat (length (zr_output zr)))) junk'])
                      /\ Z.of_nat (length (zr_output zr)) <= out_cap /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                      /\ DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds'
                      /\ AHEAPa AL RNG st LBk m'
                      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep_out
                           (strm_rngsA L pv ds ++ [(outp, out_cap)]) LBk m m') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATEPARAMS) fc None m (seg_rom psegsAUS)).
End ZdParamsStmtA.
