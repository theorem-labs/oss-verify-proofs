(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead InflateCarDef GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
Import -(notations) ZIface InflateState GzHeader.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflCtx6a.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
#[local] Abbreviation psa_so := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation to_ablockS := GzCallA.to_ablockS.
#[local] Abbreviation bmapA := LibBlkMapA.bmapA.
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation inf_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks.

 
Definition GZI_UPW_MRA_SA : Z := AddrAS.f_updatewindow + 0xd8.

 
Definition gzi_cursorsA (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegsAS m (pv + AddrAS.o_z_stream__next_in) [C8 (wz ni)]
  /\ rw_cells psegsAS m (pv + AddrAS.o_z_stream__avail_in) [C4 (wz ai)]
  /\ rw_cells psegsAS m (pv + AddrAS.o_z_stream__next_out) [C8 (wz no)]
  /\ rw_cells psegsAS m (pv + AddrAS.o_z_stream__avail_out) [C4 (wz ao)].

 
Definition gzi_in_blocksA (LBk : list ablk3) (P n : Z) : Prop :=
  exists b, In b LBk /\ LibBlkMapA.ab3_addr b <= P /\ P + n <= LibBlkMapA.ab3_addr b + LibBlkMapA.ab3_size b.

 
Definition gzi_strm_ivlsA (BL : N -> option ablk3) (pv : Z) (ist : inflate_state) : list (Z * Z) :=
  (pv, pv + 112)
  :: flat_map (fun b => match BL b with
                        | Some blk => [(LibBlkMapA.ab3_addr blk, LibBlkMapA.ab3_addr blk + LibBlkMapA.ab3_size blk)]
                        | None => []
                        end) (inf_blksS ist).

 
Definition gzi_apartA (BL : N -> option ablk3) (pv : Z) (ist : inflate_state) (lo : Z) (sp : word) : Prop :=
  Forall (fun iv => fst iv >= bv_unsigned sp \/ snd iv <= lo) (gzi_strm_ivlsA BL pv ist).

 
Definition gzi_slice_okA (RNG : footprint) (m : mem) (A k : Z) : Prop :=
  forall P n, A <= P -> P + n <= A + k -> 0 < n ->
    shz psegsAS m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.

 
Definition gzi_strm_fpA (RNG : footprint) (m : mem) (BL : N -> option ablk3) (pv : Z) (ist : inflate_state) : Prop :=
  gzi_slice_okA RNG m pv 112
  /\ (forall b blk, In b (inf_blksS ist) -> BL b = Some blk ->
        gzi_slice_okA RNG m (LibBlkMapA.ab3_addr blk) (LibBlkMapA.ab3_size blk)).



Definition gzi_xA (BL : N -> option ablk3) (pv : Z) (ist : inflate_state) (outp ocap a : Z) : Prop :=
  (pv <= a < pv + 112) \/ GzStateBlkA.gz_blks_fpA BL (inf_blksS ist) a \/ (outp <= a < outp + ocap)
  \/ A_tmallocStmt.tm_XA a.

Section GzInflCallSA.
  Context {rc : runConstT}.
   
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
   
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
   
  Local Notation sm_freeS := FrameOccA.sm_free.
   
  Local Notation ck_tabs_shz0S := Ck6aStmt.ck_tabs_shz0.
   
  Definition GZ_INFLATE_STACK_SA : Z := InflCtx6a.IA_SAVE + 32 + InflCtx6a.IA_CSTK.

  

  Definition gzi_hook_preA (L : alayout) (RNG : footprint) (d : DSA) (s : PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m : mem) (ra sp tp : word) (fc : bv 32) (lo STK : Z) : Prop :=
    AHEAPa L RNG (psa_m s) (map to_ablockS (LB ++ LBL) ++ FK) m
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV
    /\ A_tmallocStmt.tmalloc_ciA CI
    /\ LibBlkMapA.lbl_relA (DState.d_blocks d) LBL /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m d
    /\ 0 <= DState.d_sched32 d < 2^32 /\ 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + 1 < 2^31
    /\ Forall (fun b => 0 <= b < 256) (DState.d_cfg d)
    /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
    /\ List.NoDup (map fst (DState.d_blocks d))
    /\ Mem.mem_inv psegsAS m /\ rt_cellsA m
    /\ stk psegsAS m lo (bv_unsigned sp) /\ ATOP + GzCallA.GZA_PAGE <= lo /\ HIGHMEM_LO <= lo
    /\ lo + STK <= bv_unsigned sp
    /\ bv_unsigned sp <= al_top L /\ bv_unsigned sp mod 16 = 0
    /\ stk_shz0 psegsAS m (bv_unsigned sp) STK
    /\ tp = wz RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ rng RNG lo (al_top L - lo)
    /\ rng RNG (shadow_of lo) (shadow_of (al_top L) - shadow_of lo)
    /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
    /\ rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo).

  

  Definition gzi_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DSA) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
      (lo pv inp outp out_cap : Z) (inb : list Z) (ist : inflate_state) (m : mem)
      (r : ((inflate_state * ZRet) * gz_header) * DSA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ir, _) := res in let '(ist', zr) := ir in
    ITreeAU2.fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc'
       
      /\ d' = DState.sd_alloc_n
                (DState.sd_blocks
                   (DState.sd_t d (DslZlibS.zt_set_errno (DState.d_t d) (DslZlibS.zt_errno (DState.d_t d'))))
                   (nb ++ DState.d_blocks d))
                (DState.d_alloc_n d')
      /\ (DslZlibS.zt_errno (DState.d_t d') = DslZlibS.zt_errno (DState.d_t d)
          \/ DslZlibS.zt_errno (DState.d_t d') = SysState.ENOMEM)
      /\ DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + 1
      /\ (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d')
      /\ List.NoDup (map fst nb)
       
      /\ LibBlkMapA.lbl_relA nb NL
      /\ AHEAPa L RNG' (psa_m s') (map to_ablockS (LB ++ NL ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d'
       
      /\ Mem.mem_inv psegsAS m' /\ rt_cellsA m'
      /\ rw_cells psegsAS m' A_tmallocStmt.tm_errno [C4 (wz (DslZlibS.zt_errno (DState.d_t d')))]
      /\ stk psegsAS m' lo (bv_unsigned sp) /\ stk_shz0 psegsAS m' (bv_unsigned sp) GZ_INFLATE_STACK_SA
       
      /\ A_hookStmt.hpresA CI (map to_ablockS (LB ++ LBL) ++ FK) (bv_unsigned sp)
           (gzi_xA (bmapA (DState.d_blocks d) LBL) pv ist outp out_cap) m m'
       
      /\ -2^31 <= zr_rc zr < 2^31
      /\ Permutation (map fst nb ++ inf_blksS ist) (inf_blksS ist')
      /\ gz_infrep m' (bmapA (nb ++ DState.d_blocks d) (NL ++ LBL)) pv (zr_strm zr) ist'
      /\ gzi_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
           (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegsAS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
      /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
      /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
      /\ InflateCarDef.CAR ist' /\ is_head ist' = 0 /\ InflateInvCall.UI ist'.

  

  Definition gz_inflate_stmtSA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DSA) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap : Z)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (junk : list byte),
       
      gzi_hook_preA L RNG d s LB LBL FK m ra sp tp fc lo GZ_INFLATE_STACK_SA ->
      bv_unsigned sp < 2^47 ->
       
      rw_cells psegsAS m A_tmallocStmt.tm_errno [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))] ->
       
      4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
      bv_unsigned sp + 16 < al_top L ->
      In [AMALLOC_PC] (al_U L) ->
      (exists CT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uchain m (al_top L) AMALLOC_PC
                    (bv_unsigned sp) (bv_unsigned s0)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.UDEPTH - 1) CT
         /\ In ([AMALLOC_PC; GZI_UPW_MRA_SA; bv_unsigned ra] ++ CT) (al_U L)) ->
      bv_unsigned s0 <> bv_unsigned sp + 8 ->
       
      uar_on psegsAS m -> shbase_ok psegsAS m ->
      sm_freeS L (map to_ablockS (LB ++ LBL) ++ FK) 0 ->
      AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (al_fake L) (al_fake L + AFake_iface.FAKESZ) ->
       
      gz_infrep m (bmapA (DState.d_blocks d) LBL) pv z ist ->
      pv mod 8 = 0 -> gzi_in_blocksA (LB ++ LBL) pv 112 ->
      gzi_apartA (bmapA (DState.d_blocks d) LBL) pv ist lo sp ->
      gzi_strm_fpA RNG m (bmapA (DState.d_blocks d) LBL) pv ist ->
      InflateCarDef.CAR ist -> is_head ist = 0 ->
       
      InflateInvCall.UI ist ->
      gzi_cursorsA m pv inp (zlength inb) outp out_cap ->
      

      bytes_at psegsAS m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> 0 < zlength inb -> zlength inb + 4 < 2^31 ->
      InflPadPlace.pad_place psegsAS m inp ->
      AddrAS.img_hi <= inp - 4 ->
      (inp + zlength inb <= lo \/ bv_unsigned sp <= inp - 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ (pv <= a < pv + 112) /\ ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (inf_blksS ist) a) ->
      (0 < zlength inb ->
         amem_rng inp (zlength inb)
         /\ gzi_in_blocksA (LB ++ LBL) inp (zlength inb)
         /\ gzi_slice_okA RNG m inp (zlength inb)) ->
       
      rw_cells psegsAS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp ->
      AddrAS.img_hi <= outp ->
      (outp + out_cap <= lo \/ bv_unsigned sp <= outp) -> rng RNG outp out_cap -> amem_rng outp out_cap ->
      (0 < out_cap ->
         amem_rng outp out_cap
         /\ gzi_in_blocksA (LB ++ LBL) outp out_cap
         /\ gzi_slice_okA RNG m outp out_cap) ->
      (forall a, outp <= a < outp + out_cap ->
         ~ (pv <= a < pv + 112) /\ ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (inf_blksS ist) a
         /\ ~ (inp - 4 <= a < inp + zlength inb) /\ ~ A_tmallocStmt.tm_XA a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + 112) /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blksS ist) /\ bmapA (DState.d_blocks d) LBL b = Some blk
                            /\ LibBlkMapA.ab3_addr blk < outp < LibBlkMapA.ab3_addr blk + LibBlkMapA.ab3_size blk)) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
       
      shz0 psegsAS m AddrAS.d_inflate__fixedtables__lenfix 2048 ->
      shz0 psegsAS m AddrAS.d_inflate__fixedtables__distfix 128 ->
      shz psegsAS m AddrAS.d_inflate__order 38 -> ck_tabs_shz0S m ->
      shz psegsAS m AddrAS.d_inflate_table__lbase 62 -> shz psegsAS m AddrAS.d_inflate_table__lext 62 ->
      shz0 psegsAS m AddrAS.d_inflate_table__dbase 64 -> shz0 psegsAS m AddrAS.d_inflate_table__dext 64 ->
      ImplA.implMDA RNG
        (ZHooksS.zliftZC (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_zc ZHooksD.G0
           (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush gz_header_zero) d) s
        (gzi_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK lo pv inp outp out_cap
           inb ist m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz AddrAS.f_inflate) fc None m (seg_rom psegsAS)).
End GzInflCallSA.
