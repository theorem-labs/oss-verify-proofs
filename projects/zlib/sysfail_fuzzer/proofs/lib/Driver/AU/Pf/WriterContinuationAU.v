(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAU PinnedSequenceAU LocPin0SAU LocPin0InstSAU NativeWriteSpecAU.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzWrite_m GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzLeafStateAU TrampSysStmt2SAU GzWriteDSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWritePf3AU GzWritePfAU GzWritePf2AU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation GZ_OFF_MAX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_OFF_MAX.
#[local] Abbreviation zbytes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes.
#[local] Abbreviation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInputOrigin.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Section WriterContinuationAU.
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

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Abbreviation w_postA :=
    (@GzWriteSAU.gz_w_postAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS).
  #[local] Abbreviation str_keptA := (GzCallAU.gz_str_keptA sched_fp errno_addrA sys_fpA aclientS).
  #[local] Abbreviation lpinA := (GzipRuntimePinAU.pin psegsAUS LOCPS).
  #[local] Abbreviation GZWD :=
    (GzWriteSAU.GZWRITE_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation liftAU := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).

  Definition wr_buf_zA (g : gzst) (src : list Z) (len : Z) :=
    liftAU (fun hk => GzWrite_m.wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (S (Z.to_nat (2 * len))))
                       g src len len).
  Definition wr_dir_mA (hk : ZHooksS.gzhooks ZHooksS.zgS) (g : gzst) (a : Z) (src : list Z) (len : Z) :=
    ZIface.sbind (if gz_avail_in g =? 0 then ZIface.sret (0, g)
                  else GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g GzWrite_m.ZW_NO_FLUSH)
      (fun rg => let '(r2, g) := rg in
                 if r2 =? -1 then ZIface.sret (0, g)
                 else GzWrite_m.wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len))
                        (gz_set_next_in (GpAt a) g) src len len).
  Definition wr_dir_zA (g : gzst) (a : Z) (src : list Z) (len : Z) :=
    liftAU (fun hk => wr_dir_mA hk g a src len).

  Lemma gz_write_m_partsA : forall (hk : ZHooksS.gzhooks ZHooksS.zgS) (g : gzst) (a : Z) (src : list Z) (len : Z),
    GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len =
    if len =? 0 then ZIface.sret (0, g)
    else ZIface.sbind (if gz_size g =? 0 then GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g else ZIface.sret (0, g))
           (fun rg => let '(r0, g) := rg in
              if r0 =? -1 then ZIface.sret (0, g)
              else ZIface.sbind (if gz_skip g =? 0 then ZIface.sret (0, g)
                                 else GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
                     (fun rg => let '(r1, g) := rg in
                        if r1 =? -1 then ZIface.sret (0, g)
                        else if len <? gz_size g
                             then GzWrite_m.wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                    (S (S (Z.to_nat (2 * len)))) g src len len
                             else wr_dir_mA hk g a src len)).
  Proof. intros hk g a src len. reflexivity. Qed.

  Definition wr_hullA (buf len : Z) : Prop :=
    buf < AddrAUS.img_hi ->
    buf + len <= AddrAUS.img_hi
    /\ forall a, 64 * (buf / 64) <= a < 64 * ((buf + len + 63) / 64) ->
         (forall (LBs : list ablock) (s : Z), aclientS LBs s (shadow_of a))
         \/ (forall mm : mem, glob_shzS mm -> Mem.wr_at psegsAUS mm (shadow_of a) 1).

  Definition wr_invA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (AL : alayout)
      (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
      (buf len : Z) (src : list Z) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32) : Prop :=
    
    call_preA GZWD GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B
    /\ lpinA m tp
    
    /\ mem_inv psegsAUS m1 /\ stk psegsAUS m1 lo (bv_unsigned sp - 160)
    
    /\ call_postA GZWD sp tp AL RNG LB LBL FK (GzStateBlkA.gzfpA (Lof d LBL) p g) lo m st1 d1 m1 LBL1 fc1 B RNG1
    /\ GzCallAU.gz_bkeepA d d1 LBL (GzStateBlkA.gzfpA (Lof d LBL) p g) /\ GzCallAU.gz_lkeepA d d1 LBL LBL1
    
    /\ whandleA m1 d1 LBL1 p g1 /\ gz_size g1 <> 0
    /\ lpinA m1 tp
    
    /\ DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 2 * GzWriteSAU.GZ_RUN_TICKS_AU
    
    /\ 0 < len < 2 ^ 31 /\ 0 < buf /\ len <= Z.of_nat (length src) /\ Forall (fun b => 0 <= b < 256) src
    /\ bytes_at psegsAUS m buf (zbytes (GzWrite_m.zfirst len src)) /\ bytes_at psegsAUS m1 buf (zbytes (GzWrite_m.zfirst len src))
    /\ str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len
    /\ TrampSysStmt2SAU.buf_asanA m1 RNG1 buf len
    /\ (forall x, buf <= x < buf + len -> ~ GzStateBlkA.gzfpA (Lof d LBL) p g x)
    /\ (forall x, buf <= x < buf + len -> ~ GzStateBlkA.gzfpA (Lof d1 LBL1) p g1 x)
    
    /\ gz_pos g1 + gz_skip g1 + gz_have g1 + len <= GZ_OFF_MAX
    
    /\ wr_hullA buf len
    
    /\ whandleA m d LBL p g
    
    /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
    
    /\ gz_self g1 = gz_self g
    /\ (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b)
    
    /\ TrampSysStmt2SAU.buf_asanA m RNG buf len.

  Definition wr_buf_stmtA : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (AL : alayout)
           (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
           (buf len : Z) (src : list Z) (lo B : Z)
           (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
           (w0 w8 : word)
           (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word) (F1 : bvmap 5 word),
      wr_invA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g buf len src lo B
        m1 RNG1 st1 d1 LBL1 g1 fc1 ->
      len < gz_size g1 ->
      rw_cells psegsAUS m1 (bv_unsigned sp - 160)
        (GzWritePf2AU.gzwu_frameC w0 w8 (wz SHB) (wz len) (wz (p + 40)) (wz (shadow_of p + 5)) (wz (p + 48))
           ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
      ImplA.implMDA RNG1 (wr_buf_zA g1 src len d1) st1
        (w_postA GZWD whandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (GzWritePfAU.gzwu_any x1 (bv_unsigned sp) gp tp x5 x6 x7 (wz (shadow_of p + 17)) (wz p) x10 x11 (wz (p+48)) x13 x14 x15 x16 x17
           (wz (shadow_of p+6)) (wz (p+144)) (wz SHB) (wz buf) x21 (wz (p+16)) (wz (p+136)) (wz (shadow_of p+18))
           (wz (shadow_of p+2)) (wz len) x28 x29 x30 x31 F1 GzWritePf2AU.GZWU_292 fc1 m1).

  Definition wr_dir_stmtA : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (AL : alayout)
           (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
           (buf len : Z) (src : list Z) (lo B : Z)
           (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
           (j j2 : list byte)
           (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x25 x28 x29 x30 x31 : word) (F1 : bvmap 5 word),
      wr_invA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g buf len src lo B
        m1 RNG1 st1 d1 LBL1 g1 fc1 ->
      gz_size g1 <= len -> GzipInputOrigin.permitted (Layout.al_fake AL) (Layout.al_fake AL+Fake.FAKESZ) buf len ->
      rw_cells psegsAUS m1 (bv_unsigned sp - 160)
        (GzWritePfAU.gzwu_frame j (wz (shadow_of p + 5)) j2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
      ImplA.implMDA RNG1 (wr_dir_zA g1 buf src len d1) st1
        (w_postA GZWD whandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (GzWritePfAU.gzwu_any x1 (bv_unsigned sp) gp tp x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz (p+40)) (wz (p+144))
           (wz SHB) (wz buf) x21 x22 (wz (p+136)) x23 x25 (wz len) x28 x29 x30 x31 F1 GzWritePf3AU.GZWU_648 fc1 m1).

  Definition wr_head_stmtA : Prop :=
    wr_buf_stmtA -> wr_dir_stmtA ->
    @NativeWriteSpecAU.gz_write_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep aclientS
      DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A MEMCPY_DEPTH_A
      STRERR_DEPTH_A ERRNO_DEPTH_A.
End WriterContinuationAU.
