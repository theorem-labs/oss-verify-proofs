(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDriverInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAU.


From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzWriteDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU.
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
#[local] Abbreviation HIGHMEM_LO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO.
#[local] Abbreviation zbytes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes.

Section PinnedWriteAtAU.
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
   
  Variables (DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU : Z).
  Variables (MEMSET_DEPTH_AU MEMCPY_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU : Z).

   
  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Notation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Notation gzfpA := GzStateBlkA.gzfpA.
  #[local] Notation repA := (GzStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Notation whinvA := (GzCallAU.gz_whinvA psegsAUS).
  #[local] Notation str_keptA := (GzCallAU.gz_str_keptA sched_fp errno_addrA sys_fpA aclientS).
  #[local] Notation whinv_cA := (GzCallAU.gz_whinv_cA psegsAUS).
  #[local] Notation lpinA := (GzipRuntimePinAU.pin psegsAUS LOCPS).

   
  #[local] Notation gz_whandleAU := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Notation gz_whandle_cAU := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.gz_whandle_cAU gz_defrep gz_infrep).
  #[local] Notation gz_zero_zAU := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.gz_zero_zAU rc RESV).
  #[local] Notation gz_init_zAU := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.gz_init_zAU rc RESV).
  #[local] Notation gz_comp_zAU := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.gz_comp_zAU rc RESV).
  #[local] Notation gz_w_postAU := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.gz_w_postAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
    errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Notation gz_c_post_cAU := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.gz_c_post_cAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
    errno_addrA sys_fpA rt_cellsS glob_shzS gz_defrep gz_infrep).

   
  Definition zzero_atAU (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
      bv_unsigned a0 = p -> gz_whandleAU m d LBL p g -> 0 < gz_skip g ->
      gz_pos g + gz_skip g + gz_have g <= GZ_OFF_MAX ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      lpinA m tp ->
      call_preA D T AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_zero_zAU g d) st
        (gz_w_postAU D gz_whandleAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m
           RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_zero) fc None m (seg_rom psegsAUS)).

   
  Definition zcomp_atAU (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> gz_whandleAU m d LBL p g ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         0 < a /\ gz_avail_in g < 2 ^ 31
         /\ bytes_at psegsAUS m a (zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\ GzWrite_m.byte_list ext
         /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp a (gz_avail_in g)
         /\ TrampSysStmt2SAU.buf_asanA m RNG a (gz_avail_in g)
         /\ (forall x, a <= x < a + gz_avail_in g -> ~ gzfpA (Lof d LBL) p g x)) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      GzipDriverInputAU.origin glob_shzS aclientS AL g ->
      lpinA m tp ->
      call_preA D T AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_comp_zAU g ext flush d) st
        (gz_c_post_cAU D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_comp) fc None m (seg_rom psegsAUS)).

   
  Definition zcomp_atAU_bufs (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> gz_whandleAU m d LBL p g -> gz_size g <> 0 ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         0 < a /\ gz_avail_in g < 2 ^ 31
         /\ bytes_at psegsAUS m a (zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\ GzWrite_m.byte_list ext
         /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp a (gz_avail_in g)
         /\ TrampSysStmt2SAU.buf_asanA m RNG a (gz_avail_in g)
         /\ (forall x, a <= x < a + gz_avail_in g -> ~ gzfpA (Lof d LBL) p g x)) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      GzipDriverInputAU.origin glob_shzS aclientS AL g ->
      lpinA m tp ->
      call_preA D T AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_comp_zAU g ext flush d) st
        (gz_c_post_cAU D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_comp) fc None m (seg_rom psegsAUS)).

   
  Lemma zcomp_atAU_bufs_of : forall D T, zcomp_atAU D T -> zcomp_atAU_bufs D T.
  Proof.
    intros D T H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m AL RNG st d LB LBL FK p g flush ext lo B H0 H1 H2 H3 _ H5 H6 H7 H8 H9.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m AL RNG st d LB LBL FK p g flush ext lo B H0 H1 H2 H3 H5 H6 H7 H8 H9).
  Qed.

  

  Lemma zcomp_atAU_of_stmt :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PinnedWriteAU.gz_comp_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep aclientS
      DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU MEMSET_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU ->
    zcomp_atAU (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU MEMSET_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.GZCOMP_TICKS_AU.
  Proof.
    intros H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m AL RNG st d LB LBL FK p g flush ext lo B H0 H1 H2 H3 H4 H5 H6 H7 H8.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m AL RNG st d LB LBL FK p g flush ext lo B H0 H1 H2
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.gz_whandle_whandle_cAU gz_defrep gz_infrep m d LBL p g H3) H4 H5 H6 H7 H8).
  Qed.

   
  Lemma zzero_atAU_of_stmt :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PinnedWriteAU.gz_zero_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep
      DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU MEMSET_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU ->
    zzero_atAU (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.GZZERO_DEPTH_AU DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU MEMSET_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.GZZERO_TICKS_AU.
  Proof. intros H. exact H. Qed.
   
  Definition zinit_atAU (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
      bv_unsigned a0 = p -> gz_whandleAU m d LBL p g -> gz_size g = 0 ->
      2 * gz_want g <= ABase.AREQMAX ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      call_preA D T AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_init_zAU g d) st
        (gz_w_postAU D gz_whandleAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m
           RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_init) fc None m (seg_rom psegsAUS)).


   
  Lemma zinit_atAU_of_stmt :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.gz_init_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep
      DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU GZERROR_DEPTH_AU MEMSET_DEPTH_AU ->
    zinit_atAU (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU GZERROR_DEPTH_AU MEMSET_DEPTH_AU) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.GZINIT_TICKS_AU.
  Proof. intros H. exact H. Qed.

  

  Definition zcomp_at_cAU (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> gz_whandle_cAU m d LBL p g ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         0 < a /\ gz_avail_in g < 2 ^ 31
         /\ bytes_at psegsAUS m a (zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\ GzWrite_m.byte_list ext
         /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp a (gz_avail_in g)
         /\ TrampSysStmt2SAU.buf_asanA m RNG a (gz_avail_in g)
         /\ (forall x, a <= x < a + gz_avail_in g -> ~ gzfpA (Lof d LBL) p g x)) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      GzipDriverInputAU.origin glob_shzS aclientS AL g ->
      lpinA m tp ->
      call_preA D T AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_comp_zAU g ext flush d) st
        (gz_c_post_cAU D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_comp) fc None m (seg_rom psegsAUS)).

   
  Lemma zcomp_at_cAU_stmt :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PinnedWriteAU.gz_comp_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep aclientS
      DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU MEMSET_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU <->
    zcomp_at_cAU (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU MEMSET_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.GZCOMP_TICKS_AU.
  Proof. split; intro H; exact H. Qed.

   
  Lemma zcomp_atAU_of_c : forall D T, zcomp_at_cAU D T -> zcomp_atAU D T.
  Proof.
    intros D T H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m AL RNG st d LB LBL FK p g flush ext lo B H0 H1 H2 H3 H4 H5 H6 H7 H8.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m AL RNG st d LB LBL FK p g flush ext lo B H0 H1 H2
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteSAU.gz_whandle_whandle_cAU gz_defrep gz_infrep m d LBL p g H3)
             H4 H5 H6 H7 H8).
  Qed.

End PinnedWriteAtAU.
