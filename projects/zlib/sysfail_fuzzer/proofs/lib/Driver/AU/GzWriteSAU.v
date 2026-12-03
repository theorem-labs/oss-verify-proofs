(* SPDX-License-Identifier: MIT *)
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

 
Definition sext32uAU (len : Z) : Z := if len <? 2 ^ 31 then len else len + (2 ^ 64 - 2 ^ 32).



Definition GZINIT_TICKS_AU : Z := 8.
Definition GZCOMP_TICKS_AU : Z := 8.
Definition GZ_RUN_TICKS_AU : Z := 8.
Definition GZZERO_TICKS_AU : Z := GZ_RUN_TICKS_AU + Z.max GZINIT_TICKS_AU GZCOMP_TICKS_AU.
Definition GZWRITE_TICKS_AU : Z := GZ_RUN_TICKS_AU + Z.max GZINIT_TICKS_AU (Z.max GZZERO_TICKS_AU GZCOMP_TICKS_AU).
Definition GZWRITEF_TICKS_AU : Z := GZ_RUN_TICKS_AU + GZWRITE_TICKS_AU.

Lemma ticks_values_AU : GZZERO_TICKS_AU = 16 /\ GZWRITE_TICKS_AU = 24 /\ GZWRITEF_TICKS_AU = 32.
Proof.
  unfold GZZERO_TICKS_AU, GZWRITE_TICKS_AU, GZWRITEF_TICKS_AU, GZ_RUN_TICKS_AU, GZINIT_TICKS_AU, GZCOMP_TICKS_AU.
  repeat split; reflexivity.
Qed.

Section GzWriteAU.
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

  

  Definition GZINIT_DEPTH_AU : Z :=
    GZINIT_FRAME_AU + Z.max (Z.max TMALLOC_DEPTH_AU FREE_DEPTH_AU) (Z.max GZERROR_DEPTH_AU (Z.max DEFL_DEPTH_AU MEMSET_DEPTH_AU)).
  Definition GZCOMP_CALLEES_AU : Z :=
    Z.max (Z.max GZINIT_DEPTH_AU TSWRITE_DEPTH_AU)
          (Z.max DEFL_DEPTH_AU (Z.max GZERROR_DEPTH_AU (Z.max STRERR_DEPTH_AU ERRNO_DEPTH_AU))).
  Definition GZCOMP_NOREC_DEPTH_AU : Z := GZCOMP_FRAME_AU + GZCOMP_CALLEES_AU.
  Definition GZCOMP_DEPTH_AU : Z := GZCOMP_FRAME_AU + Z.max GZCOMP_NOREC_DEPTH_AU GZCOMP_CALLEES_AU.
  Definition GZZERO_DEPTH_AU : Z := GZZERO_FRAME_AU + Z.max (Z.max GZINIT_DEPTH_AU GZCOMP_DEPTH_AU) MEMSET_DEPTH_AU.
  Definition GZWRITE_DEPTH_AU : Z :=
    GZWRITE_FRAME_AU + Z.max (Z.max GZINIT_DEPTH_AU GZZERO_DEPTH_AU) (Z.max MEMCPY_DEPTH_AU GZCOMP_DEPTH_AU).
  Definition GZWRITEF_DEPTH_AU : Z := GZWRITEF_FRAME_AU + Z.max GZERROR_DEPTH_AU GZWRITE_DEPTH_AU.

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
  #[local] Notation lpinA := (GzCallAU.gz_locale_pinA psegsAUS LOCPS).

   
  Definition gz_whandleAU (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst) : Prop :=
    gz_mode g = GZ_WRITE /\ repA m (Lof d LBL) p g /\ gz_have g = 0
    /\ whinvA m (Lof d LBL) p g /\ GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL.
  

  Definition gz_whandle_cAU (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst) : Prop :=
    gz_mode g = GZ_WRITE /\ repA m (Lof d LBL) p g /\ gz_have g = 0
    /\ whinv_cA m (Lof d LBL) p g /\ GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL.
  Definition gz_ahandleAU (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst) : Prop :=
    GzStateAU.gz_handle_invA gz_defrep gz_infrep gz_rhinv whinvA m (Lof d LBL) p g
    /\ GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL.

   
  #[local] Notation liftAU := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).
  Definition gz_init_zAU (g : gzst) :=
    liftAU (fun hk => GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g).
  Definition gz_comp_zAU (g : gzst) (ext : list Z) (flush : Z) :=
    liftAU (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
  Definition gz_zero_zAU (g : gzst) :=
    liftAU (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
  Definition gz_write_zAU (g : gzst) (a : Z) (src : list Z) (len : Z) :=
    liftAU (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
  Definition gzwrite_zAU (g : gzst) (a : Z) (src : list Z) (len : Z) :=
    liftAU (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).

  

  Definition gz_w_postAU (D : Z) (HP : mem -> DSA -> list ablk3 -> Z -> gzst -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (AL : alayout) (LB LBL : list ablk3)
      (FK : list ablock) (lo B p : Z) (m : mem) (RNG : footprint) (g : gzst) (d : DSA)
      : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ call_postA D sp tp AL RNG LB LBL FK (gzfpA (Lof d LBL) p g) lo m st' d' m' LBL' fc' B RNG'
      /\ GzCallAU.gz_bkeepA d d' LBL (gzfpA (Lof d LBL) p g)
      /\ GzCallAU.gz_lkeepA d d' LBL LBL'
      /\ HP m' d' LBL' p g'.

   
  Definition gz_bufkeepAU (L L' : N -> option ablk3) (g g1 : gzst) : Prop :=
    (forall b s, gz_in g = Some (b, s) -> exists s1, gz_in g1 = Some (b, s1) /\ L' b = L b)
    /\ (forall b s, gz_out g = Some (b, s) -> exists s1, gz_out g1 = Some (b, s1) /\ L' b = L b).

   
  Definition in_bytes_keptAU (L : N -> option ablk3) (g : gzst) (m m' : mem) : Prop :=
    forall (b : N) (s : list Z) (k : ablk3) (a : Z), gz_in g = Some (b, s) -> L b = Some k ->
      LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
      m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).

   
  Definition gz_c_postAU (D : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (AL : alayout)
      (LB LBL : list ablk3) (FK : list ablock) (lo B p : Z) (m : mem) (RNG : footprint) (g : gzst) (d : DSA)
      : (Z * gzst * list Z) * DSA -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '((r, g', _), d') := res in
      gz_w_postAU D
        (fun m1 d1 LBL1 p1 g1 => gz_whandleAU m1 d1 LBL1 p1 g1 /\ gz_bufkeepAU (Lof d LBL) (Lof d1 LBL1) g g1)
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d ((r, g'), d') st' RNG' ms'.

  

  Definition gz_c_post_cAU (D : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (AL : alayout)
      (LB LBL : list ablk3) (FK : list ablock) (lo B p : Z) (m : mem) (RNG : footprint) (g : gzst) (d : DSA)
      : (Z * gzst * list Z) * DSA -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '((r, g', _), d') := res in
      gz_w_postAU D
        (fun m1 d1 LBL1 p1 g1 => gz_whandle_cAU m1 d1 LBL1 p1 g1 /\ gz_bufkeepAU (Lof d LBL) (Lof d1 LBL1) g g1
                                 /\ (gz_whandleAU m d LBL p g -> gz_whandleAU m1 d1 LBL1 p1 g1)
                                 /\ gz_avail_in g1 <= gz_avail_in g
                                 /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 ->
                                       exists q1, gz_next_in g1 = GpBuf q1)
                                 /\ in_bytes_keptAU (Lof d LBL) g m m1)
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d ((r, g'), d') st' RNG' ms'.

   
  Definition gz_init_stmtAU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
      bv_unsigned a0 = p -> gz_whandleAU m d LBL p g -> gz_size g = 0 ->
      2 * gz_want g <= ABase.AREQMAX ->
      lpinA m tp ->
      call_preA GZINIT_DEPTH_AU GZINIT_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_init_zAU g d) st
        (gz_w_postAU GZINIT_DEPTH_AU gz_whandleAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m
           RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_init) fc None m (seg_rom psegsAUS)).

   
  Definition gz_comp_stmtAU : Prop :=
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
      lpinA m tp ->
      call_preA GZCOMP_DEPTH_AU GZCOMP_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_comp_zAU g ext flush d) st
        (gz_c_post_cAU GZCOMP_DEPTH_AU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_comp) fc None m (seg_rom psegsAUS)).

   
  Definition gz_zero_stmtAU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
      bv_unsigned a0 = p -> gz_whandleAU m d LBL p g -> 0 < gz_skip g ->
      gz_pos g + gz_skip g + gz_have g <= GZ_OFF_MAX ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      lpinA m tp ->
      call_preA GZZERO_DEPTH_AU GZZERO_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_zero_zAU g d) st
        (gz_w_postAU GZZERO_DEPTH_AU gz_whandleAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m
           RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_zero) fc None m (seg_rom psegsAUS)).

  

  Definition gz_write_stmtAU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_unsigned a1 = buf -> bv_unsigned a2 = len -> 0 <= len < 2 ^ 31 ->
      (0 < len -> 0 < buf) ->
      gz_whandleAU m d LBL p g ->
      gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX ->
      bytes_at psegsAUS m buf (zbytes src) -> len <= Z.of_nat (length src) -> Forall (fun b => 0 <= b < 256) src ->
      str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len ->
      (buf < AddrAUS.img_hi ->
       buf + len <= AddrAUS.img_hi
       /\ forall a, 64 * (buf / 64) <= a < 64 * ((buf + len + 63) / 64) ->
            (forall (LBs : list ablock) (s : Z),
               aclientS LBs s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))
            \/ (forall mm : mem, glob_shzS mm ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS mm
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a) 1)) ->
      TrampSysStmt2SAU.buf_asanA m RNG buf len ->
      (forall x, buf <= x < buf + len -> ~ gzfpA (Lof d LBL) p g x) ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      lpinA m tp ->
      call_preA GZWRITE_DEPTH_AU GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_write_zAU g buf src len d) st
        (gz_w_postAU GZWRITE_DEPTH_AU gz_whandleAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p
           m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_write) fc None m (seg_rom psegsAUS)).

   
  Definition gzwrite_stmtAU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> bv_unsigned a1 = buf -> 0 <= len < 2 ^ 32 -> bv_unsigned a2 = sext32uAU len ->
      gz_ahandleAU m d LBL p g ->
      (gz_mode g = GZ_WRITE -> 0 < len < 2 ^ 31 ->
         0 < buf /\ bytes_at psegsAUS m buf (zbytes src) /\ Z.of_nat (length src) = len /\ Forall (fun b => 0 <= b < 256) src
         /\ str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len
         /\ (buf < AddrAUS.img_hi ->
             buf + len <= AddrAUS.img_hi
             /\ forall a, 64 * (buf / 64) <= a < 64 * ((buf + len + 63) / 64) ->
                  (forall (LBs : list ablock) (s : Z),
                     aclientS LBs s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))
                  \/ (forall mm : mem, glob_shzS mm ->
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS mm
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a) 1))
         /\ TrampSysStmt2SAU.buf_asanA m RNG buf len
         /\ (forall x, buf <= x < buf + len -> ~ gzfpA (Lof d LBL) p g x)) ->
      (gz_mode g = GZ_WRITE -> 0 < len < 2 ^ 31 -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX) ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      lpinA m tp ->
      call_preA GZWRITEF_DEPTH_AU GZWRITEF_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gzwrite_zAU g buf src len d) st
        (gz_w_postAU GZWRITEF_DEPTH_AU gz_ahandleAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p
           m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzwrite) fc None m (seg_rom psegsAUS)).
   
  Lemma gz_whandle_whandle_cAU : forall (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst),
    gz_whandleAU m d LBL p g -> gz_whandle_cAU m d LBL p g.
  Proof.
    intros m d LBL p g (HM & Hrep & HH & HWI & HIH).
    split; [exact HM |]. split; [exact Hrep |]. split; [exact HH |]. split; [| exact HIH].
    eapply GzCallAU.gz_whinv_c_ofA. exact HWI.
  Qed.
End GzWriteAU.



Definition gzwrite_null_postAU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ (forall a, 0 <= a < 2 ^ 64 -> ~ (bv_unsigned sp - 32 <= a < bv_unsigned sp) -> m' (wa a) = m (wa a))
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp).

Definition gzwrite_null_stmtAU : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (RNG : footprint) (lo : Z),
    bv_unsigned a0 = 0 -> mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) ->
    lo + 32 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= 2 ^ 47 ->
    HIGHMEM_LO <= bv_unsigned sp - 32 -> AddrAUS.img_hi <= lo ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (bv_unsigned sp - 32) 32 ->
    evtF psegsAUS RNG (gzwrite_null_postAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzwrite) fc None m (seg_rom psegsAUS)).
