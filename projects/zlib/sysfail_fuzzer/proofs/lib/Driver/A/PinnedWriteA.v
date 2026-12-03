(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDriverInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.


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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzWriteDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation GZ_OFF_MAX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_OFF_MAX.
#[local] Abbreviation HIGHMEM_LO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO.
#[local] Abbreviation zbytes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes.

 
Definition sext32uA (len : Z) : Z := if len <? 2 ^ 31 then len else len + (2 ^ 64 - 2 ^ 32).



Definition GZINIT_TICKS_A : Z := 8.
Definition GZCOMP_TICKS_A : Z := 8.
Definition GZ_RUN_TICKS_A : Z := 8.
Definition GZZERO_TICKS_A : Z := GZ_RUN_TICKS_A + Z.max GZINIT_TICKS_A GZCOMP_TICKS_A.
Definition GZWRITE_TICKS_A : Z := GZ_RUN_TICKS_A + Z.max GZINIT_TICKS_A (Z.max GZZERO_TICKS_A GZCOMP_TICKS_A).
Definition GZWRITEF_TICKS_A : Z := GZ_RUN_TICKS_A + GZWRITE_TICKS_A.

Lemma ticks_values_A : GZZERO_TICKS_A = 16 /\ GZWRITE_TICKS_A = 24 /\ GZWRITEF_TICKS_A = 32.
Proof.
  unfold GZZERO_TICKS_A, GZWRITE_TICKS_A, GZWRITEF_TICKS_A, GZ_RUN_TICKS_A, GZINIT_TICKS_A, GZCOMP_TICKS_A.
  repeat split; reflexivity.
Qed.

Section GzWriteA.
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

  

  Definition GZINIT_DEPTH_A : Z :=
    GZINIT_FRAME_A + Z.max (Z.max TMALLOC_DEPTH_A FREE_DEPTH_A) (Z.max GZERROR_DEPTH_A (Z.max DEFL_DEPTH_A MEMSET_DEPTH_A)).
  Definition GZCOMP_CALLEES_A : Z :=
    Z.max (Z.max GZINIT_DEPTH_A TSWRITE_DEPTH_A)
          (Z.max DEFL_DEPTH_A (Z.max GZERROR_DEPTH_A (Z.max STRERR_DEPTH_A ERRNO_DEPTH_A))).
  Definition GZCOMP_NOREC_DEPTH_A : Z := GZCOMP_FRAME_A + GZCOMP_CALLEES_A.
  Definition GZCOMP_DEPTH_A : Z := GZCOMP_FRAME_A + Z.max GZCOMP_NOREC_DEPTH_A GZCOMP_CALLEES_A.
  Definition GZZERO_DEPTH_A : Z := GZZERO_FRAME_A + Z.max (Z.max GZINIT_DEPTH_A GZCOMP_DEPTH_A) MEMSET_DEPTH_A.
  Definition GZWRITE_DEPTH_A : Z :=
    GZWRITE_FRAME_A + Z.max (Z.max GZINIT_DEPTH_A GZZERO_DEPTH_A) (Z.max MEMCPY_DEPTH_A GZCOMP_DEPTH_A).
  Definition GZWRITEF_DEPTH_A : Z := GZWRITEF_FRAME_A + Z.max GZERROR_DEPTH_A GZWRITE_DEPTH_A.

  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Notation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Notation gzfpA := GzStateBlkA.gzfpA.
  #[local] Notation repA := (GzStateA.gzrepA gz_defrep gz_infrep).
  #[local] Notation whinvA := (GzCallA.gz_whinvA psegsAS).
  #[local] Notation str_keptA := (GzCallA.gz_str_keptA sched_fp errno_addrA sys_fpA aclientS).
  #[local] Notation whinv_cA := (GzCallA.gz_whinv_cA psegsAS).
  #[local] Notation lpinA := (GzipRuntimePinA.pin psegsAS LOCPS).

   
  Definition gz_whandleA (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst) : Prop :=
    gz_mode g = GZ_WRITE /\ repA m (Lof d LBL) p g /\ gz_have g = 0
    /\ whinvA m (Lof d LBL) p g /\ GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL.
  

  Definition gz_whandle_cA (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst) : Prop :=
    gz_mode g = GZ_WRITE /\ repA m (Lof d LBL) p g /\ gz_have g = 0
    /\ whinv_cA m (Lof d LBL) p g /\ GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL.
  Definition gz_ahandleA (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst) : Prop :=
    GzStateA.gz_handle_invA gz_defrep gz_infrep gz_rhinv whinvA m (Lof d LBL) p g
    /\ GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL.

   
  #[local] Notation liftA := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).
  Definition gz_init_zA (g : gzst) :=
    liftA (fun hk => GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g).
  Definition gz_comp_zA (g : gzst) (ext : list Z) (flush : Z) :=
    liftA (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
  Definition gz_zero_zA (g : gzst) :=
    liftA (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
  Definition gz_write_zA (g : gzst) (a : Z) (src : list Z) (len : Z) :=
    liftA (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
  Definition gzwrite_zA (g : gzst) (a : Z) (src : list Z) (len : Z) :=
    liftA (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).

  

  Definition gz_w_postA (D : Z) (HP : mem -> DSA -> list ablk3 -> Z -> gzst -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (AL : alayout) (LB LBL : list ablk3)
      (FK : list ablock) (lo B p : Z) (m : mem) (RNG : footprint) (g : gzst) (d : DSA)
      : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsAS)
      /\ call_postA D sp tp AL RNG LB LBL FK (gzfpA (Lof d LBL) p g) lo m st' d' m' LBL' fc' B RNG'
      /\ GzCallA.gz_bkeepA d d' LBL (gzfpA (Lof d LBL) p g)
      /\ GzCallA.gz_lkeepA d d' LBL LBL'
      /\ HP m' d' LBL' p g'.

   
  Definition gz_bufkeepA (L L' : N -> option ablk3) (g g1 : gzst) : Prop :=
    (forall b s, gz_in g = Some (b, s) -> exists s1, gz_in g1 = Some (b, s1) /\ L' b = L b)
    /\ (forall b s, gz_out g = Some (b, s) -> exists s1, gz_out g1 = Some (b, s1) /\ L' b = L b).

   
  Definition in_bytes_keptA (L : N -> option ablk3) (g : gzst) (m m' : mem) : Prop :=
    forall (b : N) (s : list Z) (k : ablk3) (a : Z), gz_in g = Some (b, s) -> L b = Some k ->
      LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
      m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).

   
  Definition gz_c_postA (D : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (AL : alayout)
      (LB LBL : list ablk3) (FK : list ablock) (lo B p : Z) (m : mem) (RNG : footprint) (g : gzst) (d : DSA)
      : (Z * gzst * list Z) * DSA -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '((r, g', _), d') := res in
      gz_w_postA D
        (fun m1 d1 LBL1 p1 g1 => gz_whandleA m1 d1 LBL1 p1 g1 /\ gz_bufkeepA (Lof d LBL) (Lof d1 LBL1) g g1)
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d ((r, g'), d') st' RNG' ms'.

  

  Definition gz_c_post_cA (D : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (AL : alayout)
      (LB LBL : list ablk3) (FK : list ablock) (lo B p : Z) (m : mem) (RNG : footprint) (g : gzst) (d : DSA)
      : (Z * gzst * list Z) * DSA -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '((r, g', _), d') := res in
      gz_w_postA D
        (fun m1 d1 LBL1 p1 g1 => gz_whandle_cA m1 d1 LBL1 p1 g1 /\ gz_bufkeepA (Lof d LBL) (Lof d1 LBL1) g g1
                                 /\ (gz_whandleA m d LBL p g -> gz_whandleA m1 d1 LBL1 p1 g1)
                                 /\ gz_avail_in g1 <= gz_avail_in g
                                 /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 ->
                                       exists q1, gz_next_in g1 = GpBuf q1)
                                 /\ in_bytes_keptA (Lof d LBL) g m m1)
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d ((r, g'), d') st' RNG' ms'.

   
  Definition gz_comp_stmtA (T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> gz_whandle_cA m d LBL p g ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         0 < a /\ gz_avail_in g < 2 ^ 31
         /\ bytes_at psegsAS m a (zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\ GzWrite_m.byte_list ext
         /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ str_keptA (GzCallA.gz_blocksA LB LBL FK) sp tp a (gz_avail_in g)
         /\ TrampSysStmt2SA.buf_asanA m RNG a (gz_avail_in g)
         /\ (forall x, a <= x < a + gz_avail_in g -> ~ gzfpA (Lof d LBL) p g x)) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      GzipDriverInputA.origin glob_shzS aclientS AL g ->
      lpinA m tp ->
      call_preA GZCOMP_DEPTH_A T AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_comp_zA g ext flush d) st
        (gz_c_post_cA GZCOMP_DEPTH_A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gz_comp) fc None m (seg_rom psegsAS)).

   
  Definition gz_zero_stmtA (T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
      bv_unsigned a0 = p -> gz_whandleA m d LBL p g -> 0 < gz_skip g ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      lpinA m tp ->
      call_preA GZZERO_DEPTH_A T AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gz_zero_zA g d) st
        (gz_w_postA GZZERO_DEPTH_A gz_whandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m
           RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gz_zero) fc None m (seg_rom psegsAS)).

  

End GzWriteA.
