(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzWriteSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzWriteDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_pop_arg F_printf_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2 Printf_ref2s.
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
#[local] Abbreviation ASAN_GLOBALS_A := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A.
#[local] Abbreviation relro_globA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.relro_globA.

 
Definition STALL_SA : Z := AddrAUS.d_gzwrite____str__3.

 
Definition GZVACATE_TICKS_A : Z := GzWriteSAU.GZCOMP_TICKS_AU.



Definition gzv_globA (a n : Z) : Prop :=
  exists P k, In (P, k) ASAN_GLOBALS_A /\ ~ relro_globA P /\ P <= a /\ a + n <= P + k.

 
Definition gzv_heapA (LBs : list ablock) (a n : Z) : Prop :=
  exists k : ablk3, In (GzCallAU.to_ablockS k) LBs
    /\ LibBlkMapA.ab3_addr k <= a /\ a + n <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.

Section GzVprintfA.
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

  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Notation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Notation ahandleA := (GzWriteSAU.gz_ahandleAU gz_defrep gz_infrep gz_rhinv).
  #[local] Notation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Notation str_keptA := (GzCallAU.gz_str_keptA sched_fp errno_addrA sys_fpA aclientS).
  #[local] Notation str_kept_roA := (GzCallAU.gz_str_kept_roA psegsAUS sched_fp errno_addrA sys_fpA aclientS).
  #[local] Notation lpinA := (GzCallAU.gz_locale_pinA psegsAUS LOCPS).
  #[local] Notation liftA := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).

  

  Definition GZV_SHZ_A : Prop :=
    (forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (a n : Z),
        0 < n -> AHEAPS L RNG s LBs m -> gzv_heapA LBs a n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m a n)
    /\ (forall (m : mem) (a n : Z), 0 < n -> glob_shzS m -> gzv_globA a n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m a n).

   
  Definition GZVPRINTF_DEPTH_A : Z :=
    GZVPRINTF_FRAME_AU
    + Z.max (Z.max GZERROR_DEPTH_A GZVACATE_DEPTH_A)
        (Z.max (Z.max (GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A)
                      (GzWriteSAU.GZZERO_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                         MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A))
               (Z.max (Z.max (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                                GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A)
                             AMEMMOVE_DEPTH_A)
                      ICVSN_DEPTH_A)).
  Definition GZVPRINTF_TICKS_A : Z :=
    GzOpenS.GZERROR_TICKS + GzWriteSAU.GZINIT_TICKS_AU + GzWriteSAU.GZZERO_TICKS_AU + GzWriteSAU.GZCOMP_TICKS_AU
    + GZVACATE_TICKS_A + GzOpenS.GZERROR_TICKS.

  

  Definition arg_vpA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablock) (sp tp : word)
      (slot : word) (a : PrintfL.Printf_model.parg) : Prop :=
    match a with
    | PrintfL.Printf_model.PA_s s => exists slack : list byte,
        bytes_at psegsAUS m (bv_unsigned slot) (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256) s
        /\ ((- (bv_unsigned slot + Prelim.zlength s + 1)) mod 8 <= Prelim.zlength slack)
        /\ 0 < bv_unsigned slot
        /\ bv_unsigned slot + Prelim.zlength s + 1 + Prelim.zlength slack <= 2^47
        /\ (bv_unsigned slot + Prelim.zlength s + 1 + Prelim.zlength slack <= RunConst.ATOP \/ bv_unsigned sp <= bv_unsigned slot)
        /\ (forall x, bv_unsigned slot <= x < bv_unsigned slot + Prelim.zlength s + 1 + Prelim.zlength slack ->
              ~ GzStateBlkA.gzfpA L p g x)
        /\ ((gzv_globA (bv_unsigned slot) (Prelim.zlength s + 1)
             /\ (str_kept_roA LBs sp tp (bv_unsigned slot) (Prelim.zlength s + 1)
                 \/ str_keptA LBs sp tp (bv_unsigned slot) (Prelim.zlength s + 1)))
            \/ (gzv_heapA LBs (bv_unsigned slot) (Prelim.zlength s + 1)
                /\ str_keptA LBs sp tp (bv_unsigned slot) (Prelim.zlength s + 1)))
    | PrintfL.Printf_model.PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned slot mod 2^32 = i mod 2^32
    | PrintfL.Printf_model.PA_u u => 0 <= u < 2^32 /\ bv_unsigned slot mod 2^32 = u
    | PrintfL.Printf_model.PA_g d => bv_unsigned slot = d
    | PrintfL.Printf_model.PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned slot = i mod 2^64
    | PrintfL.Printf_model.PA_lu u => 0 <= u < 2^64 /\ bv_unsigned slot = u
    end.
  Fixpoint args_vpA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablock) (sp tp : word)
      (slots : list word) (args : list PrintfL.Printf_model.parg) : Prop :=
    match args with
    | [] => True
    | a :: args' => match slots with
                    | [] => False
                    | w :: slots' => arg_vpA m L p g LBs sp tp w a /\ args_vpA m L p g LBs sp tp slots' args'
                    end
    end.

  

  Definition gzv_postA (D : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (AL : alayout)
      (LB LBL : list ablk3) (FK : list ablock) (lo B p : Z) (m : mem) (RNG : footprint) (g : gzst) (d : DSA)
      : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list ablk3),
      let X := fun a => GzStateBlkA.gzfpA (Lof d LBL) p g a \/ GzStateBlkA.gzfpA (Lof d' LBL') p g' a in
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ call_postA D sp tp AL RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'
      /\ GzCallAU.gz_bkeepA d d' LBL X
      /\ GzCallAU.gz_lkeepA d d' LBL LBL'
      /\ ahandleA m' d' LBL' p g'.

   
  Definition gzvprintf_stmtA : Prop :=
    GZV_SHZ_A ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
           (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list PrintfL.Printf_model.parg) (ps : list (list Z)) (r : Z)
           (canary : word),
      bv_unsigned a0 = p -> 0 < p -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      ahandleA m d LBL p g ->
       
      (gz_size g = 0 -> 2 * gz_want g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX) ->
      lpinA m tp ->
      call_preA GZVPRINTF_DEPTH_A GZVPRINTF_TICKS_A AL RNG m st d LB LBL FK ra sp tp fc lo B ->
       
      bytes_at psegsAUS m A (F_fmt_fp_lib.zb fmt ++ [Z_to_bv 8 0]) -> Forall (fun c => 0 < c < 256) fmt ->
      65536 <= A -> A + Prelim.zlength fmt + 1 <= STATIC_SPLIT_A ->
      (forall i, 0 <= i <= Prelim.zlength fmt -> seg_rom psegsAUS (Mem.wa (A + i)) <> None) ->
      gzv_globA A (Prelim.zlength fmt + 1) ->
       
      (forall x, A <= x < A + Prelim.zlength fmt + 1 -> ~ GzStateBlkA.gzfpA (Lof d LBL) p g x) ->
       
      va_areaA m VA slots -> bv_unsigned sp <= VA ->
      VA + 8 * Prelim.zlength slots <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top AL -> VA + 8 * Prelim.zlength slots <= 2^47 ->
      (forall x, VA <= x < VA + 8 * Prelim.zlength slots -> ~ xsysA tp x) ->
       
      args_vpA m (Lof d LBL) p g (GzCallAU.gz_blocksA LB LBL FK) sp tp slots args ->
      

      PrintfL.Printf_model2.pass1_ok2 (fmt ++ [0]) = true -> PrintfL.Printf_model2.printf_pieces2 (fmt ++ [0]) args = Some (ps, r) ->
      PrintfL.Printf_ref2s.star_args_ok (fmt ++ [0]) args ->
      PrintfL.Printf_model.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
       
      gz_pos g + gz_skip g + gz_have g + r <= GZ_OFF_MAX ->
       
      ssp_cellsA m canary ->
       
      str_out STALL_SA (Prelim.zlength STALL_MSG + 1) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (liftA (fun hk => gzvprintf_x hk g (concat ps) r) d) st
        (gzv_postA GZVPRINTF_DEPTH_A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzvprintf) fc None m (seg_rom psegsAUS)).
End GzVprintfA.
