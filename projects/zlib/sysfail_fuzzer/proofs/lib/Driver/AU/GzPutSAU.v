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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzWriteDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU TrampSysStmt2SAU.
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

 
Definition GZFWRITE_TICKS_AU : Z := 2 * GzOpenS.GZERROR_TICKS + GzWriteSAU.GZWRITE_TICKS_AU.
Definition GZPUTS_TICKS_AU : Z := 2 * GzOpenS.GZERROR_TICKS + GzWriteSAU.GZWRITE_TICKS_AU.

Section GzPutAU.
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
   
  Variable STRLEN_DEPTH_AU : Z.
  Variable str_out : Z -> Z -> Prop.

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

  #[local] Notation liftAU := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).
  #[local] Notation ahandleAU := (GzWriteSAU.gz_ahandleAU gz_defrep gz_infrep gz_rhinv).
  #[local] Notation w_postAU :=
    (@GzWriteSAU.gz_w_postAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS).
  #[local] Notation GZWRITE_DEPTH_AU :=
    (GzWriteSAU.GZWRITE_DEPTH_AU DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU
       MEMSET_DEPTH_AU MEMCPY_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU).

   
  Definition GZFWRITE_DEPTH_AU : Z := GZFWRITE_FRAME_AU + Z.max GZERROR_DEPTH_AU GZWRITE_DEPTH_AU.
  Definition GZPUTS_DEPTH_AU : Z :=
    GZPUTS_FRAME_AU + Z.max GZERROR_DEPTH_AU (Z.max STRLEN_DEPTH_AU GZWRITE_DEPTH_AU).

   
  Definition ro_msg_okAU (tp : word) (a : Z) (s : list Z) : Prop :=
    (forall m', Mem.mem_inv psegsAUS m' -> GzCallP.cstr_at psegsAUS str_out m' a s)
    /\ (forall (LBs : list ablock) (sp' : word),
          GzCallAU.gz_str_kept_roA psegsAUS sched_fp errno_addrA sys_fpA aclientS LBs sp' tp a
            (Z.of_nat (List.length s) + 1)).

   
  Definition gzfwrite_zAU (g : gzst) (a : Z) (src : list Z) (size nitems : Z) :=
    liftAU (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).
  Definition gzputs_zAU (g : gzst) (a : Z) (str : list Z) :=
    liftAU (fun hk => GzPut_m.gzputs_m hk g a str).

   
  Definition gz_arg_keptAU (L : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablock) (sp tp : word) (a n : Z)
      : Prop :=
    str_keptA LBs sp tp a n /\ (forall x, a <= x < a + n -> ~ gzfpA L p g x).

   
  Definition gzfwrite_stmtAU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf size nitems : Z) (src : list Z) (lo B : Z),
      bv_unsigned a3 = p -> 0 < p ->
      bv_unsigned a0 = buf -> bv_unsigned a1 = size -> bv_unsigned a2 = nitems ->
      ahandleAU m d LBL p g ->
      (gz_mode g = GZ_WRITE -> GzBoundS.gz_lowU g) ->
      gz_pos g + gz_skip g + gz_have g + GzPutRun.gzfwrite_inc size nitems <= GZ_OFF_MAX ->
      (size = 0 \/ 2 ^ 64 <= size * nitems \/ size * nitems < 2 ^ 31) ->
      (0 < size * nitems < 2 ^ 31 ->
         bytes_at psegsAUS m buf (zbytes src) /\ Forall (fun c => 0 <= c < 256) src
         /\ size * nitems <= Z.of_nat (List.length src)
         /\ gz_arg_keptAU (Lof d LBL) p g (GzCallAU.gz_blocksA LB LBL FK) sp tp buf (Z.of_nat (List.length src))
         /\ (buf < AddrAUS.img_hi ->
             buf + size * nitems <= AddrAUS.img_hi
             /\ forall a, 64 * (buf / 64) <= a < 64 * ((buf + size * nitems + 63) / 64) ->
                  (forall (LBs : list ablock) (s : Z),
                     aclientS LBs s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))
                  \/ (forall mm : mem, glob_shzS mm ->
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS mm
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a) 1))
         /\ TrampSysStmt2SAU.buf_asanA m RNG buf (Z.of_nat (List.length src))
         /\ 0 < buf /\ buf + size * nitems < 2 ^ 64) ->
      (0 < size * nitems -> 0 < buf) ->
      ro_msg_okAU tp AddrAUS.d_gzwrite____str__1 GzPut_m.MSG_SIZET ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      lpinA m tp ->
      call_preA GZFWRITE_DEPTH_AU GZFWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gzfwrite_zAU g buf src size nitems d) st
        (w_postAU GZFWRITE_DEPTH_AU ahandleAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m
           RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzfwrite) fc None m (seg_rom psegsAUS)).

  

  Definition gzputs_stmtAU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p s : Z) (g : gzst) (str : list Z) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p ->
      bv_unsigned a1 = s -> 0 < s ->
      ahandleAU m d LBL p g ->
      (gz_mode g = GZ_WRITE -> GzBoundS.gz_lowU g) ->
      gz_pos g + gz_skip g + gz_have g + GzWrite_m.zlen str <= GZ_OFF_MAX ->
      bytes_at psegsAUS m s (zbytes (str ++ [0])) ->
      (exists k : ablk3, In k (LB ++ LBL) /\ LibBlkMapA.ab3_addr k <= s
                         /\ s + Z.of_nat (List.length str) + 1 <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
      Forall (fun c => 0 < c < 256) str ->
      gz_arg_keptAU (Lof d LBL) p g (GzCallAU.gz_blocksA LB LBL FK) sp tp s (Z.of_nat (List.length str) + 1) ->
      (s < AddrAUS.img_hi ->
       s + Z.of_nat (List.length str) <= AddrAUS.img_hi
       /\ forall a, 64 * (s / 64) <= a < 64 * ((s + Z.of_nat (List.length str) + 63) / 64) ->
            (forall (LBs : list ablock) (s : Z),
               aclientS LBs s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))
            \/ (forall mm : mem, glob_shzS mm ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS mm
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a) 1)) ->
      s + Z.of_nat (List.length str) < 2 ^ 64 ->
      ro_msg_okAU tp AddrAUS.d_gzwrite____str__2 GzPut_m.MSG_STRINT ->
      (gz_size g = 0 -> 2 * gz_want g <= ABase.AREQMAX) ->
      lpinA m tp ->
      call_preA GZPUTS_DEPTH_AU GZPUTS_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (gzputs_zAU g s str d) st
        (w_postAU GZPUTS_DEPTH_AU ahandleAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m
           RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzputs) fc None m (seg_rom psegsAUS)).
End GzPutAU.
