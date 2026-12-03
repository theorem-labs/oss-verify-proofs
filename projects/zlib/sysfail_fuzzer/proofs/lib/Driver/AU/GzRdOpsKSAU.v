(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzReadSAU GzReadSAUW2 GzRdOpsSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Section GzRdOpsKSAU.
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
   
  Variable aclientS : list ablock -> Z -> Z -> Prop.
   
  Variable LOCPS : Z.
   
  Variable RESV : list (Z * Z).
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
   
  Variables GZGETC_DEPTH_SA GZFREAD_DEPTH_SA GZUNGETC_DEPTH_SA : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wz := GzReadP.wz.
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation gzfpA := GzStateBlkA.gzfpA.
  #[local] Abbreviation repA := (GzReadSAU.repA gz_defrep gz_infrep).
  #[local] Abbreviation buf_preA := (GzReadSAU.buf_preA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation buf_bytesA := GzReadSAU.buf_bytesA.
  #[local] Abbreviation nrpostA := (GzRdOpsSAU.rdo_nrpostA gz_defrep gz_infrep).
   
  #[local] Abbreviation rdoBKDA :=
    (GzReadSAUW2.rdo_contractBKDA (rc:=rc) AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV gz_defrep gz_infrep).
   
  #[local] Abbreviation rd_file_okA := GzReadSAUW2.rd_f2sA.

  

  Definition rdo_contractXA {A : Type} (X : DSA -> DSA -> list ablk3 -> list ablk3 -> Prop) (D TICKS fentry : Z)
      (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop)
      (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DSA) (st : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> xpre m (bmapA (DState.d_blocks d) LBL) tp ->
      (forall a, W a -> a < bv_unsigned sp - D \/ bv_unsigned sp <= a) ->
      ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 model d) st
        (fun r st' RNG' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list ablk3),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
             /\ call_postA D sp tp L RNG LB LBL FK
                  (fun a => gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B RNG'
             /\ X d d' LBL LBL'
             /\ Q res m (bmapA (DState.d_blocks d) LBL) m' (bmapA (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsAUS)).
   
  Definition rdo_contractKA {A : Type} := @rdo_contractXA A GzCallAU.gz_lkeepA.

   
  Definition rdo_contractXDA {A : Type} (X : DSA -> DSA -> list ablk3 -> list ablk3 -> Prop) (dpre : DSA -> Prop)
      (D TICKS fentry : Z)
      (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop)
      (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DSA) (st : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> dpre d -> xpre m (bmapA (DState.d_blocks d) LBL) tp ->
      (forall a, W a -> a < bv_unsigned sp - D \/ bv_unsigned sp <= a) ->
      ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 model d) st
        (fun r st' RNG' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list ablk3),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
             /\ call_postA D sp tp L RNG LB LBL FK
                  (fun a => gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B RNG'
             /\ X d d' LBL LBL'
             /\ Q res m (bmapA (DState.d_blocks d) LBL) m' (bmapA (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsAUS)).
  Definition rdo_contractKDA {A : Type} := @rdo_contractXDA A GzCallAU.gz_lkeepA.

  

  Definition rdo_hpostWRKA {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option ablk3) -> mem
      -> (N -> option ablk3) -> Prop :=
    fun res _ _ m' L' => repA m' L' p (gres res) /\ GzReadM.gz_rhinv (gres res) /\ GzReadRun.gz_rdW (gres res)
      /\ (GzStateS.gz_how (gres res) = GzStateS.COPY -> GzStateS.gz_avail_in (gres res) = 0).

   
  Definition rdo_hpreKA (g : gzst) : Prop :=
    GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g
    /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
    /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
    /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0)
    /\ GzBoundS.gz_bndU g.

   
  Definition gzgetc_stmtWRK_SA : Prop :=
    forall p g f sf, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdo_contractKDA (rd_file_okA g) GZGETC_DEPTH_SA GzRdOpsP.GZGETC_TICKS_W AddrAUS.f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f g) fst p g
        (GzRdOpsP.no_args3r p)
        rdo_hpreKA
        (fun m _ tp => GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp) GzReadP.no_buf
        (fun res m L m' L' => rdo_hpostWRKA snd p res m L m' L' /\ -1 <= fst res <= 255).

  Definition gzfread_stmtWRK_SA : Prop :=
    forall p g b size nitems f sf, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      (size * nitems <= GzReadM.GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
      rdoBKDA GZFREAD_DEPTH_SA GzRdOpsP.GZFREAD_TICKS_W AddrAUS.f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p
           /\ 0 < p /\ 0 < b)
        rdo_hpreKA
        (rd_file_okA g)
        (fun m L tp => buf_preA p g b (GzRdOpsP.fread_len size nitems) m L tp
           /\ (forall a, b <= a < b + GzRdOpsP.fread_len size nitems -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ (forall a, GzReadP.in_buf b (GzRdOpsP.fread_len size nitems) a -> ~ GzCallAU.gz_locale_fpA LOCPS tp a)
           /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp)
        (GzReadP.in_buf b (GzRdOpsP.fread_len size nitems))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repA m' L' p g' /\ GzReadM.gz_rhinv g' /\ GzReadRun.gz_rdW g'
           /\ (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0)
           /\ buf_bytesA b bytes m'
           /\ (exists junk', rw_cells psegsAUS m' b [CB (Z.to_nat (GzRdOpsP.fread_len size nitems)) junk'])
           /\ Z.of_nat (length bytes) <= GzRdOpsP.fread_len size nitems).

  Definition gzungetc_stmtWRK_SA : Prop :=
    forall p g c f sf, -2147483648 <= c < 2147483648 ->
      (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdo_contractKDA (rd_file_okA g) GZUNGETC_DEPTH_SA GzRdOpsP.GZUNGETC_TICKS_W AddrAUS.f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p /\ 0 < p)
        rdo_hpreKA
        (fun m _ tp => GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp) GzReadP.no_buf
        (fun res m L m' L' => rdo_hpostWRKA snd p res m L m' L'
           /\ (GzStateS.gz_size (snd res) = 0 -> GzStateS.gz_how (snd res) = GzStateS.LOOK /\ GzStateS.gz_again (snd res) = 0)).

   
  Definition gzungetc_nr_stmtK_SA : Prop :=
    forall p g c, -2147483648 <= c < 2147483648 ->
      rdo_contractXA (fun _ _ LBL LBL' => LBL' = LBL) GZUNGETC_DEPTH_SA 0 AddrAUS.f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p)
        (fun g => gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (nrpostA (-1, g) snd p g).
  Definition gzgetc_nr_stmtK_SA : Prop :=
    forall p g,
      rdo_contractXA (fun _ _ LBL LBL' => LBL' = LBL) GZGETC_DEPTH_SA 0 AddrAUS.f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 g) fst p g
        (GzRdOpsP.no_args3 p) (fun g => gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (nrpostA (-1, g) snd p g).
  Definition gzfread_nr_stmtK_SA : Prop :=
    forall p g b size nitems,
      rdo_contractXA (fun _ _ LBL LBL' => LBL' = LBL) GZFREAD_DEPTH_SA 0 AddrAUS.f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p)
        (fun g => gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (nrpostA (0, [], g) snd p g).
End GzRdOpsKSAU.
