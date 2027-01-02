(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzOpenM GzErrorS GzPathS GzDopenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS GzDopenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzOpenSAU.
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
   
  Variable RESV : list (Z * Z).
  Variable str_out : Z -> Z -> Prop.
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variables (GZOPEN_DEPTH_SAU GZERROR_DEPTH_SAU : Z).
   
  Variable LOCPS : Z.

   
  Definition cpreA (D TICKS : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) : Prop :=
    @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
      errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B.
  Definition cpostA (D : Z) (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock)
      (X : Z -> Prop) (lo : Z) (m : mem) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32)
      (B : Z) (RNG' : footprint) : Prop :=
    @GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
      rt_cellsS glob_shzS D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.
  Definition keptA (LBs : list ablock) (sp tp : word) (a n : Z) : Prop :=
    GzCallAU.gz_str_keptA sched_fp errno_addrA sys_fpA aclientS LBs sp tp a n.
  Definition kept_roA (LBs : list ablock) (sp tp : word) (a n : Z) : Prop :=
    GzCallAU.gz_str_kept_roA psegsAUS sched_fp errno_addrA sys_fpA aclientS LBs sp tp a n.
  

  Definition str_shA (RNG : footprint) (m : mem) (a n n' : Z) : Prop :=
    shz psegsAUS m a n /\ amem_rng a n' /\ rng RNG a n' /\ rng RNG (shadow_of a) (Z.of_nat (nshz a n)).
  

  Definition gz_hstr_okA (RNG : footprint) (m : mem) (a n : Z) : Prop :=
    232 <= a
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG a n.
  

  Definition str_blkA (LBs : list ablock) (a n : Z) : Prop :=
    exists k : ablk3, In (GzCallAU.to_ablockS k) LBs
                      /\ LibBlkMapA.ab3_addr k <= a /\ a + n <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  

  Definition str_sh_keptA (L : alayout) (LBs : list ablock) (sp tp : word) (a n : Z) : Prop :=
    str_blkA LBs a n
    \/ (keptA LBs sp tp (shadow_of a) (Z.of_nat (nshz a n))
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart L (shadow_of a) (Z.of_nat (nshz a n))).
  Definition repA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) : Prop :=
    GzStateAU.gzrepA gz_defrep gz_infrep m L p g.

   
  Definition gz_open_zA (path : list Z) (fd : Z) (mode : list Z)
      : DSA -> Monad.M PStateA (option gzst * DSA) :=
    ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzOpenM.gz_open_m hk path fd mode).

   
   
   
  

  Definition gz_open_post_atA (D : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (fc : bv 32) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (m : mem)
      (d : DSA) : (option gzst * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '(r, d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (LBL' : list ablk3) (p' : Z)
             (F' : bvmap 5 word) (fc' : bv 32),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p') a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ cpostA D sp tp L RNG LB LBL FK (fun _ => False) lo m st' d' m' LBL' fc' B RNG'
      /\ GzCallAU.gz_bkeepA d d' LBL (fun _ => False)
      /\ GzCallAU.gz_lkeepA d d' LBL LBL'
      /\ match r with
         | None => p' = 0
         | Some g => repA m' (LibBlkMapA.bmapA (DState.d_blocks d') LBL') p' g
                     /\ GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d') LBL') g LBL'
                     /\ GzPathS.gz_path_ok g
         end
      

      /\ (forall k, bv_unsigned k <> 10 ->
            LinuxProcessSemantics.Riscv.Sem.reg_get F' k = LinuxProcessSemantics.Riscv.Sem.reg_get F k).
   
  Definition gz_open_postA := gz_open_post_atA GZOPEN_DEPTH_SAU.

  

  Definition gz_open_unwA (L : alayout) (m : mem) (sp s0 : word) : Prop :=
    exists tr : list Z,
      (forall m1 : mem, (forall x : word, bv_unsigned sp <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L -> m1 x = m x) ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uchain m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC (bv_unsigned sp - 176) (bv_unsigned s0)
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.UDEPTH tr)
      /\ (length tr <= 28)%nat
      /\ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC :: (AddrAUS.f_gz_open + 100) :: tr) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).

  Definition gz_open_spec_sAU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (path mode : list Z) (fd lo B : Z),
      GzCallP.cstr_at psegsAUS str_out m (bv_unsigned a0) path -> 0 < bv_unsigned a0 ->
      Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
      (exists slack : list byte,
         GzOpenS.msg_slack psegsAUS m (bv_unsigned a0) path slack
         /\ keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp (bv_unsigned a0)
              (Z.of_nat (length path) + 1 + Z.of_nat (length slack))
         /\ str_shA RNG m (bv_unsigned a0) (Z.of_nat (length path) + 1)
              (Z.of_nat (length path) + 1 + Z.of_nat (length slack))
         /\ gz_hstr_okA RNG m (bv_unsigned a0) (Z.of_nat (length path) + 1)) ->
      str_blkA (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned a0) (Z.of_nat (length path) + 1) ->
      bv_signed a1 = fd -> gz_s32 fd ->
      GzCallP.cstr_at psegsAUS str_out m (bv_unsigned a2) mode -> 0 < bv_unsigned a2 ->
      keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp (bv_unsigned a2) (Z.of_nat (length mode) + 1) ->
      str_shA RNG m (bv_unsigned a2) (Z.of_nat (length mode) + 1) (Z.of_nat (length mode) + 1) ->
      str_sh_keptA L (GzCallAU.gz_blocksA LB LBL FK) sp tp (bv_unsigned a2) (Z.of_nat (length mode) + 1) ->
       
      gz_open_unwA L m sp s0 ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      cpreA GZOPEN_DEPTH_SAU GzOpenS.GZOPEN_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (gz_open_zA path fd mode d) st
        (gz_open_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_open) fc None m (seg_rom psegsAUS)).

   
   
   
  Definition gz_error_zA (g : gzst) (err : Z) (msg : option (list Z))
      : DSA -> Monad.M PStateA (gzst * DSA) :=
    ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err msg).

   
  Definition gz_error_xA (L : N -> option ablk3) (p : Z) (g : gzst) (a : Z) : Prop :=
    (p + 120 <= a < p + 124) \/ (p + 128 <= a < p + 136)
    \/ (exists b, gz_msg_freed g = Some b /\ GzStateBlkA.gz_blks_fpA L [b] a).

   
  Definition gz_error_lookup_keepA (g : gzst) (d d' : DSA) : Prop :=
    forall (x : N) (e : aptrA * Z),
      ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> gz_msg_freed g <> Some x ->
      ZHooksD.blk_lookup x (DState.d_blocks d') = Some e.

  Definition gz_error_postCA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (fc : bv 32) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B p : Z) (g : gzst)
      (Lm : N -> option ablk3) (m : mem) (d : DSA)
      : (gzst * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '(g', d') := res in
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (LBL' : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegsAUS)
      /\ cpostA GZERROR_DEPTH_SAU sp tp L RNG LB LBL FK (gz_error_xA Lm p g) lo m st' d' m' LBL' fc B RNG'
      /\ GzCallAU.gz_bkeepA d d' LBL (gz_error_xA Lm p g)
      /\ GzCallAU.gz_lkeepA d d' LBL LBL'
      /\ repA m' (LibBlkMapA.bmapA (DState.d_blocks d') LBL') p g'
      /\ GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d') LBL') g' LBL'
      /\ gz_error_lookup_keepA g d d'.

   
  

  Definition gz_error_spec_sAU_stmtC : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => GzCallP.cstr_at psegsAUS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2
                  /\ Z.of_nat (length s) <= 40
                  /\ exists slack : list byte,
                       GzOpenS.msg_slack psegsAUS m (bv_unsigned a2) s slack
                       /\ kept_roA (GzCallAU.gz_blocksA LB LBL FK) sp tp (bv_unsigned a2)
                            (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                       /\ str_shA RNG m (bv_unsigned a2) (Z.of_nat (length s) + 1)
                            (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
      end ->
      GzPathS.gz_path_ok g ->
      repA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      cpreA GZERROR_DEPTH_SAU GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (gz_error_zA g err msg d) st
        (gz_error_postCA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B p g
           (LibBlkMapA.bmapA (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).

   
   
   
  

  Definition msg_avoids_xA (Lm : N -> option ablk3) (p : Z) (g : gzst) (a n : Z) : Prop :=
    forall x, a <= x < a + n -> ~ gz_error_xA Lm p g x.

  

  Definition gz_msg_roA (a : Z) (s : list Z) : Prop :=
    AddrAUS.img_lo <= a /\ a + Z.of_nat (length s) + 8 <= AddrAUS.seg1_lo.

  

  Definition gz_error_postDA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (fc : bv 32) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B p : Z) (g : gzst)
      (Lm : N -> option ablk3) (m : mem) (d : DSA)
      : (gzst * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' =>
      exists (F' : bvmap 5 word) (fc' : bv 32),
        (forall k, bv_unsigned k <> 10 ->
           LinuxProcessSemantics.Riscv.Sem.reg_get F' k = LinuxProcessSemantics.Riscv.Sem.reg_get F k)
        /\ gz_error_postCA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc' L RNG LB LBL FK lo B p g Lm m d
             res st' RNG' ms'.

   
  Definition gz_error_spec_sAU_stmtD : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => GzCallP.cstr_at psegsAUS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2
                  /\ Z.of_nat (length s) <= 40
                  /\ exists slack : list byte,
                       GzOpenS.msg_slack psegsAUS m (bv_unsigned a2) s slack
                       /\ kept_roA (GzCallAU.gz_blocksA LB LBL FK) sp tp (bv_unsigned a2)
                            (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                       /\ str_shA RNG m (bv_unsigned a2) (Z.of_nat (length s) + 1)
                            (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                       /\ gz_msg_roA (bv_unsigned a2) s
                       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (bv_unsigned a2)
                            (Z.of_nat (length s) + 1)
                       /\ msg_avoids_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                            (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                       /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2 ^ 47
      end ->
      GzPathS.gz_path_ok g ->
      repA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      cpreA GZERROR_DEPTH_SAU GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (gz_error_zA g err msg d) st
        (gz_error_postDA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B p g
           (LibBlkMapA.bmapA (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).

   
  

  Definition gzopen_spec_sAU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (path mode : list Z) (lo B : Z),
      GzCallP.cstr_at psegsAUS str_out m (bv_unsigned a0) path -> 0 < bv_unsigned a0 ->
      Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
      (exists slack : list byte,
         GzOpenS.msg_slack psegsAUS m (bv_unsigned a0) path slack
         /\ keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp (bv_unsigned a0)
              (Z.of_nat (length path) + 1 + Z.of_nat (length slack))
         /\ str_shA RNG m (bv_unsigned a0) (Z.of_nat (length path) + 1)
              (Z.of_nat (length path) + 1 + Z.of_nat (length slack))
         /\ gz_hstr_okA RNG m (bv_unsigned a0) (Z.of_nat (length path) + 1)) ->
      str_blkA (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned a0) (Z.of_nat (length path) + 1) ->
      GzCallP.cstr_at psegsAUS str_out m (bv_unsigned a1) mode -> 0 < bv_unsigned a1 ->
      keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp (bv_unsigned a1) (Z.of_nat (length mode) + 1) ->
      str_shA RNG m (bv_unsigned a1) (Z.of_nat (length mode) + 1) (Z.of_nat (length mode) + 1) ->
      str_sh_keptA L (GzCallAU.gz_blocksA LB LBL FK) sp tp (bv_unsigned a1) (Z.of_nat (length mode) + 1) ->
       
      gz_open_unwA L m sp s0 ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      cpreA GZOPEN_DEPTH_SAU GzOpenS.GZOPEN_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (gz_open_zA path (-1) mode d) st
        (gz_open_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzopen) fc None m (seg_rom psegsAUS)).

   
  

   
  Variable GZDOPEN_DEPTH_SAU : Z.
  Definition gzdopen_zA (fd : Z) (mode : list Z) : DSA -> Monad.M PStateA (option gzst * DSA) :=
    ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzDopenM.gzdopen_m hk fd mode).
  Definition gzdopen_spec_sAU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (mode : list Z) (fd lo B : Z),
      bv_signed a0 = fd -> gz_s32 fd ->
      GzCallP.cstr_at psegsAUS str_out m (bv_unsigned a1) mode -> 0 < bv_unsigned a1 ->
      keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp (bv_unsigned a1) (Z.of_nat (length mode) + 1) ->
      str_shA RNG m (bv_unsigned a1) (Z.of_nat (length mode) + 1) (Z.of_nat (length mode) + 1) ->
      str_sh_keptA L (GzCallAU.gz_blocksA LB LBL FK) sp tp (bv_unsigned a1) (Z.of_nat (length mode) + 1) ->
      

      bv_unsigned a1 <= ATOP ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      cpreA GZDOPEN_DEPTH_SAU GzDopenS.GZDOPEN_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (gzdopen_zA fd mode d) st
        (gz_open_post_atA GZDOPEN_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B
           m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzdopen) fc None m (seg_rom psegsAUS)).
End GzOpenSAU.
