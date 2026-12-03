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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzReadSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzReadSAUW.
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
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
   
  Variables GZDECOMP_DEPTH_SAU GZREAD_DEPTH_SAU GZREADX_DEPTH_SAU
            GZSKIP_DEPTH_SAU GZLOAD_DEPTH_SAU : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wz := GzReadP.wz.
  #[local] Abbreviation rdcBA :=
    (GzReadSAU.rd_contractBA (rc:=rc) AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV gz_defrep gz_infrep).
  #[local] Abbreviation hpostA := (GzReadSAU.rd_hpostA gz_defrep gz_infrep).
  #[local] Abbreviation buf_preA := (GzReadSAU.buf_preA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation buf_bytesA := GzReadSAU.buf_bytesA.
  #[local] Abbreviation rep_hnA := (GzReadSAU.rep_hnA gz_defrep gz_infrep).
  #[local] Abbreviation rdoBA :=
    (GzReadSAU.rdo_contractBA (rc:=rc) AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV gz_defrep gz_infrep).
  #[local] Abbreviation repA := (GzReadSAU.repA gz_defrep gz_infrep).
  #[local] Abbreviation gzfpA := GzStateBlkA.gzfpA.
  #[local] Abbreviation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).

   
  Definition rd_hpostWA {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option ablk3) -> Prop :=
    fun res m' L' => hpostA gres p res m' L' /\ GzReadRun.gz_wq (gres res) /\ GzReadRun.gz_ui (gres res).
  #[local] Abbreviation hpostWA := rd_hpostWA.

  Definition gz_decomp_user_stmtSAUW : Prop :=
    forall p g a1 a2 b n, 0 < n -> n < 2 ^ 32 -> exists f0, forall f, (f0 <= f)%nat ->
      rdcBA GZDECOMP_DEPTH_SAU GzReadP.GZDECOMP_TICKS_S AddrAUS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g)
        (fun m L tp => 0 < b /\ errno_addrA tp mod 4 = 0
           /\ rw_cells psegsAUS m (p + 160) [C8 (GzReadP.wz b)] /\ rw_cells psegsAUS m (p + 168) [C4 (GzReadP.wz n)]
           /\ buf_preA p g b n m L tp)
        (GzReadP.in_buf b n)
        (fun r m' L' => let '(_, bytes, g') := r in
           rep_hnA m' L' p g' (Z.of_nat (length bytes)) b
           /\ GzReadM.gz_rhinv (gz_set_have 0 g') /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
           /\ gz_have g' = Z.of_nat (length bytes) /\ buf_bytesA b bytes m').

  Definition gz_read_stmtSAUW : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 = len -> exists f0, forall f, (f0 <= f)%nat ->
      rdcBA GZREAD_DEPTH_SAU GzReadP.GZREAD_TICKS_S AddrAUS.f_gz_read
        (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => Z.of_nat (length (fst r))) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzBoundS.gz_bndU g)
        (fun m L tp => 0 < b /\ errno_addrA tp mod 4 = 0 /\ buf_preA p g b len m L tp) (GzReadP.in_buf b len)
        (fun r m' L' => hpostWA snd p r m' L' /\ buf_bytesA b (fst r) m').

  Definition gzread_stmtSAUW : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> exists f0, forall f, (f0 <= f)%nat ->
      rdcBA GZREADX_DEPTH_SAU GzReadP.GZREADX_TICKS_S AddrAUS.f_gzread
        (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzBoundS.gz_bndU g)
        (fun m L tp => 0 < b /\ errno_addrA tp mod 4 = 0 /\ buf_preA p g b len m L tp) (GzReadP.in_buf b len)
        (fun r m' L' => let '(_, bytes, g') := r in hpostWA (fun _ => g') p r m' L' /\ buf_bytesA b bytes m').

  Definition gz_skip_stmtSAUW : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rdcBA GZSKIP_DEPTH_SAU GzReadP.GZREAD_TICKS_S AddrAUS.f_gz_skip
        (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f g)
        fst p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ 0 < gz_skip g /\ GzBoundS.gz_bndU g)
        (fun _ _ tp => errno_addrA tp mod 4 = 0) GzReadP.no_buf (hpostWA snd p).

  Definition gz_load_B_stmtSAU : Prop :=
    forall p g (a1 a2 a3 : word) b len hv, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      0 < len ->
      rdoBA GZLOAD_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_load (fun hk => GzReadM.gz_load_m strerr gzerr hk g len)
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => 0 < p /\ GzReadM.gz_rhinv g)
        (fun m L tp => 0 < b /\ buf_preA p g b len m L tp /\ errno_addrA tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsAUS m hv [C4 w]) /\ GzStateAU.blk_shA m hv 4
           /\ forall a, hv <= a < hv + 4 ->
                ~ gzfpA L p g a /\ ~ GzReadP.in_buf b len a /\ ~ xsysA tp a)
        (fun a => GzReadP.in_buf b len a \/ (hv <= a < hv + 4))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repA m' L' p g' /\ GzReadM.gz_rhinv g' /\ buf_bytesA b bytes m'
           /\ rw_cells psegsAUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).

  Definition gz_load_in_B_stmtSAU : Prop :=
    forall p g (a1 a2 a3 : word) bi ii hv, gz_in g = Some (bi, ii) -> Z.of_nat (length ii) = gz_size g ->
      bv_unsigned a2 mod 4294967296 = gz_size g - gz_avail_in g ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      rdoBA GZLOAD_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk g (gz_size g - gz_avail_in g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => 0 < p /\ 0 < gz_size g)
        (fun m L tp => (exists k, L bi = Some k /\ bv_unsigned a1 = LibBlkMapA.ab3_addr k + gz_avail_in g
                          /\ rw_cells psegsAUS m (LibBlkMapA.ab3_addr k)
                               [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))])
           /\ errno_addrA tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsAUS m hv [C4 w]) /\ GzStateAU.blk_shA m hv 4
           /\ forall a, hv <= a < hv + 4 -> ~ gzfpA L p g a /\ ~ xsysA tp a)
        (fun a => hv <= a < hv + 4)
        (fun r _ _ m' L' => let '(_, bytes, g1) := r in
           repA m' L' p (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)) g1)
           /\ (exists k, L' bi = Some k
                 /\ rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k)
                      [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))]
                 /\ rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k + gz_avail_in g) [CB (length bytes) (GzStateP.zbytes bytes)])
           /\ rw_cells psegsAUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).

   
  Definition gz_decomp_user_stmtSAUW2 : Prop :=
    forall p g a1 a2 b n, 0 < n -> n < 2 ^ 32 -> exists f0, forall f, (f0 <= f)%nat ->
      rdcBA GZDECOMP_DEPTH_SAU GzReadP.GZDECOMP_TICKS_S AddrAUS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0))
        (fun m L tp => 0 < b /\ errno_addrA tp mod 4 = 0
           /\ rw_cells psegsAUS m (p + 160) [C8 (GzReadP.wz b)] /\ rw_cells psegsAUS m (p + 168) [C4 (GzReadP.wz n)]
           /\ buf_preA p g b n m L tp
           /\ (forall a, b <= a < b + n -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)))
        (GzReadP.in_buf b n)
        (fun r m' L' => let '(_, bytes, g') := r in
           rep_hnA m' L' p g' (Z.of_nat (length bytes)) b
           /\ GzReadM.gz_rhinv (gz_set_have 0 g') /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
           /\ gz_have g' = Z.of_nat (length bytes) /\ buf_bytesA b bytes m'
           /\ (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0)).

  Definition gz_read_stmtSAUW2 : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 = len -> exists f0, forall f, (f0 <= f)%nat ->
      rdcBA GZREAD_DEPTH_SAU GzReadP.GZREAD_TICKS_S AddrAUS.f_gz_read
        (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => Z.of_nat (length (fst r))) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzBoundS.gz_bndU g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0))
        (fun m L tp => 0 < b /\ errno_addrA tp mod 4 = 0 /\ buf_preA p g b len m L tp
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)))
        (GzReadP.in_buf b len)
        (fun r m' L' => hpostWA snd p r m' L' /\ buf_bytesA b (fst r) m'
           /\ (GzStateS.gz_how (snd r) = GzStateS.COPY -> GzStateS.gz_avail_in (snd r) = 0)).

  Definition gzread_stmtSAUW2 : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> exists f0, forall f, (f0 <= f)%nat ->
      rdcBA GZREADX_DEPTH_SAU GzReadP.GZREADX_TICKS_S AddrAUS.f_gzread
        (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzBoundS.gz_bndU g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0))
        (fun m L tp => 0 < b /\ errno_addrA tp mod 4 = 0 /\ buf_preA p g b len m L tp
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)))
        (GzReadP.in_buf b len)
        (fun r m' L' => let '(_, bytes, g') := r in hpostWA (fun _ => g') p r m' L' /\ buf_bytesA b bytes m'
           /\ (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0)).

  Definition gz_load_B2_stmtSAU : Prop :=
    forall p g (a1 a2 a3 : word) b len hv, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      0 < len ->
      rdoBA GZLOAD_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_load (fun hk => GzReadM.gz_load_m strerr gzerr hk g len)
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => 0 < p /\ GzReadM.gz_rhinv g)
        (fun m L tp => 0 < b /\ buf_preA p g b len m L tp /\ errno_addrA tp mod 4 = 0
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsAUS m hv [C4 w]) /\ GzStateAU.blk_shA m hv 4
           /\ forall a, hv <= a < hv + 4 ->
                ~ gzfpA L p g a /\ ~ GzReadP.in_buf b len a /\ ~ xsysA tp a
                /\ ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
        (fun a => GzReadP.in_buf b len a \/ (hv <= a < hv + 4))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repA m' L' p g' /\ GzReadM.gz_rhinv g' /\ buf_bytesA b bytes m'
           /\ rw_cells psegsAUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).

  Definition gz_load_in_B2_stmtSAU : Prop :=
    forall p g (a1 a2 a3 : word) bi ii hv, gz_in g = Some (bi, ii) -> Z.of_nat (length ii) = gz_size g ->
      bv_unsigned a2 mod 4294967296 = gz_size g - gz_avail_in g ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      rdoBA GZLOAD_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk g (gz_size g - gz_avail_in g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => 0 < p /\ 0 < gz_size g)
        (fun m L tp => (exists k, L bi = Some k /\ bv_unsigned a1 = LibBlkMapA.ab3_addr k + gz_avail_in g
                          /\ rw_cells psegsAUS m (LibBlkMapA.ab3_addr k)
                               [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))])
           /\ errno_addrA tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsAUS m hv [C4 w]) /\ GzStateAU.blk_shA m hv 4
           /\ forall a, hv <= a < hv + 4 -> ~ gzfpA L p g a /\ ~ xsysA tp a
                /\ ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
        (fun a => hv <= a < hv + 4)
        (fun r _ _ m' L' => let '(_, bytes, g1) := r in
           repA m' L' p (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)) g1)
           /\ (exists k, L' bi = Some k
                 /\ rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k)
                      [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))]
                 /\ rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k + gz_avail_in g) [CB (length bytes) (GzStateP.zbytes bytes)])
           /\ rw_cells psegsAUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).
End GzReadSAUW.
