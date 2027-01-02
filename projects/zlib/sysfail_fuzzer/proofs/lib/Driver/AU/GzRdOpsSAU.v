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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzHandleSAU GzReadSAU.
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

Section GzRdOpsSAU.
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
   
  Variables GZGETC_DEPTH_SAU GZFREAD_DEPTH_SAU GZUNGETC_DEPTH_SAU : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wz := GzReadP.wz.
  #[local] Abbreviation rdoA :=
    (GzReadSAU.rdo_contractA (rc:=rc) AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep).
  #[local] Abbreviation repA := (GzReadSAU.repA gz_defrep gz_infrep).
  #[local] Abbreviation buf_preA := (GzReadSAU.buf_preA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation buf_bytesA := GzReadSAU.buf_bytesA.
   
  #[local] Abbreviation gz_whinvA := (GzCallAU.gz_whinvA psegsAUS).

   
  Definition rdo_hpostA {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option ablk3) -> mem
      -> (N -> option ablk3) -> Prop :=
    fun res _ _ m' L' => repA m' L' p (gres res) /\ GzReadM.gz_rhinv (gres res).
   
  Definition rdo_nrpostA {A : Type} (r0 : A) (gres : A -> gzst) (p : Z) (g : gzst) : A -> mem -> (N -> option ablk3)
      -> mem -> (N -> option ablk3) -> Prop :=
    fun res m L m' L' => res = r0 /\ gres res = g /\ repA m' L' p g
      /\ (gz_whinvA m L p g -> gz_whinvA m' L' p g).
   
  Definition rdo_hpostWA {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option ablk3) -> mem
      -> (N -> option ablk3) -> Prop :=
    fun res _ _ m' L' => repA m' L' p (gres res) /\ GzReadRun.gz_rdW (gres res).

  #[local] Abbreviation ohpostA := rdo_hpostA.
  #[local] Abbreviation ohpostWA := rdo_hpostWA.
  #[local] Abbreviation nrpostA := rdo_nrpostA.

  Definition gzgetc_stmtSAU : Prop :=
    forall p g, exists f0, forall f, (f0 <= f)%nat ->
      rdoA GZGETC_DEPTH_SAU GzRdOpsP.GZGETC_TICKS_S AddrAUS.f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f g) fst p g
        (GzRdOpsP.no_args3 p) (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ GzBoundS.gz_bndU g)
        (fun _ _ tp => errno_addrA tp mod 4 = 0) GzReadP.no_buf (ohpostA snd p).

  Definition gzfread_stmtW_SAU : Prop :=
    forall p g b size nitems, exists f0, forall f, (f0 <= f)%nat ->
      rdoA GZFREAD_DEPTH_SAU GzRdOpsP.GZFREAD_TICKS_W AddrAUS.f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p)
        (fun g => 0 < p /\ GzReadRun.gz_rdW g /\ GzBoundS.gz_bndU g)
        (fun m L tp => 0 < b /\ errno_addrA tp mod 4 = 0 /\ buf_preA p g b (GzRdOpsP.fread_len size nitems) m L tp)
        (GzReadP.in_buf b (GzRdOpsP.fread_len size nitems))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repA m' L' p g' /\ GzReadRun.gz_rdW g' /\ buf_bytesA b bytes m').

  Definition gzungetc_stmtW_SAU : Prop :=
    forall p g c, -2147483648 <= c < 2147483648 -> exists f0, forall f, (f0 <= f)%nat ->
      rdoA GZUNGETC_DEPTH_SAU GzRdOpsP.GZUNGETC_TICKS_W AddrAUS.f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p)
        (fun g => 0 < p /\ GzReadRun.gz_rdW g /\ GzBoundS.gz_bndU g /\ GzHandleSAU.gz_rbufU g)
        (fun _ _ tp => errno_addrA tp mod 4 = 0) GzReadP.no_buf (ohpostWA snd p).

  Definition gzgetc_nr_stmtSAU : Prop :=
    forall p g,
      rdoA GZGETC_DEPTH_SAU 0 AddrAUS.f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 g) fst p g
        (GzRdOpsP.no_args3 p) (fun g => 0 < p /\ gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (nrpostA (-1, g) snd p g).

  Definition gzfread_nr_stmtSAU : Prop :=
    forall p g b size nitems,
      rdoA GZFREAD_DEPTH_SAU 0 AddrAUS.f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p)
        (fun g => 0 < p /\ gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (nrpostA (0, [], g) snd p g).

  Definition gzungetc_nr_stmtSAU : Prop :=
    forall p g c, -2147483648 <= c < 2147483648 ->
      rdoA GZUNGETC_DEPTH_SAU 0 AddrAUS.f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p)
        (fun g => 0 < p /\ gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (nrpostA (-1, g) snd p g).

   
  Definition gzfread_stmtW2_SAU : Prop :=
    forall p g b size nitems, exists f0, forall f, (f0 <= f)%nat ->
      rdoA GZFREAD_DEPTH_SAU GzRdOpsP.GZFREAD_TICKS_W AddrAUS.f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p)
        (fun g => 0 < p /\ GzReadRun.gz_rdW g /\ GzBoundS.gz_bndU g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0))
        (fun m L tp => 0 < b /\ errno_addrA tp mod 4 = 0 /\ buf_preA p g b (GzRdOpsP.fread_len size nitems) m L tp
           /\ (forall a, b <= a < b + GzRdOpsP.fread_len size nitems -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)))
        (GzReadP.in_buf b (GzRdOpsP.fread_len size nitems))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repA m' L' p g' /\ GzReadRun.gz_rdW g' /\ buf_bytesA b bytes m'
           /\ (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0)).
End GzRdOpsSAU.
