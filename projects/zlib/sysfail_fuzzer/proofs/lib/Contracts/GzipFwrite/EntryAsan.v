(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg GzWriteSA GzCallA GzCallInstSA
  ArmStmtSA GzRepsCA LocPin0SA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWDepthBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzPutSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipPinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInputOrigin.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section Entry.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation gd := GzRepsCA.gz_defrepCA.
  #[local] Abbreviation gi := GzRepsCA.gz_infrepCA.
  #[local] Abbreviation gr := GzRhinvCA.gz_rhinvCA.
  #[local] Abbreviation state_blocks d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
  #[local] Abbreviation handle := (GzWriteSA.gz_ahandleA gd gi gr).
  #[local] Abbreviation depth := (GzPutSA.GZFWRITE_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
    GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation entry_pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (GzCallInstSA.gzc_AHEAPA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation wpost := (@GzWriteSA.gz_w_postA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
     GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA
     GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  #[local] Abbreviation keep := (GzCallA.gz_str_keptA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA
        GzCallInstSA.gzc_sys_fpA (GzCallInstSA.gzc_aclientA AI)).
  Definition entry : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf sz ni : Z) (src : list Z) (lo B : Z),
      let len:=sz*ni in bv_unsigned a3=p -> 0<p -> bv_unsigned a0=buf -> bv_unsigned a1=sz -> bv_unsigned a2=ni -> (len<2^64 -> len<2^31) ->
      handle m d LBL p g ->
      (gz_mode g = GZ_WRITE -> 0 < len < 2 ^ 31 ->
         0 < buf /\ bytes_at psegsAS m buf (zbytes src) /\ len <= Z.of_nat (length src) /\ Forall (fun b => 0 <= b < 256) src
         /\ keep (GzCallA.gz_blocksA LB LBL FK) sp tp buf (Z.of_nat(length src))
         /\ (buf < AddrAS.img_hi ->
             buf + len <= AddrAS.img_hi
             /\ forall a, 64 * (buf / 64) <= a < 64 * ((buf + len + 63) / 64) ->
                  (forall (LBs : list ablock) (s : Z),
                     (GzCallInstSA.gzc_aclientA AI) LBs s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of a))
                  \/ (forall mm : mem, GzCallInstSA.gzc_glob_shzA mm ->
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAS mm
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of a) 1))
         /\ TrampSysStmt2SA.buf_asanA m RNG buf len
         /\ (forall x, buf <= x < buf + Z.of_nat(length src) -> ~ GzStateBlkA.gzfpA (state_blocks d LBL) p g x)) ->
      (0 < len < 2 ^ 31 -> GzipInputOrigin.permitted (Driver.A.AsanW.ABase.al_fake AL)
        (Driver.A.AsanW.ABase.al_fake AL + Driver.A.AsanW.AFake_iface.FAKESZ) buf len) ->
      (gz_mode g = GZ_WRITE -> 0 < len < 2 ^ 31 -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX) ->
      (gz_size g = 0 -> 2 * gz_want g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX) ->
      GzipPinA.prefix_clean m -> (LocPin0SA.gz_locale_pin0A psegsAS AciLocaleSA.LOCP_SA) m tp ->
      entry_pre depth GzPutSA.GZFWRITE_TICKS_A AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG ((GzPutSA.gzfwrite_zA resv) g buf src sz ni d) st
        (wpost depth handle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p
           m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzfwrite) fc None m (seg_rom psegsAS)).

End Entry.
