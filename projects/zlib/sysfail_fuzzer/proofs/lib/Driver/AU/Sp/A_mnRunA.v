(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverSlotsA.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_syscalls. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RDriver_ifaceSAU RDriver_ifaceXSAU SAUSpInv SAUSpFrame AstrZeroA TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require RDriverBaseSA AstrOk SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StderrW0A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SysfailMainStmtAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnDiagA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnW0A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnWUA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnWRA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnWHA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnBrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnBrB. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnBrE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnLoopA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnXitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnPenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
 
Local Ltac clr_all := repeat match goal with H : _ |- _ => clear H end.
Local Ltac lcl := first [ clr_all; lia | lia ].
Local Ltac zcl := first [ clr_all; Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia ].
 
Local Ltac cnum := first [ (apply Z.leb_le; vm_compute; reflexivity) | (apply Z.ltb_lt; vm_compute; reflexivity) ].
Local Ltac dside := first [ (left; cnum) | (right; cnum) ].
Local Ltac nlia := first [ lia | cnum ].
Local Ltac nneq := first [ lia | (apply Z.eqb_neq; vm_compute; reflexivity) ].
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation fp_le := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le.
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation astate := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
Local Notation aptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).
Local Notation in_ranges := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges.

Lemma skipn_map_l : forall {X Y : Type} (f : X -> Y) n l, skipn n (map f l) = map f (skipn n l).
Proof. intros X Y f n. induction n as [|n IH]; intros [|x l]; cbn; auto. Qed.

 
Lemma sm_free_heap : forall L LF c p A n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LF c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (HB p A n :: LF) c.
Proof.
  intros L LF c p A n (pos & HP & NI). exists pos. split; [exact HP|]. intros [E|X]; [discriminate E| exact (NI X)].
Qed.

Lemma sm_free2_heap : forall L LF c p A n, sm_free2A L LF c -> sm_free2A L (HB p A n :: LF) c.
Proof.
  intros L LF c p A n (pos1 & pos2 & H1 & H2 & H3 & N1 & N2). exists pos1, pos2.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; intros [E|X]; [discriminate E| exact (N1 X)| discriminate E| exact (N2 X)].
Qed.

Section MnRun.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  Variables (L : alayout) (usp lo : Z) (m1 : mem) (RNG0 : footprint) (st1 : astate) (LB1 : list ablock) (so0 : stdout_st).
  Hypothesis HUSP : HIGHMEM_LO <= lo /\ ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A /\ usp mod 16 = 0
                    /\ usp + 192 <= 2 ^ 47.
  Hypothesis HRSTK : rng RNG0 lo (usp + -48 - lo).
  Hypothesis HRSTKS : rng RNG0 (shadow_of lo) (shadow_of (usp - 128) - shadow_of lo).
  Hypothesis HRTOP : rng RNG0 lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo).
  Hypothesis HRTOPS : rng RNG0 (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - shadow_of lo).
  Hypothesis HRIMG : rng RNG0 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
  Hypothesis HRIMGS : rng RNG0 (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo).
  Hypothesis HRFAKE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG0.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
   
  Hypothesis ACI_ERRNO8 : exists iv, In iv CI /\ fst iv <= 8 * (RERRNO_A / 8) /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_EFILE : exists iv, In iv CI /\ fst iv <= RSTDERR /\ RSTDERR + 232 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_PAEFB : exists iv, In iv CI /\ fst iv <= PAEF_BLOCK /\ PAEF_BLOCK + 24 <= snd iv.
  Hypothesis ACI_AEFX : exists iv, In iv CI /\ fst iv <= PAEF_EXT /\ PAEF_EXT + 4096 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_PVB : forall a, pv_bytes a -> exists iv, In iv CI /\ fst iv <= a < snd iv.
  Hypothesis ACI_PVS : forall a, pv_shad a -> exists iv, In iv CI /\ fst iv <= a < snd iv.
  

  Hypothesis ACI_ERRMSGS : exists iv, In iv CI /\ fst iv <= 8 * (AddrAUS.d_errmsgstr/8)
    /\ AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr <= snd iv.
  Hypothesis ACI_SYS : exists iv, In iv CI
                         /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent
                         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent <= snd iv.
  Hypothesis ACI_SBIO : exists iv, In iv CI /\ fst iv <= AddrAUS.d_sc_io /\ AddrAUS.d_sc_io + 32769 <= snd iv.
  Hypothesis ACI_SBFILE : exists iv, In iv CI /\ fst iv <= AddrAUS.d_sc_file /\ AddrAUS.d_sc_file + 65536 <= snd iv.
  Hypothesis ACI_SBASTR : exists iv, In iv CI /\ fst iv <= AddrAUS.d_sc_astr /\ AddrAUS.d_sc_astr + 40001 <= snd iv.
  Hypothesis ACI_SBWIN : exists iv, In iv CI /\ fst iv <= AddrAUS.d_ser_win /\ AddrAUS.d_ser_win + 32768 <= snd iv.
  Hypothesis HRESV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV.
  Hypothesis H1_heap : AHEAPa L RNG0 st1 LB1 m1.
  Hypothesis H1_rt : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m1.
  Hypothesis H1_stderr : stderr_wfile0A m1.    
  Hypothesis H1_stdout : stdout_file m1 so0.
  Hypothesis H1_exit : exit_kitA m1.
  Hypothesis EK : forall m m', exit_kitA m -> stderr_file m' -> DrvAgree.magree psegsAUS (mn_ekeep AI) m m' -> exit_kitA m'.
  Hypothesis GSF : forall m m', glob_shzA m ->
    DrvAgree.magree psegsAUS (fun a => exists a', in_ranges CI a' /\ a = shadow_of a') m m' -> glob_shzA m'.
   
  Hypothesis GTAB : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_shz_tabA m.
  Hypothesis EKC' : forall m m', exit_kitA m -> ArmStmtSAU.glob_shzSAU m' ->
    DrvAgree.magree psegsAUS (fun a => in_ranges CI a /\ ~ alib_w a) m m' -> exit_kitA m'.
   
  Variable with_slot : bool.
  Hypothesis TR : DriverSlotsA.target with_slot RESV AI exit_kitA runD (fun _ _ => True).
   
  Hypothesis HSMOC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FKC.
  Hypothesis UFE : In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; A_MN_EPI]
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  Hypothesis UMZ : In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  Hypothesis UFZ : In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  Hypothesis HZAL : In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; A_DZ_MALLOC_RA]
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  Hypothesis HTRM : forall r, In r OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.SAU_TR_MALLOC_RAS ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC :: r
          :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.atr_unwSAU L (wz (usp - 128)) (wz A_MN_TR_RA))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  Hypothesis HTRF : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC
                          :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.SAU_TR_FREE_RA
                          :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.atr_unwSAU L (wz (usp - 128)) (wz A_MN_TR_RA))
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  Variables (gp s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (LF : list ablock).
  Variables (j8 : list byte) (v0 v1 v2 v3 v4 v5 v6 v7 : word).

  

  Lemma afake_rng_fpk : forall R R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk L R R' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L R ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L R'.
  Proof using H1_heap usp.
    intros R R' FK (A & B & C).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ H1_heap) as SF.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ H1_heap) as (SD & _).
    split; [| split].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FK| exact A|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_sclr. exact SF.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FK| exact B|].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.shad_end_le
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_fake;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *; lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FK| exact C|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_sclr. exact SD.
  Qed.
  Hypothesis H1_frame : mn_frame usp j8 v0 v1 v2 v3 v4 v5 v6 v7 m1.
   
  Variable AB : Z.
  Hypothesis HAB : usp <= AB <= 2 ^ 47.
  Hypothesis H1_auxv : rauxv_okA m1 AB.
  Hypothesis H1_paef : PAEF_cellsIA m1.
  Hypothesis H1_dslc : dslc_cellsIA m1.
  Hypothesis H1_sptr : astdout_ptr_cells m1.
  Hypothesis H1_gsh : glob_shzA m1.
  Hypothesis H1_gshS : ArmStmtSAU.glob_stat_shzSAU m1.
  Hypothesis H1_astr : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AstrZeroA.ASTRZA m1.
  Hypothesis H1_sysz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.SYSZ_SAU m1.
  Hypothesis H1_sbufs : ArmStmtSAU.sbufs_cellsA m1.
  Hypothesis H1_dslw : shw psegsAUS m1 A_DSLC_LO (A_DSLC_HI - A_DSLC_LO).
  Hypothesis H1_penv : penvA_m m1.
  Hypothesis HLF : forall b, In b LF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk
                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b)
                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                                          + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b).
  Hypothesis HFAKE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ).
  Hypothesis SM5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LF 5.
  Hypothesis SLOT : if with_slot then DriverSlotsA.available L LF else True.
  Hypothesis SM4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LF
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_DS_FKC.
  Hypothesis SM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LF 0.
  Hypothesis SM23 : sm_free2A L LF 3.
   
  Hypothesis NOFK4 : forall a n, ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake
                                            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_DS_FKC) a n) LF.
  Hypothesis HTRC : ArmStmtSAU.atraces_okA L.
  Hypothesis HSP0 : usp - 48 - A_MN_FRAME + 128 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_sp0 L.
  Hypothesis HFRM : frm0 fc.
  Local Notation MRC := (mrc AI L usp lo m1 RNG0).
  Local Notation SP := (wz (usp + -128)).
  Local Notation POST := (fun r s' RNG' ms' => amain_postA exit_kitA lo r s' RNG' ms').

   
  Local Notation WRUN := [(usp + -144, usp + -128); (PAEF_BLOCK, PAEF_BLOCK + 12);
                          (AddrAUS.d_dsl_alloc_armed, AddrAUS.d_dsl_alloc_armed + 1)].

   
  Lemma img_keep : forall a, (exists iv, In iv CI /\ fst iv <= a < snd iv) ->
    ~ (A_READ_STAGE <= a < A_READ_STAGE + A_READ_STAGE_LEN) -> ~ (RERRNO_A <= a < RERRNO_A + 4) ->
    ~ (PAEF_BLOCK <= a < PAEF_BLOCK + 12) -> ~ (AddrAUS.d_dsl_alloc_armed <= a < AddrAUS.d_dsl_alloc_armed + 1) ->
    mn_keep AI usp a /\ outside WRUN a.
  Proof using HUSP.
    intros a (iv & IN & I1 & I2) N1 N2 N3 N4.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as I3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in I3.
    pose proof HUSP as (U0 & U1 & U2 & U3 & U4). unfold HIGHMEM_LO in U0.
    unfold MN_STACK_A, A_MN_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME,
      ArmStmtSAU.ARM_STACK_A in U2.
    split.
    - right. left. split; [exists iv; split; [exact IN| lia]|]. split; assumption.
    - cbn [outside]. repeat split; intros X; [lia| apply N3; exact X| apply N4; exact X].
  Qed.

   
  Lemma shad_keep : forall a', (exists iv, In iv CI /\ fst iv <= a' < snd iv) ->
    mn_keep AI usp (shadow_of a') /\ outside WRUN (shadow_of a').
  Proof using HUSP.
    intros a' (iv & IN & I1 & I2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as I3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as I0.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in I3.
    pose proof HUSP as (U0 & U1 & U2 & U3 & U4). unfold HIGHMEM_LO in U0.
    unfold MN_STACK_A, A_MN_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME,
      ArmStmtSAU.ARM_STACK_A in U2.
    split.
    - right. right. exists a'. split; [right; exists iv; split; [exact IN| lia]| reflexivity].
    - rewrite shadow_of_div8 by lia. unfold SHB, PAEF_BLOCK. cbn [outside].
      repeat split; intros X; Z.div_mod_to_equations; lia.
  Qed.

   
  Lemma mn_run_exit : forall RNG (s : PStateA) (m : mem) (p : aptr) (A cap : Z) (content : list Z)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 t3 t4 t5 t6 : word),
    MRC RNG (psa_m s) (HB p A cap :: LF) m -> psa_so s = so0 -> rd_binv m A cap content -> In cap mn_caps ->
    zlength content < cap -> 6 + Z.land (Driver.le16 content) 0x7fff <= zlength content ->
    implMDA RNG
      ('(status, n) <- runD (hdr_bitmap (Z.land (Driver.le16 content) 0x7fff) content)
                            (hdr_config (Z.land (Driver.le16 content) 0x7fff) content)
                            (hdr_payload (Z.land (Driver.le16 content) 0x7fff) content) ;;
       afreeD p ;;; mret (if Z.testbit (Driver.le16 content) 15 then count_status n else status)) s POST
      (MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
               s2 (wz (zlength content)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_CL_RA) fc None m (seg_rom psegsAUS)).
  Proof using ACI_ERRMSGS ACI_AEFX ACI_AUXV ACI_BUF ACI_DSLC ACI_EFILE ACI_ERRNO8 ACI_FILE ACI_PAEFB ACI_PVB ACI_PVS ACI_SBASTR ACI_SBFILE ACI_SBIO ACI_SBWIN ACI_SYS EK EKC' GSF GTAB H1_astr H1_auxv H1_dslc H1_dslw H1_exit H1_frame H1_gsh H1_gshS H1_heap H1_paef H1_penv H1_rt H1_sbufs H1_sptr H1_stderr H1_stdout H1_sysz HAB HFAKE HFRM HLF HRESV HRFAKE HRIMG HRIMGS HRSTK HRTOP HRTOPS HSMOC HSP0 HTRC HTRF HTRM HUSP HZAL NOFK4 SM0 SM23 SM4 SM5 SLOT TR UFE UFZ UMZ.
    intros RNG s m p A cap content ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 t3 t4 t5 t6
      MR SO (cb & rest & EC & LN & RW) CAPS HLT HRUN.
    pose proof MR as (HP & MI & ST & SZ & SW & KP & (errv & ER & EOK) & STG & FP).
    pose proof HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME,
      ArmStmtSAU.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (mn_caps_bound cap CAPS) as CBD.
    pose proof (usp_seg usp lo HUSP) as USPh.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP (or_introl eq_refl))
      as (_ & BR & RA & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ (proj1 BR)) as BL.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BL.
    assert (LC : zlength content = Z.of_nat (length cb)) by (rewrite EC; unfold zlength; rewrite length_map; reflexivity).
    remember (Z.land (Driver.le16 content) 0x7fff) as Lc eqn:ELc.
    assert (LC0 : 0 <= Lc < 32768) by (subst Lc; rewrite DriverByteFacts.land15_mod; apply Z.mod_pos_bound; lia).
    destruct cb as [|d0 [|d1 cb']]; [cbn in LC; lia| cbn in LC; lia|].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.byte_range d0) as Rd0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.byte_range d1) as Rd1.
    assert (E16 : Driver.le16 content = bv_unsigned d0 + bv_unsigned d1 * 256) by (rewrite EC; reflexivity).
    assert (ELc' : Lc = Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767) by (rewrite ELc, E16; reflexivity).
    rewrite E16.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rw_cells_bytes_at' _ _ _ _ RW) as BA.
    cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
    remember (skipn (Z.to_nat (2 + Lc)) (d0 :: d1 :: cb')) as qs eqn:EQS.
    assert (LQ : (4 <= length qs)%nat) by (subst qs; rewrite length_skipn; cbn [length] in *; lia).
    destruct qs as [|q0 [|q1 [|q2 [|q3 qr]]]]; cbn [length] in LQ; try lia.
    assert (BQ : bytes_at psegsAUS m (A + 2 + Lc) (q0 :: q1 :: q2 :: q3 :: qr ++ rest)).
    { pose proof BA as BA'.
      rewrite <- (firstn_skipn (Z.to_nat (2 + Lc)) (d0 :: d1 :: cb')) in BA'. rewrite <- EQS in BA'.
      rewrite <- app_assoc in BA'. apply (Mem.bytes_at_app psegsAUS) in BA'. destruct BA' as [_ BA2].
      rewrite length_firstn in BA2. cbn [length] in *.
      replace (A + Z.of_nat (Init.Nat.min (Z.to_nat (2 + Lc)) (S (S (length cb'))))) with (A + 2 + Lc) in BA2 by lia.
      exact BA2. }
     
    assert (EBM : hdr_bitmap Lc content
                  = bv_unsigned q0 + bv_unsigned q1 * 256 + bv_unsigned q2 * 65536 + bv_unsigned q3 * 16777216).
    { unfold hdr_bitmap, Driver.le32. rewrite EC.
      rewrite skipn_map_l, <- EQS.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (map bv_unsigned (q0 :: q1 :: q2 :: q3 :: qr)) 0) with (bv_unsigned q0).
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (map bv_unsigned (q0 :: q1 :: q2 :: q3 :: qr)) 1) with (bv_unsigned q1).
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (map bv_unsigned (q0 :: q1 :: q2 :: q3 :: qr)) 2) with (bv_unsigned q2).
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (map bv_unsigned (q0 :: q1 :: q2 :: q3 :: qr)) 3) with (bv_unsigned q3).
      lia. }
     
    assert (CIm : forall a cs, rw_cells psegsAUS m1 a cs ->
              (forall x, a <= x < a + Z.of_nat (cells_size cs) ->
                 (exists iv, In iv CI /\ fst iv <= x < snd iv) /\ ~ (A_READ_STAGE <= x < A_READ_STAGE + A_READ_STAGE_LEN)
                 /\ ~ (RERRNO_A <= x < RERRNO_A + 4)) ->
              rw_cells psegsAUS m a cs).
    { intros a cs RW1 HX. eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ KP RW1). intros x Hx.
      destruct (HX x Hx) as (H1 & H2 & H3). right. left. split; [| split; assumption].
      destruct H1 as (iv & IN & I1 & I2). exists iv. split; [exact IN| lia]. }
    pose proof H1_paef as (PBK1 & PBK2 & PBK3). pose proof H1_dslc as (DS1 & DS2 & DS3 & DS4 & DS5 & DS6 & DS7).
    pose proof ACI_PAEFB as (iva & INa & Ia1 & Ia2). pose proof ACI_DSLC as (ivd & INd & Id1 & Id2).
    assert (PBKm : rw_cells psegsAUS m PAEF_BLOCK [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 (wz 0); C4 (wz 0)]).
    { apply (CIm _ _ PBK1). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      split; [exists iva; split; [exact INa| lia]|]. unfold PAEF_BLOCK, A_READ_STAGE, A_READ_STAGE_LEN, RERRNO_A, RATP_A in *.
      split; lia. }
    assert (DSLm : rw_cells psegsAUS m AddrAUS.d_dsl_alloc_armed [C1 (Z_to_bv 8 0)]).
    { apply (CIm _ _ DS1). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      unfold A_DSLC_LO, A_DSLC_HI, A_READ_STAGE, A_READ_STAGE_LEN, RERRNO_A, RATP_A in *.
      split; [exists ivd; split; [exact INd| lia]|]. split; lia. }
     
    apply mpre.
    eapply (A_mn_hcfg RNG _ usp gp (wz RATP_A) F fc A (zlength content)
              (Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767) d0 d1 (cb' ++ rest));
      [lia| lia| lia| reflexivity| exact BA| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RA| lia| lia]| |].
    { intros HO. exfalso. rewrite <- ELc' in HO. lia. }
    intros _ a0' a1'. rewrite <- ELc'.
    eapply (A_mn_hrun RNG _ usp gp (wz RATP_A) F fc USPh A (zlength content) Lc lo q0 q1 q2 q3 (qr ++ rest)
              (repeat (Z_to_bv 8 0) 3) (Z_to_bv 8 0) (Z_to_bv 8 0) (wz 0) (wz 0));
      [lia| lia| lia| lia| reflexivity| exact BQ| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RA| lia| lia]
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap]
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRSTK| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap]| lia| lia]
      | exact ST| lia| lia| exact MI| exact PBKm| exact DSLm|].
    intros m' a4' PBK' DSL' MU' WM' MI' ST'.
    apply evtF_done. cbv beta.
     
    assert (AG : DrvAgree.magree psegsAUS (fun a => mn_keep AI usp a /\ outside WRUN a) m1 m').
    { eapply DrvAgree.magree_trans.
      - eapply magree_weakenM; [exact KP|]. intros a [Ha _]. exact Ha.
      - eapply magree_weakenM; [exact (DrvAgree.magree_of_munch psegsAUS _ _ _ MU' WM')|]. intros a [_ Ha]. exact Ha. }
    assert (AGm : DrvAgree.magree psegsAUS (fun a => outside WRUN a) m m') by exact (DrvAgree.magree_of_munch psegsAUS _ _ _ MU' WM').
    assert (HP' : AHEAPa L RNG (psa_m s) (HB p A cap :: LF) m').
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU'| exact WM'|].
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range; unfold fst, snd; cbv beta iota.
      - left. left. lia.
      - left. right. left. exists iva. split; [exact INa|]. clear - Ia1 Ia2. destruct iva as [x y]. cbn [fst snd] in *.
        unfold PAEF_BLOCK in *. lia.
      - left. right. left. exists ivd. split; [exact INd|]. clear - Id1 Id2. destruct ivd as [x y]. cbn [fst snd] in *.
        unfold A_DSLC_LO, A_DSLC_HI in *. lia. }
    pose proof (mrc_stdio AI L usp lo m1 RNG0 so0 ACI_EFILE ACI_FILE ACI_BUF H1_stderr H1_stdout RNG (psa_m s) _ m MR)
      as [SEm SOm].
    assert (SE' : stderr_file m').
    { eapply stderr_file_magree; [exact AGm| | exact (stderr_wfile0A_file _ SEm)]. intros a Ha. cbn [outside].
      unfold PAEF_BLOCK. repeat split; intros X; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { rewrite SO. eapply stdout_file_magree; [exact AGm| | exact SOm]. intros a Ha. cbn [outside].
      unfold PAEF_BLOCK. repeat split; intros X; lia. }
    assert (EX' : exit_kitA m').
    { apply (EK m1 m' H1_exit SE'). eapply magree_weakenM; [exact AG|]. intros a Ha. split.
      - exact (mn_ekeep_keep AI usp a Ha).
      - destruct Ha as [(H1 & H2)|(a' & H1 & ->)].
        + destruct H1 as (iv & IN & I1 & I2).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as I3.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in I3. unfold mn_iw in H2.
          cbn [outside]. repeat split; intros X; [lia| apply H2; right; right; right; right; unfold PAEF_BLOCK in *; lia
                                                  | apply H2; right; right; right; left; exact X].
        + destruct H1 as (iv & IN & I1 & I2). exact (proj2 (shad_keep a' (ex_intro _ iv (conj IN (conj I1 I2))))). }
     
    assert (KB : forall a cs iv, rw_cells psegsAUS m1 a cs -> In iv CI -> fst iv <= a ->
                   a + Z.of_nat (cells_size cs) <= snd iv ->
                   (a + Z.of_nat (cells_size cs) <= A_READ_STAGE \/ A_READ_STAGE + A_READ_STAGE_LEN <= a) ->
                   (a + Z.of_nat (cells_size cs) <= RERRNO_A \/ RERRNO_A + 4 <= a) ->
                   (a + Z.of_nat (cells_size cs) <= PAEF_BLOCK \/ PAEF_BLOCK + 12 <= a) ->
                   (a + Z.of_nat (cells_size cs) <= AddrAUS.d_dsl_alloc_armed \/ AddrAUS.d_dsl_alloc_armed + 1 <= a) ->
                   rw_cells psegsAUS m' a cs).
    { intros a cs iv RW1 IN H1 H2 D1 D2 D3 D4. eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AG RW1). intros x Hx.
      apply img_keep; [exists iv; split; [exact IN| lia]| lia| lia| lia| lia]. }
     
    assert (BC' : bytes_at psegsAUS m' A (map (Z_to_bv 8) content)).
    { rewrite EC, DrvAgree.zbytes_map_unsigned'.
      eapply DrvAgree.bytes_at_magree; [exact AGm| |].
      - pose proof BA as BA'. apply (Mem.bytes_at_app psegsAUS) in BA'. destruct BA' as [X _]. exact X.
      - intros x Hx. cbn [length] in Hx, LN. destruct BR as (BK & _). cbn [outside].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
        unfold PAEF_BLOCK. repeat split; intros X; lia. }
    assert (ER' : rw_cells psegsAUS m' RERRNO_A [C4 errv]).
    { eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AGm ER). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      cbn [outside]. unfold RERRNO_A, RATP_A, PAEF_BLOCK in *. repeat split; intros X; lia. }
    assert (SPTR' : astdout_ptr_cells m').
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ H1_heap
                  : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.relro_noneA m1) as R1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP'
                  : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.relro_noneA m') as R2.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.relro_noneA in R1, R2.
      assert (AGR : DrvAgree.magree psegsAUS (fun a => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= a
                                                    < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI) m1 m').
      { intros a Ha Hr. assert (E : m' (Mem.wa a) = m1 (Mem.wa a)) by (rewrite (R1 a Hr), (R2 a Hr); reflexivity).
        split; [exact E|]. unfold wview. rewrite E. exact (fun W => W). }
      destruct H1_sptr as [P1 P2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *.
      split; (eapply DrvAgree.rw_cells_magree; [exact AGR| eassumption|]); intros a Ha; cbn [cells_size csize] in Ha;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI; lia. }
    assert (DSL0' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.dslc_cells0SAU m').
    { split; [exact DSL'|].
      assert (KD : forall a cs, rw_cells psegsAUS m1 a cs -> A_DSLC_LO <= a -> a + Z.of_nat (cells_size cs) <= A_DSLC_HI ->
                     (a + Z.of_nat (cells_size cs) <= AddrAUS.d_dsl_alloc_armed \/ AddrAUS.d_dsl_alloc_armed + 1 <= a) ->
                     (a + Z.of_nat (cells_size cs) <= PAEF_BLOCK \/ PAEF_BLOCK + 12 <= a) ->
                     (a + Z.of_nat (cells_size cs) <= RERRNO_A \/ RERRNO_A + 4 <= a) ->
                     rw_cells psegsAUS m' a cs).
      { intros a cs RW1 HA1 HA2 HA3 HA4 HA5. eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AG RW1). intros x Hx.
        apply img_keep; [exists ivd; split; [exact INd| lia]| | | |];
          unfold A_DSLC_LO, A_DSLC_HI, A_READ_STAGE, A_READ_STAGE_LEN in *; lia. }
      unfold A_DSLC_LO, A_DSLC_HI in KD.
      split; [apply KD; [exact DS2| | | | |]; cbn [cells_size csize Nat.add]; unfold PAEF_BLOCK, RERRNO_A, RATP_A; lia|].
      split; [apply KD; [exact DS3| | | | |]; cbn [cells_size csize Nat.add]; unfold PAEF_BLOCK, RERRNO_A, RATP_A; lia|].
      split; [apply KD; [exact DS4| | | | |]; cbn [cells_size csize Nat.add]; unfold PAEF_BLOCK, RERRNO_A, RATP_A; lia|].
      split; [apply KD; [exact DS5| | | | |]; cbn [cells_size csize Nat.add]; unfold PAEF_BLOCK, RERRNO_A, RATP_A; lia|].
      split; [apply KD; [exact DS6| | | | |]; cbn [cells_size csize Nat.add]; unfold PAEF_BLOCK, RERRNO_A, RATP_A; lia|].
      apply KD; [exact DS7| | | | |]; cbn [cells_size csize Nat.add]; unfold PAEF_BLOCK, RERRNO_A, RATP_A; lia. }
    assert (AUX' : rauxv_okA m' AB).
    { destruct H1_auxv as (av & axvs & axr & rnd & C1 & B1 & B2 & XS).
      pose proof XS as (X1 & X2 & X3 & X4 & X5 & _).
      destruct ACI_AUXV as (ivx & INx & Ix1 & Ix2).
      exists av, axvs, axr, rnd. split; [| split; [| split]].
      - eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AG C1). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
        apply img_keep; [exists ivx; split; [exact INx| lia]| | | |];
          unfold RAUXV_CELL, PAEF_BLOCK, A_READ_STAGE, A_READ_STAGE_LEN, RERRNO_A, RATP_A in *; lia.
      - eapply DrvAgree.bytes_at_magree; [exact AG| exact B1|]. intros x Hx.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u64s_length in Hx.
        split; [left; lia| cbn [outside]; unfold PAEF_BLOCK; repeat split; intros X; lia].
      - eapply DrvAgree.bytes_at_magree; [exact AG| exact B2|]. intros x Hx. rewrite length_le8 in Hx.
        split; [left; lia| cbn [outside]; unfold PAEF_BLOCK; repeat split; intros X; lia].
      - exact XS. }
    assert (SZ' : stk_shz0 psegsAUS m' (usp + -128) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.shz0_munchA; [exact SZ| exact MU'|].
       
      cbn [disjoint_from].
      rewrite !shadow_of_div8 by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME,
        ArmStmtSAU.ARM_STACK_A; lia).
      unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      unfold SHB, PAEF_BLOCK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME,
        ArmStmtSAU.ARM_STACK_A.
      rewrite Z2Nat.id by (first [clear - HUSP; Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]). repeat split; clear - U0 U1 U2 U3 U4 USPh; Z.div_mod_to_equations; lia. }
    assert (SW' : stk_shw psegsAUS m' (usp + -128) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU).
    { unfold stk_shw, shw in *. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
      exact (wr_at_transport psegsAUS m m' _ _ SW WM'). }
    assert (GSH' : glob_shzA m').
    { apply (GSF m1 m' H1_gsh). eapply magree_weakenM; [exact AG|]. intros a (a' & Ha' & ->).
      destruct Ha' as (iv & IN & I1 & I2). exact (shad_keep a' (ex_intro _ iv (conj IN (conj I1 I2)))). }
    assert (KSHD : forall a', (exists iv, In iv CI /\ fst iv <= a' < snd iv) ->
                     m' (Mem.wa (shadow_of a')) = m1 (Mem.wa (shadow_of a'))
                     /\ (wview psegsAUS m1 (Mem.wa (shadow_of a')) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a')) <> None)).
    { intros a' Ha'. apply AG; [| exact (shad_keep a' Ha')].
      destruct Ha' as (iv & IN & I1 & I2).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as I3.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as I0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in I3.
      rewrite shadow_of_div8 by lia. unfold SHB. clear - I0 I1 I2 I3. Z.div_mod_to_equations. lia. }
    assert (DSLW' : shw psegsAUS m' A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)).
    { unfold shw in *. eapply DrvAgree.wr_at_magree; [exact AG| exact H1_dslw|]. intros x Hx.
      rewrite shadow_of_div8 in Hx by (unfold A_DSLC_LO; lia).
      unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (unfold A_DSLC_LO, A_DSLC_HI; lia). change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (clr_all; unfold A_DSLC_LO, A_DSLC_HI; Z.div_mod_to_equations; lia).
      replace x with (shadow_of (8 * (x - SHB))).
      - apply shad_keep. exists ivd. split; [exact INd|].
        clear - Id1 Id2 Hx. unfold A_DSLC_LO, A_DSLC_HI, SHB in *. Z.div_mod_to_equations. lia.
      - rewrite shadow_of_div8 by (clear - Hx; unfold A_DSLC_LO, A_DSLC_HI, SHB in *; Z.div_mod_to_equations; lia).
        rewrite Z.mul_comm, Z.div_mul by lia. lia. }
    assert (GSS' : ArmStmtSAU.glob_stat_shzSAU m').
    { assert (SHC : forall x lo' hi', (exists iv, In iv CI /\ fst iv <= lo' /\ hi' <= snd iv) -> 0 <= lo' ->
                      lo' / 8 + SHB <= x < (hi' - 1) / 8 + SHB + 1 -> lo' mod 8 = 0 ->
                      mn_keep AI usp x /\ outside WRUN x).
      { intros x lo' hi' (iv & IN & I1 & I2) H0 Hx H8.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as I3.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in I3.
        replace x with (shadow_of (8 * (x - SHB))).
        - apply shad_keep. exists iv. split; [exact IN|]. unfold SHB in *. Z.div_mod_to_equations. lia.
        - rewrite shadow_of_div8 by (unfold SHB in *; Z.div_mod_to_equations; lia).
          rewrite Z.mul_comm, Z.div_mul by lia. lia. }
      assert (Z0 : forall P len, (exists iv, In iv CI /\ fst iv <= 8 * (P / 8) /\ P + len <= snd iv) -> 0 <= P -> 0 < len ->
                     shz0 psegsAUS m1 P len -> shz0 psegsAUS m' P len).
      { intros P len CIP H0 HL S. unfold shz0, u8ro in *.
        eapply DrvAgree.bytes_at_magree; [exact AG| exact S|]. intros x Hx. rewrite repeat_length in Hx.
        rewrite shadow_of_div8 in Hx by lia. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
        change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
        apply (SHC x (8 * (P / 8)) (P + len) CIP); [Z.div_mod_to_equations; lia| | ].
        - rewrite Z.mul_comm, Z.div_mul by lia. lia.
        - rewrite Z.mul_comm, Z_mod_mult. reflexivity. }
      assert (Z1 : forall P len, (exists iv, In iv CI /\ fst iv <= 8 * (P / 8) /\ P + len <= snd iv) -> 0 <= P -> 0 < len ->
                     shz psegsAUS m1 P len -> shz psegsAUS m' P len).
      { intros P len CIP H0 HL S.
        apply (shz_magreeK usp _ m1 m' P len AG H0 HL S). intros x Hx.
        rewrite shadow_of_div8 in Hx by lia. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
        change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (clear - H0 HL; Z.div_mod_to_equations; lia).
        apply (SHC x (8 * (P / 8)) (P + len) CIP); [clear - H0; Z.div_mod_to_equations; lia| | ].
        - rewrite Z.mul_comm, Z.div_mul by lia. lia.
        - rewrite Z.mul_comm, Z_mod_mult. reflexivity. }
      assert (CD : forall P len, A_DSLC_LO <= 8 * (P / 8) -> P + len <= A_DSLC_HI ->
                     exists iv, In iv CI /\ fst iv <= 8 * (P / 8) /\ P + len <= snd iv)
        by (intros P len H1 H2; exists ivd; split; [exact INd| lia]).
      unfold A_DSLC_LO, A_DSLC_HI in CD.
      pose proof ACI_ERRNO8 as (ive & INe & Ie1 & Ie2). pose proof ACI_FILE as (ivf & INf & If1 & If2).
      pose proof ACI_BUF as (ivb & INb & Ib1 & Ib2). pose proof ACI_SYS as (ivs & INs & Is1 & Is2).
      pose proof H1_gshS as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & table).
      unfold ArmStmtSAU.glob_stat_shzSAU.
      split; [apply Z1; [apply CD; zcl| nlia| nlia| exact G1]|].
      split; [apply Z1; [apply CD; zcl| nlia| nlia| exact G2]|].
      split; [apply Z0; [apply CD; zcl| nlia| nlia| exact G3]|].
      split; [apply Z0; [apply CD; zcl| nlia| nlia| exact G4]|].
      split; [apply Z0; [apply CD; zcl| nlia| nlia| exact G5]|].
      split; [apply Z0; [apply CD; zcl| nlia| nlia| exact G6]|].
      split; [apply Z0; [apply CD; zcl| nlia| nlia| exact G7]|].
      split; [apply Z0; [apply CD; unfold PAEF_BLOCK; zcl| unfold PAEF_BLOCK; nlia| nlia| exact G8]|].
      split; [apply Z0; [apply CD; unfold PAEF_EXT, PAEF_EXT_MAX; zcl| unfold PAEF_EXT; nlia
                        | unfold PAEF_EXT_MAX; nlia| exact G9]|].
      split; [apply Z0; [exists ive; split; [exact INe| split; [exact Ie1| exact Ie2]]
                        | unfold RERRNO_A, RATP_A; nlia| nlia| exact G10]|].
      split; [apply Z0; [exists ivf; split; [exact INf| clear - If1 If2; Z.div_mod_to_equations; lia]| nlia| nlia| exact G11]|].
      split; [apply Z0; [exists ivb; split; [exact INb| clear - Ib1 Ib2; Z.div_mod_to_equations; lia]| nlia| nlia| exact G12]|].
      split.
      - apply Z0; [exists ivs; split; [exact INs| split; [eapply Z.le_trans; [exact Is1| cnum]| eapply Z.le_trans; [| exact Is2]; cnum]]
                  | cnum| cnum| exact G13].
      - apply Z0; [exact ACI_ERRMSGS|cnum|cnum|exact table]. }
     
    assert (GSHS' : ArmStmtSAU.glob_shzSAU m').
    { unfold ArmStmtSAU.glob_shzSAU. split; [exact (GTAB m' GSH')| split; [exact GSS'| exact DSLW']]. }
    assert (PV' : penvA_m m').
    { apply (penvA_m_keepR AI m1 m' L RNG0 st1 LB1 L RNG (psa_m s) (HB p A cap :: LF)); [| | exact H1_heap| exact HP'| exact H1_penv].
      - intros a Ha. apply AG; [unfold pv_bytes in Ha; destruct Ha as [Ha|Ha];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard in Ha; lia|].
        apply img_keep; [exact (ACI_PVB a Ha)| | | |]; unfold pv_bytes in Ha; destruct Ha as [Ha|Ha];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard, PAEF_BLOCK, A_READ_STAGE, A_READ_STAGE_LEN,
            RERRNO_A, RATP_A in *; lia.
      - intros a' Ha'. exact (KSHD a' (ACI_PVS a' Ha')). }
     
    assert (SYSZ' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.SYSZ_SAU m').
    { pose proof ACI_SYS as (ivs & INs & Is1 & Is2).
      pose proof H1_sysz as S1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.SYSZ_SAU,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_cells in S1 |- *.
      destruct S1 as (C1 & C2 & C3 & C4 & (junk & C5) & WF).
       
      assert (SZ_CB : forall n l, Z.of_nat (cells_size [CB n l]) = Z.of_nat n) by (intros n l; cbn [cells_size csize]; lia).
       
      split; [apply (KB _ _ ivs C1 INs); [eapply Z.le_trans; [exact Is1| cnum]| eapply Z.le_trans; [| exact Is2]; cnum
                                          | dside| dside| dside| dside]|].
      split; [apply (KB _ _ ivs C2 INs); [eapply Z.le_trans; [exact Is1| cnum]| eapply Z.le_trans; [| exact Is2]; cnum
                                          | dside| dside| dside| dside]|].
      split; [apply (KB _ _ ivs C3 INs); [eapply Z.le_trans; [exact Is1| cnum]| eapply Z.le_trans; [| exact Is2]; cnum
                                          | dside| dside| dside| dside]|].
      split; [apply (KB _ _ ivs C4 INs); [eapply Z.le_trans; [exact Is1| cnum]| eapply Z.le_trans; [| exact Is2]; rewrite SZ_CB; cnum
                                          | rewrite SZ_CB; dside| rewrite SZ_CB; dside| rewrite SZ_CB; dside| rewrite SZ_CB; dside]|].
      split; [exists junk; apply (KB _ _ ivs C5 INs); [eapply Z.le_trans; [exact Is1| cnum]| eapply Z.le_trans; [| exact Is2]; cnum
                                                       | dside| dside| dside| dside]| exact WF]. }
     
    assert (SBUFS' : ArmStmtSAU.sbufs_cellsA m').
    { pose proof H1_sbufs as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)).
      pose proof ACI_SBIO as (iv1 & IN1 & J1 & K1). pose proof ACI_SBFILE as (iv2 & IN2 & J2 & K2).
      pose proof ACI_SBASTR as (iv3 & IN3 & J3 & K3). pose proof ACI_SBWIN as (iv4 & IN4 & J4 & K4).
      unfold ArmStmtSAU.sbufs_cellsA.
      split; [exists io; apply (KB _ _ iv1 B1 IN1); [exact J1| eapply Z.le_trans; [| exact K1]; cnum| dside| dside| dside| dside]|].
      split; [exists fb; apply (KB _ _ iv2 B2 IN2); [exact J2| eapply Z.le_trans; [| exact K2]; cnum| dside| dside| dside| dside]|].
      split; [exists sa; apply (KB _ _ iv3 B3 IN3); [exact J3| eapply Z.le_trans; [| exact K3]; cnum| dside| dside| dside| dside]|].
      exists sw; apply (KB _ _ iv4 B4 IN4); [exact J4| eapply Z.le_trans; [| exact K4]; cnum| dside| dside| dside| dside]. }
     
    assert (ASTR' : exists sa, rw_cells psegsAUS m' AddrAUS.d_sc_astr [CB 40001 sa]
                               /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.AstrOk.astr_ok sa).
    {  
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AstrZeroA.astrzA_ok.
      pose proof H1_astr as ZA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AstrZeroA.ASTRZA in ZA |- *.
      pose proof ACI_SBASTR as (iv3 & IN3 & J3 & K3).
      apply (KB _ _ iv3 ZA IN3); [exact J3| eapply Z.le_trans; [| exact K3]; cnum| dside| dside| dside| dside]. }
    

    assert (TC' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.trun_cells1SAU m' (hdr_bitmap Lc content)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.trun_cells1SAU.
      split; [| split; [exact DSL0'| split; [exact SPTR'
                                           | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.SYSZ_SAU_sys_cells m' SYSZ')]]].
      rewrite EBM. hnf. split; [| split; [| split]].
      - apply Stdio_pure.rw_cells_app with (cs1 := [C1 (Z_to_bv 8 1)]) in PBK'. destruct PBK' as [X _]. exact X.
      - apply Stdio_pure.rw_cells_app with (cs1 := [C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)]) in PBK'.
        destruct PBK' as [_ X]. cbn [cells_size csize Nat.add] in X. exact X.
      - exists (wz 0). eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AG PBK2). intros x Hx.
        cbn [cells_size csize Nat.add] in Hx. apply img_keep; [exists iva; split; [exact INa| unfold PAEF_BLOCK in *; lia]| | | |];
          unfold PAEF_BLOCK, A_READ_STAGE, A_READ_STAGE_LEN, RERRNO_A, RATP_A in *; lia.
      - pose proof ACI_AEFX as (ivx & INx & Ix1 & Ix2).
        exists (repeat (Z_to_bv 8 0) 4096). split; [apply repeat_length|].
        eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AG PBK3). intros x Hx.
        cbv [cells_size csize Nat.add] in Hx. apply img_keep; [exists ivx; split; [exact INx| unfold PAEF_EXT in *; lia]| | | |];
          unfold PAEF_EXT, PAEF_BLOCK, A_READ_STAGE, A_READ_STAGE_LEN, RERRNO_A, RATP_A in *; lia. }
     
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
    { eapply (TR L RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                m' s [(p, A, cap)] LF p A cap Lc content AB lo errv (hdr_bitmap Lc content)).
       
      -   exact HP'.
      -   left; reflexivity.
      -   exact HLF.
      -   exact HFAKE.
      -   destruct with_slot; [|apply sm_free_heap; exact SM5].
        split; [apply sm_free_heap; exact SM5|].
        destruct SLOT as [class2 class0]. split; [apply sm_free_heap; exact class2|apply sm_free2_heap; exact class0].
      -   exact (sm_free_heap L LF _ p A cap SM4).
      -   exact (sm_free_heap L LF 0 p A cap SM0).
      -   exact (sm_free2_heap L LF 3 p A cap SM23).
      -   exact HTRC.
      -   exact HSMOC.
      -   exact (ex_intro _ ivd (conj INd (conj Id1 Id2))).
      -   exact NOFK4.
      -   exact HRESV.
      -   exact BC'.
      -   rewrite EC; apply DrvAgree.map_unsigned_range.
      -   lia.
      -   lia.
      -   lia.
      -   lia.
      -   clear - CAPS; unfold mn_caps in CAPS; repeat (destruct CAPS as [<-|CAPS]; [reflexivity|]); destruct CAPS.
      -   reflexivity.
      -   exact TC'.
      -   exact SYSZ'.
      -   exact SBUFS'.
      -   exact ASTR'.
      -   exact AUX'.
      -   rewrite unsigned_lit by lia; lia.
      -   lia.
      -   rewrite unsigned_lit by lia; exact ST'.
      -   lia.
      -   rewrite unsigned_lit by lia;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RDriver_ifaceSAU.PTARGET_RUN_STACK_SAU,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.TR_STACK_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_TR_FRAME,
            ArmStmtSAU.ARM_STACK_A; lia.
      -   rewrite unsigned_lit by lia; unfold A_MN_FRAME in HSP0;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.SAU_START_OFF; lia.
      -   exact ER'.
      -   exact EOK.
      -   exact MI'.
      -   exact HFRM.
      -   exact SO'.
      -   exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ H1_heap HP' H1_rt).
      -   rewrite unsigned_lit by lia; exact SZ'.
      -   rewrite unsigned_lit by lia; exact SW'.
      -   exact GSHS'.
      -   exact PV'.
      -   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRTOP| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap].
      -   rewrite unsigned_lit by lia; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRSTK| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap]| lia| lia].
      -   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRTOPS| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap].
      -   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap].
      -   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMGS| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap].
      -   exact (afake_rng_fpk RNG0 RNG FP HRFAKE).
      -   rewrite unsigned_lit by (unfold A_MN_TR_RA'; nlia); unfold A_MN_TR_RA'; nlia.
      -   rewrite unsigned_lit by (unfold A_MN_TR_RA'; nlia);
          unfold A_MN_TR_RA', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; nneq.
      -   rewrite unsigned_lit by (unfold A_MN_TR_RA'; nlia);
          unfold A_MN_TR_RA', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; nneq.
      -  
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.atr_cstopSAU; rewrite !unsigned_lit by lia; lia.
      -   exact HTRF.
      -   exact HTRM.
      -   exact HZAL.
      -   exact UMZ.
      -   reflexivity.
      -   rewrite unsigned_lit by lia; clear - U0 U1 U2 U3 U4 USPh; Z.div_mod_to_equations; lia.
      -   reflexivity.
      -   reflexivity.
      -   reflexivity.
      -   reflexivity.
      -   exact EX'. }
     
    intros [status n] s' RNG' ms' [FP' PO]. cbv beta iota.
    destruct PO as (w0 & w1 & w2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & F' & fc' & m'' & errv' & LF'
                    & EMS & HST & HN & MI'' & FRM'' & ST'' & ER'' & AUX'' & PRES & HP'' & SO'' & PBK'' & SZ'' & SW''
                    & GSZ'' & SYS'' & _).
    subst ms'.
    rewrite (unsigned_lit (usp + -128)) in ST'', PRES by lia.
    replace (ret_pc (wz A_MN_TR_RA')) with (wz A_MN_TR_RA')
      by (symmetry; apply ret_pc_even; unfold A_MN_TR_RA'; [lia| reflexivity]).
     
    assert (FRm : mn_frame usp j8 v0 v1 v2 v3 v4 v5 v6 v7 m'').
    { pose proof (mrc_frame AI L usp lo m1 RNG0 HUSP j8 v0 v1 v2 v3 v4 v5 v6 v7 H1_frame RNG (psa_m s) _ m MR) as FR0.
      unfold mn_frame in *.
      eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ PRES).
      - eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AGm FR0). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        cbn [outside]. unfold PAEF_BLOCK. repeat split; intros X; lia.
      - intros a Ha. cbn [cells_size csize Nat.add] in Ha. left. lia. }
    assert (SE'' : stderr_file m'').
    { eapply stderr_file_magree; [exact PRES| | exact SE']. intros a Ha. right. right. right. left.
      destruct ACI_EFILE as (iv & I1 & I2 & I3). split; [exists iv; split; [exact I1| lia]|].
      unfold alib_w, A_DSLC_LO, A_DSLC_HI, RERRNO_A. lia. }
    assert (EX'' : exit_kitA m'').
    { apply (EKC' m' m'' EX' GSZ'').
      intros a Ha Hc. apply (PRES a Ha). right. right. right. left. exact Hc. }
    assert (XC'' : XC AI exit_kitA L usp lo RNG0 j8 v0 v1 v2 v3 v4 v5 v6 v7 RNG' s' (HB p A cap :: LF') m'').
    {  
      split; [exact HP''|]. split; [exact MI''|]. split; [exact ST''|]. split; [first [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FP FP')| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_le_r _ _ _ _ FP FP')]|].
      split; [exact FRm|]. split; [exact EX''|]. split; [exact SE''| exact SO'']. }
    rewrite DriverByteFacts.testbit15 by lia.
    destruct (Z.leb_spec 128 (bv_unsigned d1)) as [C1|C1]; cbv iota.
    -  
      replace (DriverByteFacts.sx8 (bv_unsigned d1)) with (bv_unsigned d1 - 256)
        by (unfold DriverByteFacts.sx8; destruct (Z.ltb_spec (bv_unsigned d1) 128); lia).
      destruct PBK'' as (bits & NC).
      apply mpre.
      eapply (A_mn_dtail_c RNG' _ usp gp (wz RATP_A) F' fc' (bv_unsigned d1) n bits); [lia| lia| exact NC
        | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [first [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FP FP')| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_le_r _ _ _ _ FP FP')]| exact HRIMG| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrA.mzap]|].
      intros a0'' a1''. apply evtF_done. cbv beta.
      replace (if n <? 251 then n else 251) with (count_status n) by (unfold count_status, Driver.COUNT_MAX; reflexivity).
      apply (mn_free_exit AI exit_kitA L usp lo RNG0 HUSP HRSTK HRTOP HRIMG HRIMGS ACI_EFILE ACI_FILE ACI_BUF EK UFE UFZ
               j8 v0 v1 v2 v3 v4 v5 v6 v7 gp (count_status n) RNG' s' (HB p A cap :: LF') m'' p A cap);
        [unfold count_status, Driver.COUNT_MAX; destruct (Z.ltb_spec n 251); lia| exact XC''| left; reflexivity].
    -  
      replace (DriverByteFacts.sx8 (bv_unsigned d1)) with (bv_unsigned d1)
        by (unfold DriverByteFacts.sx8; destruct (Z.ltb_spec (bv_unsigned d1) 128); lia).
      apply mpre.
      eapply (A_mn_dtail_nc RNG' _ usp gp (wz RATP_A) F' fc' (bv_unsigned d1) status); [lia| lia|].
      apply evtF_done. cbv beta.
      apply (mn_free_exit AI exit_kitA L usp lo RNG0 HUSP HRSTK HRTOP HRIMG HRIMGS ACI_EFILE ACI_FILE ACI_BUF EK UFE UFZ
               j8 v0 v1 v2 v3 v4 v5 v6 v7 gp status RNG' s' (HB p A cap :: LF') m'' p A cap);
        [lia| exact XC''| left; reflexivity].
  Qed.
End MnRun.
