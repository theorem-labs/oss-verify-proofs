(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS SysAbsentOk AstrOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablk3 := (aptrA * Z * Z)%type.
Definition ab3_addr (b : ablk3) : Z := snd (fst b).
Definition ab3_size (b : ablk3) : Z := snd b.
Definition to_ablock (b : ablk3) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap (fst (fst b))) (snd (fst b)) (snd b).

 
Definition A_DSLC_LO : Z := AddrAS.d_fa_n.
Definition A_DSLC_HI : Z := AddrAS.d_environ.
Definition alib_w (a : Z) : Prop :=
  (A_DSLC_LO <= a < A_DSLC_HI) \/ (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024)
  \/ (RERRNO_A <= a < RERRNO_A + 4).
Definition A_GOT_STDOUT : Z := AddrAS.a_dsl_vnote_v_4.
Definition A_STDOUT_CONST : Z := AddrAS.d_stdout.
Definition astdout_ptr_cells (m : mem) : Prop :=
  rw_cells psegsAS m A_GOT_STDOUT [C8 (wz A_STDOUT_CONST)] /\ rw_cells psegsAS m A_STDOUT_CONST [C8 (wz RSTDOUT)].
Definition ARM_STACK_A  : Z := 131072.
Definition vhullA_lo (vA : Z) : Z := 64 * (vA / 64).
Definition vhullA_hi (vA : Z) : Z := 64 * ((vA + VSIZE + 63) / 64).
Definition vhull_okA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) (vA : Z) : Prop :=
  shw psegsAS m (vhullA_lo vA) (vhullA_hi vA - vhullA_lo vA)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (vhullA_lo vA))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (vhullA_hi vA)
        - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (vhullA_lo vA)).
 
Definition sbufs_cellsA (m : mem) : Prop :=
  (exists io, rw_cells psegsAS m AddrAS.d_sc_io [CB 32769 io]) /\ (exists fb, rw_cells psegsAS m AddrAS.d_sc_file [CB 65536 fb])
  /\ (exists sa, rw_cells psegsAS m AddrAS.d_sc_astr [CB 40001 sa]) /\ (exists sw, rw_cells psegsAS m AddrAS.d_ser_win [CB 32768 sw]).
Definition astr_okSA (m : mem) : Prop :=
  exists sa, rw_cells psegsAS m AddrAS.d_sc_astr [CB 40001 sa] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.AstrOk.astr_ok sa.



Definition glob_stat_shzSA (m : mem) : Prop :=
  shz psegsAS m AddrAS.d_dsl_alloc_armed 1 /\ shz psegsAS m AddrAS.d_fa_ready 1 /\ shz0 psegsAS m AddrAS.d_ihdr 48
  /\ shz0 psegsAS m AddrAS.d_sc_in 8 /\ shz0 psegsAS m AddrAS.d_sc_out 8 /\ shz0 psegsAS m AddrAS.d_sc_dict 8
  /\ shz0 psegsAS m AddrAS.d_sc_win 8
  /\ shz0 psegsAS m PAEF_BLOCK 24 /\ shz0 psegsAS m PAEF_EXT PAEF_EXT_MAX
  /\ shz0 psegsAS m RERRNO_A 4
  /\ shz0 psegsAS m RSTDOUT 232 /\ shz0 psegsAS m RSTDOUT_BUF 1024
  /\ shz0 psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)
  /\ shz0 psegsAS m AddrAS.d_errmsgstr AddrAS.dz_errmsgstr.


Definition glob_shzSA (m : mem) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_shz_tabA m /\ glob_stat_shzSA m
  /\ shw psegsAS m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO).



Definition SA_STK_WORST : Z := 3464.
Definition SA_STK_MALLOC : Z := 3098.
Definition SA_STK_FREE : Z := 3034.
Definition SA_STK_FAKE : Z := 3464.
Definition SA_STK_BLK : Z := 3464.
Definition SA_STK_ICPT : Z := 2412.
 
Lemma ARM_STACK_A_coversSA :
  SA_STK_WORST <= ARM_STACK_A
  /\ SA_STK_MALLOC + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK <= ARM_STACK_A
  /\ SA_STK_FREE + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK <= ARM_STACK_A
  /\ SA_STK_FAKE + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK <= ARM_STACK_A
  /\ SA_STK_BLK + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK <= ARM_STACK_A
  /\ SA_STK_ICPT + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ICPT_DEPTH + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.FMT_FP_DEPTH <= ARM_STACK_A.
Proof. vm_compute. repeat split; discriminate. Qed.

Section ArmStmtSA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Record actxA : Type := ACTXA {
    ac_sp : Z;
    ac_s1 : Z;
    ac_fr : Z;
    ac_gp : Z;
    ac_buf : ablk3;
    ac_lb : list ablk3;
    ac_fk : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock;
    ac_pay : Z;
    ac_cfg : Z;
    ac_lo : Z;
    ac_ab : Z;
    ac_L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout
  }.
  Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
  Definition scratch_okA (m : mem) (d : DS) (LA : list ablk3) : Prop :=
    zt_in_ok (d_t d) = true /\ zt_out_ok (d_t d) = true /\ zt_dict_ok (d_t d) = true /\ zt_win_ok (d_t d) = true
    /\ exists (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (j1 j2 j3 : list byte),
         LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]

         /\ rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz (A2 + 16))]
         /\ rw_cells psegsAS m AddrAS.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegsAS m AddrAS.d_sc_win [C8 (wz (A4 + 16))]
         /\ rw_cells psegsAS m (A1 + 16) [CB 8192 j1] /\ rw_cells psegsAS m (A2 + 16) [CB 16384 j2] /\ rw_cells psegsAS m (A3 + 16) [CB 32768 j3].
  Definition pws (c : vmc) : list Z := map (fun x : Z * Z * Z => snd (fst x)) (mv_h c).
   
  Definition V_A (F : actxA) : Z := ac_fr F + SA_V_OFF.

  

  Definition MemInvAc (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) : Prop :=
    exists (LA LBL : list ablk3) (errv : word),
      VAT psegsAS m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsAS m (mv_arena c) (d_arena d) LA /\ scratch_okA m d LA
      /\ AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m
      /\ librep m d (pws c) LA LBL
      /\ aef_cells psegsAS PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (psa_so s)
      /\ bytes_at psegsAS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsAS m (ac_cfg F) (to_bytes (d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ rw_cells psegsAS m RERRNO_A [C4 errv] /\ astdout_ptr_cells m
      /\ mem_inv psegsAS m /\ stk psegsAS m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
      /\ RtCellsA.rt_cellsA m
      /\ stk_shz0 psegsAS m (ac_sp F) ARM_STACK_A /\ stk_shw psegsAS m (ac_sp F) ARM_STACK_A
      /\ shz0 psegsAS m (V_A F) SA_V_SIZE /\ glob_shzSA m

      /\ vhull_okA RNG m (V_A F)

      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG m
      /\ errv = wz (zt_errno (d_t d))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m (zt_sys (d_t d))
      /\ sbufs_cellsA m
      /\ (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
            GzBoundS.gz_runU (d_steps d) g)
      /\ astr_okSA m.
  Definition MemInvA (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) : Prop :=
    exists c : vmc, MemInvAc F RNG d s m c.
  Definition aclientA (F : actxA) (W : Z -> Prop) (a : Z) : Prop :=

    (ac_sp F <= a < 2^47 /\ ~ W a)
    \/ (exists b, In b (ac_lb F) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
    \/ (exists b, In b (ac_fk F) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= a
                  < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b /\ ~ W a)

    \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a
        /\ ~ alib_w a)

    \/ (exists a', ((ac_sp F <= a' < 2^47)
                    \/ (exists b, In b (ac_fk F) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= a'
                                  < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                    + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b))
                   /\ ~ W a' /\ a = shadow_of a').
  Definition presFA (F : actxA) (W : Z -> Prop) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> aclientA F W a -> m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None).
  Definition winVA (F : actxA) (a : Z) : Prop := V_A F <= a < V_A F + SA_V_SIZE.
  Definition sm_free2A (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout)
      (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (c : Z) : Prop :=
    exists pos1 pos2, 0 <= pos1 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_nframes c
      /\ 0 <= pos2 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_nframes c /\ pos1 <> pos2
      /\ ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_frame L c pos1)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c)) LB
      /\ ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_frame L c pos2)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c)) LB.
  

  Definition open_trace_prefix :=
    [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_gz_open + 0x64; AddrAS.f_target_run + 0x778].
  Definition open_trace_rows (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) := forall tail,
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC :: (AddrAS.f_target_run + 0x15d4) :: tail) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
    In (open_trace_prefix ++ tail) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).
  Definition ATRACES_A : list (list Z) :=
    [[OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_fa_zalloc_hook + 0x5c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_inflateInit2_ + 0x2a8];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_deflateEnd + 0x14c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_deflateEnd + 0x19c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_deflateEnd + 0x1ec];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_deflateEnd + 0x23c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_deflateEnd + 0x270];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_inflateEnd + 0x128];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_inflateEnd + 0x15c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_inflateReset2 + 0x184];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_inflateCopy + 0x1e0];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_deflateInit2_ + 0x1c0];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_deflateInit2_ + 0x35c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_deflateInit2_ + 0x3a4];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_deflateInit2_ + 0x3ec];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_deflateInit2_ + 0x478];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_inflateInit2_ + 0x13c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_updatewindow + 0xd8; AddrAS.f_gz_decomp + 232];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_updatewindow + 0xd8; AddrAS.f_uncompress2_z + 0x3a8; AddrAS.f_uncompress2 + 0x68];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_updatewindow + 0xd8; AddrAS.f_uncompress2_z + 0x3ec; AddrAS.f_uncompress2 + 0x68];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_updatewindow + 0xd8; AddrAS.f_uncompress2_z + 0x3a8; AddrAS.f_uncompress + 0x48];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_updatewindow + 0xd8; AddrAS.f_uncompress2_z + 0x3ec; AddrAS.f_uncompress + 0x48];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_inflateBackEnd + 0x7c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_deflateCopy + 0x634];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_deflateCopy + 0x664];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_deflateCopy + 0x690];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_deflateCopy + 0x6c0];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_deflateCopy + 0x6e0];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_inflateReset + 0x178];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclearerr + 0xcc];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzrewind + 0x1d8];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzseek64 + 0x24c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_look + 0x274];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_look + 0x284];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_look + 0x2a0];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_look + 0x2b0];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_init + 0x1dc];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_init + 0x1ec];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_init + 0x208];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_error + 0x84];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_open + 0x644];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_open + 0x64c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_open + 0x7b8];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzdopen + 0x60];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_r + 0x90];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_r + 0xac];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_r + 0xf0];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_r + 0x118];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x14c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x168];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x194];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x1c4];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_gzdopen + 0x28];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_gz_open + 0x64];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_gz_open + 0x408];
     open_trace_prefix; open_trace_prefix ++ [AddrAS.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_gz_look + 0x198];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_gz_look + 0x1c8];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_gz_init + 0x6c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_gz_init + 0x14c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; AddrAS.f_gz_error + 0xec]].
  

  Definition sync_trace_prefix := [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_inflateSync + 0x5dc;
    AddrAS.f_dsl_step + 0x2074; AddrAS.f_target_run + 0x778].
  Definition sync_trace_rows (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) := forall tail,
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC :: (AddrAS.f_target_run + 0x15d4) :: tail) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
    In (sync_trace_prefix ++ tail) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).
  Definition atraces_okA (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) : Prop :=
    Forall (fun t => In t (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)) ATRACES_A /\ sync_trace_rows L /\ open_trace_rows L.
  Lemma atraces_inA : forall L t, atraces_okA L -> In t ATRACES_A ->
    In t (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).
  Proof. intros L t [H _] I. rewrite Forall_forall in H. exact (H t I). Qed.
   
  Definition actx_okA (F : actxA) : Prop :=

    ac_sp F mod 32 = 0 /\ ATOP + 4096 <= ac_lo F /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F <= ac_ab F /\ ac_ab F <= 2^47
    /\ ac_fr F mod 32 = 0 /\ In (ac_buf F) (ac_lb F)

    /\ ac_sp F - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ)
    /\ (forall b, In b (ac_fk F) ->
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b))

    /\ (exists c, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c)
                        (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c)) (ac_fk F)
                  /\ SA_V_OFF + SA_V_SIZE <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c)

    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 4
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; (AddrAS.f_dsl_zalloc + 0x68)] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U (ac_L F))
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U (ac_L F))

    /\ amem_rng (V_A F) SA_V_SIZE /\ AddrAS.img_hi <= V_A F

    /\ V_A F + SA_V_SIZE <= ac_ab F

    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0
    /\ sm_free2A (ac_L F) (ac_fk F) 3

    /\ atraces_okA (ac_L F).
  Definition actx_siteA (F : actxA) : Prop :=
    ac_sp F mod 32 = 0 /\ ATOP + 4096 <= ac_lo F /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F <= ac_ab F /\ ac_ab F <= 2^47
    /\ ac_fr F mod 32 = 0 /\ In (ac_buf F) (ac_lb F)
    /\ ac_sp F - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ)
    /\ (forall b, In b (ac_fk F) ->
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b))
    /\ (exists c, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c)
                        (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c)) (ac_fk F)
                  /\ SA_V_OFF + SA_V_SIZE <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c)
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; (AddrAS.f_dsl_zalloc + 0x68)] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U (ac_L F))
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U (ac_L F))
    /\ amem_rng (V_A F) SA_V_SIZE /\ AddrAS.img_hi <= V_A F
    /\ V_A F + SA_V_SIZE <= ac_ab F

    /\ atraces_okA (ac_L F).
  Lemma actx_okA_site : forall F, actx_okA F -> actx_siteA F.
  Proof.
    intros F (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & _ & A13 & A14 & A15 & A16 & A17 & _ & _ & AT).
    repeat (split; [assumption|]). exact AT.
  Qed.
  Definition push_fkA (F : actxA) (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) : actxA :=
    ACTXA (ac_sp F) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F) (b :: ac_fk F) (ac_pay F) (ac_cfg F) (ac_lo F)
          (ac_ab F) (ac_L F).
  Lemma actx_site_pushA : forall F F',
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk F' (F' + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 4) ->
    actx_siteA (push_fkA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 4) F'
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 4))).
  Proof.
    intros F F' (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & (c & A11 & A11') & _ & A13 & A14 & A15 & A16 & A17
                 & _ & _ & AT) BK.
    unfold actx_siteA, push_fkA, V_A. cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
    repeat (split; [assumption|]).
    split; [intros b [<- | Hb]; [exact BK| exact (A10 b Hb)]|].
    split; [exists c; split; [right; exact A11| exact A11']|].
    repeat (split; [assumption|]). exact AT.
  Qed.
   
  Lemma push_sm_free_neqA : forall F F' c c', c <> c' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) c ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F)
      (ac_fk (push_fkA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c') F'
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize c')))) c.
  Proof.
    intros F F' c c' NE (pos & Hp & NI). exists pos. split; [exact Hp|].
    unfold push_fkA. cbn [ac_fk]. intros [E|H]; [injection E; intros; lia| exact (NI H)].
  Qed.

  Definition fpA (F : actxA) (RNG : footprint) : Prop :=
    rng RNG (ac_lo F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F) - ac_lo F)
    /\ rng RNG (shadow_of (ac_lo F))
         (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)) - shadow_of (ac_lo F))
    /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
    /\ rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.afake_rng (ac_L F) RNG
    /\ rng RNG (V_A F) SA_V_SIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) SA_V_SIZE))

    /\ rng RNG (ac_fr F) 2048 /\ rng RNG (shadow_of (ac_fr F)) 256.
   
   
   
   
  Definition ds_fkblkA (FB : Z) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_DS_FKC) FB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC).
  Definition arm_ctxA (F : actxA) (FB : Z) : actxA := push_fkA F (ds_fkblkA FB).
  

  Definition dframeA (F : actxA) (FB : Z) (lo mid : list byte) (sv : list word) (m : mem) : Prop :=
    rw_cells psegsAS m (ac_s1 F) (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv).
   
  Definition dfkA (FB : Z) (m : mem) : Prop :=
    rw_cells psegsAS m FB [C8 (wz SA_DS_MAGIC); C8 (wz SA_DS_DESC); C8 (wz SA_DSL_STEP)]
    /\ (exists bs : list byte, rw_cells psegsAS m (FB + SA_DS_LOC) [CB SA_DS_LOCSZ bs])
    /\ rw_cells psegsAS m (shadow_of FB) sa_ds_shcells.
   
  Definition winArmSA (F : actxA) (FB : Z) (a : Z) : Prop :=
    (FB + SA_DS_LOC <= a < FB + SA_DS_FKN) \/ winVA F a.
  

  Definition arm_regsSA (F : actxA) (FB : Z) (rcw : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) : bvmap 5 word :=
    mkR ra (wz (ac_s1 F)) gp tp t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7
        (wz FB) (wz (shadow_of FB)) (wz (V_A F)) rcw s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

  Definition arm_postSA (F : actxA) (FB : Z) (k : N) (d : DS) (m : mem) (sv : list word) (gp tp : word)
      (r : Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(rc0, d4) := r in
    exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (lo' mid' : list byte),
      ms' = MS (arm_regsSA F FB (wz rc0) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz SA_DEPI) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc' /\ 0 <= rc0 <= 2
      /\ MemInvA (arm_ctxA F FB) RNG' d4 s' m'
      /\ dframeA F FB lo' mid' sv m' /\ dfkA FB m'
      /\ presFA (arm_ctxA F FB) (winArmSA F FB) m m'
      /\ arm_frame d d4.

  Definition arm_roomA (d : DS) : Prop := arm_room d /\ 0 < zlength (d_prog d).
  

  Definition gz_roomSA (d : DS) : Prop :=
    1 <= d_steps d
    /\ (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d - 1) g).

  

  Definition arm_stmtSA (k : N) : Prop :=
    forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA)
           (lo mid : list byte) (sv : list word)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
      fpA F RNG -> MemInvA (arm_ctxA F FB) RNG d s m ->
      length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
      dinv d -> arm_roomA d -> d_nbits d = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> frm0 fc ->
      ((28 <= k)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
      gz_roomSA d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
        (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                     zser_def zser_inf zser_gz zser_fd) k d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                              /\ arm_postSA F FB k d m sv gp tp r s' RNG' ms')
        (MS (arm_regsSA F FB (wz 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
            FR (wz (SA_ARM_ENTRY k)) fc None m (seg_rom psegsAS)).

   
  Variable exit_kitA : mem -> Prop.
  Definition arm_stmtSAx_for (kit : actxA -> Z -> list word -> mem -> Prop) (k : N) : Prop :=
    forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA)
           (lo mid : list byte) (sv : list word)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
      fpA F RNG -> MemInvA (arm_ctxA F FB) RNG d s m ->
      length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
      dinv d -> arm_roomA d -> d_nbits d = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> frm0 fc ->
      ((28 <= k)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
      gz_roomSA d ->
      kit F FB sv m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
        (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                     zser_def zser_inf zser_gz zser_fd) k d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                              /\ arm_postSA F FB k d m sv gp tp r s' RNG' ms')
        (MS (arm_regsSA F FB (wz 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
            FR (wz (SA_ARM_ENTRY k)) fc None m (seg_rom psegsAS)).
  Definition arm_stmtSAx := Eval cbv beta delta [arm_stmtSAx_for] in arm_stmtSAx_for (fun _ _ _ => exit_kitA).
  Lemma arm_stmtSAx_of : forall k, arm_stmtSA k -> arm_stmtSAx k.
  Proof using Type. intros k H. unfold arm_stmtSAx. unfold arm_stmtSA in H. intros. eapply H; eassumption. Qed.
End ArmStmtSA.
