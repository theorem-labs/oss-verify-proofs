(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 Api14.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_copyCS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt A_icStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Definition ICOPY_STK_A : Z := 112 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK.
Definition zs_cellsA (z0 : list byte) (state za zf opq : Z) (z1 : list byte) : list cell :=
  [CB 56 z0; C8 (wz state); C8 (wz za); C8 (wz zf); C8 (wz opq); CB 24 z1].
Definition is_cellsA (strm mode : Z) (b1 : list byte) (wbits : Z) (b2 : list byte) (whave : Z) (b2' : list byte)
    (win : Z) (b3 : list byte)
    (lc dc : Z) (b4 : list byte) (nx : Z) (b5 : list byte) : list cell :=
  [C8 (wz strm); C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2'; C8 (wz win); CB 24 b3;
   C8 (wz lc); C8 (wz dc); CB 24 b4; C8 (wz nx); CB 7008 b5].
Definition icopy_bytesA (S W mode wbits whave lc dc nx opq : Z) (z0 z1 b1 b2 b2' b3 b4 b5 wb : list byte)
    (m : word -> option byte) (Lm : N -> option ablk3) (HA : Z -> option Z) (pd : Z) (z : zstrm) (dd : inflate_state)
    : Prop :=
  exists (blkS : ablk3) (NS W' : Z),
    Lm (is_self_blk dd) = Some blkS /\ NS = ab3_addr blkS + A_hookStmt.HOOK_HDR_A
    /\ NS + 7176 <= ab3_addr blkS + ab3_size blkS /\ (pd + 112 <= NS \/ NS + 7176 <= pd)
    /\ match is_window_blk dd with
       | Some bw => exists blkW, Lm bw = Some blkW /\ W' = ab3_addr blkW + A_hookStmt.HOOK_HDR_A
                    /\ W' + 2 ^ wbits <= ab3_addr blkW + ab3_size blkW
                    /\ (pd + 112 <= W' \/ W' + 2 ^ wbits <= pd) /\ (NS + 7176 <= W' \/ W' + 2 ^ wbits <= NS)
       | None => W' = 0
       end
    /\ (W' = 0 <-> W = 0)
    /\ rw_cells psegsAS m NS
         (is_cellsA pd mode b1 wbits b2 whave b2' W' b3 (A_icStmt.rebaseA S NS lc) (A_icStmt.rebase_dcA S NS lc dc) b4
            (NS + (nx - S)) b5)
    /\ rw_cells psegsAS m pd (zs_cellsA z0 NS A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1)
    /\ (W' <> 0 -> exists wb', rw_cells psegsAS m W' [CB (Z.to_nat (2 ^ wbits)) wb']
                               /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb).
Definition icopy_keepA (st dd : inflate_state) : Prop :=
  exists bS ow, (ow = None <-> is_window_blk st = None)
    /\ ((ow = None /\ dd = iset_window_blk (iset_self_blk st bS) ow)
        \/ (exists wb g, ow = Some wb
              /\ dd = iset_window (iset_window_blk (iset_self_blk st bS) ow)
                        (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits st))) 0 (is_window st) 0 (is_whave st)))).
Lemma zs_cellsA_flat : forall (m : word -> option byte) X z0 st za zf opq z1,
  rw_cells psegsAS m X (zs_cellsA z0 st za zf opq z1) <->
  rw_cells psegsAS m X [CB 56 z0] /\ rw_cells psegsAS m (X + 56) [C8 (wz st)]
  /\ rw_cells psegsAS m (X + 64) [C8 (wz za)] /\ rw_cells psegsAS m (X + 72) [C8 (wz zf)]
  /\ rw_cells psegsAS m (X + 80) [C8 (wz opq)] /\ rw_cells psegsAS m (X + 88) [CB 24 z1].
Proof.
  intros m X z0 st za zf opq z1. unfold zs_cellsA.
  change [CB 56 z0; C8 (wz st); C8 (wz za); C8 (wz zf); C8 (wz opq); CB 24 z1]
    with ([CB 56 z0] ++ [C8 (wz st)] ++ [C8 (wz za)] ++ [C8 (wz zf)] ++ [C8 (wz opq)] ++ [CB 24 z1]).
  rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app.
  rewrite Startup_kit.rw_cells_app. rewrite ?Startup_kit.rw_cells_app. rewrite <- !Z.add_assoc.
  repeat match goal with
         | |- context [X + ?k] => progress (let k' := eval vm_compute in k in change k with k')
         end.
  tauto.
Qed.
Lemma is_cellsA_flat : forall (m : word -> option byte) X strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5,
  rw_cells psegsAS m X (is_cellsA strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) <->
  rw_cells psegsAS m X [C8 (wz strm)] /\ rw_cells psegsAS m (X + 8) [C4 (wz mode)]
  /\ rw_cells psegsAS m (X + 12) [CB 56 b1] /\ rw_cells psegsAS m (X + 68) [C4 (wz wbits)]
  /\ rw_cells psegsAS m (X + 72) [CB 4 b2] /\ rw_cells psegsAS m (X + 76) [C4 (wz whave)]
  /\ rw_cells psegsAS m (X + 80) [CB 8 b2'] /\ rw_cells psegsAS m (X + 88) [C8 (wz win)]
  /\ rw_cells psegsAS m (X + 96) [CB 24 b3] /\ rw_cells psegsAS m (X + 120) [C8 (wz lc)]
  /\ rw_cells psegsAS m (X + 128) [C8 (wz dc)] /\ rw_cells psegsAS m (X + 136) [CB 24 b4]
  /\ rw_cells psegsAS m (X + 160) [C8 (wz nx)] /\ rw_cells psegsAS m (X + 168) [CB 7008 b5].
Proof.
  intros m X strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5. unfold is_cellsA.
  change [C8 (wz strm); C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2'; C8 (wz win); CB 24 b3;
          C8 (wz lc); C8 (wz dc); CB 24 b4; C8 (wz nx); CB 7008 b5]
    with ([C8 (wz strm)] ++ [C4 (wz mode)] ++ [CB 56 b1] ++ [C4 (wz wbits)] ++ [CB 4 b2] ++ [C4 (wz whave)] ++ [CB 8 b2']
          ++ [C8 (wz win)] ++ [CB 24 b3] ++ [C8 (wz lc)] ++ [C8 (wz dc)] ++ [CB 24 b4] ++ [C8 (wz nx)] ++ [CB 7008 b5]).
  rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app.
  rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app.
  rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app.
  rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app. rewrite Startup_kit.rw_cells_app.
  rewrite ?Startup_kit.rw_cells_app. rewrite <- !Z.add_assoc.
  repeat match goal with
         | |- context [X + ?k] => progress (let k' := eval vm_compute in k in change k with k')
         end.
  tauto.
Qed.
Section CopyWalkA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Definition copy_walkA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : word -> option byte)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv pd S W : Z) (z : zstrm) (st : inflate_state)
           (z0 z1 pdj b1 b2 b2' b3 b4 b5 wb : list byte) (opq mode wbits whave lc dc nx : Z),
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV ->
      A_hookStmt.hook_ciA CI ->
      LibRepA.lbl_relA (d_blocks d) LBL -> aef_cells psegsAS PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 2 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      mem_inv psegsAS m -> RtCellsA.rt_cellsA m ->
      stk psegsAS m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + ICOPY_STK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegsAS m (bv_unsigned sp) ICOPY_STK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; A_icStmt.A_IC_RA_ZF]
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L) ->
      rw_cells psegsAS m pv (zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1) ->
      0 < pv -> pv mod 8 = 0 -> shz0 psegsAS m pv 112 -> amem_rng pv 112 -> AddrAS.img_hi <= pv ->
      (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> 0 <= opq < 2 ^ 64 ->
      (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
      rw_cells psegsAS m S (is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5) -> shz0 psegsAS m S 7176 ->
      (exists p A n, In (p, A, n) LBL /\ S = A + A_hookStmt.HOOK_HDR_A /\ S + 7176 <= A + n) ->
      16180 <= mode <= 16211 -> 0 <= lc < 2 ^ 64 -> 0 <= dc < 2 ^ 64 -> S + 1384 <= nx <= S + 1384 + 5776 ->
      0 <= W < 2 ^ 64 ->
      (W <> 0 -> 0 <= wbits <= 23 /\ rw_cells psegsAS m W [CB (Z.to_nat (2 ^ wbits)) wb] /\ shz psegsAS m W (2 ^ wbits)
                 /\ (W + 2 ^ wbits <= S \/ S + 7176 <= W)
                 /\ 0 <= whave <= 2 ^ wbits
                 /\ exists p A n, In (p, A, n) LBL /\ W = A + A_hookStmt.HOOK_HDR_A /\ W + 2 ^ wbits <= A + n) ->
      rw_cells psegsAS m pd [CB 112 pdj] -> pd mod 8 = 0 -> 0 < pd -> shz0 psegsAS m pd 112 ->
      amem_rng pd 112 -> AddrAS.img_hi <= pd -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
      (exists b, In b LB /\ ab3_addr b <= pd /\ pd + 112 <= ab3_addr b + ab3_size b) ->
      (pd + 112 <= pv \/ pv + 112 <= pd) ->
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
      rng RNG pd 112 -> rng RNG (shadow_of pd) (Z.of_nat (nshz pd 112)) ->
      rng RNG pv 112 -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112)) ->
      Inflate.inflateStateCheck st = false -> is_wbits st = wbits -> is_whave st = whave ->
      (W = 0 <-> is_window_blk st = None) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => Api14.inflateCopy14_m hk st) d) s
        (A_copyCS.copy_postA AI (icopy_bytesA S W mode wbits whave lc dc nx opq z0 z1 b1 b2 b2' b3 b4 b5 wb) LibRepA.inf_blksA
           icopy_keepA 2 ICOPY_STK_A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pd z st m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pd) (wz pv) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_icStmt.A_IC) fc None m (seg_rom psegsAS)).
End CopyWalkA.
