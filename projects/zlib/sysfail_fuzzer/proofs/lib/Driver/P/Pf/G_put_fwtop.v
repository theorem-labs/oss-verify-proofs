(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzPut_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP AddrPS GzPutStmtPS GzDpostSeqP GzOpenS GzWriteS GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_put_nr G_put_fw.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

About GzPutStmtPS.gzfwrite_stmtPS.
About G_put_fw.gzfwrite_len0.
About G_put_nr.gzfwrite_nr.

Section PutFwTop.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis RPRES_REFL : forall LB sp X m, rpresS LB sp X m m.
  Hypothesis BIN : GzCallP.BMAP_IN bmapS.
  Hypothesis LEN0 : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf size nitems : Z) (src : list Z) (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> 48 + GZERROR_STACK_S <= D -> GzOpenS.GZERROR_TICKS <= TICKS ->
    GzPut_m.gz_guard_w g = true ->
    bv_unsigned a3 = p -> 0 < p -> bv_unsigned a0 = buf -> bv_unsigned a1 = size -> bv_unsigned a2 = nitems ->
    size * nitems = 0 ->
    gzrep DPSImg.psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DPSImg.psegsS m (bmapS (DState.d_blocks d) LBL) p g) ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra (wz SP) tp fc lo B ->
    implM DPSImg.psegsS (GzPutStmtPS.gzfwrite_z g buf src size nitems d) st
      (GzPutStmtPS.gzput_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzfwrite) fc None m (seg_rom DPSImg.psegsS)).
  Hypothesis ROUTE_OV : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                  : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf size nitems : Z) (src : list Z) (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> 48 + GZERROR_STACK_S <= D -> 2 * GzOpenS.GZERROR_TICKS <= TICKS ->
    GzPut_m.gz_guard_w g = true ->
    bv_unsigned a3 = p -> 0 < p -> bv_unsigned a0 = buf -> bv_unsigned a1 = size -> bv_unsigned a2 = nitems ->
    size <> 0 -> 2^64 <= size * nitems ->
    gzrep DPSImg.psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DPSImg.psegsS m (bmapS (DState.d_blocks d) LBL) p g) ->
    GzPutStmtPS.ro_msg_ok sched_fp str_out rclientS tp AddrPS.a_gzfwrite_1 GzPut_m.MSG_SIZET ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra (wz SP) tp fc lo B ->
    implM DPSImg.psegsS (GzPutStmtPS.gzfwrite_z g buf src size nitems d) st
      (GzPutStmtPS.gzput_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzfwrite) fc None m (seg_rom DPSImg.psegsS)).
  Hypothesis ROUTE_LEN : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                   : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf size nitems : Z) (src : list Z) (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> 48 + Z.max GZERROR_STACK_S GzWriteDS.GZWRITE_DEPTH_P <= D ->
    GzOpenS.GZERROR_TICKS + GzWriteDS.GZWRITE_TICKS_D <= TICKS ->
    GzPut_m.gz_guard_w g = true ->
    bv_unsigned a3 = p -> 0 < p -> bv_unsigned a0 = buf -> bv_unsigned a1 = size -> bv_unsigned a2 = nitems ->
    0 < size * nitems < 2^31 ->
    gz_pos g + gz_skip g + gz_have g + size * nitems <= GZ_OFF_MAX ->
    bytes_at DPSImg.psegsS m buf (zbytes src) -> Forall (fun c => 0 <= c < 256) src ->
    size * nitems <= Z.of_nat (List.length src) ->
    GzPutStmtPS.gz_arg_kept sched_fp rclientS (bmapS (DState.d_blocks d) LBL) p g LB (wz SP) tp buf
      (Z.of_nat (List.length src)) ->
    0 < buf -> buf + size * nitems < 2 ^ 63 ->
    gzrep DPSImg.psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DPSImg.psegsS m (bmapS (DState.d_blocks d) LBL) p g) ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra (wz SP) tp fc lo B ->
    implM DPSImg.psegsS (GzPutStmtPS.gzfwrite_z g buf src size nitems d) st
      (GzPutStmtPS.gzput_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzfwrite) fc None m (seg_rom DPSImg.psegsS)).

  Theorem gzfwrite_top :
    @GzPutStmtPS.gzfwrite_stmtPS rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep GZERROR_STACK_S.
  Proof.
    unfold GzPutStmtPS.gzfwrite_stmtPS.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
           p g buf size nitems src lo B Ha3 P0 Ha0 Ha1 Ha2 Hrep Hheap Hw Hr HPOS HLEN HBUF HB0 HMSG Hpre.
    pose proof (zr_word sp) as RSP. unfold inr64 in RSP.
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    pose proof (zr_word a1) as R1. pose proof (zr_word a2) as R2. unfold inr64 in R1, R2.
    rewrite Ha1 in R1. rewrite Ha2 in R2.
    assert (SZ0 : 0 <= size * nitems) by (apply Z.mul_nonneg_nonneg; lia).
    assert (TW0 : 0 <= GzWriteDS.GZWRITE_TICKS_D) by (vm_compute; discriminate).
    assert (WDS : GzWriteDS.GZWRITE_DEPTH_P <= GzWriteS.GZWRITE_STACK_S) by (vm_compute; discriminate).
    destruct (GzPut_m.gz_guard_w g) eqn:HG.
    2: { exact (G_put_nr.gzfwrite_nr RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
                  gz_infrep RPRES_REFL BIN ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                  t5 t6 F fc m st d LB LBL p g buf size nitems src _ _ lo B HG Ha3 Hrep Hheap Hw Hr Hpre). }
    rewrite ESP in Hpre |- *.
    destruct (Z.eq_dec (size * nitems) 0) as [LZ | LN].
    - apply (LEN0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB
               LBL p g buf size nitems src (GzPutStmtPS.GZFWRITE_STACK_S GZERROR_STACK_S) GzPutStmtPS.GZFWRITE_TICKS_S lo B (bv_unsigned sp)); try assumption.
      all: try (unfold GzPutStmtPS.GZFWRITE_STACK_S; lia).
      all: unfold GzPutStmtPS.GZFWRITE_TICKS_S, GzOpenS.GZERROR_TICKS; lia.
    - assert (SN : size <> 0) by (intro E; subst size; lia).
      destruct (Z_lt_le_dec (size * nitems) (2^31)) as [LT | GE].
      + destruct (HBUF ltac:(lia)) as (BA & BF & BL & BK & BE).
        assert (BK' : GzPutStmtPS.gz_arg_kept sched_fp rclientS (bmapS (DState.d_blocks d) LBL) p g LB
                        (wz (bv_unsigned sp)) tp buf (Z.of_nat (List.length src))) by (rewrite <- ESP; exact BK).
        pose proof (HB0 ltac:(lia)) as B0.
        assert (HPOS' : gz_pos g + gz_skip g + gz_have g + size * nitems <= GZ_OFF_MAX).
        { unfold GzPutRun.gzfwrite_inc in HPOS.
          assert (E : (GzPut_m.SIZE_T_MOD <=? size * nitems) = false)
            by (apply Z.leb_gt; unfold GzPut_m.SIZE_T_MOD; lia).
          rewrite E, andb_false_r in HPOS. exact HPOS. }
        apply (ROUTE_LEN ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st
                 d LB LBL p g buf size nitems src (GzPutStmtPS.GZFWRITE_STACK_S GZERROR_STACK_S) GzPutStmtPS.GZFWRITE_TICKS_S lo B (bv_unsigned sp)); try assumption.
        all: try lia.
        all: try (unfold GzPutStmtPS.GZFWRITE_STACK_S; lia).
        all: unfold GzPutStmtPS.GZFWRITE_TICKS_S, GzOpenS.GZERROR_TICKS; lia.
      + assert (OV : 2^64 <= size * nitems) by lia.
        apply (ROUTE_OV ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st
                 d LB LBL p g buf size nitems src (GzPutStmtPS.GZFWRITE_STACK_S GZERROR_STACK_S) GzPutStmtPS.GZFWRITE_TICKS_S lo B (bv_unsigned sp)); try assumption.
        all: try (unfold GzPutStmtPS.GZFWRITE_STACK_S; lia).
        all: unfold GzPutStmtPS.GZFWRITE_TICKS_S, GzOpenS.GZERROR_TICKS; lia.
  Qed.
End PutFwTop.
