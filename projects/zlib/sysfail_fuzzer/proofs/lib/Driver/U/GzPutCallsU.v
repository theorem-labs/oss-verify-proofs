(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes ITree Nodes SysStep RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzPut_m GzReadM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzOpenS GzStrKeptRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import GzPutSUw.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Definition GZFWRITE_TICKS_U : Z := 2 * GzOpenS.GZERROR_TICKS + GzWriteDS.GZWRITE_TICKS_D.
Definition GZPUTC_TICKS_U : Z := GzOpenS.GZERROR_TICKS + GzWriteDS.GZZERO_TICKS_D + GzWriteDS.GZWRITE_TICKS_D.
Definition GZPUTS_TICKS_U : Z := 2 * GzOpenS.GZERROR_TICKS + GzWriteDS.GZWRITE_TICKS_D.

Section GzPutCallU.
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

  Definition gzfwrite_stmtU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (buf size nitems : Z) (src : list Z) (lo B : Z),
      bv_unsigned a3 = p -> 0 < p -> GzHandleSU.gz_ptrU p ->
      bv_unsigned a0 = buf -> bv_unsigned a1 = size -> bv_unsigned a2 = nitems ->
      gzrep psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv psegsUS m (bmapS (DState.d_blocks d) LBL) p g) ->
      (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
      (gz_mode g = GZ_WRITE -> GzBoundS.gz_lowU g) ->
      gz_pos g + gz_skip g + gz_have g + GzPutRun.gzfwrite_inc size nitems <= GZ_OFF_MAX ->
      (size = 0 \/ 2^64 <= size * nitems \/ size * nitems < 2^31) ->
      (0 < size * nitems < 2^31 ->
         bytes_at psegsUS m buf (zbytes src) /\ Forall (fun c => 0 <= c < 256) src
         /\ size * nitems <= Z.of_nat (List.length src)
         /\ gz_arg_keptU sched_fp rclientS (bmapS (DState.d_blocks d) LBL) p g LB sp tp buf (Z.of_nat (List.length src))
         /\ 0 < buf /\ buf + size * nitems < 2^63) ->
      (0 < size * nitems -> 0 < buf) ->
      ro_msg_okU sched_fp str_out rclientS tp AddrUS.a_gzfwrite_1 GzPut_m.MSG_SIZET ->
      @GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZFWRITE_DEPTH_U GZFWRITE_TICKS_U m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (gzfwrite_zU g buf src size nitems d) st
        (gzput_postU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzfwrite) fc None m (seg_rom psegsUS)).

  Definition gzputc_stmtU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p c : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> GzHandleSU.gz_ptrU p ->
      a1 = Z_to_bv 64 c -> -2^31 <= c < 2^31 ->
      gzrep psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv psegsUS m (bmapS (DState.d_blocks d) LBL) p g) ->
      (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
      (gz_mode g = GZ_WRITE -> GzBoundS.gz_lowU g) ->
      gz_pos g + gz_skip g + gz_have g + 1 <= GZ_OFF_MAX ->
      @GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZPUTC_DEPTH_U GZPUTC_TICKS_U m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (gzputc_zU g (bv_unsigned sp - GZPUTC_FRAME_U + 7) c d) st
        (gzput_postU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzputc) fc None m (seg_rom psegsUS)).

  
  Definition gzputs_stmtU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p s : Z) (g : gzst)
           (str : list Z) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> GzHandleSU.gz_ptrU p ->
      bv_unsigned a1 = s -> 0 < s ->
      gzrep psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv psegsUS m (bmapS (DState.d_blocks d) LBL) p g) ->
      (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
      (gz_mode g = GZ_WRITE -> GzBoundS.gz_lowU g) ->
      gz_pos g + gz_skip g + gz_have g + GzWrite_m.zlen str <= GZ_OFF_MAX ->
      bytes_at psegsUS m s (zbytes (str ++ [0])) ->
      (exists b, In b LB /\ blk_addr b <= s /\ s + Z.of_nat (List.length str) + 1 <= blk_addr b + blk_size b) ->
      Forall (fun c => 0 < c < 256) str ->
      gz_arg_keptU sched_fp rclientS (bmapS (DState.d_blocks d) LBL) p g LB sp tp s (Z.of_nat (List.length str) + 1) ->
      0 < s -> s + Z.of_nat (List.length str) < 2^63 ->
      ro_msg_okU sched_fp str_out rclientS tp AddrUS.a_gzputs_1 GzPut_m.MSG_STRINT ->
      @GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZPUTS_DEPTH_U GZPUTS_TICKS_U m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (gzputs_zU g s str d) st
        (gzput_postU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzputs) fc None m (seg_rom psegsUS)).
End GzPutCallU.
