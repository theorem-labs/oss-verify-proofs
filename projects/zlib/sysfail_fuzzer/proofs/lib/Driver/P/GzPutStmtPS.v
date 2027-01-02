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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzPut_m GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzCallP GzWriteS GzWriteDS GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStrKeptRoP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation psegsS := DPSImg.psegsS.

Section GzPutCall.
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
  Variables (GZERROR_STACK_S STRLEN_STACK_S : Z).

  Definition GZFWRITE_STACK_S : Z := 48 + Z.max GZERROR_STACK_S GzWriteS.GZWRITE_STACK_S.
  Definition GZPUTC_STACK_S : Z := 32 + Z.max GZERROR_STACK_S (Z.max GzWriteS.GZZERO_STACK_S GzWriteS.GZWRITE_STACK_S).
  Definition GZPUTS_STACK_S : Z := 48 + Z.max GZERROR_STACK_S (Z.max STRLEN_STACK_S GzWriteS.GZWRITE_STACK_S).
  Definition GZFWRITE_TICKS_S : Z := 2 * GzOpenS.GZERROR_TICKS + GzWriteDS.GZWRITE_TICKS_D.
  Definition GZPUTC_TICKS_S : Z := GzOpenS.GZERROR_TICKS + GzWriteS.GZZERO_TICKS_S + GzWriteDS.GZWRITE_TICKS_D.
  Definition GZPUTS_TICKS_S : Z := 2 * GzOpenS.GZERROR_TICKS + GzWriteDS.GZWRITE_TICKS_D.

  Definition ro_msg_ok (tp : word) (a : Z) (s : list Z) : Prop :=
    (forall m', mem_inv psegsS m' -> GzCallP.cstr_at psegsS str_out m' a s)
    /\ (forall (LBs : list block) (sp' : word),
          GzStrKeptRoP.gz_str_kept_ro psegsS AddrPS.d_fabsent sched_fp rclientS LBs sp' tp a
            (Z.of_nat (List.length s) + 1)).

  Definition gzfwrite_z (g : gzst) (a : Z) (src : list Z) (size nitems : Z) : DS -> Monad.M PState ((Z * gzst) * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).
  Definition gzputc_z (g : gzst) (a c : Z) : DS -> Monad.M PState ((Z * gzst) * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a c).
  Definition gzputs_z (g : gzst) (a : Z) (str : list Z) : DS -> Monad.M PState ((Z * gzst) * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g a str).

  Definition gz_arg_kept (L : N -> option block) (p : Z) (g : gzst) (LBs : list block) (sp tp : word) (a n : Z) : Prop :=
    GzCallP.gz_str_kept AddrPS.d_fabsent sched_fp rclientS LBs sp tp a n
    /\ (forall x, a <= x < a + n -> ~ gzfp L p g x).

  Definition gzput_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (d : DS) (LB LBL : list block)
      (lo p B : Z) (g : gzst) (m : mem) : ((Z * gzst) * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
           (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m st' d' m' LBL' fc' B
      /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
      /\ gzrep psegsS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p g'
      /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') g' LBL'
      /\ (gz_mode g' = GZ_WRITE -> gz_have g' = 0 /\ GzCallP.gz_whinv psegsS m' (bmapS (DState.d_blocks d') LBL') p g')
      /\ (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g').

  Definition gzfwrite_stmtPS : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (buf size nitems : Z) (src : list Z) (lo B : Z),
      bv_unsigned a3 = p -> 0 < p ->
      bv_unsigned a0 = buf -> bv_unsigned a1 = size -> bv_unsigned a2 = nitems ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv psegsS m (bmapS (DState.d_blocks d) LBL) p g) ->
      (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
      gz_pos g + gz_skip g + gz_have g + GzPutRun.gzfwrite_inc size nitems <= GZ_OFF_MAX ->
      (size = 0 \/ 2^64 <= size * nitems \/ size * nitems < 2^31) ->
      (0 < size * nitems < 2^31 ->
         bytes_at psegsS m buf (zbytes src) /\ Forall (fun c => 0 <= c < 256) src
         /\ size * nitems <= Z.of_nat (List.length src)
         /\ gz_arg_kept (bmapS (DState.d_blocks d) LBL) p g LB sp tp buf (Z.of_nat (List.length src))
         /\ buf + size * nitems < 2 ^ 63) ->
      (0 < size * nitems -> 0 < buf) ->
      ro_msg_ok tp AddrPS.a_gzfwrite_1 GzPut_m.MSG_SIZET ->
      @GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZFWRITE_STACK_S GZFWRITE_TICKS_S m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gzfwrite_z g buf src size nitems d) st
        (gzput_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzfwrite) fc None m (seg_rom psegsS)).

  Definition gzputc_stmtPS : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p c : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> 0 < p ->
      a1 = Z_to_bv 64 c -> -2^31 <= c < 2^31 ->
      bv_unsigned sp < 2 ^ 63 ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv psegsS m (bmapS (DState.d_blocks d) LBL) p g) ->
      (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
      gz_pos g + gz_skip g + gz_have g + 1 <= GZ_OFF_MAX ->
      @GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZPUTC_STACK_S GZPUTC_TICKS_S m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gzputc_z g (bv_unsigned sp - 32 + 7) c d) st
        (gzput_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzputc) fc None m (seg_rom psegsS)).

  Definition gzputs_stmtPS : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p s : Z) (g : gzst)
           (str : list Z) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p ->
      bv_unsigned a1 = s -> 0 < s ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv psegsS m (bmapS (DState.d_blocks d) LBL) p g) ->
      (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
      gz_pos g + gz_skip g + gz_have g + GzWrite_m.zlen str <= GZ_OFF_MAX ->
      bytes_at psegsS m s (zbytes (str ++ [0])) ->
      (exists b, In b LB /\ blk_addr b <= s /\ s + Z.of_nat (List.length str) + 1 <= blk_addr b + blk_size b) ->
      Forall (fun c => 0 < c < 256) str ->
      gz_arg_kept (bmapS (DState.d_blocks d) LBL) p g LB sp tp s
        (Z.of_nat (List.length str) + 1) ->
      s + Z.of_nat (List.length str) < 2 ^ 63 ->
      ro_msg_ok tp AddrPS.a_gzputs_1 GzPut_m.MSG_STRINT ->
      @GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZPUTS_STACK_S GZPUTS_TICKS_S m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gzputs_z g s str d) st
        (gzput_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzputs) fc None m (seg_rom psegsS)).
End GzPutCall.
