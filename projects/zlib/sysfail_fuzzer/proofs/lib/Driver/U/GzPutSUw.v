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
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

 
Definition GZFWRITE_FRAME_U : Z := 48.
Definition GZPUTC_FRAME_U : Z := 32.
Lemma gzfwrite_prologue_U : GzWriteDSU.prologue_at AddrUS.f_gzfwrite GZFWRITE_FRAME_U.
Proof. unfold GzWriteDSU.prologue_at. vm_refl. Qed.
Lemma gzputc_prologue_U : GzWriteDSU.prologue_at AddrUS.f_gzputc GZPUTC_FRAME_U.
Proof. unfold GzWriteDSU.prologue_at. vm_refl. Qed.
Definition GZPUTS_FRAME_U : Z := 48.
Lemma gzputs_prologue_U : GzWriteDSU.prologue_at AddrUS.f_gzputs GZPUTS_FRAME_U.
Proof. unfold GzWriteDSU.prologue_at. vm_refl. Qed.

Definition GZFWRITE_DEPTH_U : Z := GZFWRITE_FRAME_U + Z.max GzWriteDSU.GZERROR_DEPTH_U GzWriteDSU.GZWRITE_DEPTH_U.
Definition GZPUTC_DEPTH_U : Z :=
  GZPUTC_FRAME_U + Z.max GzWriteDSU.GZERROR_DEPTH_U (Z.max GzWriteDSU.GZZERO_DEPTH_U GzWriteDSU.GZWRITE_DEPTH_U).
Lemma gzfwrite_depth_inst_U :
  GZFWRITE_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZFWRITE_DEPTH_U
  /\ GZFWRITE_FRAME_U + GzWriteDSU.GZWRITE_DEPTH_U <= GZFWRITE_DEPTH_U.
Proof. repeat split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma gzputc_depth_inst_U :
  GZPUTC_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZPUTC_DEPTH_U
  /\ GZPUTC_FRAME_U + GzWriteDSU.GZZERO_DEPTH_U <= GZPUTC_DEPTH_U
  /\ GZPUTC_FRAME_U + GzWriteDSU.GZWRITE_DEPTH_U <= GZPUTC_DEPTH_U.
Proof. repeat split; apply Z.leb_le; vm_compute; reflexivity. Qed.
 
Definition GZPUTS_DEPTH_U : Z := GZPUTS_FRAME_U + Z.max GzWriteDSU.GZERROR_DEPTH_U GzWriteDSU.GZWRITE_DEPTH_U.
Lemma gzputs_depth_inst_U :
  GZPUTS_FRAME_U + GzWriteDSU.GZERROR_DEPTH_U <= GZPUTS_DEPTH_U
  /\ GZPUTS_FRAME_U + GzWriteDSU.GZWRITE_DEPTH_U <= GZPUTS_DEPTH_U.
Proof. repeat split; apply Z.leb_le; vm_compute; reflexivity. Qed.

 
Definition GZFWRITE_TICKS_U : Z := 2 * GzOpenS.GZERROR_TICKS + GzWriteS.GZWRITE_TICKS_S.
Definition GZPUTC_TICKS_U : Z := GzOpenS.GZERROR_TICKS + GzWriteS.GZZERO_TICKS_S + GzWriteS.GZWRITE_TICKS_S.
Definition GZPUTS_TICKS_U : Z := 2 * GzOpenS.GZERROR_TICKS + GzWriteS.GZWRITE_TICKS_S.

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

  Definition ro_msg_okU (tp : word) (a : Z) (s : list Z) : Prop :=
    (forall m', mem_inv psegsUS m' -> GzCallP.cstr_at psegsUS str_out m' a s)
    /\ (forall (LBs : list block) (sp' : word),
          GzStrKeptRoP.gz_str_kept_ro psegsUS AddrUS.d_fabsent sched_fp rclientS LBs sp' tp a (Z.of_nat (List.length s) + 1)).

  Definition gzfwrite_zU (g : gzst) (a : Z) (src : list Z) (size nitems : Z) : DS -> Monad.M PState ((Z * gzst) * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).
  Definition gzputc_zU (g : gzst) (a c : Z) : DS -> Monad.M PState ((Z * gzst) * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a c).
  Definition gzputs_zU (g : gzst) (a : Z) (str : list Z) : DS -> Monad.M PState ((Z * gzst) * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g a str).

  Definition gz_arg_keptU (L : N -> option block) (p : Z) (g : gzst) (LBs : list block) (sp tp : word) (a n : Z) : Prop :=
    GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LBs sp tp a n
    /\ (forall x, a <= x < a + n -> ~ gzfp L p g x).

  Definition gzput_postU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (d : DS) (LB LBL : list block)
      (lo p B : Z) (g : gzst) (m : mem) : ((Z * gzst) * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsUS)
      /\ GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
           (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m st' d' m' LBL' fc' B
      /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
      /\ gzrep psegsUS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p g'
      /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') g' LBL'
      /\ (gz_mode g' = GZ_WRITE -> gz_have g' = 0 /\ GzCallP.gz_whinv psegsUS m' (bmapS (DState.d_blocks d') LBL') p g')
      /\ (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g').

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
         /\ gz_arg_keptU (bmapS (DState.d_blocks d) LBL) p g (LB ++ LBL) sp tp buf (Z.of_nat (List.length src))
         /\ 0 < buf /\ buf + size * nitems < 2^64) ->
      (0 < size * nitems -> 0 < buf) ->
      ro_msg_okU tp AddrUS.a_gzfwrite_1 GzPut_m.MSG_SIZET ->
      @GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZFWRITE_DEPTH_U GZFWRITE_TICKS_U m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (gzfwrite_zU g buf src size nitems d) st
        (gzput_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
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
        (gzput_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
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
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= s /\ s + Z.of_nat (List.length str) + 1 <= blk_addr b + blk_size b) ->
      Forall (fun c => 0 < c < 256) str ->
      gz_arg_keptU (bmapS (DState.d_blocks d) LBL) p g (LB ++ LBL) sp tp s (Z.of_nat (List.length str) + 1) ->
      0 < s -> s + Z.of_nat (List.length str) < 2^64 ->
      ro_msg_okU tp AddrUS.a_gzputs_1 GzPut_m.MSG_STRINT ->
      @GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZPUTS_DEPTH_U GZPUTS_TICKS_U m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (gzputs_zU g s str d) st
        (gzput_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzputs) fc None m (seg_rom psegsUS)).
End GzPutCallU.
