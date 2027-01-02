(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzSeekPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU GzSeekSU.
From LinuxProcessSemantics.Riscv Require Sem.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzSeekUK.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variables (f_gzrewind f_gzseek64 f_gzseek : Z).
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (GZREWIND_STACK_S GZSEEK64_STACK_S GZSEEK_STACK_S : Z).

   
  Definition gz_seek_postK (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (d : DS) (LB LBL : list block) (lo p : Z) (g : gzst) (m : mem) (B : Z)
      : ((Z * gzst) * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
           (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m st' d' m' LBL' fc' B
      /\ gzrep psegsS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p g'
      /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') g' LBL'
      /\ (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g')
      /\ (gz_mode g' = GZ_WRITE -> gz_have g' = 0 /\ GzCallP.gz_whinv psegsS m' (bmapS (DState.d_blocks d') LBL') p g')
      /\ (forall k, bv_unsigned k <> 10 ->
            LinuxProcessSemantics.Riscv.Sem.reg_get F' k = LinuxProcessSemantics.Riscv.Sem.reg_get F k)
       
      /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
       
      /\ (forall b, In b (gz_blks g) -> In b (gz_blks g') ->
            bmapS (DState.d_blocks d') LBL' b = bmapS (DState.d_blocks d) LBL b).

   
  Definition gzrewind_spec_sUK_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      @GzSeekSU.gz_seek_preU rc psegsS SYS_B RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S gz_defrep gz_infrep
        GZREWIND_STACK_S GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzrewind_z g d) st
        (gz_seek_postK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzrewind) fc None m (seg_rom psegsS)).

   
  Definition gzseek64_spec_sUK_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      @GzSeekSU.gz_seek_preU rc psegsS SYS_B RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S gz_defrep gz_infrep
        GZSEEK64_STACK_S GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      GzBoundS.gz_bndU g ->
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (gz_seek_postK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzseek64) fc None m (seg_rom psegsS)).

   
  Definition gzseek_spec_sUK_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      @GzSeekSU.gz_seek_preU rc psegsS SYS_B RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S gz_defrep gz_infrep
        GZSEEK_STACK_S GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      GzBoundS.gz_bndU g ->
      implM psegsS (GzSeekPS.gzseek_z g offset whence d) st
        (gz_seek_postK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzseek) fc None m (seg_rom psegsS)).

   
  Lemma gz_seek_postK_post : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B res st' ms',
    gz_seek_postK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B res st' ms' ->
    GzSeekPS.gz_seek_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B res st' ms'.
  Proof using Type.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B [[r g'] d'] st' ms'
      (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m' & LBL'
       & E & P1 & P2 & P3 & P4 & P5 & P6 & _ & _).
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m', LBL'.
    exact (conj E (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 P6)))))).
  Qed.

  Lemma gzrewind_sU_of_K : gzrewind_spec_sUK_stmt ->
    @GzSeekSU.gzrewind_spec_sU_stmt rc psegsS SYS_B f_gzrewind RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
      RATPS prelro0S gz_defrep gz_infrep GZREWIND_STACK_S.
  Proof using Type.
    intros HK. unfold GzSeekSU.gzrewind_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Hp.
    eapply implM_mono;
      [ exact (HK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m st d LB LBL p g lo B Hp)
      | intros res st' ms' HP; exact (gz_seek_postK_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP) ].
  Qed.

  Lemma gzseek64_sU_of_K : gzseek64_spec_sUK_stmt ->
    @GzSeekSU.gzseek64_spec_sU_stmt rc psegsS SYS_B f_gzseek64 RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
      RATPS prelro0S gz_defrep gz_infrep GZSEEK64_STACK_S.
  Proof using Type.
    intros HK. unfold GzSeekSU.gzseek64_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g offset whence lo B H1 H2 H3 Hp Hb.
    eapply implM_mono;
      [ exact (HK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m st d LB LBL p g offset whence lo B H1 H2 H3 Hp Hb)
      | intros res st' ms' HP; exact (gz_seek_postK_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP) ].
  Qed.

  Lemma gzseek_sU_of_K : gzseek_spec_sUK_stmt ->
    @GzSeekSU.gzseek_spec_sU_stmt rc psegsS SYS_B f_gzseek RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
      RATPS prelro0S gz_defrep gz_infrep GZSEEK_STACK_S.
  Proof using Type.
    intros HK. unfold GzSeekSU.gzseek_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g offset whence lo B H1 H2 H3 Hp Hb.
    eapply implM_mono;
      [ exact (HK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m st d LB LBL p g offset whence lo B H1 H2 H3 Hp Hb)
      | intros res st' ms' HP; exact (gz_seek_postK_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP) ].
  Qed.
End GzSeekUK.
