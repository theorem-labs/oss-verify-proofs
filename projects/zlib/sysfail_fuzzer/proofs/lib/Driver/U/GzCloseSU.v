(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzCloseU.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variables (f_gzclose f_gzclose_r f_gzclose_w : Z).
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.

   
   
   
  Definition gzclose_r_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p ->
      (0 < p /\ p mod 8 = 0) ->    
      gz_mode g = GZ_READ ->
      @GzCloseS.gzclose_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep gz_rhinv
        m st d LB LBL p g ra sp tp fc lo B ->
      implM psegsS (GzCloseS.gzclose_r_z g d) st
        (GzCloseS.gzclose_post_s psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose_r) fc None m (seg_rom psegsS)).

  Definition gzclose_w_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p ->
      (0 < p /\ p mod 8 = 0) ->    
      gz_mode g = GZ_WRITE ->
      @GzCloseS.gzclose_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep gz_rhinv
        m st d LB LBL p g ra sp tp fc lo B ->
      implM psegsS (GzCloseS.gzclose_w_z g d) st
        (GzCloseS.gzclose_post_s psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose_w) fc None m (seg_rom psegsS)).

   
  Definition gzclose_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p ->
      (0 < p /\ p mod 8 = 0) ->    
      @GzCloseS.gzclose_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep gz_rhinv
        m st d LB LBL p g ra sp tp fc lo B ->
      implM psegsS (GzCloseS.gzclose_z g d) st
        (GzCloseS.gzclose_post_s psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose) fc None m (seg_rom psegsS)).

   
   
   
  Definition gzclose_null_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem),
      bv_unsigned a0 = 0 ->
      evt psegsS (GzCloseS.gzclose_null_post psegsS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                    a1 a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose) fc None m (seg_rom psegsS)).

   
   
   
  

  Definition gzclose_r_mis_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : N -> option block) (p : Z) (g : gzst),
      bv_unsigned a0 = p ->
      p mod 8 = 0 ->    
      gz_mode g <> GZ_READ ->
      gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m L p g ->
      evt psegsS (GzCloseS.gzclose_r_mis_post psegsS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                    a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose_r) fc None m (seg_rom psegsS)).

  

  Definition gzclose_w_mis_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : N -> option block) (p : Z) (g : gzst) (lo : Z),
      bv_unsigned a0 = p ->
      p mod 8 = 0 ->    
      gz_mode g <> GZ_WRITE ->
      gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m L p g ->
      mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
      (p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p) ->    
      evt psegsS (GzCloseS.gzclose_w_mis_post psegsS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                    a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzclose_w) fc None m (seg_rom psegsS)).

   
   
   
  Lemma gzclose_r_U_of_plain :
    @GzCloseS.gzclose_r_spec_s_stmt rc psegsS SYS_B f_gzclose_r RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S bmapS gz_defrep gz_infrep gz_rhinv ->
    gzclose_r_spec_sU_stmt.
  Proof.
    intros H. unfold GzCloseS.gzclose_r_spec_s_stmt in H. unfold gzclose_r_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Ha [Hp _].
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g lo B Ha Hp).
  Qed.

  Lemma gzclose_w_U_of_plain :
    @GzCloseS.gzclose_w_spec_s_stmt rc psegsS SYS_B f_gzclose_w RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S bmapS gz_defrep gz_infrep gz_rhinv ->
    gzclose_w_spec_sU_stmt.
  Proof.
    intros H. unfold GzCloseS.gzclose_w_spec_s_stmt in H. unfold gzclose_w_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Ha [Hp _].
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g lo B Ha Hp).
  Qed.

  Lemma gzclose_U_of_plain :
    @GzCloseS.gzclose_spec_s_stmt rc psegsS SYS_B f_gzclose RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S bmapS gz_defrep gz_infrep gz_rhinv ->
    gzclose_spec_sU_stmt.
  Proof.
    intros H. unfold GzCloseS.gzclose_spec_s_stmt in H. unfold gzclose_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Ha [Hp _].
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g lo B Ha Hp).
  Qed.

  Lemma gzclose_null_U_plain : gzclose_null_spec_sU_stmt = GzCloseS.gzclose_null_spec_s_stmt psegsS f_gzclose.
  Proof. reflexivity. Qed.

  Lemma gzclose_r_mis_U_of_plain :
    GzCloseS.gzclose_r_mis_spec_s_stmt psegsS f_gzclose_r gz_defrep gz_infrep gz_rhinv -> gzclose_r_mis_spec_sU_stmt.
  Proof.
    intros H. unfold GzCloseS.gzclose_r_mis_spec_s_stmt in H. unfold gzclose_r_mis_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m L p g Ha _.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m L p g Ha).
  Qed.

  Lemma gzclose_w_mis_U_of_plain :
    GzCloseS.gzclose_w_mis_spec_s_stmt psegsS f_gzclose_w gz_defrep gz_infrep gz_rhinv -> gzclose_w_mis_spec_sU_stmt.
  Proof.
    intros H. unfold GzCloseS.gzclose_w_mis_spec_s_stmt in H. unfold gzclose_w_mis_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m L p g lo Ha _.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m L p g lo Ha).
  Qed.
End GzCloseU.
