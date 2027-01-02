(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.    
From LinuxProcessSemantics.Riscv Require Sem.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzOpenU.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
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
  Variables (f_gz_open f_gz_error : Z).
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (GZOPEN_STACK_S GZERROR_STACK_S : Z).

   
   
   
  Definition gz_open_postU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (LB LBL : list block) (lo B : Z) (m : mem) (d : DS) : (option gzst * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '(r, d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (LBL' : list block) (p' : Z)
             (F' : bvmap 5 word) (fc' : bv 32),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p') a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ GzOpenS.cpost psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL (fun _ => False) lo
           m st' d' m' LBL' fc' B
      /\ GzCallP.gz_bkeep d d' LBL (fun _ => False)      
      /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'            
      /\ match r with
         | None => p' = 0
         | Some g => gzrep psegsS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p' g
                     /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') g LBL'
                     /\ GzPathS.gz_path_ok g
                     /\ (0 < p' /\ p' mod 8 = 0)
         end
      

      /\ (forall k, bv_unsigned k <> 10 ->
            LinuxProcessSemantics.Riscv.Sem.reg_get F' k = LinuxProcessSemantics.Riscv.Sem.reg_get F k).

  Definition gz_open_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (path mode : list Z) (fd lo B : Z),
      GzOpenS.cstr psegsS str_out m (bv_unsigned a0) path -> 0 < bv_unsigned a0 ->
      GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path ->
      Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
      bv_signed a1 = fd -> gz_s32 fd ->
      GzOpenS.cstr psegsS str_out m (bv_unsigned a2) mode -> 0 < bv_unsigned a2 ->
      GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2) mode ->
      @GzOpenS.cpre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzOpenS.gz_open_z path fd mode d) st
        (gz_open_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_open) fc None m (seg_rom psegsS)).

   
   
   
   
  Definition gz_error_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => GzOpenS.cstr psegsS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2
                  /\ GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2) s
      end ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      @GzOpenS.cpre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
        GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzOpenS.gz_error_z g err msg d) st
        (GzOpenS.gz_error_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g (bmapS (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_error) fc None m (seg_rom psegsS)).

  

  Definition gz_error_spec_sU_stmtB : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => GzOpenS.cstr psegsS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2
                  /\ GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2) s
                  /\ Z.of_nat (length s) <= 40
      end ->
      GzPathS.gz_path_ok g ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      @GzOpenS.cpre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
        GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzOpenS.gz_error_z g err msg d) st
        (GzOpenS.gz_error_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g (bmapS (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_error) fc None m (seg_rom psegsS)).

   
  

   
  

  Definition gz_error_spec_sU_stmtC : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => GzOpenS.cstr psegsS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
                  /\ exists slack : list byte, GzOpenS.msg_slack psegsS m (bv_unsigned a2) s slack
                       /\ GzOpenS.kept_ro psegsS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2)
                            (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
      end ->
      GzPathS.gz_path_ok g ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      @GzOpenS.cpre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
        GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzOpenS.gz_error_z g err msg d) st
        (GzOpenS.gz_error_postC psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g (bmapS (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_error) fc None m (seg_rom psegsS)).

   
   
   
  

  Definition gz_error_spec_sU_stmtD : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => GzOpenS.cstr psegsS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
                  /\ exists slack : list byte, GzOpenS.msg_slack psegsS m (bv_unsigned a2) s slack
                       /\ GzOpenS.kept_ro psegsS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2)
                            (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                       /\ GzOpenS.msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                            (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                       /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
      end ->
      GzPathS.gz_path_ok g ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      @GzOpenS.cpre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
        GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzOpenS.gz_error_z g err msg d) st
        (GzOpenS.gz_error_postD psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g (bmapS (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_error) fc None m (seg_rom psegsS)).

  

  Lemma gz_error_spec_sU_stmtD_of_C : gz_error_spec_sU_stmtC -> gz_error_spec_sU_stmtD.
  Proof.
    intros HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g err msg lo B E0 Hal E1 HS HM HP HR HH HC0.
    eapply implM_mono.
    - apply (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        F fc m st d LB LBL p g err msg lo B E0 Hal E1 HS); [| exact HP | exact HR | exact HH | exact HC0].
      destruct msg as [s|]; [| exact HM].
      destruct HM as (Hc & Hp & Hl & slack & Hsl & Hk & _).
      exact (conj Hc (conj Hp (conj Hl (ex_intro _ slack (conj Hsl Hk))))).
    - intros res st' ms' HQ. exists F, fc. split; [intros; reflexivity | exact HQ].
  Qed.

   
   
   
  Lemma gz_open_postU_post : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d res st' ms',
    gz_open_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d res st' ms' ->
    GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d res st' ms'.
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d [r d'] st' ms' H.
    unfold gz_open_postU in H. unfold GzOpenS.gz_open_post.
    destruct H as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & LBL' & p' & F' & fc' & E & C & K
                   & LK & R & FR).
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m', LBL', p', F', fc'.
    split; [exact E|]. split; [exact C|]. split; [exact K|]. split; [exact LK|]. split; [|exact FR].
    destruct r as [g|]; [|exact R].
    destruct R as (R1 & R2 & R3 & _). exact (conj R1 (conj R2 R3)).
  Qed.

  Lemma gz_open_U_plain :
    gz_open_spec_sU_stmt ->
    @GzOpenS.gz_open_spec_s_stmt rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
      prelro0S rclientS f_gz_open bmapS gz_defrep gz_infrep GZOPEN_STACK_S.
  Proof.
    intros H. unfold gz_open_spec_sU_stmt in H. unfold GzOpenS.gz_open_spec_s_stmt. intros.
    eapply implM_mono.
    - eapply H; eassumption.
    - intros res st' ms' HQ. apply gz_open_postU_post. exact HQ.
  Qed.

  Lemma gz_error_U_of_plain :
    @GzOpenS.gz_error_spec_s_stmt rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
      prelro0S rclientS f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S ->
    gz_error_spec_sU_stmt.
  Proof.
    intros H. unfold GzOpenS.gz_error_spec_s_stmt in H. unfold gz_error_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err msg lo B Hp _.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g err msg lo B Hp).
  Qed.
   
  Lemma gz_error_U_of_plainB :
    @GzOpenS.gz_error_spec_s_stmtB rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
      prelro0S rclientS f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S ->
    gz_error_spec_sU_stmtB.
  Proof.
    intros H. unfold GzOpenS.gz_error_spec_s_stmtB in H. unfold gz_error_spec_sU_stmtB.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err msg lo B Hp _.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g err msg lo B Hp).
  Qed.

   
  Lemma gz_error_U_of_plainC :
    @GzOpenS.gz_error_spec_s_stmtC rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
      prelro0S rclientS f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S ->
    gz_error_spec_sU_stmtC.
  Proof.
    intros H. unfold GzOpenS.gz_error_spec_s_stmtC in H. unfold gz_error_spec_sU_stmtC.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err msg lo B Hp _.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g err msg lo B Hp).
  Qed.

   
  Lemma gz_error_U_of_plainD :
    @GzOpenS.gz_error_spec_s_stmtD rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
      prelro0S rclientS f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S ->
    gz_error_spec_sU_stmtD.
  Proof.
    intros H. unfold GzOpenS.gz_error_spec_s_stmtD in H. unfold gz_error_spec_sU_stmtD.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err msg lo B Hp _.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g err msg lo B Hp).
  Qed.

End GzOpenU.
