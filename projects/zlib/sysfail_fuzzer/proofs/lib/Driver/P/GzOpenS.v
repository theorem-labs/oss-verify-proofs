(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzOpenM GzErrorS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStrKeptRoP.    
From LinuxProcessSemantics.Riscv Require Sem.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).



Definition GZOPEN_TICKS : Z := 2.
Definition GZERROR_TICKS : Z := 1.

Section GzOpen.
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

   
  Definition cpre (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word) (fc : bv 32)
      (lo B : Z) : Prop :=
    @GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra sp tp fc lo B.
  Definition cpost (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PState) (d' : DS)
      (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z) : Prop :=
    GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m st' d' m'
      LBL' fc' B.
  Definition cstr (m : mem) (a : Z) (s : list Z) : Prop := GzCallP.cstr_at psegsS str_out m a s.
  

  Definition kept (LBs : list block) (sp tp : word) (a : Z) (s : list Z) : Prop :=
    GzCallP.gz_str_kept SYS_B sched_fp rclientS LBs sp tp a (Z.of_nat (length s) + 1).

   
  Definition gz_open_z (path : list Z) (fd : Z) (mode : list Z) : DS -> Monad.M PState (option gzst * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzOpenM.gz_open_m hk path fd mode).
  Definition gz_error_z (g : gzst) (err : Z) (msg : option (list Z)) : DS -> Monad.M PState (gzst * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err msg).

   
  

   
  Definition gz_open_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (LB LBL : list block) (lo B : Z) (m : mem) (d : DS) : (option gzst * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '(r, d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (LBL' : list block) (p' : Z)
             (F' : bvmap 5 word) (fc' : bv 32),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p') a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ cpost sp tp LB LBL (fun _ => False) lo m st' d' m' LBL' fc' B
      /\ GzCallP.gz_bkeep d d' LBL (fun _ => False)      
      /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'            
      /\ match r with
         | None => p' = 0
         | Some g => gzrep psegsS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p' g
                     /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') g LBL'
                     /\ GzPathS.gz_path_ok g      
         end
      

      /\ (forall k, bv_unsigned k <> 10 ->
            LinuxProcessSemantics.Riscv.Sem.reg_get F' k = LinuxProcessSemantics.Riscv.Sem.reg_get F k).

  Definition gz_open_spec_s_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (path mode : list Z) (fd lo B : Z),
      cstr m (bv_unsigned a0) path -> 0 < bv_unsigned a0 -> kept (LB ++ LBL) sp tp (bv_unsigned a0) path ->
      Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->      
      bv_signed a1 = fd -> gz_s32 fd ->
      cstr m (bv_unsigned a2) mode -> 0 < bv_unsigned a2 -> kept (LB ++ LBL) sp tp (bv_unsigned a2) mode ->
      cpre GZOPEN_STACK_S GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gz_open_z path fd mode d) st
        (gz_open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_open) fc None m (seg_rom psegsS)).

   
  

   
  Definition gz_error_x (L : N -> option block) (p : Z) (g : gzst) (a : Z) : Prop :=
    (p + 120 <= a < p + 124) \/ (p + 128 <= a < p + 136)
    \/ (exists b, gz_msg_freed g = Some b /\ gz_blks_fp L [b] a).

  Definition gz_error_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (LB LBL : list block) (lo B p : Z) (g : gzst) (L : N -> option block) (m : mem) (d : DS)
      : (gzst * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '(g', d') := res in
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegsS)
      /\ cpost sp tp LB LBL (gz_error_x L p g) lo m st' d' m' LBL' fc B
      /\ GzCallP.gz_bkeep d d' LBL (gz_error_x L p g)      
      /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'              
      /\ gzrep psegsS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p g'
      /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') g' LBL'.

  

  Definition gz_error_spec_s_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => cstr m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ kept (LB ++ LBL) sp tp (bv_unsigned a2) s
      end ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      cpre GZERROR_STACK_S GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gz_error_z g err msg d) st
        (gz_error_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
           (bmapS (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_error) fc None m (seg_rom psegsS)).
  

  Definition gz_error_spec_s_stmtB : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => cstr m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ kept (LB ++ LBL) sp tp (bv_unsigned a2) s
                  /\ Z.of_nat (length s) <= 40
      end ->
      GzPathS.gz_path_ok g ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      cpre GZERROR_STACK_S GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gz_error_z g err msg d) st
        (gz_error_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
           (bmapS (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_error) fc None m (seg_rom psegsS)).

   
  

   
   
  Definition msg_slack (m : mem) (a : Z) (s : list Z) (slack : list byte) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at psegsS m (a + Z.of_nat (length s) + 1) slack
    /\ (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack).
   
  Definition kept_ro (LBs : list block) (sp tp : word) (a n : Z) : Prop :=
    GzStrKeptRoP.gz_str_kept_ro psegsS SYS_B sched_fp rclientS LBs sp tp a n.
   
  Definition gz_error_lookup_keep (g : gzst) (d d' : DS) : Prop :=
    forall (x : N) (e : bptr * Z),
      ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> gz_msg_freed g <> Some x ->
      ZHooksD.blk_lookup x (DState.d_blocks d') = Some e.

  Definition gz_error_postC (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (LB LBL : list block) (lo B p : Z) (g : gzst) (L : N -> option block) (m : mem) (d : DS)
      : (gzst * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' =>
      gz_error_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g L m d res st' ms'
      /\ gz_error_lookup_keep g d (snd res).

  Definition gz_error_spec_s_stmtC : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => cstr m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
                  /\ exists slack : list byte, msg_slack m (bv_unsigned a2) s slack
                       /\ kept_ro (LB ++ LBL) sp tp (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
      end ->
      GzPathS.gz_path_ok g ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      cpre GZERROR_STACK_S GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gz_error_z g err msg d) st
        (gz_error_postC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
           (bmapS (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_error) fc None m (seg_rom psegsS)).

   
   
   
   
  Definition msg_avoids_x (L : N -> option block) (p : Z) (g : gzst) (a n : Z) : Prop :=
    forall x, a <= x < a + n -> ~ gz_error_x L p g x.

  

  Definition gz_error_postD (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (LB LBL : list block) (lo B p : Z) (g : gzst) (L : N -> option block) (m : mem) (d : DS)
      : (gzst * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' =>
      exists (F' : bvmap 5 word) (fc' : bv 32),
        (forall k, bv_unsigned k <> 10 ->
           LinuxProcessSemantics.Riscv.Sem.reg_get F' k = LinuxProcessSemantics.Riscv.Sem.reg_get F k)
        /\ gz_error_postC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc' LB LBL lo B p g L m d res st' ms'.

  Definition gz_error_spec_s_stmtD : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => cstr m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
                  /\ exists slack : list byte, msg_slack m (bv_unsigned a2) s slack
                       /\ kept_ro (LB ++ LBL) sp tp (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                       /\ msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                            (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                       /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
      end ->
      GzPathS.gz_path_ok g ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      cpre GZERROR_STACK_S GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gz_error_z g err msg d) st
        (gz_error_postD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
           (bmapS (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_error) fc None m (seg_rom psegsS)).

  

  Lemma gz_error_spec_s_stmtD_of_C : gz_error_spec_s_stmtC -> gz_error_spec_s_stmtD.
  Proof.
    intros HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g err msg lo B E0 E1 HS HM HP HR HH HC0.
    eapply implM_mono.
    - apply (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        F fc m st d LB LBL p g err msg lo B E0 E1 HS); [| exact HP | exact HR | exact HH | exact HC0].
      destruct msg as [s|]; [| exact HM].
      destruct HM as (Hc & Hp & Hl & slack & Hsl & Hk & _).
      exact (conj Hc (conj Hp (conj Hl (ex_intro _ slack (conj Hsl Hk))))).
    - intros res st' ms' HQ. exists F, fc. split; [intros; reflexivity | exact HQ].
  Qed.

End GzOpen.
