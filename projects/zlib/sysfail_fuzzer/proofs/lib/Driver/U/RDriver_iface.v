(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate RDriver_iface to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Plain/RDriver_iface.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_syscalls StdioFiles Startup.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface Stdio_iface AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Malloc Monad Stdio Driver Adapter Harness Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkUntriedMalloc.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).

 
 
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Definition PMAIN : Z := AddrUS.f_main.
Definition PSTAGE2_RET : Z := (addr! (AddrUS.f_libc_start_main_stage2 + 0x44)).       
Definition PEXIT : Z := AddrUS.f_exit.
Definition PTARGET_ALLOC_INIT : Z := AddrUS.f_target_alloc_init.
Definition PTARGET_ALLOC_COUNT : Z := AddrUS.f_target_alloc_count.
Definition PTARGET_RUN : Z := AddrUS.f_target_run.



Definition PRELRO_LO : Z := AddrUS.seg2_lo.
Definition PRELRO_HI : Z := AddrUS.a___init_ssp_1.       
 
Definition PGOT_STDOUT : Z := AddrUS.a_dsl_vnote_v_1.
Definition PSTDOUT_CONST : Z := AddrUS.d_stdout.
Definition stdout_ptr_cells (m : mem) : Prop :=
  rw_cells psegsUS m PGOT_STDOUT [C8 (wz PSTDOUT_CONST)] /\ rw_cells psegsUS m PSTDOUT_CONST [C8 (wz RSTDOUT)].


Definition PLIB_W_LO : Z := AddrUS.d_fa_n.
Definition PLIB_W_HI : Z := AddrUS.d_environ.
 
Definition PTARGET_RUN_STACK : Z := 1184 + 352 + 65536.    

 
Definition harness_cells (m : mem) : Prop :=
  forall a, PRELRO_LO <= a < PRELRO_HI -> m (Z_to_bv 64 a) = None.



Definition stderr_file0 (m : mem) : Prop :=
  rw_cells psegsUS m RSTDERR (file_cells (Z_to_bv 64 5) 0 0 0 F_STDIO_WRITE RSTDERR_BUF 0 2 (wz 0) 0xffffffff (repeat (Z_to_bv 8 0) 80)).
Lemma stderr_file0_wfile0 : forall m, stderr_file0 m -> stderr_wfile0 m.
Proof.
  intros m H. exists (Z_to_bv 64 5), (wz 0), 0, 0, (repeat (Z_to_bv 8 0) 80). split; [exact H|].
  split; [rewrite unsigned_lit by lia; reflexivity|]. split; [left; reflexivity| lia].
Qed.
Lemma stderr_file0_file : forall m, stderr_file0 m -> stderr_file m.
Proof. intros m H. apply stderr_wfile0_file, stderr_file0_wfile0, H. Qed.

 
 



Definition pat_exit (code : Z) (s : PState) (ms : machine_state) : Prop :=
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo t : Z) (td0 td1 td2 td3 guard : word)
         (cdt thr sec : byte) (tm1 : word),       
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 PEXIT) fc None m (seg_rom psegsUS)
    /\ stk psegsUS m lo (bv_unsigned sp)
    /\ rw_cells psegsUS m AddrUS.d_builtin_tls [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)]
    /\ rw_cells psegsUS m AddrUS.d_exit__exit_lock [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegsUS m AddrUS.a___libc_exit_fini_1 [C8 (Z_to_bv 64 AddrUS.d_configuration_table); C8 (Z_to_bv 64 AddrUS.d___fini)]
    /\ rw_cells psegsUS m AddrUS.d___fini [C8 (Z_to_bv 64 AddrUS.f___do_fini)]
    /\ rw_cells psegsUS m AddrUS.d___do_fini____finalized [C1 (Z_to_bv 8 0)]
    /\ rw_cells psegsUS m AddrUS.a___do_fini_1 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]       
    /\ rw_cells psegsUS m AddrUS.d___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]
    /\ rw_cells psegsUS m AddrUS.d_ofl_head [C8 (Z_to_bv 64 0)] /\ rw_cells psegsUS m AddrUS.d_dummy_file [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegsUS m AddrUS.d___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells psegsUS m AddrUS.d___stderr_used [C8 (Z_to_bv 64 RSTDERR)]
    /\ stdout_file m (ps_so s) /\ stderr_file m
    /\ rw_cells psegsUS m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegsUS m ssp_guard [C8 guard]
    /\ mem_inv psegsUS m
    /\ tp = Z_to_bv 64 RTP /\ a0 = Z_to_bv 64 code
    /\ 0 < t < 4194304 /\ lo <= bv_unsigned sp - 176 /\ AddrUS.img_hi <= lo
    /\ bv_unsigned sp < 2^47.                                    

 
Definition STG (m : mem) : Prop := exists sj, rw_cells psegsUS m PREAD_STAGE [CB PSTAGE_LEN sj].



Definition dvalid_sp (sp0 : word) (argv envp : list (list byte)) : Prop :=
  valid_sp sp0 /\ ATOP = bv_unsigned sp0 - 8388608 /\ entry_stack_fits sp0 argv envp    
  /\ InitMem.launch_ok RL_la sp0 RL_top argv envp RL_execfn.    

 
Section MainStmt.
Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PState (Z * Z).      
Definition pmain_stmt : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (ms : machine_state),
    dvalid_sp sp0 argv envp -> valid_argv argv -> valid_envp envp -> SECRET = InitMem.draw_secret draw ->
    Startup.pat_main sp0 argv envp uid hw draw CAN ms ->
    implM psegsUS
      (main_modelD Prog.io raw_malloc raw_free PREAD_STAGE runD (argv_Z argv))
      (ps_init (reservedZ psegsUS) ATOP)
      (fun code s' ms' => pat_exit code s' ms') ms.
End MainStmt.

 
 



Definition dslc_cells0 (m : mem) : Prop :=
  exists p1 p2 : list byte, length p1 = 3%nat /\ length p2 = 3%nat /\
    rw_cells psegsUS m PDSL_STATICS
      [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2;
       C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)].
 
Definition dslc_cellsI (m : mem) : Prop :=
  exists p1 p2 : list byte, length p1 = 3%nat /\ length p2 = 3%nat /\
    rw_cells psegsUS m PDSL_STATICS
      [C1 (Z_to_bv 8 0); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2;
       C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)].
 
Definition aef_cellsI (m : mem) : Prop :=
  rw_cells psegsUS m PAEF_BLOCK [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 z64; C4 z64]
  /\ rw_cells psegsUS m (PAEF_BLOCK + 16) [C8 z64]
  /\ rw_cells psegsUS m PAEF_EXT [CB 4096 (repeat (Z_to_bv 8 0) 4096)].

 
Definition ptarget_alloc_init_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (bitmap lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (PAEF_BLOCK, PAEF_BLOCK + 12); (PDSL_STATICS, PDSL_STATICS + 1)]%Z m m'
    /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ stk psegsUS m' lo (bv_unsigned sp)
    /\ aef_cells0 psegsUS PAEF_BLOCK PAEF_EXT m' bitmap
    /\ dslc_cells0 m'.
 
Local Definition hcells (sg : list Segment) (mm : mem) (A : Z) (cs : list cell) : Prop := rw_cells sg mm A cs.

Lemma ptarget_alloc_init_spec : forall (bitmap : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
  stk psegsUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z -> (GLOBALS_TOP <= lo)%Z ->
  aef_cellsI m -> dslc_cellsI m -> mem_inv psegsUS m ->
  (bv_unsigned a0 mod 2^32 = bitmap)%Z ->           
  evt psegsUS (ptarget_alloc_init_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc bitmap lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 PTARGET_ALLOC_INIT) fc None m (seg_rom psegsUS)).
Proof.
  intros until lo. intros ST LO GLO (AB & AL & AX) (p1 & p2 & L1 & L2 & DS) MI Hb.
  assert (Hb2 : (0 <= bitmap < 2^32)%Z) by (rewrite <- Hb; apply Z.mod_pos_bound; lia).
  unfold PTARGET_ALLOC_INIT, GLOBALS_TOP in *.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EB : PAEF_BLOCK = ltac:(let v := eval cbv in PAEF_BLOCK in exact v)) by reflexivity.
  assert (ED : PDSL_STATICS = ltac:(let v := eval cbv in PDSL_STATICS in exact v)) by reflexivity.
  assert (EX : PAEF_EXT = ltac:(let v := eval cbv in PAEF_EXT in exact v)) by reflexivity.
  rewrite EB in AB, AL. rewrite ED in DS. rewrite EX in AX.
  

  lazymatch type of AX with rw_cells ?sg ?mm0 ?A ?cs => assert (AXb : hcells sg mm0 A cs) by exact AX end.
  clear AX.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (PAEF_BLOCK, PAEF_BLOCK + 12); (PDSL_STATICS, PDSL_STATICS + 1)]%Z m) as MU.
  rewrite EB, ED in MU. pose proof (wmono_refl psegsUS m) as WM.
  apply (proj1 (rw_cells_app psegsUS _ _ [_] [_;_;_;_;_;_;_;_])) in DS. destruct DS as [DS0 DS1]. cbn [cells_size csize Nat.add] in DS1.
  carve_frame 16%nat ST. lstep. lstep. lstep.
  call (aef_alloc_arm_spec); [exact AB | exact MI |].
  lazymatch type of AXb with hcells ?sg ?mm0 ?A ?cs =>
  lazymatch goal with MUx : munch ?W mm0 ?m2, WMx : wmono _ mm0 ?m2 |- _ =>
    assert (AX : rw_cells sg m2 A cs)
      by (apply (rw_cells_transport sg W mm0 m2 A cs); [exact AXb | exact MUx | exact WMx |
          lazymatch goal with |- disjoint_from _ _ (Z.of_nat ?k) => let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end;
          cbn [disjoint_from]; lia])
  end end.
  clear AXb.
  lstep. lstep. lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
  unfold ptarget_alloc_init_post. rewrite EB, ED, EX. finish2; try eassumption.
  -                  unfold aef_cells0. unfold PAEF_BLOCK, wz in *. split; [eassumption|].
    split. { match goal with H : rw_cells _ ?mm (_ + 4)%Z [C4 a0; C4 z64] |- _ =>
               exact (rw_cells_C4_eq psegsUS _ _ [] a0 (Z_to_bv 64 bitmap) [C4 z64] ltac:(rewrite unsigned_lit by lia; rewrite Hb; symmetry; apply Z.mod_small; lia) H) end. }
    split.
    + eexists; eassumption.
    + exists (repeat (Z_to_bv 8 0) 4096). split; [apply repeat_length| eassumption].
  -   exists p1, p2. split; [exact L1|]. split; [exact L2|].
    match goal with H0 : rw_cells _ ?mm AddrUS.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)], H1 : rw_cells _ _ (AddrUS.d_dsl_alloc_armed + Z.of_nat 1)%Z _ |- _ =>
      exact (proj2 (rw_cells_app psegsUS _ _ [_] [_;_;_;_;_;_;_;_]) (conj H0 H1)) end.
Qed.

 
Lemma ptarget_alloc_count_spec : forall (n : Z) (bits : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsUS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> (0 <= n < 2^31)%Z ->
  evt psegsUS (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegsUS))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 PTARGET_ALLOC_COUNT) fc None m (seg_rom psegsUS)).
Proof.
  intros until m. intros NC Hn. unfold PTARGET_ALLOC_COUNT.
  lstep. eapply aef_alloc_count_spec; [exact NC | exact Hn].
Qed.

 



Definition trun_cells0 (m : mem) : Prop :=
  aef_cellsI m /\ dslc_cellsI m /\ stdout_ptr_cells m /\ harness_cells m /\ (exists S : SysState.sysS, TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m S).
 
Definition trun_cells1 (m : mem) (bitmap : Z) : Prop :=
  aef_cells0 psegsUS PAEF_BLOCK PAEF_EXT m bitmap /\ dslc_cells0 m /\ stdout_ptr_cells m /\ harness_cells m /\ (exists S : SysState.sysS, TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m S).



Definition pstdout_ivs : list (Z * Z) :=
  [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024); (PLIB_W_LO, PLIB_W_HI)].

Fixpoint rin_ivs (ivs : list (Z * Z)) (a : Z) : Prop :=
  match ivs with [] => False | (lo, hi) :: ivs' => (lo <= a < hi) \/ rin_ivs ivs' a end.



Definition pdrv_pres (LB : list block) (SP : Z) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ rin_ivs pstdout_ivs a ->
    m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).

Lemma pdrv_pres_refl : forall LB SP m, pdrv_pres LB SP m m.
Proof. intros LB SP m a _ _ _. auto. Qed.

Lemma pdrv_pres_trans : forall LB SP m1 m2 m3, pdrv_pres LB SP m1 m2 -> pdrv_pres LB SP m2 m3 -> pdrv_pres LB SP m1 m3.
Proof.
  intros LB SP m1 m2 m3 H1 H2 a Ha Hc Hx. destruct (H1 a Ha Hc Hx) as [E1 W1]. destruct (H2 a Ha Hc Hx) as [E2 W2].
  split; [congruence| auto].
Qed.

Lemma pdrv_pres_of_heap : forall LB SP m m', rheap_pres LB SP m m' -> pdrv_pres LB SP m m'.
Proof. intros LB SP m m' H a Ha Hc _. apply H; [exact Ha| exact Hc]. Qed.

Lemma pdrv_pres_agree : forall LB SP m m', pdrv_pres LB SP m m' ->
  magree psegsUS (fun a => rclient_addr LB SP a /\ ~ rin_ivs pstdout_ivs a) m m'.
Proof. intros LB SP m m' H a Ha [Hc Hx]. apply H; assumption. Qed.



Definition ptarget_run_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (AB lo : Z) (m : mem)
    (r : Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => let '(status, n) := r in
    exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz status) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegsUS)
    /\ 0 <= status <= 3 /\ 0 <= n < 2^31
    /\ mem_inv psegsUS m' /\ frm0 fc' /\ stk psegsUS m' lo (bv_unsigned sp)
    /\ rw_cells psegsUS m' RERRNO [C4 errv']
    /\ rauxv_ok m' AB
    /\ pdrv_pres LB (bv_unsigned sp) m m'
    /\ RHEAP s' LB m'
    /\ stdout_file m' (ps_so s')
    /\ aef_cellsN psegsUS PAEF_BLOCK m' n
    /\ (exists S' : SysState.sysS, TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m' S').



Definition errno0_ok (e : word) : Prop := e = Z_to_bv 64 0 \/ 1 <= bv_unsigned e <= 4095.



Lemma rheap_live_tried : forall (s : PState) (LB : list block) (m : mem) (b : block),
  RHEAP s LB m -> In b LB -> ~ RMallocE.rbrk_untried s.
Proof.
  intros s LB m b (st & LB0 & HP & STR & _ & _ & AR) HIn U.
  unfold RMallocE.rbrk_untried in U. rewrite <- STR in U.
  pose proof (BrkUntriedMalloc.areach_untried _ _ _ AR U) as [E _]. subst LB0.
  apply Permutation.Permutation_nil in HP. subst LB. exact HIn.
Qed.

Section TargetRunStmt.
Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PState (Z * Z).
Definition ptarget_run_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (AB lo : Z) (errv : word) (bitmap : Z),
  RHEAP s LB m -> In (p, A, cap) LB ->
  bytes_at psegsUS m A (zbytes content) -> Forall (fun c => 0 <= c < 256) content ->
  zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
  bitmap = hdr_bitmap L content -> trun_cells1 m bitmap ->
  rauxv_ok m AB -> bv_unsigned sp <= AB -> AB <= 2^47 ->
  stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - PTARGET_RUN_STACK ->
  rw_cells psegsUS m RERRNO [C4 errv] -> errno0_ok errv -> ~ RMallocE.rbrk_untried s ->
  mem_inv psegsUS m -> frm0 fc ->
  stdout_file m (ps_so s) ->
  tp = wz RATP -> bv_unsigned sp mod 16 = 0 ->
  a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
  implM psegsUS (runD bitmap (hdr_config L content) (hdr_payload L content)) s
        (ptarget_run_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB AB lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz PTARGET_RUN) fc None m (seg_rom psegsUS)).
End TargetRunStmt.
End CANSEC1.
