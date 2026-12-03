(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ITree Nodes RzCPS NodesA SysStep RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Notation wz := (Z_to_bv 64).

Definition E_LSEEK : Z := 0xc7214.
(** lseek's trap, and the instruction after it. *)
Definition E_LSEEK_TRAP : Z := 0xc7218.
Definition E_LSEEK_RET : Z := 0xc721c.

Lemma ls_trap_next : (Z_to_bv 64 E_LSEEK_TRAP + Z_to_bv 64 4)%bv = Z_to_bv 64 E_LSEEK_RET.
Proof. apply lit_add_lit. Qed.

(** lseek(fd, off, whence) to its trap. *)
Lemma lsA_entry : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  evt bsegs (eq (MSsvc (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 (wz 62)
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz 0xc7218) (wz 62) fc None m (seg_rom bsegs)))
    (entry_st ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc E_LSEEK m).
Proof.
  intros. unfold entry_st, E_LSEEK.
  step. step_ecall. reflexivity.
Qed.

(** An answer [v] in [0, 2^63): __syscall_ret returns it. *)
Lemma ls_ok : forall (sp lo v : Z) (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  0 <= v < 2 ^ 63 -> stk bsegs m lo sp -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz v) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))
                 /\ munch [] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 (wz 62)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0xc721c) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hv ST MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EV : bv_unsigned (wz v) = v) by (apply unsigned_lit; lia).
  step. step. step.
  step. rewrite ?EV. if_true.
  step.
  apply evt_done. eexists. split; [do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

(** An answer -e (1 <= e <= 4095): __syscall_ret sets errno to e and returns -1. *)
Lemma ls_err : forall (sp lo e : Z) (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6 : word) F fc (m : word -> option byte) (errv : word),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 16 <= sp -> sp < 2^64 -> 1 <= e <= 4095 ->
  rw_cells bsegs m (bv_unsigned tp + -164) [C4 errv] ->
  164 <= bv_unsigned tp -> bv_unsigned tp + -164 + 4 <= 0x624d58 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz (-1)) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))
                 /\ munch [(sp + -16, sp); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m m'
                 /\ wmono bsegs m m' /\ mem_inv bsegs m'
                 /\ rw_cells bsegs m' (bv_unsigned tp + -164) [C4 (wz e)]
                 /\ stk bsegs m' lo sp)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (- e)) a1 a2 a3 a4 a5 a6 (wz 62)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0xc721c) fc None m (seg_rom bsegs)).
Proof.
  intros until errv. intros ST LO0 LO UT He ERR TP TPB MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp + -16, sp); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EE : bv_unsigned (wz (- e)) = 2^64 - e) by (rewrite unsigned_lit_wrap; Z.div_mod_to_equations; lia).
  assert (ES : bv_swrap 32 (2^64 - e + 0) = - e).
  { rewrite Z.add_0_r. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    replace (2^64 - e + 2^31) with ((2^31 - e) + 2^32 * 2^32) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  step. step. step.
  step. rewrite ?EE, ?ES. if_false.
  carve_frame 16%nat ST.
  do 3 step.
  rewrite ?EE, ?ES.
  do 6 step.
  do 4 step.
  release_frame FR ST sp.
  step.
  apply evt_done. eexists. split.
  { do 15 eexists. reflexivity. }
  split; [intros x Hx; apply MU; cbn [outside] in *; intuition lia|]. split; [exact WM|]. split; [exact MI|].
  rewrite EE, negw_errno in ERR by lia. replace (2^64 - (2^64 - e)) with e in ERR by lia.
  split; [exact ERR| replace (sp + -16 + 16) with sp in ST by lia; exact ST].
Qed.

(* ------------------------------------------------------------------------- *)
(* The trap under AST                                                        *)
(* ------------------------------------------------------------------------- *)

Section RulesL.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

(** lseek(fd, off, whence) at every model where [Lib.Nodes.lseek_res] relates the answer [eff] to a next model:
    the same answer, that model (lps's lseek on a file fd, or -EBADF on a closed one). *)
Lemma ast_lseek : forall A Pm PM K KM fd off whence (eff : resp),
  3 <= fd < 2^32 -> 0 <= whence <= 2 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 62) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 off /\ areg ms 12 = Z_to_bv 64 whence /\ K (nretA ms eff)) ->
  (forall mo, PM mo -> exists mo', lseek_res fd off whence mo eff mo' /\ KM mo') ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd off whence eff Hfd Hwh HKM Hm HM. apply (ast_node1 segs segtop Hwx Hsegs); [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & HK). destruct (HM _ HPM) as (mo' & Hres & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2.
  assert (Hvm : vm_same mo mo').
  { unfold lseek_res in Hres. cbv zeta in Hres.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|];
      [destruct (fe_file e) as [[p cur]|]; [| contradiction];
       destruct (fs_lookup (m_fs mo) p) as [data|]; [| contradiction];
       destruct (lseek_base (Z_to_bv 64 whence) cur (len_word data)) as [base|]; [| contradiction];
       destruct (lseek_dest base (Z_to_bv 64 off)) as [r'|]|];
      destruct Hres as [_ ->]; first [apply vm_same_refl | apply vm_same_with_fds]. }
  exists (Z_to_bv 64 62). split; [exact Hsvc|]. intros tail _.
  assert (Ea : forall n, areg (set_rom (seg_rom (segs ++ tail)) ms) n = areg ms n) by (intros n; reflexivity).
  exists eff, mo'.
  split.
  { intros r. rewrite syscall_spec_62 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, !Ea, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    change (whence32 (Z_to_bv 64 whence)) with (fd32 (Z_to_bv 64 whence)).
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    unfold lseek_res in Hres. cbv zeta in Hres.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hl.
    - destruct (fe_file e) as [[p cur]|] eqn:Hfe; [| contradiction].
      destruct (fs_lookup (m_fs mo) p) as [data|] eqn:Hfs; [| contradiction].
      destruct (lseek_base (Z_to_bv 64 whence) cur (len_word data)) as [base|] eqn:Hb; [| contradiction].
      assert (WH : (bv_unsigned (Z_to_bv 64 whence) <= SEEK_MAX)%Z)
        by (rewrite unsigned_lit by lia; unfold SEEK_MAX; lia).
      rewrite (lseek_file_outcome _ _ _ _ _ _ e p cur data base Hl Hfe Hfs WH Hb).
      destruct (lseek_dest base (Z_to_bv 64 off)) as [r'|]; destruct Hres as [-> ->]; reflexivity.
    - destruct Hres as [-> ->]. apply lseek_ebadf_outcome. exact Hl. }
  split; [exact Hvm|]. split.
  { unfold lseek_res in Hres. cbv zeta in Hres.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|];
      [destruct (fe_file e) as [[p cur]|]; [| contradiction];
       destruct (fs_lookup (m_fs mo) p) as [data|]; [| contradiction];
       destruct (lseek_base (Z_to_bv 64 whence) cur (len_word data)) as [base|]; [| contradiction];
       destruct (lseek_dest base (Z_to_bv 64 off)) as [r'|]|];
      destruct Hres as [-> _]; apply io_eff_mkEffect. }
  split.
  { unfold lseek_res in Hres. cbv zeta in Hres.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|];
      [destruct (fe_file e) as [[p cur]|]; [| contradiction];
       destruct (fs_lookup (m_fs mo) p) as [data|]; [| contradiction];
       destruct (lseek_base (Z_to_bv 64 whence) cur (len_word data)) as [base|]; [| contradiction];
       destruct (lseek_dest base (Z_to_bv 64 off)) as [r'|]|];
      destruct Hres as [-> _]; apply ranges_avoid_nil'. }
  split; assumption.
Qed.

End RulesL.
