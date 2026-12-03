(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocU Require Import RMallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UMuslSys.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UBrLib UBridgesF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UCallees.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).
Variable cstk : gz_callee -> Z.

(* ------------------------------------------------------------------------- *)
(* lseek                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma seek_ghost_err : forall s fd off whence e, seek_ghost s fd off whence = SkErr e -> e = EBADF \/ e = EINVAL.
Proof.
  intros s fd off whence e H. unfold seek_ghost in H.
  destruct (gfd s fd) as [en|]; [| injection H as <-; left; reflexivity].
  destruct (fe_file en) as [[p cur]|]; [| discriminate].
  destruct (fs_lookup (gs_fs s) p); [| discriminate].
  destruct (lseek_base _ _ _); [| discriminate].
  destruct (lseek_dest _ _); [discriminate| injection H as <-; right; reflexivity].
Qed.

Lemma seek_ghost_to : forall s fd off whence r e', seek_ghost s fd off whence = SkTo r e' -> bv_unsigned r < 2 ^ 63.
Proof.
  intros s fd off whence r e' H. unfold seek_ghost in H.
  destruct (gfd s fd) as [en|]; [| discriminate].
  destruct (fe_file en) as [[p cur]|]; [| discriminate].
  destruct (fs_lookup (gs_fs s) p); [| discriminate].
  destruct (lseek_base _ _ _) as [base|]; [| discriminate].
  destruct (lseek_dest base (wz off)) as [r'|] eqn:Ed; [| discriminate]. injection H as <- _.
  unfold lseek_dest in Ed. cbv zeta in Ed.
  destruct ((0 <=? bv_unsigned base + bv_signed (wz off)) && (bv_unsigned base + bv_signed (wz off) <? 2 ^ 63)) eqn:C;
    [| discriminate]. injection Ed as <-. apply andb_true_iff in C as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2.
  rewrite unsigned_lit by lia. exact C2.
Qed.

(** What c_lseek returns for a raw answer [x] lseek can give: the offset, or -1. *)
Lemma lseek_res_ok : forall x, ((exists e, (e = EBADF \/ e = EINVAL) /\ x = - e) \/ 0 <= x < 2 ^ 63) ->
  match (if sys_failed x then inr (- x) else inl x : (Z + Z)%type) with
  | inl o => cret x = wz o /\ 0 <= o < 2 ^ 63
  | inr _ => cret x = wz (-1)
  end.
Proof.
  intros x [(e & He & ->) | Hx]; [destruct He as [-> | ->]; reflexivity|].
  unfold sys_failed. replace ((-4095 <=? x) && (x <? 0)) with false
    by (symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
  unfold cret. replace (x <? 0) with false by (symmetry; apply Z.ltb_ge; lia). split; [reflexivity| exact Hx].
Qed.

Hypothesis CSTK_LSEEK : 16 <= cstk CLseek.

(** One lseek syscall on the model's decoder: the answer [x] it admits, the state unchanged. *)
Lemma lseek_msys : forall (fd off whence x : Z) (s : GSt)
    ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo,
  stk usegs m lo (bv_unsigned sp) -> rw_cells usegs m (errno_addr tp) [C4 errv] -> mem_inv usegs m ->
  3 <= fd < 2 ^ 32 -> 0 <= whence <= 2 -> lo <= bv_unsigned sp - 16 ->
  errno_addr tp + 4 <= bv_unsigned sp - 16 -> 164 <= bv_unsigned tp ->
  implM usegs (msys (NLseek fd off whence) (dec_exact x)) s
    (fun v st ms1 => v = x /\ st = s /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m x ms1)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz off) (wz whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz lseek_entry) fc None m (seg_rom usegs)).
Proof.
  intros fd off whence x s ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m errv lo ST ERR MI FD WH LO SEP TP.
  apply implM_sys.
  eapply evt_mono; [exact (impl_enode_inv _ _ _ _
    (lseek_spec ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz off) (wz whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m fd off whence errv lo ST ERR MI eq_refl eq_refl eq_refl FD WH LO (or_introl SEP) TP))|].
  intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp v Hd. destruct (dec_exact_Some _ _ _ Hd) as [Hd' ->].
  eapply evt_mono; [exact (Hk rsp x Hd')|]. intros ms' Hp. split; [reflexivity|]. split; [reflexivity| exact Hp].
Qed.

(** [GzP.GzOpenP.lseek_cspec]: the offset lps sets (below 2^63), or -1 with errno -EBADF / -EINVAL. *)
Lemma br_lseek : lseek_cspec gops cstk gaddr genv gframe.
Proof.
  intros O fd off whence Hfd Hwh Hoff ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Henv (Ha0 & Ha1 & Ha2) Hlo Hsp Hfc. subst a0 a1 a2. rewrite !gzw_wz.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  assert (Hlo16 : lo <= bv_unsigned sp - 16) by lia.
  assert (SEP : errno_addr tp + 4 <= bv_unsigned sp - 16) by (rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia).
  change (gzio_callee_pc_u CLseek) with lseek_entry.
  unfold c_lseek. cbn [gsys_lseek gbind gret gzops]. unfold g_sys_lseek.
  apply implM_bind with
    (Q1 := fun v st ms1 => ((exists e, (e = EBADF \/ e = EINVAL) /\ v = - e) \/ 0 <= v < 2 ^ 63)
             /\ gs_p st = gs_p s /\ ghost_keep s st
             /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m v ms1).
  2:{ intros v st ms1 (Hv & Hp & Hg & POST). apply implM_ret. apply evt_done.
      apply (sys1_gz_post _ O [] (fp_of gaddr O) (fun _ => O) _ c s st m lo 16 v ra sp gp tp s0 s1 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo16 ltac:(lia) Hfc eq_refl eq_refl (or_intror eq_refl) Hp Hg POST).
      intros m'. exact (lseek_res_ok v Hv). }
  apply implM_get_bind. cbv beta zeta.
  destruct (fd_rangeb fd) eqn:Hr; cbn [negb]; [| apply implM_unr].
  assert (FD : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Hr; apply andb_true_iff in Hr as [R1 R2];
                                      apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
  destruct (seek_ghost s fd off whence) as [r e'|e|] eqn:Esk; [| | apply implM_unr].
  - destruct (negb (is_wfd s fd) || wr_roomb (set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s) fd 0) eqn:G;
      [| apply implM_unr].
    apply implM_bind with
      (Q1 := fun v st ms1 => v = bv_unsigned r /\ st = s
               /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m (bv_unsigned r) ms1).
    + exact (lseek_msys fd off whence (bv_unsigned r) s ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo ST ERR MI FD Hwh Hlo16 SEP TP164).
    + intros v st ms1 (-> & -> & POST).
      apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s /\ ms2 = ms1).
      * change (mput (set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s))
          with (mupd (fun _ : GSt => set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s)).
        apply implM_upd. apply evt_done. split; reflexivity.
      * intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
        split; [right; split; [exact (proj1 (bv_unsigned_in_range 64 r))| exact (seek_ghost_to s fd off whence r e' Esk)]|].
        split; [reflexivity|]. split; [exact (ghost_keep_seek fd off whence r e' s Esk G)| exact POST].
  - eapply implM_mono.
    + exact (lseek_msys fd off whence (- e) s ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo ST ERR MI FD Hwh Hlo16 SEP TP164).
    + intros v st ms1 (-> & -> & POST). split; [left; exists e; split; [exact (seek_ghost_err s fd off whence e Esk)
                                                 | reflexivity]|].
      split; [reflexivity|]. split; [apply ghost_keep_refl| exact POST].
Qed.

(* ------------------------------------------------------------------------- *)
(* open                                                                      *)
(* ------------------------------------------------------------------------- *)

Hypothesis CSTK_OPEN : 112 <= cstk COpen.

(** [GzP.GzOpenP.open_cspec]: GzBridgesF's [br_open_home] (the path in any place [GzP.GzLibP.str_home] names). *)
Lemma br_open : open_cspec gops cstk gaddr genv gframe.
Proof. intros O P path md cl ex nb Hmd. apply br_open_home; [exact CSTK_OPEN| exact Hmd]. Qed.

End WithCeiling.
