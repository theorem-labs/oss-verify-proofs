(** * GzInst.GzBridgesOW — lseek's callee contract at the W env (HNE-3     ;          , 2026-11-02)

    [br_lseekW] proves [GzP.GzOpenP.lseek_cspec] at GzEnvW ([genvW] / [gframeW]) for GzStW's [g_sys_lseekW]:
    [GzBridgesO.br_lseek]'s proof with lps's answer accepted by [dec_isW] ([lseek_msysW]: the machine's return
    decodes to it, [ret_z_wz]), the ghost's seek kept by [rd_keepW] ([seek_rd_keepW]), and GzEnv's post at the
    cleaned ghost read at W ([genvW_post_st]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzOpenP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzEnvW GzEnvWT GzGhost GzBrLib GzBridgesF
  GzBridgesO.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** lps's plain answers: an offset below 2^63, or an errno, decode back to themselves. *)
Lemma ret_z_wz : forall x, (0 <= x < 2 ^ 63 \/ (exists e, 1 <= e <= 4095 /\ x = - e)) -> ret_z (wz x) = x.
Proof.
  intros x [Hx | (e & He & ->)]; unfold ret_z, errno_of.
  - rewrite unsigned_lit by lia. replace (2 ^ 64 - 4095 <=? x) with false by (symmetry; apply Z.leb_gt; lia).
    reflexivity.
  - rewrite unsigned_lit_wrap.
    replace (- e) with ((2 ^ 64 - e) + (-1) * 2 ^ 64) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
    replace (2 ^ 64 - 4095 <=? 2 ^ 64 - e) with true by (symmetry; apply Z.leb_le; lia). f_equal. lia.
Qed.

(** A seek leaves every fd that reads a held file reading it.           b1 (#2049): [rd_file] holds of every fd
    (an inode always has bytes, MReadG p6g3), so each [rd_keepW] below is immediate. *)
Lemma seek_rd_keepW : forall s fd off whence r e', seek_ghost s fd off whence = SkTo r e' ->
  rd_keepW s (set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s).
Proof. intros s fd off whence r e' Esk fd0 H p off0 E. reflexivity. Qed.

(** A close leaves the file system as it was, and every fd that reads a held file and stays open still reads it. *)
Lemma close_after_fs : forall fd v s, gs_fs (close_after fd v s) = gs_fs s.
Proof. intros fd v s. unfold close_after. destruct (v =? 0); reflexivity. Qed.

Lemma close_rd_keepW : forall fd v s, rd_keepW s (close_after fd v s).
Proof. intros fd v s fd0 H p off E. reflexivity. Qed.

(** Between cleaned ghosts nothing of GzSt's ghost_keep can fail: neither has a fd. *)
Lemma ghost_keep_gclean : forall s s', ghost_keep (gclean s) (gclean s').
Proof.
  intros s s'. split; intros fd _.
  - intros p off E. unfold gfd in E. cbn in E. discriminate E.
  - intros W. unfold is_wfd, gfd in W. cbn in W. discriminate W.
Qed.

(** An open GzStW lets through keeps every fd that reads a held file reading it. *)
Lemma open_rd_keepW : forall p fl s,
  open_guardW s p fl = false -> open_okb s p fl = true ->
  fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None ->
  rd_keepW s (open_ghost p fl (bv_unsigned (alloc_fd (gs_fds s))) s).
Proof. intros p fl s G OK Free fd' H q off' E. reflexivity. Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** GzEnv's post at the cleaned ghosts read at GzEnvW: any [st] that keeps [s]'s read fds. *)
Lemma genvW_post_gen : forall {A} (a : A) (st : GSt) (K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms',
  loc_cell m -> rd_keepW s st ->
  (forall m' a0, R a (gclean st) m' a0 -> R a st m' a0) ->
  gz_post psegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c (gclean s) m lo [] K O' R a
    (gclean st) ms' ->
  gz_post psegs genvW gframeW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] K O' R a st ms'.
Proof.
  intros A a st K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms' L Kk HR
    (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & -> & Hfc & E & Fr & Kp
     & Hr).
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [split; [exact E| exact (loc_cell_gframe _ _ _ _ _ _ Fr L)]|].
  split; [split; [exact Fr| exact Kk]|].
  split; [exact Kp| exact (HR m' _ Hr)].
Qed.

(** GzEnv's post at the cleaned ghost, for a state [st] whose cleaned ghost is [s]'s and which keeps [s]'s read fds,
    is GzEnvW's at [st]. *)
Lemma genvW_post_st : forall {A} (a : A) (st : GSt) (K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms',
  loc_cell m -> gclean st = gclean s -> rd_keepW s st ->
  (forall m' a0, R a (gclean s) m' a0 -> R a st m' a0) ->
  gz_post psegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c (gclean s) m lo [] K O' R a
    (gclean s) ms' ->
  gz_post psegs genvW gframeW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] K O' R a st ms'.
Proof.
  intros A a st K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms' L Ec Kk HR
    (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & -> & Hfc & E & Fr & Kp
     & Hr).
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [split; [rewrite Ec; exact E| exact (loc_cell_gframe _ _ _ _ _ _ Fr L)]|].
  split; [split; [rewrite Ec; exact Fr| exact Kk]|].
  split; [exact Kp| exact (HR m' _ Hr)].
Qed.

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
Local Notation opsW := (gzopsW strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).
Variable cstk : gz_callee -> Z.
Hypothesis CSTK_LSEEK : 16 <= cstk CLseek.

(** One lseek syscall on the W decoder: lps's answer [x], the state unchanged. *)
Lemma lseek_msysW : forall (fd off whence x : Z) (s : GSt)
    ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo,
  (0 <= x < 2 ^ 63 \/ (exists e, 1 <= e <= 4095 /\ x = - e)) ->
  stk psegs m lo (bv_unsigned sp) -> rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m ->
  3 <= fd < 2 ^ 32 -> 0 <= whence <= 2 -> lo <= bv_unsigned sp - 16 ->
  errno_addr tp + 4 <= bv_unsigned sp - 16 -> 164 <= bv_unsigned tp ->
  implM psegs (msys (NLseek fd off whence) (dec_isW x x)) s
    (fun v st ms1 => v = x /\ st = s /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m x ms1)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz off) (wz whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz lseek_entry) fc None m (seg_rom psegs)).
Proof.
  intros fd off whence x s ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m errv lo Hx ST ERR MI FD WH LO SEP TP.
  apply implM_sys.
  eapply evt_mono; [exact (impl_enode_inv _ _ _ _
    (lseek_spec ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz off) (wz whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m fd off whence errv lo ST ERR MI eq_refl eq_refl eq_refl FD WH LO (or_introl SEP) TP))|].
  intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp v Hd. destruct (dec_isW_Some _ _ _ _ Hd) as [-> ->].
  assert (Hd' : dec_ret (eff0 (wz x)) = Some x) by (rewrite dec_ret_eff0; f_equal; apply ret_z_wz; exact Hx).
  eapply evt_mono; [exact (Hk _ x Hd')|]. intros ms' Hp. split; [reflexivity|]. split; [reflexivity| exact Hp].
Qed.

(** [GzP.GzOpenP.lseek_cspec] at GzEnvW: the offset lps sets (below 2^63), or -1 with errno -EBADF / -EINVAL. *)
Lemma br_lseekW : lseek_cspec opsW cstk gaddr genvW gframeW.
Proof.
  intros O fd off whence Hfd Hwh Hoff ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo [Henv L] (Ha0 & Ha1 & Ha2) Hlo Hsp Hfc. subst a0 a1 a2. rewrite !gzw_wz.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c (gclean s) m O sp tp lo Henv) as [TPv TP164].
  assert (Hlo16 : lo <= bv_unsigned sp - 16) by lia.
  assert (SEP : errno_addr tp + 4 <= bv_unsigned sp - 16) by (rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia).
  change (gzio_callee_pc CLseek) with lseek_entry.
  unfold c_lseek. cbn [gsys_lseek gbind gret gzopsW]. unfold g_sys_lseekW.
  apply implM_bind with
    (Q1 := fun v st ms1 => ((exists e, (e = EBADF \/ e = EINVAL) /\ v = - e) \/ 0 <= v < 2 ^ 63)
             /\ gs_p st = gs_p s /\ gs_fs st = gs_fs s /\ rd_keepW s st
             /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m v ms1).
  2:{ intros v st ms1 (Hv & Hp & Hfs & Hk & POST). apply implM_ret. apply evt_done.
      eapply genvW_post_st; [exact L| exact (gclean_same s st Hp Hfs)| exact Hk| intros ? ? H; exact H|].
      apply (sys1_gz_post _ O [] (fp_of gaddr O) (fun _ => O) _ c (gclean s) (gclean s) m lo 16 v ra sp gp tp s0 s1 s2
               s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo16 ltac:(lia) Hfc eq_refl eq_refl (or_intror eq_refl)
               eq_refl (ghost_keep_refl _) POST).
      intros m'. exact (lseek_res_ok v Hv). }
  apply implM_get_bind. cbv beta zeta.
  destruct (fd_rangeb fd) eqn:Hr; cbn [negb]; [| apply implM_unr].
  assert (FD : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Hr; apply andb_true_iff in Hr as [R1 R2];
                                      apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
  destruct (seek_ghost s fd off whence) as [r e'|e|] eqn:Esk; [| | apply implM_unr].
  - apply implM_bind with
      (Q1 := fun v st ms1 => v = bv_unsigned r /\ st = s
               /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m (bv_unsigned r) ms1).
    + exact (lseek_msysW fd off whence (bv_unsigned r) s ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo
               (or_introl (conj (proj1 (bv_unsigned_in_range 64 r)) (seek_ghost_to s fd off whence r e' Esk)))
               ST ERR MI FD Hwh Hlo16 SEP TP164).
    + intros v st ms1 (-> & -> & POST).
      apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s /\ ms2 = ms1).
      * change (mput (set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s))
          with (mupd (fun _ : GSt => set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s)).
        apply implM_upd. apply evt_done. split; reflexivity.
      * intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
        split; [right; split; [exact (proj1 (bv_unsigned_in_range 64 r))| exact (seek_ghost_to s fd off whence r e' Esk)]|].
        split; [reflexivity|]. split; [reflexivity|]. split; [exact (seek_rd_keepW s fd off whence r e' Esk)| exact POST].
  - assert (He : e = EBADF \/ e = EINVAL) by exact (seek_ghost_err s fd off whence e Esk).
    assert (Hre : 1 <= e <= 4095) by (destruct He as [He | He]; rewrite He; vm_compute; split; discriminate).
    eapply implM_mono.
    + exact (lseek_msysW fd off whence (- e) s ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo (or_intror (ex_intro _ e (conj Hre eq_refl)))
               ST ERR MI FD Hwh Hlo16 SEP TP164).
    + intros v st ms1 (-> & -> & POST). split; [left; exists e; split; [exact He| reflexivity]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [apply rd_keepW_refl| exact POST].
Qed.

(* ------------------------------------------------------------------------- *)
(* close (gzclose_w's)                                                       *)
(* ------------------------------------------------------------------------- *)

Hypothesis CSTK_CLOSE : 32 <= cstk CClose.

(** [GzBridgesC1.br_close_wr] at GzEnvW: close(fd), 0 or -1. musl's close on the real ghost ([close_core]); GzEnv's
    post at the cleaned ghost (a close answered 1 leaves it as it is) read at the ghost after the close. *)
Lemma br_close_wrW : forall (O : list (gptr * Z)) (fd : Z), in_int fd ->
  call_contract psegs genvW gframeW (gzio_callee_pc CClose) (cstk CClose) O (c_close opsW fd) [] (fp_of gaddr O)
    (fun _ => O) (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = gzw fd)
    (fun r _ _ a0' => match r with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end).
Proof.
  intros O fd Hfd0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo [Henv L] Ha0 Hlo Hsp Hfc. subst a0. rewrite (gzw_wz fd). unfold in_int in Hfd0.
  destruct (Z_lt_le_dec fd 3) as [Hlt | Hge]; [destruct (Z.eq_dec fd (-1)) as [Em | Hne]|].
  2: { (* an fd below 3 but -1: the model's munr *)
    unfold c_close. cbn [gsys_close gbind gret gzopsW]. unfold g_sys_close. cbv zeta.
    replace ((fd =? -1) || fd_rangeb fd) with false
      by (unfold fd_rangeb; symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; lia|];
          apply andb_false_iff; left; apply Z.leb_gt; lia).
    apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros _ _ _ []]. }
  all: assert (Hfd : fd = -1 \/ 3 <= fd < 2 ^ 32) by lia.
  all: pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  all: destruct (genv_errno c (gclean s) m O sp tp lo Henv) as [TPv TP164].
  all: assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  all: change (gzio_callee_pc CClose) with close_entry.
  all: unfold c_close; cbn [gsys_close gbind gret gzopsW].
  all: apply (close_core fd _ s _ ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo);
         [exact Hfd | exact ST | exact ERR | exact MI | exact Hlo32
         | rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia | exact TP164 |].
  all: intros a ms1 OK POST; cbv beta zeta; apply implM_ret; apply evt_done.
  all: eapply genvW_post_st;
         [exact L| exact (gclean_same _ _ (close_after_p fd (sret_z a) s) (close_after_fs fd (sret_z a) s))
         | exact (close_rd_keepW fd (sret_z a) s)| intros ? ? H; exact H|].
  all: apply (close_gz_post _ O [] (fp_of gaddr O) (fun _ => O) _ c (gclean s) (gclean s) m lo fd 1 a
                ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo32 Hfc eq_refl eq_refl
                (or_intror eq_refl) eq_refl POST).
  all: intros m'; destruct (close_res a OK) as [E1 E2]; rewrite E1, E2.
  all: destruct a as [e|v]; [destruct (e =? EINTR)|]; first [split; reflexivity | rewrite gzw_wz; reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* open                                                                      *)
(* ------------------------------------------------------------------------- *)

Hypothesis CSTK_OPEN : 112 <= cstk COpen.

(* (*         minigzip S1: cut (musl open at 0x22848; minigzip's COpen is    's __wrap_open: GzInst/GzOpenMg.v) *): open_coreW cut (99 lines) *)

(* (*         minigzip S1: cut (musl open at 0x22848; minigzip's COpen is    's __wrap_open: GzInst/GzOpenMg.v) *): br_openW cut (11 lines) *)

End WithCeiling.
