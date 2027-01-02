(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
Import ListNotations.
Local Open Scope Z_scope.

(** The C return value of a syscall answer [r]: -errno, or the value. *)
Definition ret_z (r : word) : Z :=
  match errno_of r with Some e => - e | None => bv_unsigned r end.

Definition dec_ret (rsp : resp) : option Z :=
  match rsp with
  | mkEffectU r [] [] [] [] [] => Some (ret_z r)
  | _ => None
  end.

Lemma dec_ret_eff0 : forall r, dec_ret (eff0 r) = Some (ret_z r).
Proof. reflexivity. Qed.

Lemma ret_z_errno : forall e, 1 <= e <= 4095 -> ret_z (errno_ret e) = - e.
Proof. intros e He. unfold ret_z. rewrite errno_of_errno_ret by exact He. reflexivity. Qed.

Lemma ret_z_lit : forall z, 0 <= z <= 2^64 - 4096 -> ret_z (Z_to_bv 64 z) = z.
Proof. intros z Hz. unfold ret_z. rewrite errno_of_lit by exact Hz. apply unsigned_lit. lia. Qed.

(** The same, keeping only the values [ok] admits (an errno is always kept): a wrapper whose machine code
    branches on the value (open's fd test, remove's -EISDIR) is refined only on the answers lps can give. *)
Definition dec_rz (ok : Z -> bool) (rsp : resp) : option Z :=
  match rsp with
  | mkEffectU r [] [] [] [] [] =>
      match errno_of r with
      | Some e => Some (- e)
      | None => if ok (bv_unsigned r) then Some (bv_unsigned r) else None
      end
  | _ => None
  end.

Lemma dec_rz_Some : forall ok rsp v, dec_rz ok rsp = Some v ->
  (exists e, rsp = efferr e /\ v = - e /\ 1 <= e <= 4095)
  \/ (rsp = eff0 (Z_to_bv 64 v) /\ ok v = true /\ 0 <= v <= 2^64 - 4096).
Proof.
  intros ok rsp v H. destruct (dec_plain ok rsp) as [a|] eqn:Ep.
  - apply dec_plain_Some in Ep as Hp. destruct a as [e|z].
    + destruct Hp as [-> He]. left. exists e. split; [reflexivity|]. split; [|exact He].
      unfold dec_rz, efferr, eff0 in H. rewrite errno_of_errno_ret in H by exact He. injection H as <-. reflexivity.
    + destruct Hp as (-> & Hok & Hz). right. unfold dec_rz, eff0 in H. rewrite errno_of_lit in H by exact Hz.
      rewrite unsigned_lit in H by lia. rewrite Hok in H. injection H as <-. auto.
  - exfalso. unfold dec_plain, dec_rz in *. destruct rsp as [r ws zs us cs ci].
    destruct ws, zs, us, cs, ci; try discriminate H.
    destruct (errno_of r); [discriminate Ep|]. destruct (ok (bv_unsigned r)); discriminate.
Qed.

Lemma dec_rz_err : forall ok e, 1 <= e <= 4095 -> dec_rz ok (efferr e) = Some (- e).
Proof. intros ok e He. unfold dec_rz, efferr, eff0. rewrite errno_of_errno_ret by exact He. reflexivity. Qed.

Lemma dec_rz_val : forall ok z, 0 <= z <= 2^64 - 4096 -> ok z = true -> dec_rz ok (eff0 (Z_to_bv 64 z)) = Some z.
Proof.
  intros ok z Hz Hok. unfold dec_rz, eff0. rewrite errno_of_lit by exact Hz. rewrite unsigned_lit by lia.
  rewrite Hok. reflexivity.
Qed.

(** The values each wrapper's machine code is refined on. *)
Definition fd_ok (v : Z) : bool := (3 <=? v) && (v <=? 4096).
Definition zero_ok (v : Z) : bool := v =? 0.

Definition bytes_of (l : list Z) : list byte := map (Z_to_bv 8) l.

(** The nodes these wrappers issue. *)
Definition file_node (n : node) : Prop :=
  match n with
  | NOpen _ | NClose _ | NOpenF _ _ | NWriteF _ _ | NLseek _ _ _ | NFcntl _ | NUnlinkat _ _ => True
  | _ => False
  end.

Lemma create_res_eff0 : forall mo fs' ent rsp mo' evs,
  create_res mo fs' ent (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok rsp mo' evs) -> exists r, rsp = eff0 r.
Proof. intros mo fs' ent rsp mo' evs [(e & _ & H) | (_ & H)]; injection H as -> _ _; eexists; reflexivity. Qed.

(** Every answer of a file node is a plain return. *)
Lemma nstep_eff0 : forall n mo rsp mo' evs, file_node n -> nstep n mo rsp mo' evs -> exists r, rsp = eff0 r.
Proof.
  intros n mo rsp mo' evs Hn H. destruct n; try contradiction; cbn [nstep] in H.
  - destruct H as [_ H].
    destruct (path_max <=? length path)%nat; [destruct H as [-> _]; eexists; reflexivity|].
    destruct path as [|c path']; [destruct H as [-> _]; eexists; reflexivity|].
    destruct (path_eqb (c :: path') dot_path);
      [| destruct (fs_lookup (m_fs mo) (c :: path')); [| destruct H as [-> _]; eexists; reflexivity]];
      (destruct H as [(e & _ & -> & _) | (_ & -> & _)]; eexists; reflexivity).
  - destruct H as (_ & _ & H). destruct (fd_lookup _ _); destruct H as [-> _]; eexists; reflexivity.
  - unfold wcreate_res in H. cbv zeta in H. split_res H;
      first [ injection H as -> _ _; eexists; reflexivity | exact (create_res_eff0 _ _ _ _ _ _ H) ].
  - destruct H as [_ H]. unfold write_res in H. cbv zeta in H.
    (* the linux-process-semantics model's FdEntry has 14 kinds, and write_res (Lib/Nodes) has no append cap. *)
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off| |s|pi pw|rd wr| |sid sside sst|ctx|fam|aid af]|];
      try contradiction; try (destruct H as [-> _]; eexists; reflexivity);
      destruct (fs_lookup (m_fs mo) p); try contradiction;
      try destruct (rw_pos_einvalb _ _);
      destruct H as [-> _]; eexists; reflexivity.
  - destruct H as [_ H]. unfold lseek_res in H. cbv zeta in H.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|]; [|destruct H as [-> _]; eexists; reflexivity].
    destruct (fe_file e) as [[p cur]|]; [|contradiction].
    destruct (fs_lookup (m_fs mo) p); [|contradiction].
    destruct (lseek_base _ _ _); [|contradiction].
    destruct (lseek_dest _ _); destruct H as [-> _]; eexists; reflexivity.
  - destruct H as (_ & _ & ->). destruct (fd_lookup _ _); eexists; reflexivity.
  - unfold unlink_res in H. cbv zeta in H. split_res H;
      first [ discriminate H | injection H as -> _ _; eexists; reflexivity
            | destruct H as [(e & _ & H) | H]; injection H as -> _ _; eexists; reflexivity
            | destruct H as [H | H]; injection H as -> _ _; eexists; reflexivity ].
Qed.

Section Wrappers.
Context {St : Type}.

(** open(path, fl, mode): openat(AT_FDCWD, path, fl, mode); musl's [O_CLOEXEC] fcntl is the caller's
    ([c_open]).  The read word is [NOpen], the write-create words [NOpenF]. *)
Definition open_node (path : list byte) (fl : Z) : node :=
  if Z.eqb (Z.ldiff fl open_ignored_flags) 0 then NOpen path else NOpenF path fl.

Definition sys_open (path : list Z) (fl : Z) : M St Z := msys (open_node (bytes_of path) fl) (dec_rz fd_ok).
Definition sys_close (fd : Z) : M St Z := msys (NClose fd) (dec_rz zero_ok).
Definition sys_write (fd : Z) (bs : list Z) : M St Z := msys (NWriteF fd (bytes_of bs)) dec_ret.
Definition sys_lseek (fd off whence : Z) : M St Z := msys (NLseek fd off whence) dec_ret.
Definition sys_fcntl_setfd (fd : Z) : M St Z := msys (NFcntl fd) (dec_rz zero_ok).
Definition sys_unlinkat (path : list Z) (rmdir : bool) : M St Z :=
  msys (NUnlinkat (bytes_of path) rmdir) (dec_rz zero_ok).

End Wrappers.
