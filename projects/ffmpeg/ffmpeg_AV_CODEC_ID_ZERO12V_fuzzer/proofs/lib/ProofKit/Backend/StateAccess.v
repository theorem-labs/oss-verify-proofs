(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YI16.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YI16.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YI16.v for ffmpeg_AV_CODEC_ID_ANULL_DEC_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/ProofKit/Reusable/YI16.v: the body of its os_upd, which stands here as update_os. *)
(* LPS new: record-layout details belong only in this backend. *)
From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State.

Definition update_os (vm' : VmMaps) (fds' : list (word * FdEntry)) (fs' : Fs.Fs)
    (pins' : list (Fs.path * list byte)) (m : Model) : Model :=
  mkModelOf (mkFdState fds' (m_pipes m))
    (mkVmState vm' (m_vm_lazy m) (m_vm_materialized m) (m_kernel m) (m_vdso m))
    (m_io m) (mkFsState fs')
    (mkProcState (m_halted m) (m_tid m) (m_creds m)
      (m_setsid_succeeded m) (m_sigmask m) (m_has_children m) (m_utsname m)
      (m_sigaltstack_installed m) (procst_killed (m_proc m))
      (m_sigabrt_pending m) (m_abort_terminal m) pins' (procst_sigpipe_pending (m_proc m)) (procst_channel_reader (m_proc m))
      (procst_sigpipe_action (m_proc m)) (procst_sigpipe_terminal (m_proc m)))
    (m_lim m) (m_time m).

Lemma update_os_self m :
  update_os (m_vmmaps m) (m_fds m) (m_fs m) (m_statpins m) m = m.
Proof. destruct m as [fd vm io fs pr li tm]; destruct fd, vm, fs, pr; reflexivity. Qed.

Lemma update_os_overwrite v f s p v' f' s' p' m :
  update_os v' f' s' p' (update_os v f s p m) = update_os v' f' s' p' m.
Proof. reflexivity. Qed.

Lemma update_os_vm v f s p m : m_vmmaps (update_os v f s p m) = v.
Proof. reflexivity. Qed.
Lemma update_os_fds v f s p m : m_fds (update_os v f s p m) = f.
Proof. reflexivity. Qed.
Lemma update_os_fs v f s p m : m_fs (update_os v f s p m) = s.
Proof. reflexivity. Qed.
Lemma update_os_pins v f s p m : m_statpins (update_os v f s p m) = p.
Proof. reflexivity. Qed.

(* Preserve entire unaffected subsystems, including future fields in them. *)
Lemma update_os_frame v f s p m :
  m_io (update_os v f s p m) = m_io m /\
  m_lim (update_os v f s p m) = m_lim m /\
  m_time (update_os v f s p m) = m_time m /\
  m_pipes (update_os v f s p m) = m_pipes m /\
  m_halted (update_os v f s p m) = m_halted m /\
  m_vm_lazy (update_os v f s p m) = m_vm_lazy m /\
  m_vm_materialized (update_os v f s p m) = m_vm_materialized m.
Proof. repeat split; reflexivity. Qed.

Lemma update_vm v m :
  update_os v (m_fds m) (m_fs m) (m_statpins m) m = with_vmmaps v m.
Proof. destruct m as [fd vm io fs pr li tm]; destruct fd, vm, fs, pr; reflexivity. Qed.
Lemma update_fds f m :
  update_os (m_vmmaps m) f (m_fs m) (m_statpins m) m = with_fds f m.
Proof. destruct m as [fd vm io fs pr li tm]; destruct fd, vm, fs, pr; reflexivity. Qed.
Lemma update_fs s m :
  update_os (m_vmmaps m) (m_fds m) s (statpins_restrict s (m_statpins m)) m = with_fs s m.
Proof. destruct m as [fd vm io fs pr li tm]; destruct fd, vm, fs, pr; reflexivity. Qed.

Lemma update_os_kernel v f s p m :
  m_kernel (update_os v f s p m) = m_kernel m.
Proof. reflexivity. Qed.
Lemma update_os_vdso v f s p m :
  m_vdso (update_os v f s p m) = m_vdso m.
Proof. reflexivity. Qed.
Lemma update_os_sigpipe v f s p m :
  procst_sigpipe_pending (m_proc (update_os v f s p m)) = procst_sigpipe_pending (m_proc m) /\
  procst_channel_reader (m_proc (update_os v f s p m)) = procst_channel_reader (m_proc m) /\
  procst_sigpipe_action (m_proc (update_os v f s p m)) = procst_sigpipe_action (m_proc m) /\
  procst_sigpipe_terminal (m_proc (update_os v f s p m)) = procst_sigpipe_terminal (m_proc m).
Proof. repeat split; reflexivity. Qed.
Print Assumptions update_os_sigpipe.


Definition state_access_checked :=
  (update_os_self, update_os_overwrite, update_os_frame, update_vm, update_fds, update_fs).
Print Assumptions state_access_checked.
