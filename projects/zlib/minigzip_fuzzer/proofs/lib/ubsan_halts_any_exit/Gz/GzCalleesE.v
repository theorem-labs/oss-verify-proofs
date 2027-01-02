(** * Gz.GzCalleesE — write(2) with lps's answers on a write or append fd (HNE-3     DRAFT;        , 2026-11-02;
      gzio row 1 at alloc_forced_cfg)

    [write_spec_e]: [GzCallees.write_ok_spec]'s text with lps's answers in the post. Near lps's size cap an append
    write is cut (a count [0 <= k <= n], the first [k] bytes written) or refused (-1, errno set, nothing written),
    so the post is a count in range or an errno. [wr_ok] is the instance's "a write or append fd names a held file"
    (        18:56Z item 3). [write_spec_e_ok]: the old full-count form gives it (an FdFileW fd's bridge).
    DRAFT for                (R0); not yet consumed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzCallees.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section CalleesE.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable wr_ok : St -> Z -> Prop.
(**      (g-residue, 2026-11-03): lps refuses an [n]-byte write on [fd] in this state: an append fd whose file is at
    lps's size cap (EFBIG), or whose offset plus [n] overflows (EINVAL). Either refusal leaves the kernel model as it
    was (Lib.Nodes.write_res: [mo' = mo]), so the same write is refused again. *)
Variable wr_refused : St -> Z -> Z -> Prop.
(** errno's cell holds [e] ([GzR.GzReadCallsG.read_spec]'s [errno_at]: gz_comp's error arm reads it for strerror). *)
Variable errno_at : St -> mem -> Z -> Prop.

Local Notation call := (call_contract segs env frame).

Definition write_spec_e : Prop :=
  forall (O : list (ptr * Z)) (fd B : Z) (bs : list Z),
  in_int fd -> zlen bs <= GZ_MAXPUT ->
  call (cpc_of CWrite) (cstack_of CWrite) O (c_write gops fd bs) [] (fp_of addr O) (fun _ => O)
    (fun _ s m sp a0 a1 a2 _ _ _ _ _ =>
       wr_ok s fd /\ bytes_at segs m B (gz_bytes bs) /\ a0 = gzw fd /\ a1 = wz B /\ a2 = wz (zlen bs)
       /\ ((exists p k, In (p, k) O /\ addr p <= B /\ B + zlen bs <= addr p + k) \/ bv_unsigned sp <= B))
    (fun r s' m' a0' => match r with
                        | inl k => (0 < zlen bs -> 0 < k) /\ 0 <= k <= zlen bs /\ a0' = wz k
                        | inr e => 0 < e < 4096 /\ a0' = gzw (-1) /\ errno_at s' m' e /\ wr_refused s' fd (zlen bs)
                                   (* zlib 1.4 (A) (g-residue 17:23Z; TL 17:26Z YES on condition): no -EAGAIN, so a
                                      failed write never sets 1.4's [again] (GzWrite l.132 / l.154: blocked e).
                                      lps has no blocking and no O_NONBLOCK (Sys/Fs/ReadWrite.v l.689-693); the
                                      instance discharges this conjunct by mmap-port's node lemma, never a premise of
                                      a top.  APPENDED, so destructs that end in [_] absorb it. *)
                                   /\ e <> EAGAIN
                        end).

(**     , write(2) refused, from any buffer whose range is inside user space (an owned block, or gz_write's stale
    caller's buffer, a dead VLA just below the caller's sp, read here by gzclose_w's retry in direct mode): -1 with
    errno, the refusal kept. F3 (a') (g-residue 13:07Z; TL 13:12Z / 13:52Z,        's lps check 13:51Z): no placement,
    no bytes, no mapping. In lps's [write_spec] (Sys/Fs/ReadWrite.v) no refusal reads the buffer's contents: EBADF
    first; on an append fd the count gate, [access_okb], EINVAL on the position and EFBIG, all before the copy; so
    the premise is [access_okb]'s, the range below lps's TASK_SIZE (= [Lib.Mem.UTOP], 2^47), and musl's frame may
    overlap the buffer (was: mapped writable, [wr_at]; before F3: an owned block, above [sp], or below the callee's
    whole stack, with its bytes). *)
Definition write_spec_r : Prop :=
  forall (O : list (ptr * Z)) (fd B : Z) (bs : list Z),
  in_int fd -> 1 <= zlen bs <= GZ_MAXPUT ->
  call (cpc_of CWrite) (cstack_of CWrite) O (c_write gops fd bs) [] (fp_of addr O) (fun _ => O)
    (fun _ s m sp a0 a1 a2 _ _ _ _ _ =>
       wr_ok s fd /\ wr_refused s fd (zlen bs) /\ 0 <= B /\ B + zlen bs <= UTOP /\ a0 = gzw fd /\ a1 = wz B
       /\ a2 = wz (zlen bs))
    (fun r s' m' a0' => exists e, r = inr e /\ 0 < e < 4096 /\ a0' = gzw (-1) /\ errno_at s' m' e
                                  /\ wr_refused s' fd (zlen bs)).

Lemma write_spec_e_ok :
  write_ok_spec segs gops cpc_of cstack_of addr env frame wr_ok -> write_spec_e.
Proof.
  intros H O fd B bs Hfd Hn. eapply call_contract_mono; [| exact (H O fd B bs Hfd Hn)].
  intros r s' m' a0' [-> Ea]. split; [intros P; exact P|]. split; [unfold zlen; lia| exact Ea].
Qed.

End CalleesE.
