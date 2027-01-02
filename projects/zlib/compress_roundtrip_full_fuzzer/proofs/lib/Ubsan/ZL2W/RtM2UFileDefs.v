(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         gen_twin_x1 (=         gen_twin_r5): made again from the plain text ZL2W/RtM2UFileDefs.v (md5                                 ) for the UBSan build; hex and decimal addresses by the cross map with the auipc pairing first. *)
(* rb14-reloc r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2W.RtM2UFileDefs — definitions only: the contracts of open / read / close, which the model's streaming-file
      pass ([RtMProg.mstream_file]) calls besides RtM2Defs' and RtM2MemDefs' callees (g-residue,           , M2-file;
      DRAFT r0 for           's m2_file_stmt;                   YES: its own callee type and entries, RtM2UDefs r3
      stays locked).

    In RtM2Defs' style ([GzContracts.call_contract] over the abstract [env] / [frame], the model's effect record [e]
    at the Spec monad), one statement per callee, each proved once about musl's wrapper over its syscall node
    (NOpen, NRead, NClose under Lib/NodesRt's nstep_rt; unit-d's W5 scope: from minigzip's or gzio's trees), with
    RtMProg's [e_open] / [e_read] / [e_close] as the act.  memchr and memcpy are             's ZL2L/RtLibcC
    r2 (        ) texts, copied word for word at the end (proved there).  What each promises is what [mstream_file] needs: open's descriptor
    or a negative result; read's bytes into the owned buffer (at most [want]) or -1; close's return.

    r2 (            ,           ,           s2;            / g-residue co-sign by md5): the descriptors are the
    Linux model's own domain.  Lib/Nodes' [at_node] of NRead / NClose asks [3 <= fd < 2^32] and NRead
    [0 < count <=           ], so read / close take [3 <= fd] (and read [want <=           ]); open's post gives
    what musl's open returns, the descriptor in [3, 4096] or -1 (RtMSpec r1's s_open,         ).  The harness's fds
    come from open and its want is RT_PIECE_MAX, so every caller discharges them. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtM2UDefs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageU.rtu_psegs.

(** open / read / close, and their entries in the plain image (U_rt_entry_file's lff_open / lff_read /
    lff_close) *)
Inductive rt_fcallee : Type := RFOpen | RFRead | RFClose | RFFstat | RFGetcwd | RFErrno.

Definition rt_fcallee_pc (c : rt_fcallee) : Z :=
  match c with
  | RFOpen => (symaddr Symbols.Ubsan.s_open)
  | RFRead => (symaddr Symbols.Ubsan.s_read)
  | RFClose => (symaddr Symbols.Ubsan.s_close)
  | RFFstat => (symaddr Symbols.Ubsan.s___fstat)
  | RFGetcwd => (symaddr Symbols.Ubsan.s_getcwd)
  | RFErrno => (symaddr Symbols.Ubsan.s____errno_location)
  end.

(** O_RDONLY *)
Definition RT_O_RDONLY : Z := 0.
(** the harness's open flags: O_RDONLY | O_NOFOLLOW | O_NONBLOCK *)
Definition RT_O_FLAGS : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x324)%Z).

Section FCallees.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
(** the caller's memory a callee may write for it (getcwd's buffer) *)
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
(** each callee's stack budget below the caller's sp (from its walk) *)
Variable fstk : rt_fcallee -> Z.

Local Notation call := (call_contract psegs env frame).

(** open(path, O_RDONLY | O_NOFOLLOW | O_NONBLOCK) of the NUL-terminated name at the start of the owned block
    [(p, k)] (the harness's path copy): the descriptor, or a negative result (an int, sign-extended in a0).  It
    writes nothing the caller sees. *)
Definition rt_open_spec : Prop :=
  forall (O : list (ptr * Z)) (p : ptr) (k : Z) (name : list Z),
  In (p, k) O -> rlen name + 1 <= k ->
  call (rt_fcallee_pc RFOpen) (fstk RFOpen) O (e_open e name) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ a0 a1 _ _ _ _ _ _ =>
       a0 = wz (addr p) /\ a1 = wz RT_O_FLAGS /\ cstr psegs m (addr p) name /\ 0 < addr p
       /\ addr p + k < 2 ^ 63)
    (fun fd _ _ a0' => a0' = wz fd /\ (3 <= fd <= 4096 \/ fd = -1)).

(** fstat(fd, &st) and the harness's test of it (RtMProg's [e_fstat]): [ST] is the caller's struct stat (128
    bytes in its frame above sp, the client's); fstat writes it and answers 0 or -1 (an int, sign-extended); the act
    answers true exactly when the answer is 0 and st_mode (ST + 16) names a regular file (S_IFMT bits S_IFREG). *)
Definition rt_fstat_spec : Prop :=
  forall (O : list (ptr * Z)) (fd ST : Z),
  call (rt_fcallee_pc RFFstat) (fstk RFFstat) O (e_fstat e fd) [(ST, ST + 128)] (fp_of addr O) (fun _ => O)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz fd /\ a1 = wz ST /\ 3 <= fd < 2 ^ 31 /\ bv_unsigned sp <= ST /\ ST mod 8 = 0
       /\ (exists jk, rw_cells psegs m ST [CB 128 jk]) /\ client c s sp ST 128)
    (fun r _ m' a0' => exists (j1 j2 : list byte) (MODE : Z),
       rw_cells psegs m' ST [CB 16 j1; C4 (wz MODE); CB 108 j2] /\ 0 <= MODE < 2 ^ 32
       /\ (a0' = wz 0 \/ a0' = wz (-1))
       /\ (r = true <-> (a0' = wz 0 /\ (Z.land MODE 61440 =? 32768) = true))).

(** getcwd(buf, 2) and the harness's errno test (RtMProg's [e_getcwd]): [B] the caller's two-byte buffer, [EA] the
    thread's errno cell (the address __errno_location answers); getcwd answers NULL or [B]; after a NULL answer the
    errno cell holds a positive int (an errno value); the act answers true exactly when it answers NULL with errno
    ERANGE. *)
Definition rt_getcwd_spec (EA : Z) : Prop :=
  forall (O : list (ptr * Z)) (B : Z),
  call (rt_fcallee_pc RFGetcwd) (fstk RFGetcwd) O (e_getcwd e) [(B, B + 2)] (fp_of addr O) (fun _ => O)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz B /\ a1 = wz 2 /\ bv_unsigned sp <= B /\ (exists jk, rw_cells psegs m B [CB 2 jk])
       /\ client c s sp B 2)
    (fun r _ m' a0' => exists x : word,
       rw_cells psegs m' EA [C4 x] /\ (exists jk, rw_cells psegs m' B [CB 2 jk])
       /\ (a0' = wz 0 -> bv_unsigned x < 2 ^ 31)
       /\ (r = true <-> (a0' = wz 0 /\ x = wz 34))).

(** __errno_location(): the thread's errno cell [EA]; no effect: the cell keeps its value [x] *)
Definition rt_errno_spec (EA : Z) : Prop :=
  forall (O : list (ptr * Z)) (x : word),
  call (rt_fcallee_pc RFErrno) (fstk RFErrno) O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ _ _ _ _ _ _ _ _ => rw_cells psegs m EA [C4 x])
    (fun _ _ m' a0' => a0' = wz EA /\ rw_cells psegs m' EA [C4 x]).

(** read(fd, buf, want) into the owned block [(b, k)] at its start, 0 < want <= k: the bytes read, at most [want],
    at the block's start (a0 = their count), or -1 (None).  Every other owned block is kept. *)
Definition rt_read_spec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (b : ptr) (k fd want : Z),
  0 < want <= k ->
  call (rt_fcallee_pc RFRead) (fstk RFRead) (O1 ++ (b, k) :: O2) (e_read e fd b want) [] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ (b, k) :: O2)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz fd /\ a1 = wz (addr b) /\ a2 = wz want /\ (3 <= fd < 2 ^ 31 /\ want <= 0x7ffff000)
       /\ 0 < addr b /\ addr b + k < 2 ^ 63 /\ wr_at psegs m (addr b) k)
    (fun r _ m' a0' =>
       wr_at psegs m' (addr b) k
       /\ match r with
          | None => a0' = wz (-1)
          | Some bs => a0' = wz (rlen bs) /\ rlen bs <= want /\ bytes_at psegs m' (addr b) (zbytes bs)
                       /\ Forall (fun x => 0 <= x < 256) bs
          end).

(** close(fd): its result is ignored ((void)close). *)
Definition rt_close_spec : Prop :=
  forall (O : list (ptr * Z)) (fd : Z),
  call (rt_fcallee_pc RFClose) (fstk RFClose) O (e_close e fd) [] (fp_of addr O) (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz fd /\ 3 <= fd < 2 ^ 31)
    (fun _ _ _ _ => True).

End FCallees.

(** ** memchr and memcpy:             's ZL2L/RtLibcC r2 (                                ) texts, WORD FOR WORD
    (                   by md5), each in a section with RtLibcC's variables in RtLibcC's order, so that RtLibcC's
    [rt_memchr_ok] / [rt_memcpy_ok] prove these by unfolding.  Copied so that M2-file builds over           's
    overlay alone.  r2 (                   , g-residue's request B): memcpy keeps the destination block past the
    copy. *)
Definition RT_MEMCHR : Z := (symaddr Symbols.Ubsan.s_memchr).

Section Memchr.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable stk : Z.

Definition rt_memchr_cspec : Prop :=
  forall (O : list (ptr * Z)) (A c : Z) (xs : list Z),
  call_contract psegs env frame RT_MEMCHR stk O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz c /\ a2 = wz (Z.of_nat (length xs)) /\ bytes_at psegs m A (zbytes xs)
       /\ Forall (fun x => 0 <= x < 256) xs /\ 0 <= c < 256 /\ 0 < A)
    (fun _ _ _ a0' => a0' = wz (memchr_res A c (Z.of_nat (length xs)) (zbytes xs))
                      /\ (bv_unsigned a0' = 0 <-> ~ In c xs)).

End Memchr.

Definition RT_MEMCPY : Z := (symaddr Symbols.Ubsan.s_memcpy).

Section Memcpy.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable stk : Z.

Definition rt_memcpy_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (k off S : Z) (bs : list Z),
  call_contract psegs env frame RT_MEMCPY stk (O1 ++ (p, k) :: O2) (mret tt) []
    ((addr p + off + Z.of_nat (length bs), addr p + k) :: fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ (p, k) :: O2)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz (addr p + off) /\ a1 = wz S /\ a2 = wz (Z.of_nat (length bs))
       /\ 0 <= off /\ off + Z.of_nat (length bs) <= k
       /\ (exists junk : list byte, rw_cells psegs m (addr p + off) [CB (length bs) junk])
       /\ bytes_at psegs m S (zbytes bs)
       /\ (S + Z.of_nat (length bs) <= addr p + off \/ addr p + off + Z.of_nat (length bs) <= S)
       /\ Forall (fun iv => snd iv <= addr p + off \/ addr p + off + Z.of_nat (length bs) <= fst iv)
            (fp_of addr (O1 ++ O2)))
    (fun _ _ m' a0' => a0' = wz (addr p + off) /\ bytes_at psegs m' (addr p + off) (zbytes bs)).

End Memcpy.

(** ** M2-file's comparison invariant (g-residue r2,             moved here from RtM2File, so that RtM2IcF and
    RtM2DStepF can name it without the whole M2-file proof): the run's comparison source is the second descriptor
    [fd2] and the buffer [eb], which stays writable. *)
Section FCmp.
Context {St ptr : Type}.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.

Definition fcmp (fd2 : Z) (eb : ptr) (r : mrun z) (s : St) (m : mem) (R : Z) : Prop :=
  (exists buf, m_es z r = MFile fd2 eb buf)
  /\ 0 < addr eb /\ addr eb + RT_PIECE_MAX < 2 ^ 63 /\ wr_at psegs m (addr eb) RT_PIECE_MAX.

Lemma wr_at_keeps : forall K m m' a n lo hi, keeps psegs K m m' -> In (lo, hi) K -> lo <= a -> a + n <= hi ->
  wr_at psegs m a n -> wr_at psegs m' a n.
Proof.
  intros K m m' a n lo hi HK Hin H1 H2 (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. destruct (HK (wa (a + i))) as [_ HW].
  - rewrite wa_unsigned by lia. eapply inside_K; [exact Hin| exact H1| exact H2| lia].
  - apply HW. apply W2. exact Hi.
Qed.

(**           's FCMP keep law (RtM2DStepFileDefs r6): fcmp survives any step that keeps ebuf and the source *)
Lemma fcmp_keep : forall fd2 eb r r' s s' m m' R,
  fcmp fd2 eb r s m R -> m_es z r' = m_es z r -> keeps psegs (fp_of addr [(eb, RT_PIECE_MAX)]) m m' ->
  fcmp fd2 eb r' s' m' R.
Proof.
  intros fd2 eb r r' s s' m m' R ((buf & EB) & A0 & A1 & W) E K.
  split; [exists buf; rewrite E; exact EB|]. split; [exact A0|]. split; [exact A1|].
  eapply (wr_at_keeps _ m m' (addr eb) RT_PIECE_MAX (addr eb) (addr eb + RT_PIECE_MAX)); [exact K| left; reflexivity| lia| lia| exact W].
Qed.

(**           's FCMP home law (RtM2DStepFileDefs r6, [fcmp_home]) at [Oc := [(eb, RT_PIECE_MAX)]]: the buffer es_rel
    reads is ebuf (r3,           ) *)
Lemma fcmp_in_home : forall fd2 eb r s m R fd' eb' buf,
  fcmp fd2 eb r s m R -> m_es z r = MFile fd' eb' buf -> In (eb', RT_PIECE_MAX) [(eb, RT_PIECE_MAX)].
Proof.
  intros fd2 eb r s m R fd' eb' buf ((buf0 & E0) & _) E. rewrite E0 in E. injection E as H1 H2 H3.
  rewrite <- H2. left. reflexivity.
Qed.

End FCmp.
