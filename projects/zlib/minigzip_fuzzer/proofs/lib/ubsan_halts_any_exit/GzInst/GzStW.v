(** * GzInst.GzStW — GzSt's effect records with reads of a NONEMPTY file (       , W8 (b), gzio row 1 under R1 at
      alloc_forced_cfg; DRAFT in        's R1 twin): since 08:0xZ every file effect answers as lps does on a file
      of ANY content and size.

    Row 1's chain reads and writes a pre-existing GZP of any size (TL 01:43Z, pc-inflate's (vi): Option 2, a K1
    twin; GzSt and the graded halts / eq stages stay as they are).  GzSt leaves to [munr] several states the harness
    reaches only on such a GZP: a read of a nonempty file, an append open of a file of 2^62 bytes or more, a write
    without room below 2^62, a seek that leaves a write fd improper (W8 (b)'s findings 07:56Z / 07:58Z).  So the
    file effects below answer as lps does (the vendored lps of R1, [Lib.Nodes.nstep]), exactly as GzADrv/GzuRefK's
    reference computes, and are [munr] only where GzuRefK's are: a fd outside 3..2^32, a 0-byte I/O, a second fd
    on a name, an unlink of a name a fd names, an rmdir of an implied directory showing no entry.
    - [g_sys_readW]: [read_resW] is GzuRefK's [r_read] on the ghost: EBADF / EISDIR on a fd that does not read a
      file, -EINVAL when the position plus [n] passes 2^63 - 1, else the file's bytes at the offset ([file_read],
      fewer at the end) and the offset moved by them.  Read, write and lseek take lps's answer from the ghost and
      accept only the response that carries it ([dec_rdW] / [dec_isW];         16:3xZ, for      the 08:0xZ
      decoder accepted every response, which no machine contract can meet).
    - [g_sys_writeW]: [write_resW] is GzuRefK's [r_write] on a write or append fd: on an append fd -EINVAL where the
      position overflows, else the count cut to end there (gz-st, move297: model c0dd863a has no -EFBIG size
      cap, and its scalar file read no -EINVAL position test).  On a fd that writes no file it is
      [munr], as GzSt's write is (TL 18:40Z, option (a); GzuRefK answers -EBADF there, which the gz layer never asks).
      On a write-only fd whose position plus the count passes 2^63 - 1 it is [munr] too (         e1, team-lead
      decision 3 option (c)): the Mg callers show minigzip never reaches that case.
    - [g_sys_lseekW]: GzSt's [g_sys_lseek] without its room test (GzuRefK's [r_sys_lseek]).
    - [g_sys_openW]: [open_guardW] keeps only GzSt's first disjunct (a fd names the path).
    - [g_unlinkatW] ([hzopsW]): [unlink_guardW] is GzuRefK's [r_unlinkat]'s [munr] cases.
    Every other effect is GzSt's own.  Facts for HNE-3's     ([read_spec] at this instance): [read_resW_some] /
    [read_resW_post] / [read_resW_rd_file] / [read_resW_empty]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes Decode RelSpecF Ceiling SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** The model computes lps's answer from the ghost and accepts only the response that carries it: any other
    response is [unr], as GzSt's [dec_exact] / [dec_eof] make it, so a machine contract ([Spec.Monad.implM_sys]
    quantifies over every response the decoder accepts) need only meet lps's answer.  On a step of lps the node gives
    exactly that answer ([dec_isW_eff0], [dec_rdW_lps]), so the model's paths never reach these [unr] leaves.
    - [dec_isW v]: a plain answer, the return word [wz v] and nothing written (write, lseek);
    - [dec_rdW B n r bs]: read's, [dec_read]'s answer equal to [rd_ansW r bs] (the errno [- r], or exactly [bs]). *)
Definition dec_isW {A} (v : Z) (a : A) (rsp : resp) : option A :=
  match rsp with
  | mkEffectU r [] [] [] [] [] => if bv_eqb r (Z_to_bv 64 v) then Some a else None
  | _ => None
  end.

Lemma dec_isW_eff0 : forall {A} v (a : A), dec_isW v a (eff0 (Z_to_bv 64 v)) = Some a.
Proof. intros A v a. unfold dec_isW, eff0. cbn. rewrite (proj2 (bv_eqb_eq _ _) eq_refl). reflexivity. Qed.

Lemma dec_isW_eff0u : forall {A} (w : word) (a : A), dec_isW (bv_unsigned w) a (eff0 w) = Some a.
Proof. intros A w a. pose proof (dec_isW_eff0 (bv_unsigned w) a) as H. rewrite Z_to_bv_bv_unsigned in H. exact H. Qed.

Lemma dec_isW_Some : forall {A} v (a a' : A) rsp, dec_isW v a rsp = Some a' -> a' = a /\ rsp = eff0 (Z_to_bv 64 v).
Proof.
  intros A v a a' [r ws zs us cs ci] H. unfold dec_isW in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate].
  destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (bv_eqb r (Z_to_bv 64 v)) eqn:E; [|discriminate]. apply bv_eqb_eq in E. subst r.
  injection H as <-. split; reflexivity.
Qed.

(** An errno [e]'s return word is [wz (- e)]. *)
Lemma errno_ret_wz : forall e, 1 <= e <= 4095 -> errno_ret e = Z_to_bv 64 (- e).
Proof.
  intros e He. apply bv_eq. rewrite unsigned_errno_ret by lia. rewrite unsigned_lit_wrap.
  replace (- e) with ((2 ^ 64 - e) + (-1) * 2 ^ 64) by lia. rewrite Z.mod_add by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma dec_isW_err : forall {A} e (a : A), 1 <= e <= 4095 -> dec_isW (- e) a (efferr e) = Some a.
Proof. intros A e a He. unfold efferr. rewrite errno_ret_wz by exact He. apply dec_isW_eff0. Qed.

(** GzSt's filter accepts no more than [dec_isW] does. *)
Lemma dec_exact_isW : forall x rsp v, dec_exact x rsp = Some v -> dec_isW x x rsp = Some x.
Proof.
  intros x [r ws zs us cs ci] v H. unfold dec_exact, dec_ret in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate].
  destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (ret_z r =? x) eqn:E; [|discriminate]. apply Z.eqb_eq in E. subst x.
  unfold dec_isW. replace (bv_eqb r (Z_to_bv 64 (ret_z r))) with true; [reflexivity|].
  symmetry. apply bv_eqb_eq. unfold ret_z. destruct (errno_of r) as [e|] eqn:Ee.
  - apply errno_of_Some in Ee as [-> He]. apply errno_ret_wz. exact He.
  - symmetry. apply Z_to_bv_bv_unsigned.
Qed.

(** read's answer as [dec_read] gives it. *)
Definition rd_ansW (r : Z) (bs : list byte) : read_ans := if r <? 0 then RdErr (- r) else RdData bs.

Definition read_ans_eqb (a b : read_ans) : bool :=
  match a, b with
  | RdErr e, RdErr e' => e =? e'
  | RdData bs, RdData bs' => path_eqb bs bs'
  | _, _ => false
  end.

Lemma read_ans_eqb_eq : forall a b, read_ans_eqb a b = true -> a = b.
Proof.
  intros [e|bs] [e'|bs'] H; cbn [read_ans_eqb] in H; try discriminate H.
  - apply Z.eqb_eq in H. subst e'. reflexivity.
  - apply path_eqb_eq in H. subst bs'. reflexivity.
Qed.

Lemma read_ans_eqb_refl : forall a, read_ans_eqb a a = true.
Proof. intros [e|bs]; cbn [read_ans_eqb]; [apply Z.eqb_refl| apply path_eqb_refl]. Qed.

Definition dec_rdW (B n r : Z) (bs : list byte) (rsp : resp) : option unit :=
  match dec_read B n rsp with
  | Some a => if read_ans_eqb a (rd_ansW r bs) then Some tt else None
  | None => None
  end.

Lemma dec_rdW_Some : forall B n r bs rsp u, dec_rdW B n r bs rsp = Some u -> dec_read B n rsp = Some (rd_ansW r bs).
Proof.
  intros B n r bs rsp u H. unfold dec_rdW in H. destruct (dec_read B n rsp) as [a|]; [|discriminate H].
  destruct (read_ans_eqb a (rd_ansW r bs)) eqn:E; [|discriminate H]. apply read_ans_eqb_eq in E. subst a. reflexivity.
Qed.

Lemma dec_rdW_err : forall B n e, 1 <= e <= 4095 -> dec_rdW B n (- e) [] (efferr e) = Some tt.
Proof.
  intros B n e He. unfold dec_rdW, dec_read, efferr, eff0. rewrite errno_of_errno_ret by lia.
  unfold rd_ansW. replace (- e <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
  cbn [read_ans_eqb]. rewrite Z.opp_involutive, Z.eqb_refl. reflexivity.
Qed.

Lemma dec_rdW_data : forall B n (bs : list byte), Z.of_nat (length bs) <= n -> n < 2 ^ 63 ->
  dec_rdW B n (zlen bs) bs (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 B) bs) []) = Some tt.
Proof.
  intros B n bs Hl Hn. unfold dec_rdW, rd_ansW.
  replace (zlen bs <? 0) with false by (symmetry; apply Z.ltb_ge; unfold zlen; lia).
  destruct bs as [|b bs'].
  - unfold dec_read, len_word. cbn [delivered_writes length Z.of_nat]. rewrite errno_of_lit by lia.
    rewrite unsigned_lit by lia. cbn. reflexivity.
  - unfold dec_read, len_word. cbn [delivered_writes].
    rewrite (proj2 (bv_eqb_eq _ _) eq_refl). rewrite unsigned_lit by (cbn [length] in *; lia).
    replace (1 <=? Z.of_nat (length (b :: bs'))) with true by (symmetry; apply Z.leb_le; cbn [length]; lia).
    replace (Z.of_nat (length (b :: bs')) <=? n) with true by (symmetry; apply Z.leb_le; lia).
    rewrite Z.eqb_refl. cbn [andb]. rewrite read_ans_eqb_refl. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* read                                                                      *)
(* ------------------------------------------------------------------------- *)

(** lps's answer to read(fd, buf, n): the code, the bytes, the ghost after.  #2049 (         p6g3): the read arm
    tests the position ([rw_pos_einvalb], Lib/Nodes [NRead]) and reads the inode's bytes; a device fd is [None]
    ([munr]) here. *)
Definition read_resW (s : GSt) (fd n : Z) : option (Z * list byte * GSt) :=
  let k := Z_to_bv 64 fd in
  match fd_lookup (gs_fds s) k with
  | None | Some (FdFileW _ _) | Some (FdFileA _ _) => Some (- EBADF, [], s)
  | Some (FdDir _) => Some (- EISDIR, [], s)
  | Some (FdFile p off) =>
      if rw_pos_einvalb off n then Some (- EINVAL, [], s)
      else
        let bs := file_read (fs_ino_data (gs_fs s) p) off (Z_to_bv 64 n) in
        Some (zlen bs, bs, set_ghost (fd_insert (gs_fds s) k (FdFile p (off + len_word bs)%bv)) (gs_fs s) s)
  | Some _ => None
  end.

(** The gz layer hands no buffer address: it is a pick, answered by a1. *)
Definition g_sys_readW (fd n : Z) : M GSt (Z * list Z) :=
  mbind mget (fun s =>
    if fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000)
    then match read_resW s fd n with
         | Some (r, bs, s') =>
             mbind pick_z (fun B =>
             mbind (msys (NRead fd B n) (dec_rdW B n r bs)) (fun _ =>
             mbind (mput s') (fun _ => mret (r, map bv_unsigned bs))))
         | None => munr
         end
    else munr).

(** A read fd on a held file has an answer. *)
Lemma read_resW_some : forall s fd n, rd_fileb s fd = true -> exists r bs s', read_resW s fd n = Some (r, bs, s').
Proof.
  intros s fd n H. unfold rd_fileb, gfd in H. unfold read_resW. cbv zeta.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|]; [|discriminate H].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r w|ur uw|si ss st|ctx|fam]; try discriminate H.
  destruct (rw_pos_einvalb off n); eexists _, _, _; reflexivity.
Qed.

(** What a read of a held file gives: -EINVAL with nothing read, or at most [n] bytes, their count; the file system
    kept, the fd table changed only at [fd], whose entry stays a read entry on the same file. *)
Lemma read_resW_post : forall s fd n r bs s', 0 <= n < 2 ^ 64 -> rd_fileb s fd = true ->
  read_resW s fd n = Some (r, bs, s') ->
  gs_fs s' = gs_fs s /\ gs_p s' = gs_p s
  /\ ((r = - EINVAL /\ bs = [] /\ s' = s)
      \/ (r = zlen bs /\ zlen bs <= n
          /\ exists p off off', gfd s fd = Some (FdFile p off)
                                /\ gs_fds s' = fd_insert (gs_fds s) (Z_to_bv 64 fd) (FdFile p off'))).
Proof.
  intros s fd n r bs s' Hn Hf H. unfold rd_fileb, gfd in Hf. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|] eqn:L; [|discriminate Hf].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate Hf.
  destruct (rw_pos_einvalb off n).
  - injection H as <- <- <-. split; [reflexivity|]. split; [reflexivity|]. left. auto.
  - injection H as <- <- <-.
    split; [reflexivity|]. split; [reflexivity|]. right. split; [reflexivity|]. split.
    + unfold zlen. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia.
    + exists p, off, (off + len_word (file_read (fs_ino_data (gs_fs s) p) off (Z_to_bv 64 n)))%bv.
      split; [exact L | reflexivity].
Qed.

(** The fd still reads a held file after its read. *)
Lemma read_resW_rd_file : forall s fd n r bs s', rd_file s fd -> read_resW s fd n = Some (r, bs, s') -> rd_file s' fd.
Proof. intros s fd n r bs s' R H i off G. reflexivity. Qed.

(** lps's response to the read node passes [dec_rdW] with [read_resW]'s answer, the model's fd table and file
    system being the ghost's. *)
Lemma dec_rdW_lps : forall s fd B n r bs s' mo rsp mo' evs, 0 < n <= 0x7ffff000 ->
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s ->
  read_resW s fd n = Some (r, bs, s') -> nstep (NRead fd B n) mo rsp mo' evs -> dec_rdW B n r bs rsp = Some tt.
Proof.
  intros s fd B n r bs s' mo rsp mo' evs Hn EF EFS ER Hst.
  cbn [nstep] in Hst. destruct Hst as [_ Hst]. rewrite EF, EFS in Hst.
  unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|];
    [| injection ER as <- <- _; destruct Hst as [-> _]; apply dec_rdW_err; unfold EBADF; lia].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate ER;
    try (injection ER as <- <- _; destruct Hst as [-> _]; apply dec_rdW_err; unfold EBADF, EISDIR; lia).
  destruct (rw_pos_einvalb off n).
  - injection ER as <- <- _. destruct Hst as [-> _]. apply dec_rdW_err. unfold EINVAL. lia.
  - injection ER as <- <- _.
    destruct Hst as [-> _]. apply dec_rdW_data; [| lia].
    rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia.
Qed.

(** On an empty file, at an offset below 2^63 - n: nothing read, GzSt's answer. *)
Lemma read_resW_empty : forall s fd n p off, gfd s fd = Some (FdFile p off) -> fs_ino_data (gs_fs s) p = [] ->
  rw_pos_einvalb off n = false ->
  exists s', read_resW s fd n = Some (0, [], s') /\ gs_fs s' = gs_fs s
             /\ gs_fds s' = fd_insert (gs_fds s) (Z_to_bv 64 fd) (FdFile p (off + len_word (@nil byte))%bv).
Proof.
  intros s fd n p off L F E. unfold read_resW. unfold gfd in L. cbv zeta. rewrite L. cbv iota.
  rewrite E, F. cbv iota zeta.
  rewrite file_read_unguarded, skipn_nil, firstn_nil. eexists. split; [reflexivity|]. split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* write                                                                     *)
(* ------------------------------------------------------------------------- *)

(** lps's answer to write(fd, bs) on a write or append fd (GzuRefK's [r_write] on the ghost): the code and the ghost
    after.  A fd that writes no file is [None], so the write is [munr] there, as GzSt's is (TL 18:40Z, option (a)):
    the gz layer writes only a write handle's fd, and the harness cases' [L_wr_env] then holds at every fd.
    #2049 (         p6g3): both arms test the position ([rw_pos_einvalb], Lib/Nodes [write_res]); an append writes
    the inode's end.           e1 (team-lead decision 3, option (c), 08:31Z): on a write-only fd the position
    refusal (offset plus count past 2^63 - 1) is [None], so the write is [munr] there: each Mg caller shows that
    case is not reached (a minigzip write fd starts at 0, each write is below 2^31, the gz output stays below
    2^62); it is a proof obligation of the callers, never an assumption.  lps's -EINVAL there needs no node arm
    of [wref_ghostW] / [Lib.Nodes.wref_errno]. *)
Definition write_resW (s : GSt) (fd : Z) (bs : list byte) : option (Z * GSt) :=
  match gfd s fd with
  | None | Some (FdFile _ _) | Some (FdDir _) => None
  | Some (FdFileW p off) =>
      if rw_pos_einvalb off (Z.of_nat (length bs)) then None
      else Some (bv_unsigned (len_word bs), write_ghost fd bs s)
  | Some (FdFileA p off) =>
      if rw_pos_einvalb off (Z.of_nat (length bs)) then Some (- EINVAL, s)
      else Some (bv_unsigned (len_word (append_cut (fs_ino_data (gs_fs s) p) bs)),
                 write_ghost fd (append_cut (fs_ino_data (gs_fs s) p) bs) s)
  | Some _ => None
  end.

(**         (NWriteR, TL 15:20Z option (i)): lps's refusal of an [n]-byte write on [fd] from the fd entry and the
    count alone, at the ghost: on an append fd, the position test (EINVAL), [write_resW]'s refused arm.  lps answers
    it before it reads a byte, so the model answers it through [NWriteR], which reads none. *)
Definition wref_ghostW (s : GSt) (fd n : Z) : option Z :=
  match gfd s fd with
  | Some (FdFileA p off) => if rw_pos_einvalb off n then Some EINVAL else None
  | _ => None
  end.

Definition g_sys_writeW (fd : Z) (bs : list Z) : M GSt Z :=
  mbind mget (fun s =>
    if fd_rangeb fd && (1 <=? zlen bs)
    then match wref_ghostW s fd (zlen bs) with
         | Some e => msys (NWriteR fd (zlen bs)) (dec_isW (- e) (- e))
         | None =>
             match write_resW s fd (bytes_of bs) with
             | Some (r, s') =>
                 mbind (msys (NWriteF fd (bytes_of bs)) (dec_isW r r)) (fun v => mbind (mput s') (fun _ => mret v))
             | None => munr
             end
         end
    else munr).

(** The ghost's refusal is lps's ([Lib.Nodes.wref_errno]) at a model with the ghost's fd table and file system. *)
Lemma wref_ghostW_errno : forall s fd n e mo, m_fds mo = gs_fds s -> m_fs mo = gs_fs s ->
  wref_ghostW s fd n = Some e -> wref_errno fd n mo = Some e.
Proof.
  intros s fd n e mo EF EFS H. unfold wref_ghostW, gfd in H. unfold wref_errno. rewrite EF.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]|];
    try discriminate H. exact H.
Qed.

Lemma wref_ghostW_range : forall s fd n e, wref_ghostW s fd n = Some e -> 1 <= e <= 4095.
Proof.
  intros s fd n e H. unfold wref_ghostW in H.
  destruct (gfd s fd) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]|]; try discriminate H.
  destruct (rw_pos_einvalb off n); [injection H as <-; unfold EINVAL; lia| discriminate H].
Qed.

(** lps's response to the refused-write node passes [dec_isW] with the ghost's errno. *)
Lemma dec_isW_writeR : forall s fd n e mo rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s ->
  wref_ghostW s fd n = Some e -> nstep (NWriteR fd n) mo rsp mo' evs -> dec_isW (- e) (- e) rsp = Some (- e).
Proof.
  intros s fd n e mo rsp mo' evs EF EFS EW Hst.
  cbn [nstep] in Hst. destruct Hst as (_ & _ & e' & He' & ->).
  rewrite (wref_ghostW_errno s fd n e mo EF EFS EW) in He'. injection He' as <-.
  apply dec_isW_err. exact (wref_ghostW_range s fd n e EW).
Qed.

(** lps's response to the write node passes [dec_isW] with [write_resW]'s answer. *)
Lemma dec_isW_write : forall s fd bs r s' mo rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s ->
  write_resW s fd bs = Some (r, s') -> nstep (NWriteF fd bs) mo rsp mo' evs -> dec_isW r r rsp = Some r.
Proof.
  intros s fd bs r s' mo rsp mo' evs EF EFS EW Hst.
  cbn [nstep] in Hst. destruct Hst as [_ Hw]. unfold write_res in Hw. rewrite EF, EFS in Hw.
  unfold write_resW, gfd in EW. cbv zeta in Hw.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|]; [| discriminate EW].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate EW.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))).
    + discriminate EW.
    + injection EW as <- _. destruct Hw as [-> _]. apply dec_isW_eff0u.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))).
    + injection EW as <- _. destruct Hw as [-> _]. apply dec_isW_err. unfold EINVAL. lia.
    + injection EW as <- _. destruct Hw as [-> _]. apply dec_isW_eff0u.
Qed.

(* ------------------------------------------------------------------------- *)
(* lseek                                                                     *)
(* ------------------------------------------------------------------------- *)

(** lseek(fd, off, whence): lps's answer in the ghost, whatever it leaves a write fd's position (GzuRefK's
    [r_sys_lseek]). *)
Definition g_sys_lseekW (fd off whence : Z) : M GSt Z :=
  mbind mget (fun s =>
    if negb (fd_rangeb fd) then munr else
    match seek_ghost s fd off whence with
    | SkNone => munr
    | SkErr e => msys (NLseek fd off whence) (dec_isW (- e) (- e))
    | SkTo r e' =>
        mbind (msys (NLseek fd off whence) (dec_isW (bv_unsigned r) (bv_unsigned r)))
              (fun v => mbind (mput (set_ghost (fd_insert (gs_fds s) (Z_to_bv 64 fd) e') (gs_fs s) s)) (fun _ => mret v))
    end).

(* ------------------------------------------------------------------------- *)
(* open                                                                      *)
(* ------------------------------------------------------------------------- *)

(** GzuRefK's [r_sys_open]'s [munr] case.  #2049 (         p6g3): GzSt's [open_held]: a name that is not absolute,
    a resolution lps does not model, or a file some fd already holds. *)
Definition open_guardW (s : GSt) (p : path) (fl : Z) : bool := open_held s p fl.

Lemma open_guardW_le : forall s p fl, open_guardW s p fl = true -> open_guard s p fl = true.
Proof. intros s p fl H. unfold open_guardW in H. unfold open_guard. rewrite H. reflexivity. Qed.

Definition g_sys_openW (path : list Z) (fl mode : Z) : M GSt Z :=
  mbind mget (fun s =>
    let p := bytes_of path in
    let fl' := Z.lor fl O_LARGEFILE in
    if open_guardW s p fl' then munr
    else mbind (msys (open_node p fl') (dec_open_g (gs_fds s) (open_okb s p fl')))
           (fun v => if 0 <=? v then mbind (mupd (open_ghost p fl' v)) (fun _ => mret v) else mret v)).

(* ------------------------------------------------------------------------- *)
(* unlinkat                                                                  *)
(* ------------------------------------------------------------------------- *)

(** GzuRefK's [r_unlinkat]'s [munr] cases.  #2049 (         p6g3): GzSt's [unlink_guard] (every rmdir, a name that
    is not absolute, a resolution lps declines, a file some fd holds); the node's 0 passes where lps gives one, and
    the ghost then leaves GzSt's [unlink_fs]. *)
Definition unlink_guardW (s : GSt) (p : path) (rmdir : bool) : bool := unlink_guard s p rmdir.

Definition g_unlinkatW (path : list Z) (flags : Z) : M GSt Z :=
  mbind mget (fun s =>
    let p := bytes_of path in
    let rmdir := flags =? AT_REMOVEDIR in
    if unlink_guardW s p rmdir then munr
    else mbind (msys (NUnlinkat p rmdir) (dec_rz zero_ok))
           (fun v => if v =? 0
                     then mbind (mupd (fun s0 => set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) p rmdir) s0)) (fun _ => mret v)
                     else mret v)).

(* ------------------------------------------------------------------------- *)
(* The effect records                                                        *)
(* ------------------------------------------------------------------------- *)

Section Ops.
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

Definition gzopsW : gz_ops (M GSt) gptr DS IS :=
  @mkGzOps (M GSt) gptr DS IS (@mret GSt) (@mbind GSt) (@munr GSt)
    g_malloc g_free g_fresh g_sys_writeW g_sys_readW g_sys_lseekW g_sys_close g_sys_openW g_sys_fcntl
    strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end.

Lemma gzopsW_bind : forall A B (m : M GSt A) (f : A -> M GSt B), gbind gzopsW m f = mbind m f.
Proof. reflexivity. Qed.

Lemma gzopsW_ret : forall A (a : A), gret gzopsW a = mret a.
Proof. reflexivity. Qed.

Lemma gzopsW_unr : forall A, gunr gzopsW (A := A) = munr.
Proof. reflexivity. Qed.

End Ops.

(** The harness's record with [g_unlinkatW]; [out] is the adapter's line on stdout (the driver's). *)
Definition hzopsW (out : list Z -> M GSt unit) : h_ops (M GSt) :=
  @mkHOps (M GSt) out g_unlinkatW g_vla_open g_vla_close.

End WithCeiling.
