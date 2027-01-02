(** * Mg3.MgS3T — S3's top: one LLVMFuzzerTestOneInput of minigzip's harness never fails a massert and returns 0

    [td_fuzz_one]: from a state where no live fd holds a file and the file system has Mg3.MgKpFs's [KpFs], for every
    input [d] of bytes, MgHarness's [mg_fuzz_one d] is defined (in the sense of the TD record, Mg3.MgS3TD) and
    returns 0.  The asserts it holds are gz_uncompress's two (Mg3.MgS3U), the one after every gzwrite (Mg3.MgS3C) and
    the read-back's memcmp, here: IN_NAME ends absent or holding a prefix of [d], because OUT_NAME holds an ended S5
    session fed [d] or nothing, and R1 reads back a prefix of what that decodes to.  The chain at every level and
    strategy the harness can pick (Mg3.MgWOpen's [mg_outmode_ok]).

    On lps #2049 an fd holds an inode, so each FILE is stated by the inode it holds:
    - IN_NAME's first write open binds a file ([Mg3.MgKpFs.KpFs_open_in]: the create walk ends at no device) and the
      read open of IN_NAME binds the same inode after it ([Mg3.MgFsFacts.ot_wr_rd]); fwrite and fclose keep every
      name, so file_compress starts from IN_NAME's read open binding the file that holds [d];
    - file_compress (Mg3.MgS3C) runs with its [Kp] at [KpFs]; file_uncompress (Mg3.MgS3U) runs from its end:
      IN_NAME's read open binds nothing, OUT_NAME's binds nothing or the file the session wrote, and IN_NAME's write
      open binds a file when it binds anything ([KpFs_open_in] again);
    - the read-back's open fails where IN_NAME's read open binds nothing ([mg_fopen_r_none]).
    Section hypotheses:
    - [RT]: an ended S5 session from deflateInit2's state, fed at most MG_MAXSIZE bytes, is a gzip stream R1 reads
      back as those bytes.  It is J2's top ([J2Top.S5Sess.j2_top_s5f]; its [fin_tail] is this tree's
      Mg3.MgWClose.fin_tail word for word) with J2's output bound, and R2's facts ([fmagic], [r2_fit], [istep_fit],
      and [istep_prog] for TD_gzread's loop measure) from J2's inflate result;
    - [FIN1] / [FIN2]: S5's Z_FINISH facts (Mg3.MgWClose's FIN1T / FIN2T);
    - the callees' TD facts: lps's definedness of each callee from the states S3 reaches, with lps's answers S3
      needs, at the two names the harness uses (IN_NAME and OUT_NAME).
    No Axiom, no Admitted. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF WalkDevKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib GzRead GzClose GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgS5Sess MgS5Call MgGzLemmas
  MgWSess MgWWrite MgWFirst MgWClose MgWFail MgWFail2 MgWOpen MgWHok MgWFrame MgRFile MgRInv MgStdioF MgStdioR
  MgS3TD MgS3U MgS3C MgFsFacts MgKpFs MgRDecomp MgRLoad.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma lsub_prefix : forall (P t : list Z) off k, 0 <= off -> 0 <= k -> off + k <= zlen P ->
  firstn (Z.to_nat k) (skipn (Z.to_nat off) (P ++ t)) = lsub P off k.
Proof.
  intros P t off k H0 H1 H2. unfold lsub, zlen in *. rewrite skipn_app.
  replace (Z.to_nat off - length P)%nat with 0%nat by lia. rewrite skipn_O.
  rewrite firstn_app, length_skipn. replace (Z.to_nat k - (length P - Z.to_nat off))%nat with 0%nat by lia.
  cbn [firstn]. apply app_nil_r.
Qed.

Lemma s5_ops_ok : forall ops, bytes_ok (s5_fed ops) ->
  Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops ->
  Forall (fun o => bytes_ok (op_extra o) /\ 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH))
    ops.
Proof.
  induction ops as [|o os IH]; intros Hb Hf; [constructor|].
  unfold s5_fed, bytes_ok in Hb. cbn [map concat] in Hb. apply Forall_app in Hb as [Hb1 Hb2].
  inversion Hf as [|? ? Hf1 Hf2]; subst. constructor; [exact (conj Hb1 Hf1)| apply IH; [exact Hb2| exact Hf2]].
Qed.

(** fopen(path, "r" / "rb") where the read open binds nothing: the open fails ([MgStdioR.open_gen_ok]: an fd is bound
    only where [GzSt.open_okb] holds). *)
Section FopenNone.
Context {CE__ : Ceiling}.

Lemma mg_fopen_r_none : forall (s0 : GSt) (path : list Z),
  open_target (gs_fs s0) (bytes_of path) 0 = None ->
  SALL (fun s => s = s0) (mg_fopen path false) (fun r _ => exists e, r = inr e).
Proof.
  intros s0 path HT. unfold mg_fopen.
  assert (Hw0 : open_word (Z.lor FOPEN_R O_LARGEFILE) = 0) by (vm_compute; reflexivity).
  assert (Hok : open_okb s0 (bytes_of path) (Z.lor FOPEN_R O_LARGEFILE) = false).
  { unfold open_okb.
    replace (open_target (gs_fs s0) (bytes_of path) (Z.lor FOPEN_R O_LARGEFILE))
      with (open_target (gs_fs s0) (bytes_of path) 0); [rewrite HT; reflexivity|].
    unfold open_target, open_res. rewrite Hw0. reflexivity. }
  eapply SALL_bind; [apply open_gen_ok|]. intros v. cbv beta. apply SALL_or.
  { apply SALL_pure_l. intros Hn. apply SALL_pure_l. intros _.
    replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
    apply SALL_ret. intros s _. eexists. reflexivity. }
  apply SALL_pure_l. intros Hv. apply SALL_pure_l. intros Hok'. rewrite Hok in Hok'. discriminate Hok'.
Qed.

End FopenNone.

(** [KpFs] reads names only. *)
Lemma KpFs_names : forall fs fs', (forall q, fs_lookup fs' q = fs_lookup fs q) -> KpFs fs -> KpFs fs'.
Proof.
  intros fs fs' H. apply KpFs_look; [intros q; left; exact (H q)| exact (H root)| exact (H tmp_dir)].
Qed.

(** gz_open's write word ([MgWOpen.FLW]) is fopen's ("w"). *)
Lemma flw_same : Z.lor FOPEN_W O_LARGEFILE = MgWOpen.FLW.
Proof. vm_compute. reflexivity. Qed.

Lemma Kp_open_mg : forall fs e fs', KpFs fs -> open_target fs (bytes_of (sealZ OUT_NAME)) MgWOpen.FLW = Some (e, fs') ->
  KpFs fs' /\ exists i off, e = FdFileW i off.
Proof. intros fs e fs' K H. apply (KpFs_open_out fs e fs' K). rewrite flw_same. exact H. Qed.

Section S3T.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Variable T : TDOI.
Local Notation TDO := (tdo T).
Local Notation pIN := (bytes_of (sealZ IN_NAME)).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).
Local Notation fb f := (fst (mf_ptr f)).
Local Notation wz := (Z_to_bv 64).
Hypothesis SE : forall e, zlen (strerror e) < 2 ^ 62.

(** A gz handle's heap blocks. *)
Variable hblk : G -> list bptr.
Local Notation ob := (oblk hblk).

(** S5's Z_FINISH facts. *)
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.

(** W2 and R2: an ended S5 session is a gzip stream R1 reads back as its input (J2's top with its output bound, then
    R2's facts from J2's inflate result). *)
Hypothesis RT : forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
  Forall (fun o => bytes_ok (op_extra o) /\ 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH))
    ops ->
  fin_tail ops ->
  s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) ->
  last codes Z_OK = Z_STREAM_END ->
  zlen (s5_fed ops) <= MG_MAXSIZE ->
  zlen outs <= 4294967290 /\ Forall (fun b => 0 <= b < 256) outs
  /\ fmagic outs /\ (outs <> [] -> r2_fit outs (s5_fed ops)) /\ (outs <> [] -> istep_fit outs)
  /\ (outs <> [] -> istep_prog outs).

(** ** The callees' TD facts (each FILE by the inode it holds; the opens and unlinks at IN_NAME and OUT_NAME) *)

Hypothesis TD_gzread : forall (F x : list Z) (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  zlen F <= 4294967290 -> fmagic F -> (F <> [] -> r2_fit F x) -> (F <> [] -> istep_fit F) -> (F <> [] -> istep_prog F) ->
  rfile s0 fd i F off -> fd_rangeb fd = true -> rph fd F x g off R ->
  TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => ob (fst (fst r))) (fun _ _ => True).
Hypothesis TD_fread : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true ->
  TDO [] (fun s => s = s0) (mg_fread f MG_BUFLEN) (fun _ => []) (fun _ _ => True).
Hypothesis TD_fwrite : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C bs : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true -> zlen bs <= 0x7ffff000 - FBUFSIZ ->
  TDO [] (fun s => s = s0) (mg_fwrite f bs) (fun _ => []) (fun _ _ => True).
Hypothesis TD_gzwrite : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> WP iW lv st g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 ->
  zlen fed + zlen bs <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => ob (fst r)) (fun _ _ => True).
Hypothesis TD_error : forall (msg : option (list Z)) (s0 : GSt), (forall l, msg = Some l -> zlen l < 2 ^ 62) ->
  TDO [] (fun s => s = s0) (mg_error msg) (fun _ => []) (fun _ _ => True).
Hypothesis TD_stderr : forall (ps : list (list Z)) (s0 : GSt), Forall (fun p => zlen p < 2 ^ 62) ps ->
  TDO [] (fun s => s = s0) (stderr_fprintf ps) (fun _ => []) (fun _ _ => True).
Hypothesis TD_perror : forall (msg : list Z) (e : Z) (s0 : GSt), zlen msg < 2 ^ 62 -> zlen (strerror e) < 2 ^ 62 ->
  TDO [] (fun s => s = s0) (mg_perror strerror msg e) (fun _ => []) (fun _ _ => True).
(** lps closes a fd it gave: a FILE's close answers 0, gzclose's close removes the fd; both free their blocks. *)
Hypothesis TD_fclose_w : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Hypothesis TD_fclose_r : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true -> mf_buf f = [] ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Hypothesis TD_gzclose_r : forall (g : G) (s0 : GSt),
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true -> rzok g ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
Hypothesis TD_gzclose_w : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> bytes_ok fed -> WP iW lv st g s0 fed -> zlen fed <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
(** The opens: defined; a fd an open gives is in lps's range and its block is the caller's; a failed fopen leaves
    no fd.  A write open and gzopen take [nolive_but k0 s0 p] (no live fd but [k0] holds a file), from which the
    instance reads the free lowest fd the #2049 hub asks for.  A read open takes the name's read binding to be a
    file or nothing (so the fd it may give holds a file); gzopen "rb" takes a file holding bytes (fewer
    than 2 ^ 62), and gzopen for writing a mode that parses to a write mode (Mg3.MgWOpen's [wmode_ok]). *)
Hypothesis TD_gzopen_r : forall (s0 : GSt), nolive s0 pOUT ->
  (forall e fs', open_target (gs_fs s0) pOUT 0 = Some (e, fs') ->
     exists i F, e = FdFile i (Z_to_bv 64 0) /\ fs_ino_data (gs_fs s0) i = gz_bytes F /\ zlen F < 2 ^ 62
                 /\ Forall (fun b => 0 <= b < 256) F) ->
  TDO [] (fun s => s = s0) (gzopen gops OUT_NAME [114; 98]) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Hypothesis TD_gzopen_w : forall (s0 : GSt) (k0 : word) (mode : list Z) (pm : gzmode),
  parse_mode mode mode0 = Some pm -> wmode_ok pm -> nolive_but k0 s0 pOUT ->
  TDO [] (fun s => s = s0) (gzopen gops OUT_NAME mode) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Hypothesis TD_fopen_r : forall (s0 : GSt), nolive s0 pIN ->
  (forall e fs', open_target (gs_fs s0) pIN 0 = Some (e, fs') -> exists i, e = FdFile i (Z_to_bv 64 0)) ->
  TDO [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) false) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
Hypothesis TD_fopen_w : forall (s0 : GSt) (k0 : word), nolive_but k0 s0 pIN ->
  TDO [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) true) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
(** The unlinks: names that are some of the names before, every file still named keeps its bytes; IN_NAME's (at
    forced_only) also removes the name its read open bound, and keeps "/" and "/tmp". *)
Hypothesis TD_unlink_in : forall (s0 : GSt), nolive s0 pIN -> KpFs (gs_fs s0) ->
  TDO [] (fun s => s = s0) (g_unlinkatW (sealZ IN_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                  /\ (forall i, open_target (gs_fs s0) pIN 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s0) ->
                      open_target (gs_fs s) pIN 0 = None)
                  /\ fs_lookup (gs_fs s) root = fs_lookup (gs_fs s0) root
                  /\ fs_lookup (gs_fs s) tmp_dir = fs_lookup (gs_fs s0) tmp_dir).
Hypothesis TD_unlink_out : forall (s0 : GSt), nolive s0 pOUT ->
  TDO [] (fun s => s = s0) (g_unlinkatW (sealZ OUT_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)).

(** gzread on an empty file. *)
Lemma TD_gzread_nil : forall (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  rfile s0 fd i [] off -> fd_rangeb fd = true -> rph fd [] [] g off R ->
  TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => ob (fst (fst r))) (fun _ _ => True).
Proof.
  intros i g s0 fd off R.
  exact (TD_gzread [] [] i g s0 fd off R ltac:(change (zlen (@nil Z)) with 0; lia) (fun H => False_ind _ (H eq_refl))
           (fun H => False_ind _ (H eq_refl)) (fun H => False_ind _ (H eq_refl)) (fun H => False_ind _ (H eq_refl))).
Qed.

(** ** The read-back loop: each chunk lies inside [d] and equals it *)

Theorem td_check_loop : forall (fuel : nat) (d P : list Z) (i : Fs.ino) (f : mfile) (off : Z),
  (exists t, d = P ++ t) -> zlen P - off < Z.of_nat fuel ->
  TDO [fb f] (fun s => rfF s f i P off /\ fd_rangeb (mf_fd f) = true) (mg_check_loop fuel d f off)
      (fun r => [fb r]) (fun r s => rfF s r i P (zlen P) /\ fd_rangeb (mf_fd r) = true).
Proof.
  induction fuel as [|fuel IH]; intros d P i f off (t & Ed) Hfu.
  { apply (TDO_pre T _ (fun _ => False)); [| apply TDO_false].
    intros s (Hrf & _). pose proof (rfF_off _ _ _ _ _ Hrf). cbn [Z.of_nat] in Hfu. lia. }
  rewrite Nat2Z.inj_succ in Hfu. cbn [mg_check_loop].
  apply TDO_point. intros s1 (Hrf & Hrg). pose proof (rfF_off _ _ _ _ _ Hrf) as Hpos.
  eapply TDO_bind.
  { apply TDO_call; [apply TDO_frame0; exact (TD_fread f s1 i P off Hrf Hrg)|].
    exact (mg_fread_rf s1 f i P off MG_BUFLEN Hrf ltac:(unfold MG_BUFLEN, FBUFSIZ; lia)). }
  intros [bs f']. cbv beta iota. apply TDO_point. intros s2 (Ebs & Hrf2 & (Efd2 & Ept2 & _)).
  cbn [fst snd] in Ebs, Hrf2, Efd2, Ept2. rewrite <- Ept2.
  assert (Hrg2 : fd_rangeb (mf_fd f') = true) by (rewrite Efd2; exact Hrg).
  remember (Z.min MG_BUFLEN (zlen P - off)) as k eqn:Ek.
  assert (Hk : 0 <= k /\ off + k <= zlen P /\ (k = 0 -> off = zlen P)) by (unfold MG_BUFLEN in *; lia).
  assert (Hzb : zlen bs = k) by (rewrite Ebs; apply lsub_len; lia).
  destruct (zlen bs =? 0) eqn:E0; cbv iota.
  - apply Z.eqb_eq in E0. apply (TDO_ret' T); [reflexivity|]. intros s ->.
    split; [replace (zlen P) with (off + k) by lia; exact Hrf2| exact Hrg2].
  - apply Z.eqb_neq in E0.
    assert (Hok : ((off + zlen bs <=? zlen d) && zl_eqb bs (firstn (length bs) (skipn (Z.to_nat off) d))) = true).
    { apply andb_true_intro. split.
      - apply Z.leb_le. rewrite Ed, zlen_app'. unfold zlen in *. lia.
      - apply zl_eqb_eq. rewrite Ed.
        replace (length bs) with (Z.to_nat k) by (unfold zlen in Hzb; lia).
        rewrite lsub_prefix by lia. exact Ebs. }
    eapply TDO_bind; [apply TDO_massert; exact Hok|]. intros [].
    apply (TDO_pre T _ (fun s => rfF s f' i P (off + zlen bs) /\ fd_rangeb (mf_fd f') = true));
      [intros s ->; rewrite Hzb; exact (conj Hrf2 Hrg2)|].
    apply IH; [exists t; exact Ed| lia].
Qed.

(** The same with the ghost outside the read FILE's fd kept from [s0] ([Mg3.MgRFile.rq]), and the fd. *)
Theorem td_check_loop_q : forall (fuel : nat) (d P : list Z) (i : Fs.ino) (f : mfile) (off : Z) (s0 : GSt),
  (exists t, d = P ++ t) -> zlen P - off < Z.of_nat fuel ->
  TDO [fb f] (fun s => rfF s f i P off /\ fd_rangeb (mf_fd f) = true /\ rq (mf_fd f) s0 s) (mg_check_loop fuel d f off)
      (fun r => [fb r])
      (fun r s => rfF s r i P (zlen P) /\ fd_rangeb (mf_fd r) = true /\ mf_fd r = mf_fd f /\ rq (mf_fd f) s0 s).
Proof.
  induction fuel as [|fuel IH]; intros d P i f off s0 (t & Ed) Hfu.
  { apply (TDO_pre T _ (fun _ => False)); [| apply TDO_false].
    intros s (Hrf & _). pose proof (rfF_off _ _ _ _ _ Hrf). cbn [Z.of_nat] in Hfu. lia. }
  rewrite Nat2Z.inj_succ in Hfu. cbn [mg_check_loop].
  apply TDO_point. intros s1 (Hrf & Hrg & Hq1). pose proof (rfF_off _ _ _ _ _ Hrf) as Hpos.
  eapply TDO_bind.
  { apply TDO_call; [apply TDO_frame0; exact (TD_fread f s1 i P off Hrf Hrg)|].
    exact (mg_fread_rf s1 f i P off MG_BUFLEN Hrf ltac:(unfold MG_BUFLEN, FBUFSIZ; lia)). }
  intros [bs f']. cbv beta iota. apply TDO_point. intros s2 (Ebs & Hrf2 & (Efd2 & Ept2 & _ & Hq2)).
  cbn [fst snd] in Ebs, Hrf2, Efd2, Ept2. rewrite <- Ept2.
  assert (Hrg2 : fd_rangeb (mf_fd f') = true) by (rewrite Efd2; exact Hrg).
  assert (Hq02 : rq (mf_fd f) s0 s2) by exact (rq_trans _ _ _ _ Hq1 Hq2).
  remember (Z.min MG_BUFLEN (zlen P - off)) as k eqn:Ek.
  assert (Hk : 0 <= k /\ off + k <= zlen P /\ (k = 0 -> off = zlen P)) by (unfold MG_BUFLEN in *; lia).
  assert (Hzb : zlen bs = k) by (rewrite Ebs; apply lsub_len; lia).
  destruct (zlen bs =? 0) eqn:E0; cbv iota.
  - apply Z.eqb_eq in E0. apply (TDO_ret' T); [reflexivity|]. intros s ->.
    split; [replace (zlen P) with (off + k) by lia; exact Hrf2|].
    split; [exact Hrg2|]. split; [exact Efd2| exact Hq02].
  - apply Z.eqb_neq in E0.
    assert (Hok : ((off + zlen bs <=? zlen d) && zl_eqb bs (firstn (length bs) (skipn (Z.to_nat off) d))) = true).
    { apply andb_true_intro. split.
      - apply Z.leb_le. rewrite Ed, zlen_app'. unfold zlen in *. lia.
      - apply zl_eqb_eq. rewrite Ed.
        replace (length bs) with (Z.to_nat k) by (unfold zlen in Hzb; lia).
        rewrite lsub_prefix by lia. exact Ebs. }
    eapply TDO_bind; [apply TDO_massert; exact Hok|]. intros [].
    apply (TDO_pre T _ (fun s => rfF s f' i P (off + zlen bs) /\ fd_rangeb (mf_fd f') = true /\ rq (mf_fd f') s0 s));
      [intros s ->; rewrite Hzb; split; [exact Hrf2| split; [exact Hrg2| rewrite Efd2; exact Hq02]]|].
    eapply TDO_mono; [apply IH; [exists t; exact Ed| lia]|].
    intros r s (H1 & H2 & H3 & H4). rewrite Efd2 in H3, H4. exact (conj H1 (conj H2 (conj H3 H4))).
Qed.

(** ** One LLVMFuzzerTestOneInput *)

(** The call ends with no live fd holding a file (the next call's start, and lps's starting fd table back
    at the instance); [td_fuzz_one] below is this with that part of the post left out. *)
Theorem td_fuzz_one_nl : forall d : list Z, bytes_ok d ->
  TDO [] (fun s => nolive s pIN /\ nolive s pOUT /\ KpFs (gs_fs s)) (mg_fuzz_one gops gfuel strerror d) (fun _ => [])
      (fun r s => r = 0 /\ nolive s pIN).
Proof.
  intros d Hdb. apply TDO_point. intros s0 (Hni0 & Hno0 & HK0).
  unfold mg_fuzz_one.
  destruct ((zlen d <? 1) || (MG_MAXSIZE <? zlen d)) eqn:Esz; cbv iota.
  { apply TDO_ret. intros s ->. split; [reflexivity| exact Hni0]. }
  apply orb_false_iff in Esz as [Esz1 Esz2]. apply Z.ltb_ge in Esz1. apply Z.ltb_ge in Esz2.
  cbv zeta.
  set (fuel := S (S (Z.to_nat (zlen d)))).
  assert (Hfu : zlen d < Z.of_nat fuel) by (unfold fuel; rewrite !Nat2Z.inj_succ, Z2Nat.id by lia; lia).
  assert (HdL : zlen d < 2 ^ 62) by (unfold MG_MAXSIZE in Esz2; lia).
  destruct flw_facts_k as (Gw & Ga & Ge & Gm).
  (* fopen(IN_NAME, "wb") *)
  eapply TDO_bind.
  { exact (tdo_sall T _ _ _ _ _ _ (TD_fopen_w s0 (wz 0) (fun k e _ E => Hni0 k e E)) (mg_fopen_wf s0 (sealZ IN_NAME))). }
  intros o. cbv beta. apply TDO_point. intros s1 ((Hok1 & Herr1) & Hc1).
  destruct o as [f | er]; cbv iota.
  2:{ eapply TDO_bind; [apply TDO_call; [apply TDO_frame0, TD_perror; [vm_compute; reflexivity| apply SE]| apply mg_perror_keep]|].
      intros []. apply TDO_ret. intros s ->. split; [reflexivity|].
      intros k e E. rewrite (Herr1 er eq_refl k) in E. exact (Hni0 k e E). }
  destruct Hc1 as (e1 & Ht1 & Ge1 & Hwr1 & Hbuf1 & Hwf1 & Hfd1 & Hfree1 & Dq1).
  destruct (KpFs_open_in _ _ _ HK0 Ht1) as (HK1 & i & off1 & ->).
  pose proof (Hwf1 i off1 eq_refl) as Hw1.
  pose proof (Hok1 f eq_refl) as Hrg1.
  assert (Hro1 : open_target (gs_fs s1) pIN 0 = Some (FdFile i (wz 0), gs_fs s1))
    by exact (ot_wr_rd _ _ _ _ _ _ Gw Ga Ge Gm Ht1).
  (* fwrite(d) *)
  eapply TDO_bind.
  { apply TDO_call; [apply TDO_frame0; exact (TD_fwrite f s1 i [] d Hw1 Hrg1 ltac:(unfold MG_MAXSIZE, FBUFSIZ in *; lia))|].
    exact (mg_fwrite_wf s1 f i [] d Hw1 HdL). }
  intros [w f']. cbv beta iota. apply TDO_point. intros s2 (Ew & Hw2 & Efd2 & Ept2 & Fq2 & Dq2 & _).
  cbn [fst snd] in Ew, Hw2, Efd2, Ept2. subst w. rewrite Z.eqb_refl. cbv iota.
  eapply (TDO_bind T _ _ _ _ _ (fun (_ : unit) s => s = s2)); [apply TDO_ret; intros s Hs; exact Hs|]. intros [].
  (* fclose *)
  rewrite <- Ept2.
  eapply TDO_bind.
  { exact (tdo_sall T _ _ _ _ _ _ (TD_fclose_w f' s2 i ([] ++ d) Hw2 ltac:(rewrite Efd2; exact Hrg1))
             (mg_fclose_wf s2 f' i ([] ++ d) Hw2 ltac:(rewrite Efd2; exact Hfd1) HdL)). }
  intros r. cbv beta. apply TDO_point. intros s3 (-> & Fi3 & Fq3 & Dq3 & Hrm3).
  specialize (Hrm3 eq_refl). rewrite Efd2 in Dq3, Hrm3.
  rewrite Z.eqb_refl. cbv iota.
  eapply (TDO_bind T _ _ _ _ _ (fun (_ : unit) s => s = s3)); [apply TDO_ret; intros s Hs; exact Hs|]. intros [].
  assert (THRU : forall k e, k <> Z_to_bv 64 (mf_fd f) -> fd_lookup (gs_fds s3) k = Some e ->
                             fd_lookup (gs_fds s0) k = Some e).
  { intros k e Hk E. rewrite (Dq3 k Hk), (Dq2 k Hk), (Dq1 k Hk) in E. exact E. }
  assert (Hni3 : nolive s3 pIN).
  { intros k e E. destruct (bv_eqb k (Z_to_bv 64 (mf_fd f))) eqn:Ek.
    - apply bv_eqb_eq in Ek. subst k. rewrite Hrm3 in E. discriminate E.
    - apply bv_neq_of in Ek. exact (Hni0 k e (THRU k e Ek E)). }
  assert (Hno3 : nolive s3 pOUT).
  { intros k e E. destruct (bv_eqb k (Z_to_bv 64 (mf_fd f))) eqn:Ek.
    - apply bv_eqb_eq in Ek. subst k. rewrite Hrm3 in E. discriminate E.
    - apply bv_neq_of in Ek. exact (Hno0 k e (THRU k e Ek E)). }
  assert (Nm3 : forall q, fs_lookup (gs_fs s3) q = fs_lookup (gs_fs s1) q).
  { intros q. rewrite (proj1 Fq3 q). exact (proj1 Fq2 q). }
  assert (HK3 : KpFs (gs_fs s3)) by exact (KpFs_names _ _ Nm3 HK1).
  assert (Hr3 : open_target (gs_fs s3) pIN 0 = Some (FdFile i (wz 0), gs_fs s3)) by exact (ot_rd_ext _ _ _ _ Nm3 Hro1).
  (* file_compress(IN_NAME, mode) *)
  destruct (mg_outmode_ok (hd 0 d)) as (pm & Hpm & Hwm).
  eapply TDO_bind.
  { apply (TDO_pre T _ (FCpre d KpFs)).
    { intros s ->. split; [exists i; exact (conj Hr3 Fi3)| exact (conj Hni3 (conj Hno3 HK3))]. }
    exact (td_file_compress vsnprintf gfuel strerror T SE hblk FIN1 FIN2 TD_fread TD_gzwrite TD_error TD_fclose_r
             TD_gzclose_w d Hdb HdL Esz2 KpFs KpFs_sub Kp_open_mg TD_stderr TD_perror
             (fun s0 H _ HB => TD_fopen_r s0 H HB) (fun s0 k0 mode pm0 E0 W0 H _ => TD_gzopen_w s0 k0 mode pm0 E0 W0 H) TD_unlink_in
             fuel (mg_outmode (hd 0 d)) pm Hpm Hwm Hfu). }
  intros rc. apply TDO_point. intros s4 Hfc.
  destruct Hfc as [(-> & Hgone & Hni4 & Hno4 & HK4 & (lv & st & x & Hlv & Hst & Hx & Hout4))
                  | (Hrc & Hi4 & Hni4 & HK4)].
  2:{ (* file_compress returned -1: return 0 *)
      replace (rc =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hrc). cbv iota.
      apply TDO_ret. intros s ->. split; [reflexivity| exact Hni4]. }
  rewrite Z.eqb_refl. cbv iota.
  (* file_uncompress(OUT_NAME) when file_compress returned 0 *)
  eapply (TDO_bind T _ _ _ _ (fun _ => []) (fun (ru : Z) s => (ru = 0 \/ ru = -1) /\ nolive s pIN /\ IU d s)).
  { - assert (Hiu4 : IU d s4) by (left; exact Hgone).
      assert (Hwf4 : WFILE s4) by (intros e fs' H; exact (proj2 (KpFs_open_in _ _ _ HK4 H))).
      assert (Hxd : exists t, d = x ++ t) by (destruct Hx as [-> | ->]; [exists []; rewrite app_nil_r| exists d];
                                             reflexivity).
      assert (Hxf : zlen x < Z.of_nat fuel)
        by (destruct Hx as [-> | ->]; [exact Hfu| change (zlen (@nil Z)) with 0; lia]).
      destruct Hout4 as [Hon4 | (iO & Ho4 & Hss)].
      + (* OUT_NAME's read open binds nothing *)
        apply (TDO_pre T _ (FU [] d)).
        { intros s ->. split; [right; exact Hon4|]. split; [exact Hwf4|]. split; [exact Hni4|].
          split; [exact Hno4| exact Hiu4]. }
        eapply TDO_mono.
        { exact (td_file_uncompress vsnprintf gfuel strerror T SE hblk TD_fwrite TD_error TD_stderr TD_perror TD_fclose_w
                   TD_gzclose_r [] [] (fun H => False_ind _ (H eq_refl)) (fun H => False_ind _ (H eq_refl))
                   (fun H => False_ind _ (H eq_refl)) ltac:(change (zlen (@nil Z)) with 0; lia) d (ex_intro _ d eq_refl)
                   TD_gzread_nil TD_gzread_nil TD_gzopen_r TD_fopen_w TD_unlink_out fuel
                   ltac:(change (zlen (@nil Z)) with 0; lia) ltac:(change (zlen (@nil Z)) with 0; lia) (Forall_nil _)). }
        intros r s H. exact H.
      + destruct Hss as [(Gj & ops & xe & u & codes & outs & Hrun & Hlast & Hops & Hft & Exf & Hout) | (Ex & Hout)].
        * (* OUT_NAME holds an ended session *)
          assert (Hxb : bytes_ok (s5_fed ops)) by (rewrite <- Exf; destruct Hx as [-> | ->]; [exact Hdb| constructor]).
          assert (Hxl : zlen (s5_fed ops) <= MG_MAXSIZE)
            by (rewrite <- Exf; destruct Hx as [-> | ->]; [lia| change (zlen (@nil Z)) with 0; unfold MG_MAXSIZE; lia]).
          destruct (RT Gj lv st ops xe u codes outs Hlv Hst (s5_ops_ok ops Hxb Hops) Hft Hrun Hlast Hxl)
            as (HoL & HoB & FM & R2 & IS2 & PG2).
          assert (HoL' : zlen outs < 2 ^ 62) by lia.
          rewrite Exf in Hxd, Hxf.
          apply (TDO_pre T _ (FU outs d)).
          { intros s ->. split; [left; exists iO; exact (conj Ho4 (Hout HoL'))|]. split; [exact Hwf4|].
            split; [exact Hni4|]. split; [exact Hno4| exact Hiu4]. }
          eapply TDO_mono.
          { exact (td_file_uncompress vsnprintf gfuel strerror T SE hblk TD_fwrite TD_error TD_stderr TD_perror
                     TD_fclose_w TD_gzclose_r outs (s5_fed ops) FM R2 IS2 ltac:(unfold MG_MAXSIZE in Hxl; lia) d Hxd
                     (fun i g s0 fd off R => TD_gzread outs (s5_fed ops) i g s0 fd off R HoL FM R2 IS2 PG2)
                     TD_gzread_nil TD_gzopen_r TD_fopen_w TD_unlink_out fuel Hxf HoL' HoB). }
          intros r s H. exact H.
        * (* OUT_NAME is empty *)
          subst x.
          apply (TDO_pre T _ (FU [] d)).
          { intros s ->. split; [left; exists iO; exact (conj Ho4 Hout)|]. split; [exact Hwf4|].
            split; [exact Hni4|]. split; [exact Hno4| exact Hiu4]. }
          eapply TDO_mono.
          { exact (td_file_uncompress vsnprintf gfuel strerror T SE hblk TD_fwrite TD_error TD_stderr TD_perror
                     TD_fclose_w TD_gzclose_r [] [] (fun H => False_ind _ (H eq_refl)) (fun H => False_ind _ (H eq_refl))
                     (fun H => False_ind _ (H eq_refl)) ltac:(change (zlen (@nil Z)) with 0; lia) d Hxd
                     TD_gzread_nil TD_gzread_nil TD_gzopen_r TD_fopen_w TD_unlink_out fuel Hxf
                     ltac:(change (zlen (@nil Z)) with 0; lia) (Forall_nil _)). }
          intros r s H. exact H. }
  intros ru. apply TDO_point. intros s5 (Hru & Hni5 & Hiu5).
  destruct Hru as [-> | ->].
  2:{ (* file_uncompress returned -1: return 0 *)
      change (-1 =? 0) with false. cbv iota.
      apply TDO_ret. intros s ->. split; [reflexivity| exact Hni5]. }
  rewrite Z.eqb_refl. cbv iota.
  (* fopen(IN_NAME, "rb") and the read-back *)
  destruct Hiu5 as [Hnone | (iR & R & (t & ER) & HR & HdR)].
  - (* IN_NAME's read open binds nothing: the open fails *)
    eapply TDO_bind; [exact (tdo_sall T _ _ _ _ _ _ (TD_fopen_r s5 Hni5 ltac:(intros e fs' E; rewrite Hnone in E; discriminate E)) (mg_fopen_r_none s5 (sealZ IN_NAME) Hnone))|].
    intros o2. cbv beta. apply TDO_point. intros s6 ((_ & Herr6) & (e6 & Eo6)). subst o2. cbv iota.
    eapply TDO_bind; [apply TDO_call; [apply TDO_frame0, TD_perror; [vm_compute; reflexivity| apply SE]| apply mg_perror_keep]|].
    intros []. apply TDO_ret. intros s ->. split; [reflexivity|].
    intros k e E. rewrite (Herr6 e6 eq_refl k) in E. exact (Hni5 k e E).
  - (* IN_NAME holds R, a prefix of d *)
    assert (HRL : zlen R < 2 ^ 62) by (rewrite ER, zlen_app' in HdL; unfold zlen in *; lia).
    assert (HRB : Forall (fun b => 0 <= b < 256) R)
      by (unfold bytes_ok in Hdb; rewrite ER in Hdb; apply Forall_app in Hdb as [H _]; exact H).
    eapply TDO_bind.
    { exact (tdo_sall T _ _ _ _ _ _ (TD_fopen_r s5 Hni5 ltac:(intros e fs' E; rewrite HR in E; injection E as <- _; eexists; reflexivity))
               (mg_fopen_rf s5 (sealZ IN_NAME) iR R HR HdR HRL HRB)). }
    intros o2. cbv beta. apply TDO_point. intros s6 ((Hok6 & Herr6) & _ & Hc6).
    destruct o2 as [g | er2]; cbv iota.
    2:{ eapply TDO_bind; [apply TDO_call; [apply TDO_frame0, TD_perror; [vm_compute; reflexivity| apply SE]| apply mg_perror_keep]|].
        intros []. apply TDO_ret. intros s ->. split; [reflexivity|].
        intros k e E. rewrite (Herr6 er2 eq_refl k) in E. exact (Hni5 k e E). }
    destruct Hc6 as (Hrf6 & _ & Hfd6 & _ & Dq6).
    eapply TDO_bind.
    { apply (TDO_pre T _ (fun s => rfF s g iR R 0 /\ fd_rangeb (mf_fd g) = true /\ rq (mf_fd g) s6 s));
        [intros s ->; exact (conj Hrf6 (conj (Hok6 g eq_refl) (rq_refl _ _)))|].
      apply td_check_loop_q; [exists t; exact ER|].
      rewrite ER, zlen_app' in Hfu. unfold zlen in *. lia. }
    intros g'. apply TDO_point. intros s7 (Hrf7 & Hrg7 & Efd7 & Hq7).
    assert (Hbuf7 : mf_buf g' = [])
      by (destruct Hrf7 as (_ & off & (_ & _ & Ho & _) & Hp & Eb & _); rewrite Eb; replace (off - zlen R) with 0 by lia;
          apply lsub_zero).
    assert (Hfd7 : 0 <= mf_fd g') by (rewrite Efd7; exact Hfd6).
    eapply TDO_bind;
      [exact (tdo_sall T _ _ _ _ _ _ (TD_fclose_r g' s7 iR R (zlen R) Hrf7 Hrg7 Hbuf7) (mg_fclose_rf s7 g' Hbuf7 Hfd7))|].
    intros r2. apply TDO_point. intros s8 (-> & _ & Dq8 & Hrm8).
    specialize (Hrm8 eq_refl). rewrite Efd7 in Dq8, Hrm8.
    eapply (TDO_bind T _ _ _ _ (fun _ => []) (fun (_ : unit) s => s = s8)).
    { rewrite Z.eqb_refl. apply TDO_ret. intros s Hs. exact Hs. }
    intros []. apply TDO_ret. intros s ->. split; [reflexivity|].
    intros k e E. destruct (bv_eqb k (Z_to_bv 64 (mf_fd g))) eqn:Ek.
    + apply bv_eqb_eq in Ek. subst k. rewrite Hrm8 in E. discriminate E.
    + apply bv_neq_of in Ek. rewrite (Dq8 k Ek), (proj2 Hq7 k Ek), (Dq6 k Ek) in E. exact (Hni5 k e E).
Qed.

Theorem td_fuzz_one : forall d : list Z, bytes_ok d ->
  TDO [] (fun s => nolive s pIN /\ nolive s pOUT /\ KpFs (gs_fs s)) (mg_fuzz_one gops gfuel strerror d) (fun _ => [])
      (fun r _ => r = 0).
Proof. intros d Hdb. eapply TDO_mono; [exact (td_fuzz_one_nl d Hdb)|]. intros r s [H _]. exact H. Qed.

End S3T.

(** The two sealed names differ: they have different lengths. *)
Lemma names_differ : bytes_of (sealZ OUT_NAME) <> bytes_of (sealZ IN_NAME).
Proof. intros E. apply (f_equal (@length _)) in E. unfold bytes_of in E. rewrite !length_map in E. vm_compute in E. discriminate E. Qed.
