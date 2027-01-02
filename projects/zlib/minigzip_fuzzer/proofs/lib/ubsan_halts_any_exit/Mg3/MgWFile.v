(** * Mg3.MgWFile — a file written through a write fd, in GzStW's ghost (       , minigzip S3, 2026-11-03)

    [wfile s fd i file]: [fd] is a write fd (O_WRONLY | O_CREAT | O_TRUNC, lps's FdFileW) on the inode [i], whose
    offset is the end of what it holds, and [i] holds [file].  A write of [bs] (non-empty) through it is answered
    with every byte ([write_resW]) and leaves [wfile] at [file ++ bs].  minigzip's .gz file is written this way:
    gzopen(outfile, "wb..") opens it, and only gz_comp's writes touch it until gzclose. NEW.
    #2049 (       m3, 2026-11-24): a write fd holds an INODE (State.FdFileW i off), so the file is named by its
    inode, not its path; and lps refuses with -EINVAL a write whose end passes 2^63 - 1 ([rw_pos_einvalb],
    GzStW's [write_resW]), so "every byte" needs the offset: [write_resW_w] takes it as a premise. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState RelSpec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW.
Import ListNotations.
Open Scope Z_scope.

Definition wfile (s : GSt) (fd : Z) (i : Fs.ino) (file : list Z) : Prop :=
  gfd s fd = Some (FdFileW i (Z_to_bv 64 (zlen file))) /\ fs_ino_data (gs_fs s) i = gz_bytes file
  /\ zlen file < 2 ^ 62.

(** [fd] is a write fd on the inode [i] (whatever it holds, at whatever offset). *)
Definition wfile_w (s : GSt) (fd : Z) (i : Fs.ino) : Prop :=
  exists off data, gfd s fd = Some (FdFileW i off) /\ fs_ino_data (gs_fs s) i = data.

Lemma wfile_wfile_w : forall s fd i file, wfile s fd i file -> wfile_w s fd i.
Proof. intros s fd i file (G & F & _). exists (Z_to_bv 64 (zlen file)), (gz_bytes file). exact (conj G F). Qed.

Lemma gz_bytes_length : forall l, length (gz_bytes l) = length l.
Proof. intros l. unfold gz_bytes. apply length_map. Qed.

Lemma file_write_end : forall file bs, bs <> [] -> zlen file < 2 ^ 62 ->
  file_write (gz_bytes file) (Z_to_bv 64 (zlen file)) (gz_bytes bs) = gz_bytes (file ++ bs).
Proof.
  intros file bs Hb Hf. destruct bs as [|b bs']; [contradiction|].
  (* mgz-w r13: c0dd863a's file_write pads through Fs.file_extend (gz-st's form, GzInst/GzGhost l.177-178) *)
  unfold file_write, file_extend. cbv beta iota zeta. cbn [gz_bytes map].
  assert (Ew : word_to_nat (Z_to_bv 64 (zlen file)) = length (gz_bytes file)).
  { unfold word_to_nat. rewrite unsigned_lit by (unfold zlen in *; lia). rewrite gz_bytes_length.
    unfold zlen. lia. }
  rewrite Ew, Nat.sub_diag. cbn [repeat]. rewrite app_nil_r, firstn_all.
  rewrite skipn_all2 by (cbn [length]; lia). rewrite app_nil_r.
  unfold gz_bytes. rewrite map_app. reflexivity.
Qed.

(** A write through a write fd: every byte, and [wfile] at the bytes appended. *)
Lemma write_resW_wfile : forall s fd i file bs,
  wfile s fd i file -> bs <> [] -> zlen file + zlen bs < 2 ^ 62 ->
  write_resW s fd (gz_bytes bs) = Some (zlen bs, write_ghost fd (gz_bytes bs) s)
  /\ wfile (write_ghost fd (gz_bytes bs) s) fd i (file ++ bs).
Proof.
  intros s fd i file bs (Gf & Fp & Hf) Hb Hl.
  assert (Hbs : 0 <= zlen bs) by (unfold zlen; lia).
  assert (Elen : bv_unsigned (len_word (gz_bytes bs)) = zlen bs).
  { unfold len_word. rewrite gz_bytes_length. rewrite unsigned_lit by (unfold zlen in *; lia). reflexivity. }
  (* #2049: the position test passes, the write ending below 2^62 *)
  assert (Hpos : rw_pos_einvalb (Z_to_bv 64 (zlen file)) (Z.of_nat (length (gz_bytes bs))) = false).
  { rewrite gz_bytes_length. apply Nodes.rw_pos_lit_false; unfold zlen in *; lia. }
  split.
  - unfold write_resW. rewrite Gf. rewrite Hpos, Elen. reflexivity.
  - unfold write_ghost. unfold gfd in Gf. rewrite Gf, Fp. split; [| split].
    + rewrite gfd_set_ghost, fd_lookup_insert, bv_eqb_refl. f_equal. f_equal.
      apply bv_eq. rewrite bv_add_unsigned, Elen. rewrite unsigned_lit by (unfold zlen in *; lia).
      rewrite unsigned_lit by (unfold zlen in *; rewrite length_app; lia).
      rewrite bv_wrap_small by (unfold bv_modulus, zlen in *; lia). unfold zlen. rewrite length_app. lia.
    + cbn [gs_fs set_ghost]. rewrite Fs.fs_ino_data_set_eq. exact (file_write_end file bs Hb Hf).
    + unfold zlen in *. rewrite length_app. lia.
Qed.

(** A write through a write fd whose offset leaves room for the bytes: every byte, and still a write fd on [i].
    #2049: the room premise is new (lps's position test). *)
Lemma write_resW_w : forall s fd i off bs,
  gfd s fd = Some (FdFileW i off) -> bv_unsigned off + zlen bs <= 2 ^ 63 - 1 ->
  write_resW s fd (gz_bytes bs) = Some (zlen bs, write_ghost fd (gz_bytes bs) s)
  /\ wfile_w (write_ghost fd (gz_bytes bs) s) fd i.
Proof.
  intros s fd i off bs Gf Hl.
  assert (Hbs : 0 <= zlen bs) by (unfold zlen; lia).
  pose proof (bv_unsigned_in_range _ off) as Ho. unfold bv_modulus in Ho.
  assert (Elen : bv_unsigned (len_word (gz_bytes bs)) = zlen bs).
  { unfold len_word. rewrite gz_bytes_length. rewrite unsigned_lit by (unfold zlen in *; lia). reflexivity. }
  assert (Hpos : rw_pos_einvalb off (Z.of_nat (length (gz_bytes bs))) = false).
  { unfold rw_pos_einvalb. rewrite gz_bytes_length. apply Z.ltb_ge. unfold zlen in Hl. lia. }
  split.
  - unfold write_resW. rewrite Gf. rewrite Hpos, Elen. reflexivity.
  - unfold write_ghost. unfold gfd in Gf. rewrite Gf.
    exists (off + len_word (gz_bytes bs))%bv, (file_write (fs_ino_data (gs_fs s) i) off (gz_bytes bs)). split.
    + rewrite gfd_set_ghost, fd_lookup_insert, bv_eqb_refl. reflexivity.
    + cbn [gs_fs set_ghost]. rewrite Fs.fs_ino_data_set_eq. reflexivity.
Qed.
