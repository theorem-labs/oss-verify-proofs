(** * Mg3.MgWOpen — gzopen(path, mode) for writing at minigzip's instance gives W1's fresh handle (       , minigzip
      S3, 2026-11-03)

    [gzopen_wr]: for a write mode string with no '+', 'T', 'e', 'x' or 'a' ([wmode_ok]; the harness's
    [mg_outmode d0], "wb" with maybe a skipped byte and a strategy letter, is one: [mg_outmode_ok]), gzopen returns
    NULL with the ghost unchanged, or W1's fresh handle (Mg3.MgWFirst's [wfresh], given lps's fd range) on the
    truncated file, whose fd was free; every other file and fd kept. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgWFirst MgWClose MgGzLemmas
  MgRFile MgRLoad MgRInv MgRDecomp MgROpen MgStdioF MgStdioR MgWWrite.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** A write mode gz_open parses to: write, direct 0, no close-on-exec, no O_EXCL, a strategy W1 handles. *)
Definition wmode_ok (pm : gzmode) : Prop :=
  pm_mode pm = GZ_WRITE /\ pm_direct pm = 0 /\ pm_cloexec pm = false /\ pm_excl pm = false /\ pm_nonblock pm = false
  /\ 0 <= pm_strategy pm <= Z_FIXED /\ (pm_level pm = Z_DEFAULT_COMPRESSION \/ 0 <= pm_level pm <= 9).

Section WOpen.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Variable path : list Z.
Local Notation p := (bytes_of (sealZ path)).

Definition FLW : Z := Z.lor (gz_oflag GZ_WRITE false false false) O_LARGEFILE.

(**        m19 (NEW): what gzopen's write open binds on a file: the inode, emptied, at offset 0. *)
Lemma flw_target_w : forall fs i off fs',
  open_target fs p FLW = Some (FdFileW i off, fs') -> fs_ino_data fs' i = [] /\ off = Z_to_bv 64 0.
Proof.
  intros fs i off fs' H. unfold open_target in H.
  replace (open_word FLW =? 0) with false in H by (vm_compute; reflexivity).
  replace (open_appendb FLW) with false in H by (vm_compute; reflexivity).
  replace (open_exclb FLW) with false in H by (vm_compute; reflexivity).
  destruct (open_res fs p FLW) as [k [j| |[|]|lb]|par nm|kn|pre| | |dp nm]; cbv iota beta in H; try discriminate H.
  - injection H as <- <- <-. split; [apply fs_ino_data_set_eq| reflexivity].
  - injection H as <- <- <-. split; [apply ino_data_create_eq| reflexivity].
Qed.

(** gz_reset of a write handle. *)
Lemma gz_reset_wr : forall (s3 : GSt) (g : G), g_mode g = GZ_WRITE ->
  SALL (gq s3) (gz_reset gops g)
    (fun g' s => gq s3 s /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_want g' = g_want g
                 /\ g_size g' = g_size g /\ g_direct g' = g_direct g /\ g_strategy g' = g_strategy g
                 /\ g_level g' = g_level g /\ g_reset g' = 0 /\ g_skip g' = 0 /\ g_err g' = Z_OK
                 /\ s_ain (g_strm g') = 0 /\ s_src (g_strm g') = s_src (g_strm g) /\ g_path g' = g_path g
                 /\ g_self g' = g_self g /\ g_again g' = 0).
Proof.
  (* zlib 1.4 (s2, 2026-11-12): the post gives [g_skip g' = 0] (was [g_seek g' = 0]: the writing entries test
     skip) and, APPENDED, [g_again g' = 0]; MgRDecomp's gkE tuple has 22 components (junk, again joined) *)
  intros s3 g Hm. unfold gz_reset. cbv zeta. cbn [gbind gret gr_opsMg gzopsMg].
  replace (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ) with false
    by (cbn [g_mode set_have set_past set_x]; rewrite Hm; reflexivity).  (* 1.4: gz_reset sets past first *)
  cbv iota.
  eapply SALL_bind; [apply gz_error_okE|]. intros g4. cbv beta. apply SALL_hypC. intros (Ek & Ee).
  unfold gkE in Ek.
  injection Ek as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22.
  apply SALL_ret. intros s Hs. split; [exact Hs|].
  cbn [g_mode g_fd g_want g_size g_direct g_strategy g_level g_reset g_skip g_again g_err g_strm g_path g_self set_ain
       set_pos set_x set_strm s_ain s_src].
  rewrite E3, E4, E7, E6, E10, E16, E15, E17, E18, Ee, E20, E5, E1, E22. cbn. repeat split.
Qed.

(**        m19 (#2049): the handle's fd holds what the write open binds ([GzSt.open_target]: a create makes the name,
    on a file it finds the open empties the inode), and the file system is the one the open leaves (was: [p] holds no
    bytes and every other path is kept, [fq p]); W1's fresh handle on the inode when the open binds a file. *)
Definition wopen_post (lvl : Z) (s0 : GSt) (r : option G) (s : GSt) : Prop :=
  (r = None /\ gq s0 s)
  \/ exists g en, r = Some g /\ g_level g = lvl /\ fd_lookup (gs_fds s0) (Z_to_bv 64 (g_fd g)) = None /\ 0 <= g_fd g
     /\ dq (g_fd g) s0 s /\ open_target (gs_fs s0) p FLW = Some (en, gs_fs s) /\ gfd s (g_fd g) = Some en
     /\ (forall i off, en = FdFileW i off -> fd_rangeb (g_fd g) = true -> wfresh i g s).

(** gzopen(path, mode) for writing. *)
Theorem gzopen_wr : forall (s0 : GSt) (mode : list Z) (pm : gzmode),
  parse_mode mode mode0 = Some pm -> wmode_ok pm ->
  SALL (gq s0) (gzopen gops path mode) (wopen_post (pm_level pm) s0).
Proof.
  intros s0 mode pm Hpm (Hm & Hd & Hc & Hx & Hn & Hst & _). unfold gzopen, gz_open. cbn [gbind gret gunr gr_opsMg gzopsMg].
  eapply SALL_bind; [apply g_malloc_gq|]. intros [p0|]; cbv iota.
  2:{ apply SALL_ret. intros s Hs. left. split; [reflexivity| exact Hs]. }
  rewrite Hpm. cbv iota. rewrite Hm, Hd, Hc, Hx, Hn.
  replace (GZ_WRITE =? GZ_NONE) with false by reflexivity.
  (* 1.4 (O4): the two refused pairs (READ with T, not READ with G), then direct as parsed *)
  replace (GZ_WRITE =? GZ_READ) with false by reflexivity.
  replace (0 =? 1) with false by reflexivity. replace (0 =? -1) with false by reflexivity.
  cbn [andb negb]. cbv iota zeta.
  eapply SALL_bind; [apply g_malloc_gq|]. intros [q|]; cbv iota.
  2:{ eapply SALL_bind; [apply g_free_gq|]. intros []. apply SALL_ret. intros s Hs. left. split; [reflexivity| exact Hs]. }
  replace (-1 =? -1) with true by reflexivity. cbv iota.  (* 1.4: gz_open tests fd == -1 *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gr_opsMg gzopsMg].
  replace (negb (Z.land (gz_oflag GZ_WRITE false false false) O_CLOEXEC =? 0)) with false by reflexivity.
  eapply SALL_bind with (Q := fun r s => match r with
      | inr _ => gq s0 s
      | inl fd' => exists s1, gq s0 s1 /\ 0 <= fd' /\ open_okb s1 p FLW = true
                              /\ fd_lookup (gs_fds s1) (Z_to_bv 64 fd') = None /\ s = open_ghost p FLW fd' s1
      end).
  { apply SALL_point. intros s1 Hq1.
    eapply SALL_bind; [apply open_gen_ok|].
    intros v. rewrite andb_false_r. cbv beta iota. apply SALL_or.
    - apply SALL_pure_l. intros Hneg. apply SALL_pure_l. intros Hf.
      apply SALL_bind_ret. apply SALL_ret. intros s ->. rewrite Hf. exact Hq1.
    - apply SALL_pure_l. intros Hv. apply SALL_pure_l. intros Hok. apply SALL_pure_l. intros Hfree.
      apply SALL_bind_ret. apply SALL_ret. intros s ->.
      replace (sys_failed v) with false by (symmetry; unfold sys_failed; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      exists s1. split; [exact Hq1| split; [exact Hv| split; [exact Hok| split; [exact Hfree| reflexivity]]]]. }
  intros [fd'|e]; cbv iota.
  2:{ eapply SALL_bind; [apply g_free_gq|]. intros []. eapply SALL_bind; [apply g_free_gq|]. intros [].
      apply SALL_ret. intros s Hs. left. split; [reflexivity| exact Hs]. }
  apply SALL_ex_pre. intros s1. apply SALL_pure_l. intros Hq1. apply SALL_pure_l. intros Hv.
  apply SALL_pure_l. intros Hok. apply SALL_pure_l. intros Hfree.
  set (s2 := open_ghost p FLW fd' s1).
  destruct (open_target (gs_fs s0) p FLW) as [[en fs2]|] eqn:HT;
    [| unfold open_okb in Hok; rewrite (proj2 Hq1), HT in Hok; discriminate Hok].
  assert (Gf2 : gfd s2 fd' = Some en).
  { unfold s2. rewrite open_ghost_fd. unfold open_entry. rewrite (proj2 Hq1), HT. reflexivity. }
  assert (Fs2 : gs_fs s2 = fs2).
  { unfold s2, open_ghost. cbn [gs_fs set_ghost]. unfold open_fs. rewrite (proj2 Hq1), HT. reflexivity. }
  assert (Dq2 : dq fd' s0 s2).
  { intros k Hk. unfold s2. rewrite (open_ghost_dq _ _ _ _ k Hk). rewrite (proj1 Hq1). reflexivity. }
  replace (GZ_WRITE =? GZ_APPEND) with false by reflexivity. cbv iota.
  apply SALL_bind_ret. cbv beta. cbn [g_mode]. replace (GZ_WRITE =? GZ_READ) with false by reflexivity. cbv iota.
  apply SALL_bind_ret. cbv beta.
  eapply SALL_bind.
  { eapply SALL_pre; [| apply (SALL_gq_stable (fun s => gs_fs s = fs2 /\ dq fd' s0 s /\ gfd s fd' = Some en))].
    - intros s ->. split; [exact Fs2| split; [exact Dq2| exact Gf2]].
    - intros s s' [E1 E2] (F1 & D1 & G1). split; [rewrite E2; exact F1|].
      split; [intros k Hk; rewrite E1; exact (D1 k Hk)| unfold gfd in *; rewrite E1; exact G1].
    - intros s3. apply gz_reset_wr. reflexivity. }
  intros g3. cbv beta. apply SALL_ret. intros s ((Fs & Dq & Gf) & Em & Efd & Ew & Esz & Edr & Est & Elv & Er & Esk & Ee
                                                   & Ea & Es & Epa & Ese & Eag).
  right. exists g3, en. cbn [g_fd g_mode g_want g_size g_direct g_strategy g_level g_strm s_src] in *.
  rewrite Efd. split; [reflexivity|]. split; [rewrite Elv; reflexivity|].
  split; [rewrite <- (proj1 Hq1); exact Hfree|]. split; [exact Hv|].
  split; [exact Dq|]. split; [rewrite Fs; exact HT|]. split; [exact Gf|].
  intros i off Een Hr. destruct (flw_target_w (gs_fs s0) i off fs2) as [Hdat ->]; [rewrite HT, Een; reflexivity|].
  unfold wfresh. rewrite Esz, Ew, Ea, Efd.
  split; [reflexivity|]. split; [reflexivity|].
  split; [unfold wmode; rewrite Em, Ee, Edr, Er, Esk; repeat split|].
  split; [reflexivity|].
  split; [unfold src_off; rewrite Es; cbn; lia|].
  split; [intros off E; rewrite Es in E; injection E as <-; unfold GZBUFSIZE; lia|].
  split; [exact Hr|].
  split; [split; [rewrite Gf, Een; reflexivity| split; [rewrite Fs, Hdat; reflexivity| unfold zlen; cbn; lia]]|].
  (* zlib 1.4 (s2): wfresh ends with [g_again g = 0] *)
  rewrite Est. split; [exact Hst| exact Eag].
Qed.

(** The harness's mode string parses to such a mode (the release harness: "wb", or "wb", a byte 1..9 that is not a
    digit character, and maybe a strategy letter; the level stays Z_DEFAULT_COMPRESSION). *)
Lemma mg_outmode_ok : forall d0 : Z,
  exists pm, parse_mode ([119; 98] ++
                         (if d0 mod 10 =? 0 then []
                          else [d0 mod 10] ++ (match d0 mod 4 with 1 => [102] | 2 => [104] | 3 => [82] | _ => [] end)))
                        mode0 = Some pm
             /\ wmode_ok pm.
Proof.
  intros d0.
  assert (H10 : d0 mod 10 = 0 \/ d0 mod 10 = 1 \/ d0 mod 10 = 2 \/ d0 mod 10 = 3 \/ d0 mod 10 = 4 \/ d0 mod 10 = 5
                \/ d0 mod 10 = 6 \/ d0 mod 10 = 7 \/ d0 mod 10 = 8 \/ d0 mod 10 = 9)
    by (pose proof (Z.mod_pos_bound d0 10 ltac:(lia)); lia).
  assert (H4 : d0 mod 4 = 0 \/ d0 mod 4 = 1 \/ d0 mod 4 = 2 \/ d0 mod 4 = 3)
    by (pose proof (Z.mod_pos_bound d0 4 ltac:(lia)); lia).
  destruct H10 as [E1|[E1|[E1|[E1|[E1|[E1|[E1|[E1|[E1|E1]]]]]]]]];
    destruct H4 as [E2|[E2|[E2|E2]]]; rewrite E1, E2;
    (eexists; split; [reflexivity|];
     split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
     cbn; unfold Z_FIXED, Z_FILTERED, Z_HUFFMAN_ONLY, Z_RLE, Z_DEFAULT_STRATEGY, Z_DEFAULT_COMPRESSION; lia).
Qed.

End WOpen.
