(** * Mg3.MgRLoad — gz_load and gz_avail on a read fd, at minigzip's instance (       , minigzip S3, 2026-11-03)

    On a handle whose fd reads [F] at [off] ([MgRFile.rst]):
    - [gz_load_loop_ok]: GzRead's [gz_load] returns 0 and [F]'s next [min len (|F| - off)] bytes (lps answers every
      read of a read fd), setting [eof] or not, and moves the offset past them.  It never takes the error arm.
    - [gz_avail_0]: gz_avail with nothing pending ([avail_in = 0], as gz_look and gz_decomp call it) returns 0 with
      [F]'s next [k <= size] bytes pending at the start of [in]; only [in]'s bytes, [next_in], [avail_in] and [eof]
      change ([gkA]).  At [eof = 0], [k = min size (|F| - off)]. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgGzLemmas MgRFile.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma lsub_zlen_min : forall (l : list Z) off n, 0 <= off <= zlen l -> 0 <= n ->
  zlen (lsub l off n) = Z.min n (zlen l - off).
Proof. intros l off n H0 H1. unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia. Qed.

Lemma lsub_min : forall (l : list Z) off n, 0 <= off <= zlen l -> 0 <= n ->
  lsub l off n = lsub l off (Z.min n (zlen l - off)).
Proof.
  intros l off n H0 H1. unfold lsub, zlen in *.
  destruct (Z.le_ge_cases n (Z.of_nat (length l) - off)) as [H|H].
  - rewrite Z.min_l by lia. reflexivity.
  - rewrite Z.min_r by lia. rewrite !firstn_all2; [reflexivity| |]; rewrite length_skipn; lia.
Qed.

Lemma lsub_put0 : forall (l bs : list Z), zlen bs <= zlen l -> lsub (lput l 0 bs) 0 (zlen bs) = bs.
Proof.
  intros l bs H. unfold lsub, lput, zlen in *.
  replace (Z.to_nat 0) with O by reflexivity.
  rewrite firstn_O, skipn_O, app_nil_l, Nat2Z.id.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Lemma in_avail_0 : forall {ptr DS IS} (g : gzst ptr DS IS), s_ain (g_strm g) = 0 -> in_avail g = [].
Proof. intros ptr DS IS g E. unfold in_avail. rewrite E. destruct (s_src (g_strm g)); reflexivity. Qed.

(** A pure conjunct of the precondition. *)
Lemma SALL_pure_l : forall {A} (Inv : GSt -> Prop) (P : Prop) (m : @M GSt A) (Q : A -> GSt -> Prop),
  (P -> SALL Inv m Q) -> SALL (fun s => P /\ Inv s) m Q.
Proof. intros A Inv P m Q H s [HP Hs]. exact (H HP s Hs). Qed.

(** A fact every precondition state gives. *)
Lemma SALL_fact : forall {A} (Inv : GSt -> Prop) (P : Prop) (m : @M GSt A) (Q : A -> GSt -> Prop),
  (forall s, Inv s -> P) -> (P -> SALL Inv m Q) -> SALL Inv m Q.
Proof. intros A Inv P m Q HI H s Hs. exact (H (HI s Hs) s Hs). Qed.

Section RLoad.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Variable fd : Z.
(* #2049 (       m12): the read file is named by its inode (MgRFile m11) *)
Variable p : Fs.ino.
Variable F : list Z.

(** The fields gz_avail keeps: all but [in]'s bytes, [next_in], [avail_in] and [eof].  zlib 1.4 (s2, 2026-11-12):
    [junk] and [again] join the tuple ([again] is kept because gz_avail is called at [again = 0], see
    [gz_avail_0]). *)
Definition gkA (g : G) :=
  (g_self g, g_x g, g_mode g, g_fd g, g_path g, g_size g, g_want g, b_ptr (g_in g), g_out g, g_direct g, g_how g,
   g_start g, g_past g, g_level g, g_strategy g, g_reset g, g_skip g, g_seek g, g_err g, g_msg g,
   s_nout (g_strm g), s_aout (g_strm g), s_z (g_strm g), g_junk g, g_again g).

(** A handle whose [again] is already [v]. *)
Lemma set_again_same : forall (g : G) v, g_again g = v -> set_again v g = g.
Proof. intros g v E. destruct g. cbn in E. subst. reflexivity. Qed.

Lemma rst_off : forall s0 off s, rst fd p F s0 off s -> 0 <= off <= zlen F.
Proof. intros s0 off s [(_ & _ & H & _) _]. exact H. Qed.

(** gz_load's loop: [F]'s next bytes, up to [len] in all. *)
Theorem gz_load_loop_ok : forall (n : nat) (g : G) (len : Z) (acc : list Z) (s0 : GSt) (off : Z),
  g_fd g = fd -> zlen acc < len ->
  SALL (rst fd p F s0 off) (gz_load_loop gops n g len acc)
    (fun r s => snd r = 0 /\ snd (fst r) = acc ++ lsub F off (Z.min (len - zlen acc) (zlen F - off))
                /\ (fst (fst r) = g \/ fst (fst r) = set_eof 1 g)
                /\ rst fd p F s0 (off + Z.min (len - zlen acc) (zlen F - off)) s).
Proof.
  induction n as [|n IH]; intros g len acc s0 off Hfd Hl.
  - cbn [gz_load_loop]. apply SALL_unr.
  - apply (SALL_fact _ _ _ _ (rst_off s0 off)). intros Ho.
    cbn [gz_load_loop]. cbv zeta. cbn [gbind gret gr_opsMg gzopsMg]. rewrite Hfd.
    set (get := Z.min (len - zlen acc) GZ_MAXPUT).
    assert (Hg : get = Z.min (len - zlen acc) (2 ^ 30)) by reflexivity.
    assert (Hget : 0 < get <= 0x7ffff000) by (clearbody get; lia).
    eapply SALL_bind; [exact (c_read_rst_any vsnprintf s0 fd get p F off Hget)|].
    intros r. cbv beta. apply SALL_pure_l. intros ->. cbv iota.
    assert (Ebs : zlen (lsub F off get) = Z.min get (zlen F - off)) by (apply lsub_zlen_min; clearbody get; lia).
    destruct (zlen (lsub F off get)) as [|k|k] eqn:Ek; cbv iota zeta.
    + (* end of file *)
      apply SALL_ret. intros s' Hs'. cbn [fst snd].
      assert (EF : zlen F - off = 0) by (clearbody get; lia).
      rewrite EF. replace (Z.min (len - zlen acc) 0) with 0 by lia. rewrite lsub_zero, app_nil_r.
      split; [reflexivity| split; [reflexivity| split; [right; reflexivity| exact Hs']]].
    + (* k bytes *)
      assert (Eget : lsub F off get = lsub F off (Z.pos k)).
      { rewrite (lsub_min F off get) by (clearbody get; lia). f_equal. clearbody get. lia. }
      rewrite firstn_all2 by (unfold zlen in Ek; lia).
      destruct (zlen (acc ++ lsub F off get) <? len) eqn:Elt; cbv iota.
      * apply Z.ltb_lt in Elt.
        eapply SALL_mono; [exact (IH g len (acc ++ lsub F off get) s0 (off + Z.pos k) Hfd Elt)|].
        intros [[g' got] rc] s' (E1 & E2 & E3 & E4). cbn [fst snd] in *.
        rewrite zlen_app', Ek in E2, E4.
        assert (Em : Z.min (len - zlen acc) (zlen F - off)
                     = Z.pos k + Z.min (len - (zlen acc + Z.pos k)) (zlen F - (off + Z.pos k))).
        { rewrite zlen_app', Ek in Elt. clearbody get. lia. }
        rewrite Em. split; [exact E1|]. split; [| split; [exact E3|]].
        -- rewrite E2, <- app_assoc. f_equal. rewrite Eget. apply lsub_split; clearbody get; lia.
        -- replace (off + (Z.pos k + Z.min (len - (zlen acc + Z.pos k)) (zlen F - (off + Z.pos k))))
             with (off + Z.pos k + Z.min (len - (zlen acc + Z.pos k)) (zlen F - (off + Z.pos k))) by lia.
           exact E4.
      * apply Z.ltb_ge in Elt. rewrite zlen_app', Ek in Elt.
        apply SALL_ret. intros s' Hs'. cbn [fst snd].
        assert (Em : Z.min (len - zlen acc) (zlen F - off) = Z.pos k) by (clearbody get; lia).
        rewrite Em. split; [reflexivity|]. split; [| split; [left; reflexivity| exact Hs']].
        rewrite Eget. reflexivity.
    + clearbody get. lia.
Qed.

(** What gz_avail with nothing pending leaves: [F]'s next [k] bytes at the start of [in]. *)
Definition avail_post (g : G) (off k : Z) (g' : G) : Prop :=
  0 <= k <= g_size g /\ in_avail g' = lsub F off k /\ s_ain (g_strm g') = k
  /\ s_src (g_strm g') = SrcIn (src_off g') /\ 0 <= src_off g' /\ src_off g' + k <= zlen (b_data (g_in g'))
  /\ zlen (b_data (g_in g')) = zlen (b_data (g_in g)) /\ gkA g' = gkA g
  /\ (g_eof g = 0 -> k = Z.min (g_size g) (zlen F - off)).

(** gz_avail with nothing pending: [F]'s next [k] bytes at the start of [in]. *)
Theorem gz_avail_0 : forall (g : G) (s0 : GSt) (off : Z),
  g_fd g = fd -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> s_ain (g_strm g) = 0 ->
  0 < g_size g -> zlen (b_data (g_in g)) = g_size g -> 0 <= src_off g <= zlen (b_data (g_in g)) ->
  s_src (g_strm g) = SrcIn (src_off g) -> g_again g = 0 ->
  SALL (rst fd p F s0 off) (gz_avail gops gfuel g)
    (fun r s => snd r = 0 /\ exists k, avail_post g off k (fst r) /\ rst fd p F s0 (off + k) s).
Proof.
  intros g s0 off Hfd Herr Ha Hs Hl Ho Hsrc Hag.
  apply (SALL_fact _ _ _ _ (rst_off s0 off)). intros Hoff.
  unfold gz_avail.
  replace ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) with true by (destruct Herr as [-> | ->]; reflexivity).
  cbn [negb]. destruct (g_eof g =? 0) eqn:Ee; cbn [negb].
  2:{ cbn [gret gr_opsMg gzopsMg]. apply SALL_ret. intros s Hr. split; [reflexivity|]. exists 0.
      rewrite Z.add_0_r. cbn [fst]. split; [| exact Hr]. unfold avail_post. split; [lia|].
      rewrite lsub_zero, in_avail_0 by exact Ha.
      split; [reflexivity| split; [exact Ha| split; [exact Hsrc| split; [lia| split; [lia| split; [reflexivity| split; [reflexivity|]]]]]]].
      intros E. apply Z.eqb_neq in Ee. contradiction. }
  apply Z.eqb_eq in Ee. rewrite Ha. cbv zeta. cbn [negb Z.eqb]. rewrite Z.sub_0_r.
  cbn [gbind gret gr_opsMg gzopsMg]. unfold gz_load.
  (* zlib 1.4 (s2): gz_load clears [again] before its loop; the handle's [again] is 0 already *)
  rewrite (set_again_same g 0 Hag).
  eapply SALL_bind; [exact (gz_load_loop_ok gfuel g (g_size g) [] s0 off Hfd Hs)|].
  intros [[g2 got] rc]. cbv beta iota. cbn [fst snd]. replace (zlen (@nil Z)) with 0 by reflexivity.
  rewrite Z.sub_0_r. apply SALL_pure_l. intros ->. apply SALL_pure_l. intros Egot.
  cbn [app] in Egot. subst got. apply SALL_pure_l. intros Eg2. cbn [Z.eqb].
  set (k := Z.min (g_size g) (zlen F - off)).
  assert (Hk : 0 <= k <= g_size g) by (unfold k; lia).
  assert (Ezk : zlen (lsub F off k) = k) by (rewrite lsub_zlen_min by lia; unfold k; lia).
  assert (Eg2s : g_size g2 = g_size g /\ b_data (g_in g2) = b_data (g_in g) /\ gkA g2 = gkA g).
  { destruct Eg2 as [-> | ->]; (split; [reflexivity| split; reflexivity]). }
  destruct Eg2s as (Es2 & Ei2 & Ek2).
  apply SALL_ret. intros s Hr. cbn [fst snd]. split; [reflexivity|]. exists k.
  split; [| exact Hr]. unfold avail_post. split; [exact Hk|].
  unfold in_avail, src_off. cbn [g_strm set_src set_ain set_inb set_strm s_src s_ain g_in set_in b_data b_ptr].
  rewrite Ei2. rewrite zlen_lput by lia.
  split.
  { replace (0 + zlen (lsub F off k)) with (zlen (lsub F off k)) by lia. apply lsub_put0. lia. }
  split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [reflexivity|].
  split; [exact Ek2|]. intros _. reflexivity.
Qed.

(** gz_avail on a handle whose err is Z_MEM_ERROR: -1 at once. *)
Lemma gz_avail_mem : forall (Inv : GSt -> Prop) (g : G), g_err g = Z_MEM_ERROR ->
  SALL Inv (gz_avail gops gfuel g) (fun r s => r = (g, -1) /\ Inv s).
Proof.
  intros Inv g E. unfold gz_avail. rewrite E.
  replace ((Z_MEM_ERROR =? Z_OK) || (Z_MEM_ERROR =? Z_BUF_ERROR)) with false by reflexivity.
  cbn [negb gret gr_opsMg gzopsMg]. apply SALL_ret. intros s Hs. split; [reflexivity| exact Hs].
Qed.

Lemma gkA_inv : forall (g g' : G), gkA g' = gkA g ->
  g_x g' = g_x g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_size g' = g_size g /\ g_want g' = g_want g
  /\ g_out g' = g_out g /\ g_how g' = g_how g /\ g_skip g' = g_skip g /\ g_err g' = g_err g
  /\ s_nout (g_strm g') = s_nout (g_strm g) /\ s_aout (g_strm g') = s_aout (g_strm g)
  /\ s_z (g_strm g') = s_z (g_strm g) /\ g_direct g' = g_direct g /\ b_ptr (g_in g') = b_ptr (g_in g)
  /\ g_junk g' = g_junk g /\ g_again g' = g_again g.
Proof.
  (* zlib 1.4 (s2): the eighth conjunct is [g_skip] (1.3.1: [g_seek]; the reading entries test skip); [junk] and
     [again] APPENDED *)
  intros g g' H. unfold gkA in H.
  injection H as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25.
  repeat split; assumption.
Qed.

End RLoad.
