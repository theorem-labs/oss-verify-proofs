(* SPDX-License-Identifier: MIT *)
(** * GzB.GzLookKitB — gz_look's model and handle lemmas for its contract on gzio's ASan image

    GzR.PLook's generic pieces, copied (that file needs plain's image): the handle gz_look builds ([gk_gb], plain's
    [pl_gb]), its gz_ok / gz_er / gz_rel (the last at [bsegs]), the allocation-list lemmas, and the fresh blocks.
    The model lemmas are implMA's: on ASan malloc never fails and inflateInit2_ succeeds (RtCalleesB.malloc_specA,
    and the inflate side's spec), so [gk_zcont] has no failure arm. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The model's bytes for a block: what memory holds there. *)
Lemma gk_gz_bytes_of : forall bs : list byte, gz_bytes (map (fun b => bv_unsigned b) bs) = bs.
Proof.
  intros bs. unfold gz_bytes. rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b.
  apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. apply Z.mod_small. apply bv_unsigned_in_range.
Qed.

Lemma gk_bytes_range : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map (fun b => bv_unsigned b) bs).
Proof.
  intros bs. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as H. unfold bv_modulus in H. cbn in H. lia.
Qed.

Lemma gk_forall_perm : forall {T} (P : T -> Prop) l l', Permutation l l' -> Forall P l -> Forall P l'.
Proof.
  intros T P l l' Hp H. rewrite Forall_forall in H |- *. intros x Hx. apply H.
  eapply Permutation_in; [apply Permutation_sym; exact Hp| exact Hx].
Qed.

Lemma gk_disj_perm : forall l l', Permutation l l' -> ivs_disjoint l -> ivs_disjoint l'.
Proof.
  intros l l' Hp. induction Hp as [| x l l' Hp IH | x y l | l l' l'' H1 IH1 H2 IH2]; cbn [ivs_disjoint].
  - tauto.
  - intros [Hx Hl]. split; [eapply gk_forall_perm; [exact Hp| exact Hx]| exact (IH Hl)].
  - intros [Hy [Hx Hl]]. inversion Hy as [|y' l0 Hyx Hyl]; subst. cbv beta in Hyx.
    split; [constructor; [cbv beta; lia| exact Hx]|]. split; [exact Hyl| exact Hl].
  - intros H. exact (IH2 (IH1 H)).
Qed.

Lemma gk_disj_app : forall l1 l2, ivs_disjoint l1 -> ivs_disjoint l2 ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) l1) l2 -> ivs_disjoint (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 H1 H2 H12; cbn [app ivs_disjoint] in *; [exact H2|].
  destruct H1 as [Ha H1]. split.
  - apply Forall_app. split; [exact Ha|]. rewrite Forall_forall in H12 |- *. intros b Hb. specialize (H12 b Hb).
    inversion H12 as [|? ? Hba _]; subst. cbv beta in Hba |- *. lia.
  - apply IH; [exact H1| exact H2|]. eapply Forall_impl; [|exact H12]. intros b Hb. inversion Hb; subst. assumption.
Qed.

Lemma gk_rw_cells_app : forall m A cs1 cs2,
  rw_cells bsegs m A cs1 -> rw_cells bsegs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells bsegs m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)].
  pose proof (cells_bytes_length cs1 W1) as L1.
  unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split; [split; [split; assumption|] |].
  - split; [exact B1|]. rewrite L1. exact B2.
  - split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

Lemma gk_cells_recast : forall m A cs cs', rw_cells bsegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells bsegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

(** The z_stream's private 64 bytes as gz_look writes them (zalloc, zfree, opaque among them). *)
Lemma gk_split64 : forall m a j, rw_cells bsegs m a [CB 64 j] ->
  exists zm zst za zf zo zr, rw_cells bsegs m a [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr].
Proof.
  intros m a j H. pose proof H as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _].
  exists (le_bytes_to_word (firstn 8 j)), (le_bytes_to_word (firstn 8 (skipn 8 j))),
         (le_bytes_to_word (firstn 8 (skipn 16 j))), (le_bytes_to_word (firstn 8 (skipn 24 j))),
         (le_bytes_to_word (firstn 8 (skipn 32 j))), (skipn 40 j).
  eapply gk_cells_recast; [exact H| |].
  - cbn [cells_wf cell_wf]. repeat split. rewrite length_skipn. lia.
  - cbn [cells_bytes cbytes]. rewrite !le8_le_bytes_to_word by (rewrite length_firstn, ?length_skipn; lia).
    rewrite !app_nil_r.
    replace (skipn 40 j) with (skipn 8 (skipn 32 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 32 j) with (skipn 8 (skipn 24 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 24 j) with (skipn 8 (skipn 16 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 16 j) with (skipn 8 (skipn 8 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    apply firstn_skipn.
Qed.

(** Client bytes an interceptor does not write ([RT_iface.rt_pres_ex]) keep their cells and arrays. *)
Lemma gk_pres_rw : forall (live : list (Z * Z)) (frames : list (Z * nat)) sp d n (m m' : mem) a cs,
  rt_pres_ex live frames sp d n m m' ->
  (forall x, a <= x < a + Z.of_nat (cells_size cs) -> aclient live frames sp x /\ ~ (d <= x < d + n)) ->
  rw_cells bsegs m a cs -> rw_cells bsegs m' a cs.
Proof.
  intros live frames sp d n m m' a cs HP HX H. apply (rw_cells_agree_nw bsegs m m' a cs H).
  intros w Hw. destruct (HX _ Hw) as [H1 H2]. exact (HP w H1 H2).
Qed.

Lemma gk_pres_u8 : forall (live : list (Z * Z)) (frames : list (Z * nat)) sp d n (m m' : mem) a bs,
  rt_pres_ex live frames sp d n m m' ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> aclient live frames sp x /\ ~ (d <= x < d + n)) ->
  u8arr bsegs m a bs -> u8arr bsegs m' a bs.
Proof.
  intros live frames sp d n m m' a bs HP HX [Hb Hw]. split.
  - apply (bytes_at_agree bsegs m m' a bs Hb). intros w Hw'. destruct (HX _ Hw') as [H1 H2]. exact (HP w H1 H2).
  - apply (wr_at_agree_nw bsegs m m' a _ Hw). intros w Hw'. destruct (HX _ Hw') as [H1 H2]. exact (HP w H1 H2).
Qed.

(** An array a write misses. *)
Lemma gk_u8_munch : forall W (m m' : mem) a bs, u8arr bsegs m a bs -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W a (Z.of_nat (length bs)) -> u8arr bsegs m' a bs.
Proof.
  intros W m m' a bs [Hb Hw] MU WM D.
  split; [exact (bytes_at_transport bsegs W m m' a bs Hb MU D)| exact (wr_at_transport bsegs m m' a _ Hw WM)].
Qed.

(** Three zero words written as 24 zero bytes, where the memory is writable. *)
Lemma gk_rw_zero3 : forall (m : mem) a, bytes_at bsegs m a (repeat (Z_to_bv 8 0) 24) -> wr_at bsegs m a 24 ->
  rw_cells bsegs m a [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].
Proof.
  intros m a Hb Hw. split; [split|].
  - cbn [cells_wf cell_wf]. repeat split.
  - change (cells_bytes [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])
      with (repeat (Z_to_bv 8 0) 24). exact Hb.
  - change (Z.of_nat (cells_size [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])) with 24. exact Hw.
Qed.

Section LookKit.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.

Local Notation implMA := (implMA bsegs node nstep obsF).

Lemma gk_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q c,
  implMA x s (fun a s' c' => implMA (f a) s' Q c') c -> implMA (gbind gops x f) s Q c.
Proof. intros A B x f s Q c H. rewrite gbind_mbind. exact (implMA_bindK nstep Hnobs x f s Q c H). Qed.

Lemma gk_gret : forall {A} (a : A) s Q c, Q a s c -> implMA (gret gops a) s Q c.
Proof. intros A a s Q c H. rewrite gret_mret. exact (implMA_retF nstep a s Q c H). Qed.

(** [gbind (gret a) k] is [k a] (stated with [k] abstract, so the conversion is cheap; plain's [pl_gbind_gret]). *)
Lemma gk_gbind_gret : forall {A B} (a : A) (k : A -> @M St B) s Q c,
  implMA (gbind gops (gret gops a) k) s Q c -> implMA (k a) s Q c.
Proof. intros A B a k s Q c H. rewrite gbind_mbind, gret_mret in H. exact H. Qed.

(** gz_look once the buffers exist, auto-detect (1.4, Gz/GzRead.gz_look: direct <> -1, junk <> 0): gz_avail, then
    return what it returned on an empty input (plain PlainE0/GzR/PLook's [pl_model_avail], under implMA). *)
Lemma gk_model_nz : forall (g : G) s (Q : G * Z -> St -> config -> Prop) c,
  g_size g <> 0 -> g_direct g <> -1 -> g_junk g <> 0 ->
  implMA (gz_avail gops gfuel g) s
    (fun z s' c' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ implMA (mret z) s' Q c') c ->
  implMA (gz_look gops gfuel g) s Q c.
Proof.
  intros g s Q c Hnz Hd Hj H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply gk_gbind. apply gk_gret. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  replace (g_direct g =? -1) with false by (symmetry; apply Z.eqb_neq; exact Hd).
  replace (g_junk g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hj). cbn [orb]. cbv beta iota.
  apply gk_gbind.
  eapply implMA_mono; [exact H|]. intros [ga ra] s' c' (Hr & Ha & Hk). cbn [fst snd] in Hr, Ha, Hk.
  cbv beta iota. destruct Hr as [Er|Er]; subst ra.
  - replace (0 =? -1) with false by reflexivity. cbv beta iota. rewrite Ha.
    replace (0 =? 0) with true by reflexivity. cbn [orb]. cbv beta iota.
    rewrite gret_mret. exact Hk.
  - replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    rewrite gret_mret. exact Hk.
Qed.

(** ... a later member (1.4: junk = 0), no input pending: gz_avail at the second site, then return what it returned
    on an empty input (plain's [pl_model_avail2]). *)
Lemma gk_model_avail2 : forall (g : G) s (Q : G * Z -> St -> config -> Prop) c,
  g_size g <> 0 -> g_junk g = 0 -> s_ain (g_strm g) = 0 ->
  implMA (gz_avail gops gfuel g) s
    (fun z s' c' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ implMA (mret z) s' Q c') c ->
  implMA (gz_look gops gfuel g) s Q c.
Proof.
  intros g s Q c Hnz Hj Eain H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply gk_gbind. apply gk_gret. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  rewrite Hj, Eain. replace (0 =? 0) with true by reflexivity. rewrite orb_true_r. cbn [andb]. cbv beta iota.
  apply gk_gbind. apply gk_gbind.
  eapply implMA_mono; [exact H|]. intros [ga ra] s' c' (Hr & Ha & Hk). cbn [fst snd] in Hr, Ha, Hk.
  cbv beta iota. destruct Hr as [Er|Er]; subst ra.
  - replace (0 =? -1) with false by reflexivity. cbv beta iota. rewrite Ha.
    replace (0 =? 0) with true by reflexivity. cbv beta iota.
    apply gk_gret. cbv beta iota. rewrite gret_mret. exact Hk.
  - replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    apply gk_gret. cbv beta iota. rewrite gret_mret. exact Hk.
Qed.

(** The handle once both buffers are allocated: [in], [out], [size = want], [avail_in = 0], [next_in = NULL]. *)
Definition gk_gb (g : G) (i o : ptr) (inb outb : list Z) : G :=
  set_src (SrcIn 0) (set_ain 0 (set_size (g_want g) (set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g)))).

(** What is left to show of gz_look with [size = 0] once both mallocs returned blocks (malloc never fails on ASan,
    inflateInit2_ succeeds: the other arms are [False]). *)
Definition gk_zcont (g : G) (pi po : option ptr) (s2 : St) (Q : G * Z -> St -> config -> Prop) (c2 : config) : Prop :=
  match pi, po with
  | Some i, Some o =>
      implMA (gfresh gops i (g_want g)) s2 (fun inb s3 c3 =>
        implMA (gfresh gops o (g_want g * 2)) s3 (fun outb s4 c4 =>
          implMA (gi_init2 gops) s4 (fun ri s5 c5 =>
            match ri with
            | inl is =>
                implMA (gz_avail gops gfuel (set_z (ZInf is) (gk_gb g i o inb outb))) s5
                  (fun z s' c' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0
                                  /\ implMA (mret z) s' Q c') c5
            | inr _ => False
            end) c4) c3) c2
  | _, _ => False
  end.

(** gz_look with [size = 0]: malloc twice, then [gk_zcont]. *)
Lemma gk_model_z : forall (g : G) s (Q : G * Z -> St -> config -> Prop) c,
  g_size g = 0 -> 0 < g_want g -> g_direct g <> -1 -> g_junk g <> 0 ->
  implMA (gmalloc gops (g_want g)) s (fun pi s1 c1 =>
    implMA (gmalloc gops (g_want g * 2)) s1 (fun po s2 c2 => gk_zcont g pi po s2 Q c2) c1) c ->
  implMA (gz_look gops gfuel g) s Q c.
Proof.
  intros g s Q c Hsz Hw Hd Hj H. unfold gz_look. rewrite Hsz. change (0 =? 0) with true. cbv beta iota.
  apply gk_gbind. apply gk_gbind.
  eapply implMA_mono; [exact H|]. intros pi s1 c1 H1. cbv beta.
  apply gk_gbind. eapply implMA_mono; [exact H1|]. intros po s2 c2 H2. cbv beta.
  unfold gk_zcont in H2.
  destruct pi as [i|]; destruct po as [o|]; cbv beta iota in H2 |- *; [| contradiction H2| contradiction H2|
                                                                       contradiction H2].
  apply gk_gbind. eapply implMA_mono; [exact H2|]. intros inb s3 c3 H3. cbv beta zeta.
  apply gk_gbind. eapply implMA_mono; [exact H3|]. intros outb s4 c4 H4. cbv beta zeta.
  apply gk_gbind. eapply implMA_mono; [exact H4|]. intros ri s5 c5 H5. cbv beta.
  destruct ri as [is|e]; cbv beta iota in H5 |- *; [| contradiction H5].
  apply gk_gret. cbv beta iota.
  pose proof (gk_model_nz (set_z (ZInf is) (gk_gb g i o inb outb)) s5 Q c5 ltac:(cbn; lia) ltac:(cbn; exact Hd)
                ltac:(cbn; exact Hj) H5) as HL.
  unfold gz_look in HL. replace (g_size (set_z (ZInf is) (gk_gb g i o inb outb)) =? 0) with false in HL
    by (symmetry; apply Z.eqb_neq; cbn; lia).
  (* plain PLook's [pl_model_z] route: [gbind (gret a) k] to [k a] with [k] abstract, then unfold the handle *)
  cbv beta iota in HL. apply gk_gbind_gret in HL. cbv beta iota in HL. unfold gk_gb in HL. exact HL.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handle gz_look builds, on an explicit record (cheap conversions)      *)
(* ------------------------------------------------------------------------- *)

(* 1.4's gz_state (Gz/GzDefs.gzst): [g_junk] after [g_direct], [g_again] after [g_how] (plain PLook's [pl_rec]). *)
Ltac gk_rec g :=
  destruct g as [gself gx gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast glevel
                 gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [gk_gb set_z set_size set_src set_ain set_out set_in set_strm g_self g_x g_mode g_fd g_path g_size g_want g_in
       g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg
       g_strm s_src s_ain s_nout s_aout s_z b_ptr b_data] in *.

Lemma gk_gen_ok_g1 : forall (g : G) i o inb outb is, gz_ok g -> g_size g = 0 -> g_mode g = GZ_READ ->
  0 < g_want g < 2 ^ 30 -> zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  gz_ok (set_z (ZInf is) (gk_gb g i o inb outb)).
Proof.
  intros g i o inb outb is H Hs Hm Hw Hi Ho. unfold gz_ok, out_live in *. gk_rec g. subst gsize.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  refine (conj H1 (conj _ (conj H3 (conj H4 (conj H5 (conj _ (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj _ (conj _
         (conj _ (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - intros _. rewrite Hm, Z.eqb_refl. cbv iota. lia.
  - intros _. rewrite Hm, Z.eqb_refl. cbv iota. lia.
Qed.

Lemma gk_gen_er_g1 : forall (g : G) i o inb outb is, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some g) -> g_mode g = GZ_READ -> x_have (g_x g) = 0 ->
  gz_er (Some (set_z (ZInf is) (gk_gb g i o inb outb))).
Proof.
  intros g i o inb outb is Hob H Hm Hh g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _ & H14 & H15).
  clear H. gk_rec g.
  refine (conj _ (conj H2 (conj eq_refl (conj H4 (conj _ (conj (or_intror eq_refl) (conj H7 (conj H8 (conj H9
         (conj _ (conj _ (conj H12 (conj Hob (conj H14 H15)))))))))))))).
  - destruct H1 as [E|(E1 & E2 & _)]; [left; exact E| right; split; [exact E1| split; [exact E2| lia]]].
  - intros Hc. exfalso. exact (Hc Hh).
  - intros Hc. exfalso. lia.
  - intros _. exists is. reflexivity.
Qed.

(** gz_look's handle keeps the position of the one it was given. *)
Lemma gk_same_pos_g1 : forall (g : G) i o inb outb is, same_pos g (set_z (ZInf is) (gk_gb g i o inb outb)).
Proof. intros g i o inb outb is. gk_rec g. exact (same_pos_refl _). Qed.

(** gz_look's handle's fields, stated on a variable handle (no computation on the record in a walk's context). *)
Lemma gk_g1_self : forall (g : G) i o inb outb is, g_self (set_z (ZInf is) (gk_gb g i o inb outb)) = g_self g.
Proof. reflexivity. Qed.
Lemma gk_g1_mode : forall (g : G) i o inb outb is, g_mode (set_z (ZInf is) (gk_gb g i o inb outb)) = g_mode g.
Proof. reflexivity. Qed.
Lemma gk_g1_fd : forall (g : G) i o inb outb is, g_fd (set_z (ZInf is) (gk_gb g i o inb outb)) = g_fd g.
Proof. reflexivity. Qed.
Lemma gk_g1_size : forall (g : G) i o inb outb is, g_size (set_z (ZInf is) (gk_gb g i o inb outb)) = g_want g.
Proof. reflexivity. Qed.

(** A fresh block: writable, its bytes. *)
Definition gk_blk (m : mem) (p : ptr) (n : Z) (bs : list byte) : Prop :=
  wr_at bsegs m (addr p) n /\ bytes_at bsegs m (addr p) bs.

Lemma gk_u8_blk : forall m p n bs, gk_blk m p n bs -> Z.of_nat (length bs) = n ->
  u8arr bsegs m (addr p) (gz_bytes (map (fun b => bv_unsigned b) bs)).
Proof. intros m p n bs [Hw Hb] Hl. rewrite gk_gz_bytes_of. split; [exact Hb| rewrite Hl; exact Hw]. Qed.

(** At gz_avail's call after inflateInit2 succeeded: the handle with both buffers and the inflate state. *)
Lemma gk_gen_rel_g1 : forall (g : G) i o bsi bso is m A nxt inp outp start skip ni no how eof past rst ao
    (pad0 pad1 p1' p2' : list byte),
  g_size g = 0 -> g_mode g = GZ_READ -> x_have (g_x g) = 0 ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  rw_cells bsegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                        (g_want g) (g_want g) (addr i) (addr o) (g_direct g) how start eof past (g_level g)
                        (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + GZ_OFF_STRM) is -> i_tin is = 0 -> i_tout is = 0 ->
  u8arr bsegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr bsegs m (addr p) (gz_bytes (bs ++ [0]))) ->
  gk_blk m i (g_want g) bsi -> gk_blk m o (g_want g * 2) bso ->
  ivs_disjoint (gz_fp addr dblocks iblocks
                  (set_z (ZInf is) (gk_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
    (gz_fp addr dblocks iblocks
       (set_z (ZInf is) (gk_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A
    (set_z (ZInf is) (gk_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
Proof.
  intros g i o bsi bso is m A nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2'
         Hs Hmd Hh Hf Hli Hlo GH ZS Hz Hti Hto Hp Hm [Hwi Hbi] [Hwo Hbo] Hd Hr.
  gk_rec g. subst gsize.
  exists nxt, (addr i), (addr o), start, skip, 0, no, 0, 0, how, eof, past, rst, ao, pad0, pad1, p1', p2'.
  split; [exact GH|]. split; [exact ZS|].
  split.
  { destruct Hf as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj _ (conj _ (conj _ (conj F4 (conj F5 (conj F6 (conj _ (conj _ _)))))))).
    - intros _. exists i. split; reflexivity.
    - intros _. exists o. split; reflexivity.
    - intros _ H. exfalso. exact (H Hmd Hh).
    - intros H. exfalso. apply H. reflexivity.
    - intros (_ & Hw & _). exfalso. cbn [g_mode] in Hw. rewrite Hmd in Hw. unfold GZ_READ, GZ_WRITE in Hw.
      discriminate Hw.
    - (* 1.4 gz_fields: a read handle *)
      intros Hw. exfalso. cbn [g_mode] in Hw. rewrite Hmd in Hw. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw. }
  split.
  { split.
    - intros _. exact (gk_u8_blk m i _ bsi (conj Hwi Hbi) Hli).
    - split.
      + intros _. exact (gk_u8_blk m o _ bso (conj Hwo Hbo) Hlo).
      + split; [intros H; exfalso; apply H; reflexivity|]. split; [exact Hp| exact Hm]. }
  split; [split; [exact Hz| split; symmetry; assumption]|].
  split; [exact Hd| exact Hr].
Qed.

(** The allocations gz_look's handle owns, from the entry handle's (no buffers, no stream state) and the two
    blocks and the inflate state's. *)
Lemma gk_perm_g1 : forall (g : G) pi po inb outb is, g_size g = 0 -> s_z (g_strm g) = ZNone -> 0 < g_want g ->
  zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  Permutation (((po, g_want g * 2) :: (pi, g_want g) :: owned dblocks iblocks (Some g)) ++ iblocks is)
              (gz_allocs dblocks iblocks (set_z (ZInf is) (gk_gb g pi po inb outb))).
Proof.
  intros g pi po inb outb is Hsz0 Ezn Hw Hi Ho.
  unfold owned, gz_allocs, gz_owned, z_allocs, buf_allocs, gk_gb.
  cbn [g_size g_in g_out b_ptr b_data g_strm s_z g_self g_path g_msg set_z set_src set_ain set_size set_out set_in
       set_strm].
  rewrite Hsz0, Ezn. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  change (0 =? 0) with true. cbv beta iota. cbn [app]. rewrite Hi, Ho, app_nil_r.
  eapply perm_trans; [apply perm_swap|]. eapply perm_trans; [apply perm_skip; apply perm_swap|]. apply perm_swap.
Qed.

End LookKit.
