(** * MgU.GzInst.GzSegsBridge — the plain / UBSan segment bridge (       , H-ubsan U6 option (a), 2026-11-04; TL 02:36Z
      item 1,                02:43Z)

    The plain representation relations ([gr_zrd] = DInstance's [zrdf], [gr_zri] = IInstRSi's [zriPI]) carry
    [rw_cells psegs] inside, while U6_PREM's laws and contracts are at [usegs].  Two facts carry them across:
    - a memory fact's segments matter only where memory is undefined: [wview] / [mrd] read [m] first, so
      [keeps segs W m m'] does not depend on [segs] ([keeps_segs]), and neither does [rw_cells segs m A cs] on a block
      whose bytes [m] defines ([rw_cells_segs]; [rw_cells_defined] gives that from a block off the image's read-only
      bytes);
    - a frame law is a keep law: writes outside the footprint keep it ([keeps_of_munch]).
    So U6_PREM's five laws at [usegs] are the plain ones (GzModelsRSW / GzErrMgE at [psegs]): [grU_zrd_keep_law],
    [grU_zri_keep_law], [grU_zrdE_keep], [grU_zrd_frame], [grU_zri_frame].  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Frame Step Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS GzModelsRSW GzErrMgE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* Where memory is defined, the segments do not matter                       *)
(* ------------------------------------------------------------------------- *)

Lemma wview_ext : forall segs (m m' : mem) x, m' x = m x -> wview segs m' x = wview segs m x.
Proof. intros segs m m' x E. unfold wview. rewrite E. reflexivity. Qed.

Lemma wview_some : forall segs (m : mem) x b, m x = Some b -> wview segs m x = Some b.
Proof. intros segs m x b E. unfold wview. rewrite E. reflexivity. Qed.

Lemma mrd_some : forall segs (m : mem) x b, m x = Some b -> mrd segs m x = Some b.
Proof. intros segs m x b E. unfold mrd. rewrite E. reflexivity. Qed.

(** [keeps]: memory unchanged on the footprint, and so its write view (whatever the segments). *)
Lemma keeps_segs : forall s1 s2 W (m m' : mem), keeps s1 W m m' -> keeps s2 W m m'.
Proof.
  intros s1 s2 W m m' H x Hx. destruct (H x Hx) as [E _]. split; [exact E|].
  rewrite (wview_ext s2 m m' x E). exact (fun H0 => H0).
Qed.

(** A block whose bytes are all defined: [rw_cells] at any segments. *)
Lemma rw_cells_segs : forall s1 s2 (m : mem) A cs,
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> m (wa (A + i)) <> None) ->
  rw_cells s1 m A cs -> rw_cells s2 m A cs.
Proof.
  intros s1 s2 m A cs D [[Hwf (H0 & H1 & Hb)] (W0 & W1 & Hw)].
  pose proof (cells_bytes_length cs Hwf) as Hlen.
  split; [split; [exact Hwf|] |].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi.
    rewrite <- (Hb i Hi).
    assert (Hd : m (wa (A + Z.of_nat i)) <> None) by (apply D; lia).
    destruct (m (wa (A + Z.of_nat i))) as [b|] eqn:E; [| contradiction].
    rewrite (mrd_some s2 m _ b E), (mrd_some s1 m _ b E). reflexivity.
  - split; [exact W0|]. split; [exact W1|]. intros i Hi.
    assert (Hd : m (wa (A + i)) <> None) by (apply D; exact Hi).
    destruct (m (wa (A + i))) as [b|] eqn:E; [| contradiction].
    rewrite (wview_some s2 m _ b E). discriminate.
Qed.

(** A block of [rw_cells s1] off [s1]'s read-only bytes has all its bytes defined. *)
Lemma rw_cells_defined : forall s1 (m : mem) A cs,
  rw_cells s1 m A cs ->
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> seg_rom s1 (wa (A + i)) = None) ->
  forall i, 0 <= i < Z.of_nat (cells_size cs) -> m (wa (A + i)) <> None.
Proof.
  intros s1 m A cs [[Hwf (H0 & H1 & Hb)] _] Hro i Hi E.
  pose proof (cells_bytes_length cs Hwf) as Hlen.
  assert (Hi' : (Z.to_nat i < length (cells_bytes cs))%nat) by lia.
  pose proof (Hb (Z.to_nat i) Hi') as R. rewrite Z2Nat.id in R by lia.
  unfold mrd in R. rewrite E, (Hro i Hi) in R.
  destruct (nth_error (cells_bytes cs) (Z.to_nat i)) eqn:N; [discriminate|].
  apply nth_error_None in N. lia.
Qed.

(** The bridge itself, both ways, for a block off both images' read-only bytes. *)
Lemma rw_cells_psegs_usegs : forall (m : mem) A cs,
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> seg_rom psegs (wa (A + i)) = None) ->
  rw_cells psegs m A cs -> rw_cells usegs m A cs.
Proof. intros m A cs Hro H. exact (rw_cells_segs psegs usegs m A cs (rw_cells_defined psegs m A cs H Hro) H). Qed.

Lemma rw_cells_usegs_psegs : forall (m : mem) A cs,
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> seg_rom usegs (wa (A + i)) = None) ->
  rw_cells usegs m A cs -> rw_cells psegs m A cs.
Proof. intros m A cs Hro H. exact (rw_cells_segs usegs psegs m A cs (rw_cells_defined usegs m A cs H Hro) H). Qed.

(* ------------------------------------------------------------------------- *)
(* A frame law is a keep law                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma outside_of_disjoint : forall W lo n x, disjoint_from W lo n -> lo <= x < lo + n -> outside W x.
Proof.
  induction W as [|[a b] W IH]; intros lo n x HD Hx; cbn in *; [exact I|].
  destruct HD as [H1 H2]. split; [lia | exact (IH _ _ _ H2 Hx)].
Qed.

Lemma keeps_of_munch : forall segs W FP (m m' : mem), munch W m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) FP -> keeps segs FP m m'.
Proof.
  intros segs W FP m m' MU HD x Hx.
  assert (Ho : outside W (bv_unsigned x)).
  { induction FP as [|[lo hi] FP IH]; cbn [outside] in Hx; [exfalso; apply Hx; exact I|].
    apply Forall_cons_iff in HD as [HD1 HD2]. cbn [fst snd] in HD1.
    destruct (Z_le_gt_dec lo (bv_unsigned x)) as [L|L]; [destruct (Z_lt_ge_dec (bv_unsigned x) hi) as [R|R]|].
    - apply (outside_of_disjoint W lo (hi - lo)); [exact HD1 | lia].
    - apply IH; [exact HD2|]. intros Hout. apply Hx. split; [lia | exact Hout].
    - apply IH; [exact HD2|]. intros Hout. apply Hx. split; [lia | exact Hout]. }
  pose proof (MU x Ho) as E. split; [exact E|].
  rewrite (wview_ext segs m m' x E). exact (fun H0 => H0).
Qed.

(* ------------------------------------------------------------------------- *)
(* U6_PREM's five laws at usegs, from the plain ones                          *)
(* ------------------------------------------------------------------------- *)

Lemma grU_zrd_keep_law : zrd_keep_law usegs gaddr gr_zrd gr_dblocks.
Proof. intros b m m' S d Hz Hk. exact (grW_zrd_keep_law b m m' S d Hz (keeps_segs usegs psegs _ _ _ Hk)). Qed.

Lemma grU_zri_keep_law : zri_keep_law usegs gaddr gr_zri gr_iblocks.
Proof. intros m m' S i Hz Hk. exact (grW_zri_keep_law m m' S i Hz (keeps_segs usegs psegs _ _ _ Hk)). Qed.

Lemma grU_zrdE_keep : zrd_keep_law usegs gaddr gr_zrdE gr_dblocks.
Proof. intros b m m' S d Hz Hk. exact (grE_zrdE_keep b m m' S d Hz (keeps_segs usegs psegs _ _ _ Hk)). Qed.

Lemma grU_zrd_frame : forall b W (m m' : mem) S d, gr_zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_dblocks d)) -> gr_zrd b m' S d.
Proof.
  intros b W m m' S d Hz MU _ D1 D2.
  apply (grW_zrd_keep_law b m m' S d Hz).
  apply (keeps_of_munch psegs W _ m m' MU).
  constructor; [cbn [fst snd]; replace (S + ZSTREAM_SIZE - (S + ZSTREAM_PUB)) with (ZSTREAM_SIZE - ZSTREAM_PUB) by lia;
                exact D1 | exact D2].
Qed.

Lemma grU_zri_frame : forall W (m m' : mem) S i, gr_zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_iblocks i)) -> gr_zri m' S i.
Proof.
  intros W m m' S i Hz MU _ D1 D2.
  apply (grW_zri_keep_law m m' S i Hz).
  apply (keeps_of_munch psegs W _ m m' MU).
  constructor; [cbn [fst snd]; replace (S + ZSTREAM_SIZE - (S + ZSTREAM_PUB)) with (ZSTREAM_SIZE - ZSTREAM_PUB) by lia;
                exact D1 | exact D2].
Qed.
