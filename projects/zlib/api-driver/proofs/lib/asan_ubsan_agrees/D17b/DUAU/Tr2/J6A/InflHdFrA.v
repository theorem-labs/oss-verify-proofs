(*                           (                         , my share by          's handover                                   ;            MINE          ): this text is          's draft                                  byte for byte below this comment (statements and proofs unchanged,     ). RELABEL DATA CHECK (                  ): the numeric literals outside comments are: 140737488355328 = 2 ^ 47 (the stack ceiling, outside every image range); NO literal from image data. Image values only by AddrAU / AddrAUo names (addr-audit OK);      no T ABase / PenvA / ArmStmtA / SpineStmtA. Data objects byte-equal AU r2 vs 11-15 Both per          's dis compare (header below). *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                 (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (            has every changed line,              every number in the image's range). Comments below are the ASan text's and may name ASan numbers. *)
(*              (inflate() G6 the header layer, H4 piece (a),           ): frame facts of InflHdSA's record on the dsl
   ASan image, the twins of J6U/InflHd1's obuf6_agree / hrep6_agree. A buffer and the whole record survive a change
   (agree_out) outside the record's footprint and the struct's shadow, in memory that only grows. A buffer's ASan window
   (Callee6a.asan_win) is a write-permission fact on its shadow, so growth alone keeps it. client_not_shadow and
   shadow_rng_apart separate the record from the shadow ranges a walk writes. For H4's call tower and H1's loop.
   r2 (       , InflHdSA r2): obufA now states shz over a present buffer, so obufA_agree and hrepA6_agree also take the
   buffers' shadow apart from the change (obuf_shA / obufs_shA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** a buffer's ASan window in memory that only grows *)
Lemma asan_win_grow : forall M M' p n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win M p n -> (forall x, M x <> None -> M' x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win M' p n.
Proof.
  intros M M' p n (A & B & RLO & RHI & R1 & R2 & R3 & R4 & W) G.
  split; [exact A|]. split; [exact B|]. exists RLO, RHI.
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  unfold ShadowWrA.shw, Mem.wr_at in *. destruct W as (W0 & W1 & W).
  split; [exact W0|]. split; [exact W1|].
  intros i Hi. exact (ShadowKitA.wmono_grow s6a_segs M M' G _ (W i Hi)).
Qed.

(** r2: InflHdSA.obuf_shA where obufA states shz, i.e. for a non-empty buffer *)
Definition obuf_shA0 (F : list (Z * Z)) (p : Z) (o : option (list Z)) : Prop :=
  match o with
  | Some l => 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of p) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l)))
  | None => True
  end.

Lemma obuf_shA0_of : forall F p o, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_shA F p o -> obuf_shA0 F p o.
Proof. intros F p [l|] H; [intros _; exact H | exact I]. Qed.

(** a buffer across a change outside it and outside its shadow (InflHd1.obuf6_agree's twin; r2,          obufA's shz
    needs the shadow apart too) *)
Lemma obufA_agree : forall F M M' p o,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M p o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F M M' -> (forall x, M x <> None -> M' x <> None) ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA p o x) -> obuf_shA0 F p o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M' p o.
Proof.
  intros F M M' p [l|] H Hag Hg Hd Hs; [| exact I]. cbn [obufA obuf_inA obuf_shA0] in *.
  destruct H as (P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  split; [exact P0|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
  split; [exact P5|]. split.
  - eapply (cells_agree_out _ _ M M'); [exact Hag | | cbn; lia | lia | lia | exact P6].
    intros x Hx Hin. apply (Hd x Hin). lia.
  - split; [intros x Hx; apply Hg, P7, Hx|].
    split; [intros Hn; exact (asan_win_grow M M' p (zlength l) (P8 Hn) Hg)|].
    intros Hn. exact (shz_agree s6a_segs F M M' p (zlength l) ltac:(lia) Hn Hag (Hs Hn) (P9 Hn)).
Qed.

(** r2: the three non-empty buffers' shadow off a range list *)
Definition obufs_shA (F : list (Z * Z)) (hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hbufsA) (g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header) : Prop :=
  obuf_shA0 F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_x hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g) /\ obuf_shA0 F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_n hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g) /\ obuf_shA0 F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_c hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g).

(** r2: obuf_shA0 from its points: each point of a non-empty buffer's shadow is off the list *)
Lemma obuf_shA0_pts : forall F p o,
  (forall l, o = Some l -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l -> forall y, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of p <= y < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of p + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l)) ->
                                                      ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F y) -> obuf_shA0 F p o.
Proof. intros F p [l|] H; [exact (H l eq_refl) | exact I]. Qed.

(** the record across a change outside its footprint, the struct's shadow and (r2) the buffers' shadow
    (InflHd1.hrep6_agree's twin) *)
Lemma hrepA6_agree : forall F M M' H hb g,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F M M' -> (forall x, M x <> None -> M' x <> None) ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of H) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz H 80)) ->
  obufs_shA F hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M' H hb g.
Proof.
  intros F M M' H hb g HH Hag Hg Hd Hsh (Sx & Sn & Sc).
  destruct HH as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                  & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                  & Rdone & Bx & Bn & Bc).
  assert (DS : forall a n, H <= a -> a + n <= H + 80 -> disj_franges F a n).
  { intros a n A1 A2 x Hx Hin. apply (Hd x Hin). left. lia. }
  unfold hrepA6.
  split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
  split; [intros x Hx; apply Hg, Hmap, Hx|].
  split; [exact (shz0_agree s6a_segs F M M' H 80 Hag Hsh Hshz)|].
  repeat match goal with
         | |- cell _ _ _ _ _ /\ _ =>
             split; [eapply (cell_agree_out _ _ M M'); [exact Hag | apply DS; cbn; lia | lia | cbn; lia | eassumption]|]
         | |- (_ <= _ < _) /\ _ => split; [assumption|]
         end.
  split; [| split].
  - eapply obufA_agree; [eassumption | exact Hag | exact Hg | | exact Sx].
    intros x Hin Hb. apply (Hd x Hin). unfold hfpA6. right; left. exact Hb.
  - eapply obufA_agree; [eassumption | exact Hag | exact Hg | | exact Sn].
    intros x Hin Hb. apply (Hd x Hin). unfold hfpA6. right; right; left. exact Hb.
  - eapply obufA_agree; [eassumption | exact Hag | exact Hg | | exact Sc].
    intros x Hin Hb. apply (Hd x Hin). unfold hfpA6. right; right; right. exact Hb.
Qed.

(** the record's footprint shrinks along the loop (ZiHdKept.hrel: a buffer is kept at its length or cleared;
    InflHdLoop.hfp6_hrel's twin) *)
Lemma obuf_inA_kept : forall p o o' x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbuf_kept o o' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA p o' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA p o x.
Proof.
  intros p o [l'|] x K A; [| destruct A]. destruct K as (l & -> & E). cbn [obuf_inA] in *. unfold zlength in *.
  rewrite E in A. exact A.
Qed.

Lemma hfpA6_kept : forall H hb g g', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbufs_kept g g' -> forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x.
Proof.
  intros H hb g g' (KX & KN & KC & _) x [A|[A|[A|A]]];
    [left; exact A | right; left; exact (obuf_inA_kept _ _ _ _ KX A)
    | right; right; left; exact (obuf_inA_kept _ _ _ _ KN A) | right; right; right; exact (obuf_inA_kept _ _ _ _ KC A)].
Qed.

Lemma hshort_of_hrepA6 : forall M H hb g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hshort g.
Proof.
  intros M H hb g HR.
  destruct HR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X1 & X2 & X3).
  unfold ZiHdKept.hshort, ZiHdKept.bshort. split; [|split].
  - destruct (gzh_extra g) as [l|]; cbn [obufA] in X1 |- *; [|exact I].
    destruct X1 as (_ & _ & Z & _). unfold zlength in Z. lia.
  - destruct (gzh_name g) as [l|]; cbn [obufA] in X2 |- *; [|exact I].
    destruct X2 as (_ & _ & Z & _). unfold zlength in Z. lia.
  - destruct (gzh_comment g) as [l|]; cbn [obufA] in X3 |- *; [|exact I].
    destruct X3 as (_ & _ & Z & _). unfold zlength in Z. lia.
Qed.

Lemma hfpA6_hrel : forall M H hb g0 g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g0 g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M H hb g ->
  forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g0 x.
Proof.
  intros M H hb g0 g K HR. exact (hfpA6_kept H hb g0 g (ZiHdKept.hrel_short g0 g K (hshort_of_hrepA6 _ _ _ _ HR))).
Qed.

(** a byte of the record's footprint lies in a client range (the struct or a present buffer) *)
Lemma hfpA6_amem : forall M H hb g x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x -> exists a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng a n /\ a <= x < a + n.
Proof.
  intros M H hb g x HH Hx.
  destruct HH as (_ & _ & _ & _ & Ham & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & Bn & Bc).
  destruct Hx as [Hx|[Hx|[Hx|Hx]]].
  - exists H, 80. split; [exact Ham | exact Hx].
  - destruct (gzh_extra g) as [l|]; cbn [obufA obuf_inA] in Bx, Hx; [|contradiction].
    destruct Bx as (_ & _ & _ & _ & Bam & _). exists (hba_x hb), (zlength l). split; [exact Bam | exact Hx].
  - destruct (gzh_name g) as [l|]; cbn [obufA obuf_inA] in Bn, Hx; [|contradiction].
    destruct Bn as (_ & _ & _ & _ & Bam & _). exists (hba_n hb), (zlength l). split; [exact Bam | exact Hx].
  - destruct (gzh_comment g) as [l|]; cbn [obufA obuf_inA] in Bc, Hx; [|contradiction].
    destruct Bc as (_ & _ & _ & _ & Bam & _). exists (hba_c hb), (zlength l). split; [exact Bam | exact Hx].
Qed.

(** a point of a range list lies in one of its ranges *)
Lemma in_franges_In : forall F x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> exists a n, In (a, n) F /\ a <= x < a + n.
Proof.
  induction F as [|[a n] F IH]; intros x Hx; [destruct Hx|].
  destruct Hx as [Hx|Hx]; [exists a, n; split; [left; reflexivity | exact Hx]|].
  destruct (IH x Hx) as (a' & n' & Hi & Hr). exists a', n'. split; [right; exact Hi | exact Hr].
Qed.

(** a client address is never a shadow byte of a client range (LayoutA.shadow_apart the other way round) *)
Lemma client_not_shadow : forall a n b m x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng b m -> 0 < n -> b <= x < b + m ->
  ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz a n)).
Proof.
  intros a n b m x Ha Hb Hn Hx Hs. unfold nshz in Hs.
  rewrite Z2Nat.id in Hs by (unfold amem_rng in Ha; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                             Z.div_mod_to_equations; lia).
  unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs. change (2 ^ 47) with 140737488355328 in *.
  destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb]; Z.div_mod_to_equations; lia.
Qed.

(** the shadows of two apart ranges are apart when the later range starts on a granule *)
Lemma shadow_rng_apart : forall a n b m y, 0 <= a -> 0 <= b -> 0 < n -> 0 < m ->
  (a + n <= b /\ b mod 8 = 0 \/ b + m <= a /\ a mod 8 = 0) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a <= y < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz a n) -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of b <= y < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of b + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz b m)).
Proof.
  intros a n b m y Ha Hb Hn Hm Hab Hy Hy'. unfold nshz, shadow_of in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id in Hy' by (Z.div_mod_to_equations; lia).
  destruct Hab as [(A1 & A2)|(A1 & A2)]; Z.div_mod_to_equations; lia.
Qed.

(** r2: the shadows of two apart ranges are apart when the earlier range ends on a granule *)
Lemma shadow_rng_apart_end : forall a n b m y, 0 <= a -> 0 <= b -> 0 < n -> 0 < m -> a + n <= b -> (a + n) mod 8 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a <= y < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz a n) -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of b <= y < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of b + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz b m)).
Proof.
  intros a n b m y Ha Hb Hn Hm Hab Hal Hy Hy'. unfold nshz, shadow_of in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id in Hy' by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations; lia.
Qed.

(** r2: obufs_shA from one argument over any buffer of the record *)
Lemma obufs_shA_of : forall F M H hb g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M H hb g ->
  (forall p o, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M p o -> (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA p o x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x) -> obuf_shA0 F p o) ->
  obufs_shA F hb g.
Proof.
  intros F M H hb g HR K.
  destruct HR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & Bn & Bc).
  split; [exact (K _ _ Bx (fun x Hx => or_intror (or_introl Hx)))|].
  split; [exact (K _ _ Bn (fun x Hx => or_intror (or_intror (or_introl Hx))))|].
  exact (K _ _ Bc (fun x Hx => or_intror (or_intror (or_intror Hx)))).
Qed.

(** r2: a buffer's shadow is off any list of client ranges *)
Lemma obuf_shA0_client : forall F M p o, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M p o ->
  (forall y, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F y -> exists a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng a n /\ a <= y < a + n) -> obuf_shA0 F p o.
Proof.
  intros F M p [l|] B HF; [| exact I]. cbn [obufA obuf_shA0] in *. destruct B as (_ & _ & _ & _ & Bam & _).
  intros Hl y Hy Hin. destruct (HF y Hin) as (a & n & Ha & Hya).
  exact (client_not_shadow p (zlength l) a n y Bam Ha Hl Hya Hy).
Qed.
