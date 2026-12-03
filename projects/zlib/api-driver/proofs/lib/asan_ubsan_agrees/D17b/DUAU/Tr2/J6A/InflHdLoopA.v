(*                           (                         , my share by          's handover                                   ;            MINE          ): this text is          's draft                                  byte for byte below this comment (statements and proofs unchanged,     ). RELABEL DATA CHECK (                  ): the numeric literals outside comments are: 112 = AddrAUo.osz_z_stream and 7176 = AddrAUo.osz_inflate_state (the AU layout file holds the same sizes); NO literal from image data. Image values only by AddrAU / AddrAUo names (addr-audit OK);      no T ABase / PenvA / ArmStmtA / SpineStmtA. Data objects byte-equal AU r2 vs 11-15 Both per          's dis compare (header below). *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               3 border Require(s) re-pointed at the twin's D17b/ texts, 31 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                   (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (            has every changed line,              every number in the image's range). Comments below are the ASan text's and may name ASan numbers. *)
(* H1 (          ,           ,          ): the inflate loop with the gz_header record at ca_hd v <> 0 on the dsl ASan
   image, g-residue's InflHdSA.hloop_stmtA, the twin of my                          over                 A step is a
   header arm (harm_stmtA) or a plain one (arm_stmtA, from the head-erased state; the record is outside its MFRAMEA, so
   hrepA6 holds across it: hrepA6_mframeA). The measure, pinvc and the mode order come from the model, as in U
   (J6U/InflHdLoop's model lemmas are reused as they are: pinvc_wl, srel_whd0, hstep_rel, dispatch_h_plain_hd, ...).
   The frame is over the final record (U's F3): the run carries CLRSA hb g0 g M, and MFRAMEAH_narrow trades the entry
   frame for the final one at the end.
   The ASan part: hrepA6 also holds the struct's shadow zero (shz0) and each buffer's ASan window. A window needs only
   growth (InflHdFrA.asan_win_grow). The struct's shadow is apart from every client range MFRAMEA lets change
   (client_not_shadow), from the callees' stack shadow (shadow_rng_apart) and from the scratch ranges (hctxA's last
   conjunct, the        ask).
   r2 (       , InflHdSA r2): a present buffer's shz is kept the same way as the struct's shadow, with hctxA's three
   obuf_shA conjuncts for the scratch ranges (hrepA6_mframeA, oclrA_step, hctxA_kept3). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateGarbBase InflateGarb InflateInv InflateInvKit InflateInvLoop InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InfcLoop InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdLoop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflHdOrd.   (* model lemmas, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflLoop6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ---- small facts ---- *)
Lemma in_franges_app : forall F G x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (F ++ G) x <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges G x.
Proof. induction F as [|[a n] F IH]; intros G x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto. Qed.

Lemma is_head_set : forall s h, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s h) = h.
Proof. intros [] h. reflexivity. Qed.

Lemma same_blocksA_head : forall s s' h, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA s s' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s' h).
Proof. intros s [] h E. exact E. Qed.

(* ---- the record's frame relations ---- *)
Lemma MFRAMEAH_of : forall v hb g p0 p1 M M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p0 p1 M M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g p0 p1 M M'.
Proof.
  intros v hb g p0 p1 M M' (A & B & Cc). split; [exact A|]. split; [exact B|].
  intros x N1 N2 N3 N4 N5 N6 N7 _ N9. exact (Cc x N1 N2 N3 N4 N5 N6 N7 N9).
Qed.

Lemma MFRAMEAH_trans : forall v hb g g1 p0 p1 p2 M0 M1 M2,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g p0 p1 M0 M1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g1 p1 p2 M1 M2 ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g1 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g p0 p2 M0 M2.
Proof.
  intros v hb g g1 p0 p1 p2 M0 M1 M2 (A1 & A2 & A3) (B1 & B2 & B3) Hfp. split; [lia|].
  split; [intros x Hx; apply B2, A2, Hx|].
  intros x N1 N2 N3 N4 N5 N6 N7 N8 N9.
  rewrite (B3 x N1 N2 N3 N4 N5 N6 ltac:(lia) (fun X => N8 (Hfp _ X)) N9).
  exact (A3 x N1 N2 N3 N4 N5 N6 ltac:(lia) N8 N9).
Qed.

Lemma MFRAMEAH_widen : forall v hb g g0 p0 p1 M M', (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g0 x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g p0 p1 M M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 p0 p1 M M'.
Proof.
  intros v hb g g0 p0 p1 M M' Hs (A & B & Cc). split; [exact A|]. split; [exact B|].
  intros x N1 N2 N3 N4 N5 N6 N7 N8 N9. exact (Cc x N1 N2 N3 N4 N5 N6 N7 (fun X => N8 (Hs _ X)) N9).
Qed.

(* ---- a buffer across a change that keeps its bytes; two records' bytes on one buffer (U's obuf6_eqon / _same) ---- *)
(* r2 (       , InflHdSA r2): obufA's shz needs the buffer's shadow bytes kept too *)
Lemma obufA_eqon : forall M M' p o, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M p o -> (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA p o (bv_unsigned x) -> M' x = M x) ->
  (forall x, M x <> None -> M' x <> None) ->
  (forall l, o = Some l -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l -> forall x : word,
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of p <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of p + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l)) -> M' x = M x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M' p o.
Proof.
  intros M M' p [l|] H He Hg Hs; [| exact I]. cbn [obufA obuf_inA] in *.
  destruct H as (P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  split; [exact P0|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
  split; [exact P5|]. split.
  - intros i Hi. specialize (P6 i Hi). unfold cell in *. rewrite <- P6.
    apply rdn_ext; rewrite u_zw_small by lia; [lia|]. intros x Hx. apply He. lia.
  - split; [intros x Hx; apply Hg, P7, Hx|].
    split; [intros Hn; exact (asan_win_grow M M' p (zlength l) (P8 Hn) Hg)|].
    intros Hn.
    apply (ShadowE1.shz_agree s6a_segs [(0, shadow_of p); (shadow_of p + Z.of_nat (nshz p (zlength l)), 2 ^ 64)] M M' p
             (zlength l) ltac:(lia) Hn); [| | exact (P9 Hn)].
    + intros x Hx. apply (Hs l eq_refl Hn x).
      pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. change (2 ^ Z.of_N 64) with (2 ^ 64) in Rx.
      assert (S0 : 0 <= shadow_of p).
      { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.div_pos p (2 ^ 3) ltac:(lia) ltac:(lia)).
        unfold SHB. lia. }
      destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of p)) as [L1|L1]; [exfalso; apply Hx; cbn; left; lia|].
      destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of p + Z.of_nat (nshz p (zlength l)))) as [L2|L2]; [lia|].
      exfalso; apply Hx; cbn; right; left; lia.
    + intros y Hy Hin. cbn in Hin. lia.
Qed.

Lemma obufA_same : forall M M' p l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M p (Some l) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M' p (Some l) ->
  forall x : word, p <= bv_unsigned x < p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l -> M' x = M x.
Proof.
  intros M M' p l (P0 & P1 & _ & _ & _ & _ & P6 & P7 & _) (_ & _ & _ & _ & _ & _ & Q6 & Q7 & _) x Hx.
  pose proof (P6 (bv_unsigned x - p) ltac:(lia)) as C1. pose proof (Q6 (bv_unsigned x - p) ltac:(lia)) as C2.
  replace (p + 1 * (bv_unsigned x - p)) with (bv_unsigned x) in C1, C2 by lia.
  unfold cell in C1, C2. cbn [rdn Z_to_le_bytes] in C1, C2. unfold zw in C1, C2. rewrite Z_to_bv_bv_unsigned in C1, C2.
  pose proof (P7 x Hx) as N1. pose proof (Q7 x Hx) as N2.
  destruct (M x) as [b|]; [| exfalso; exact (N1 eq_refl)]. destruct (M' x) as [b'|]; [| exfalso; exact (N2 eq_refl)].
  cbn in C1, C2. injection C1 as C1. injection C2 as C2. rewrite <- C2 in C1. congruence.
Qed.

Lemma hrepA6_obufs : forall M H hb g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M H hb g ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_x hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_n hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_c hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g).
Proof.
  intros M H hb g HR.
  destruct HR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X1 & X2 & X3).
  exact (conj X1 (conj X2 X3)).
Qed.

Lemma obufA_x_hfp : forall H hb g x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_x hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x.
Proof. intros H hb g x Hx. right; left; exact Hx. Qed.
Lemma obufA_n_hfp : forall H hb g x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_n hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x.
Proof. intros H hb g x Hx. right; right; left; exact Hx. Qed.
Lemma obufA_c_hfp : forall H hb g x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_c hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x.
Proof. intros H hb g x Hx. right; right; right; exact Hx. Qed.

Lemma obuf_inA_dec : forall p o x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA p o x \/ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA p o x.
Proof. intros p [l|] x; cbn; [lia | right; intros []]. Qed.
Lemma hfpA6_dec : forall H hb g x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x \/ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x.
Proof.
  intros H hb g x. unfold hfpA6.
  assert (Hs : H <= x < H + 80 \/ ~ (H <= x < H + 80)) by lia.
  destruct (obuf_inA_dec (hba_x hb) (gzh_extra g) x), (obuf_inA_dec (hba_n hb) (gzh_name g) x),
    (obuf_inA_dec (hba_c hb) (gzh_comment g) x); tauto.
Qed.

(* ---- hctxA along ZiHdKept.hrel: the buffers kept at their lengths or cleared, the caps unchanged ---- *)
Lemma sep_keptA : forall H p o o', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbuf_kept o o' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.sep H 80 (match o with Some _ => p | None => H end) (match o with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l | None => 0 end) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.sep H 80 (match o' with Some _ => p | None => H end) (match o' with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l | None => 0 end).
Proof.
  intros H p o [l'|] K S; cbv beta iota; [| unfold sep; lia].
  destruct K as (l & -> & E). cbv beta iota in S. unfold zlength in *. rewrite E. exact S.
Qed.

Lemma fit_keptA : forall o o' mx, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbuf_kept o o' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_fitA o mx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_fitA o' mx.
Proof.
  intros o [l'|] mx K F; [| exact I]. destruct K as (l & -> & E). cbn [obuf_fitA] in *. unfold zlength in *.
  rewrite E. exact F.
Qed.

Lemma osep_keptA : forall p o q o2 o' o2', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbuf_kept o o' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbuf_kept o2 o2' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_sepA p o q o2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_sepA p o' q o2'.
Proof.
  intros p o q o2 [l'|] [l2'|] K1 K2 S; cbn [obuf_sepA]; try exact I.
  destruct K1 as (l & -> & E1). destruct K2 as (l2 & -> & E2). cbn [obuf_sepA] in S. unfold zlength in *.
  rewrite E1, E2. exact S.
Qed.

Lemma obuf_rngA_kept : forall RNG p o o', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbuf_kept o o' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_rngA RNG p o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_rngA RNG p o'.
Proof.
  intros RNG p o [l'|] K R; [| exact I]. destruct K as (l & -> & E). cbn [obuf_rngA] in *. unfold zlength in *.
  rewrite E. exact R.
Qed.

Lemma obuf_shA_kept : forall F p o o', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbuf_kept o o' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_shA F p o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_shA F p o'.
Proof.
  intros F p o [l'|] K R; [| exact I]. destruct K as (l & -> & E). cbn [obuf_shA] in *. unfold zlength in *.
  rewrite E. exact R.
Qed.

Lemma hctxA_kept3 : forall v RNG hb g g', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbufs_kept g g' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g'.
Proof.
  intros v RNG hb g g' K (HF & S1 & S2 & S3 & F1 & F2 & F3 & P1 & P2 & P3 & R1 & R2 & O1 & O2 & O3 & SH & Q1 & Q2 & Q3).
  pose proof K as (KX & KN & KC & EX & EN & EC).
  unfold hctxA. rewrite EX, EN, EC.
  split; [intros x Hx; exact (HF x (hfpA6_kept _ hb g g' K x Hx))|].
  split; [exact (sep_keptA _ _ _ _ KX S1)|]. split; [exact (sep_keptA _ _ _ _ KN S2)|].
  split; [exact (sep_keptA _ _ _ _ KC S3)|].
  split; [exact (fit_keptA _ _ _ KX F1)|]. split; [exact (fit_keptA _ _ _ KN F2)|]. split; [exact (fit_keptA _ _ _ KC F3)|].
  split; [exact (osep_keptA _ _ _ _ _ _ KX KN P1)|]. split; [exact (osep_keptA _ _ _ _ _ _ KX KC P2)|].
  split; [exact (osep_keptA _ _ _ _ _ _ KN KC P3)|].
  split; [exact R1|]. split; [exact R2|].
  split; [exact (obuf_rngA_kept _ _ _ _ KX O1)|]. split; [exact (obuf_rngA_kept _ _ _ _ KN O2)|].
  split; [exact (obuf_rngA_kept _ _ _ _ KC O3)|]. split; [exact SH|].
  split; [exact (obuf_shA_kept _ _ _ _ KX Q1)|]. split; [exact (obuf_shA_kept _ _ _ _ KN Q2)|].
  exact (obuf_shA_kept _ _ _ _ KC Q3).
Qed.

Lemma hctxA_hrel : forall v RNG hb g0 g M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g0 g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g.
Proof.
  intros v RNG hb g0 g M HC K HR.
  exact (hctxA_kept3 v RNG hb g0 g (ZiHdKept.hrel_short g0 g K (hshort_of_hrepA6 _ _ _ _ HR)) HC).
Qed.

(** a buffer of g0 that g no longer has is outside g's footprint *)
Lemma hfpA6_gone_x : forall v RNG hb g0 g M x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g0 g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_x hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g0) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g = None -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g x.
Proof.
  intros v RNG hb g0 g M x (_ & S1 & _ & _ & _ & _ & _ & P1 & P2 & _) K HR Hx E Hf.
  destruct (ZiHdKept.hrel_short g0 g K (hshort_of_hrepA6 _ _ _ _ HR)) as (_ & KN & KC & _).
  destruct (gzh_extra g0) as [l|] eqn:E0; cbn in Hx, S1; [| contradiction]. unfold sep in S1.
  destruct Hf as [A | [A | [A | A]]]; [lia | rewrite E in A; exact A | |].
  - pose proof (obuf_inA_kept _ _ _ _ KN A) as A0.
    destruct (gzh_name g0) as [ln|]; cbn in A0, P1; [unfold sep in P1; lia | exact A0].
  - pose proof (obuf_inA_kept _ _ _ _ KC A) as A0.
    destruct (gzh_comment g0) as [lc|]; cbn in A0, P2; [unfold sep in P2; lia | exact A0].
Qed.
Lemma hfpA6_gone_n : forall v RNG hb g0 g M x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g0 g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_n hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g0) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g = None -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g x.
Proof.
  intros v RNG hb g0 g M x (_ & _ & S2 & _ & _ & _ & _ & P1 & _ & P3 & _) K HR Hx E Hf.
  destruct (ZiHdKept.hrel_short g0 g K (hshort_of_hrepA6 _ _ _ _ HR)) as (KX & _ & KC & _).
  destruct (gzh_name g0) as [l|] eqn:E0; cbn in Hx, S2; [| contradiction]. unfold sep in S2.
  destruct Hf as [A | [A | [A | A]]]; [lia | | rewrite E in A; exact A |].
  - pose proof (obuf_inA_kept _ _ _ _ KX A) as A0.
    destruct (gzh_extra g0) as [lx|]; cbn in A0, P1; [unfold sep in P1; lia | exact A0].
  - pose proof (obuf_inA_kept _ _ _ _ KC A) as A0.
    destruct (gzh_comment g0) as [lc|]; cbn in A0, P3; [unfold sep in P3; lia | exact A0].
Qed.
Lemma hfpA6_gone_c : forall v RNG hb g0 g M x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g0 g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_c hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g0) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g = None -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g x.
Proof.
  intros v RNG hb g0 g M x (_ & _ & _ & S3 & _ & _ & _ & _ & P2 & P3 & _) K HR Hx E Hf.
  destruct (ZiHdKept.hrel_short g0 g K (hshort_of_hrepA6 _ _ _ _ HR)) as (KX & KN & _ & _).
  destruct (gzh_comment g0) as [l|] eqn:E0; cbn in Hx, S3; [| contradiction]. unfold sep in S3.
  destruct Hf as [A | [A | [A | A]]]; [lia | | | rewrite E in A; exact A].
  - pose proof (obuf_inA_kept _ _ _ _ KX A) as A0.
    destruct (gzh_extra g0) as [lx|]; cbn in A0, P2; [unfold sep in P2; lia | exact A0].
  - pose proof (obuf_inA_kept _ _ _ _ KN A) as A0.
    destruct (gzh_name g0) as [ln|]; cbn in A0, P3; [unfold sep in P3; lia | exact A0].
Qed.

(** CLRSA without a cleared buffer *)
Lemma CLRSA_noclr : forall hb g g' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR g g' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g g' M'.
Proof.
  intros hb g g' M' (Nx & Nn & Nc). unfold CLRSA, oclrA.
  split; [| split];
    [ destruct (gzh_extra g') eqn:E; [exact I | rewrite (Nx eq_refl); exact I]
    | destruct (gzh_name g') eqn:E; [exact I | rewrite (Nn eq_refl); exact I]
    | destruct (gzh_comment g') eqn:E; [exact I | rewrite (Nc eq_refl); exact I] ].
Qed.

(** the frame over the entry record, narrowed to the final one (U's F3) *)
Lemma MFRAMEAH_narrow : forall v hb g0 g' p0 p1 M M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g0 g' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 p0 p1 M M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g0 g' M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g' p0 p1 M M'.
Proof.
  intros v hb g0 g' p0 p1 M M' HR0 K HR' (A1 & A2 & A3) (Cx & Cn & Cc).
  split; [exact A1|]. split; [exact A2|].
  intros x N1 N2 N3 N4 N5 N6 N7 N8 N9.
  destruct (hfpA6_dec (ca_hd v) hb g0 (bv_unsigned x)) as [Hin | Hout]; [| exact (A3 x N1 N2 N3 N4 N5 N6 N7 Hout N9)].
  destruct (ZiHdKept.hrel_short g0 g' K (hshort_of_hrepA6 _ _ _ _ HR')) as (KX & KN & KC & _).
  pose proof (hrepA6_obufs M _ hb g0 HR0) as (Bx & Bn & Bc).
  destruct Hin as [S | [S | [S | S]]].
  - exfalso. apply N8. left. exact S.
  - destruct (gzh_extra g') as [l'|] eqn:E'.
    + exfalso. apply N8. right; left. rewrite E'. destruct KX as (l & E0 & EL). rewrite E0 in S. cbn in S |- *.
      unfold zlength in *. lia.
    + cbn [oclrA] in Cx. destruct (gzh_extra g0) as [l|] eqn:E0; [| cbn in S; contradiction].
      exact (obufA_same M M' (hba_x hb) l Bx Cx x S).
  - destruct (gzh_name g') as [l'|] eqn:E'.
    + exfalso. apply N8. right; right; left. rewrite E'. destruct KN as (l & E0 & EL). rewrite E0 in S. cbn in S |- *.
      unfold zlength in *. lia.
    + cbn [oclrA] in Cn. destruct (gzh_name g0) as [l|] eqn:E0; [| cbn in S; contradiction].
      exact (obufA_same M M' (hba_n hb) l Bn Cn x S).
  - destruct (gzh_comment g') as [l'|] eqn:E'.
    + exfalso. apply N8. right; right; right. rewrite E'. destruct KC as (l & E0 & EL). rewrite E0 in S.
      cbn in S |- *. unfold zlength in *. lia.
    + cbn [oclrA] in Cc. destruct (gzh_comment g0) as [l|] eqn:E0; [| cbn in S; contradiction].
      exact (obufA_same M M' (hba_c hb) l Bc Cc x S).
Qed.

(* ---- the record across an arm's MFRAMEA, and the buffers cleared so far across a step ---- *)
Section Fr.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v).
  Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).

  (** MFRAMEA's change set as ranges *)
  Definition mfA_F (p0 p1 : Z) : list (Z * Z) :=
    [(FA, sp - FA); (NF + 32, 4); (CS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of CS, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz CS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK)); (S, 7176); (ZP, 112);
     (P0 + p0, p1 - p0)] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_SCR v.

  Lemma MFRAMEA_agree : forall p0 p1 M M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p0 p1 M M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (mfA_F p0 p1) M M'.
  Proof.
    intros p0 p1 M M' (Hp & Hg & HE) x Hx. unfold mfA_F in Hx. rewrite in_franges_app in Hx. cbn [in_franges] in Hx.
    apply HE.
    - intros Y. apply Hx. left. left. lia.
    - intros Y. apply Hx. left. right. left. lia.
    - intros Y. apply Hx. left. do 2 right. left. lia.
    - intros Y. apply Hx. left. do 3 right. left. lia.
    - intros Y. apply Hx. left. do 4 right. left. lia.
    - intros Y. apply Hx. left. do 5 right. left. lia.
    - intros Y. apply Hx. left. do 6 right. left. lia.
    - left. intros Y. apply Hx. right. exact Y.
  Qed.

  (** hrepA6 across an arm's MFRAMEA run (U's hrep6_mframe) *)
  Lemma hrepA6_mframeA : forall RNG hb g p0 p1 M M',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g -> 0 <= p0 -> p1 <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p0 p1 M M' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g.
  Proof.
    intros RNG hb g p0 p1 M M' HC HR H0 H1 HF. pose proof HF as (Hp & Hg & _).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _ & Am_P & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    destruct HC as (HCf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSCR & Shx & Shn & Shc).
    pose proof HR as (Hh0 & Hhal & Hh80 & _ & Ham & _).
    assert (HB : ca_hd v + 80 <= CS).
    { destruct (HCf (ca_hd v + 79) ltac:(left; lia)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L). lia. }
    assert (CS8 : CS mod 8 = 0) by (unfold IA_CSTK; clear - CC3; Z.div_mod_to_equations; lia).
    apply (hrepA6_agree _ M M' (ca_hd v) hb g HR (MFRAMEA_agree p0 p1 M M' HF) Hg).
    - intros x Hin Hfp. destruct (HCf x Hfp) as (N1 & N2 & N3 & N4 & N5 & _ & N7 & _ & N9 & _).
      unfold mfA_F in Hin. rewrite in_franges_app in Hin. destruct Hin as [Hin | Hin]; [| exact (N9 Hin)].
      cbn [in_franges] in Hin.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]].
      + apply N1. lia.
      + apply N2. unfold IA_NFR. lia.
      + apply N3. lia.
      + destruct (hfpA6_amem M _ hb g x HR Hfp) as (a & n & Ha & Hx).
        exact (client_not_shadow CS IA_CSTK a n x Am_C Ha ltac:(unfold IA_CSTK; lia) Hx Hin).
      + apply N4. lia.
      + apply N5. lia.
      + apply N7. lia.
    - intros y Hy Hin. unfold mfA_F in Hin. rewrite in_franges_app in Hin.
      destruct Hin as [Hin | Hin]; [| exact (HSCR y Hy Hin)].
      cbn [in_franges] in Hin.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]].
      + exact (client_not_shadow (ca_hd v) 80 FA (sp - FA) y Ham Am_F ltac:(lia) Hin Hy).
      + exact (client_not_shadow (ca_hd v) 80 NF IA_NFR y Ham Am_N ltac:(lia) ltac:(unfold IA_NFR; lia) Hy).
      + exact (client_not_shadow (ca_hd v) 80 CS IA_CSTK y Ham Am_C ltac:(lia) Hin Hy).
      + exact (shadow_rng_apart (ca_hd v) 80 CS IA_CSTK y ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold IA_CSTK; lia)
                 (or_introl (conj HB CS8)) Hy Hin).
      + exact (client_not_shadow (ca_hd v) 80 S 7176 y Ham Am_S ltac:(lia) Hin Hy).
      + exact (client_not_shadow (ca_hd v) 80 ZP 112 y Ham Am_Z ltac:(lia) Hin Hy).
      + assert (NO0 : 0 < NO) by lia.
        exact (client_not_shadow (ca_hd v) 80 P0 NO y Ham (Am_P NO0) ltac:(lia) ltac:(lia) Hy).
    - (* r2: the buffers' shadow, off every client range MFRAMEA changes, off the callees' stack shadow (every buffer
         byte lies below CS) and off the scratch ranges (hctxA's r2 conjuncts) *)
      assert (SB : forall p o, obufA M p o -> (forall x, obuf_inA p o x -> hfpA6 (ca_hd v) hb g x) ->
                   obuf_shA (ca_SCR v) p o -> obuf_shA0 (mfA_F p0 p1) p o).
      { intros p [l|] Bo Hin Hs; [| exact I]. cbn [obufA obuf_inA obuf_shA obuf_shA0] in *.
        destruct Bo as (Bp0 & _ & _ & _ & Bam & _).
        intros Hl y Hy Hf. unfold mfA_F in Hf. rewrite in_franges_app in Hf.
        destruct Hf as [Hf | Hf]; [| exact (Hs y Hy Hf)].
        assert (HBe : p + zlength l <= CS).
        { destruct (HCf (p + zlength l - 1) (Hin (p + zlength l - 1) ltac:(lia))) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L).
          lia. }
        cbn [in_franges] in Hf.
        destruct Hf as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[]]]]]]]].
        + exact (client_not_shadow p (zlength l) FA (sp - FA) y Bam Am_F Hl Hf Hy).
        + exact (client_not_shadow p (zlength l) NF IA_NFR y Bam Am_N Hl ltac:(unfold IA_NFR; lia) Hy).
        + exact (client_not_shadow p (zlength l) CS IA_CSTK y Bam Am_C Hl Hf Hy).
        + exact (shadow_rng_apart p (zlength l) CS IA_CSTK y ltac:(lia) ltac:(lia) Hl ltac:(unfold IA_CSTK; lia)
                   (or_introl (conj HBe CS8)) Hy Hf).
        + exact (client_not_shadow p (zlength l) S 7176 y Bam Am_S Hl Hf Hy).
        + exact (client_not_shadow p (zlength l) ZP 112 y Bam Am_Z Hl Hf Hy).
        + assert (NO0 : 0 < NO) by lia.
          exact (client_not_shadow p (zlength l) P0 NO y Bam (Am_P NO0) Hl ltac:(lia) Hy). }
      pose proof (hrepA6_obufs M _ hb g HR) as (Bx & Bn & Bc).
      split; [exact (SB _ _ Bx (obufA_x_hfp _ hb g) Shx)|].
      split; [exact (SB _ _ Bn (obufA_n_hfp _ hb g) Shn) | exact (SB _ _ Bc (obufA_c_hfp _ hb g) Shc)].
  Qed.

  (** one buffer across one step: cleared before (its entry bytes kept so far, outside the step's footprint), or
      cleared by this step (it held its entry bytes, which the step keeps) *)
  Lemma oclrA_step : forall RNG hb g0 g M M2 put0 put1 p o0 o o1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 -> (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA p o0 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g0 x) ->
    (o = None -> forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_inA p o0 x -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g x) ->
    0 <= put0 -> put1 <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g put0 put1 M M2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.oclrA M p o0 o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.oclrA M2 p o o1 -> (o <> None -> o1 = None -> o = o0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obuf_shA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_SCR v) p o0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.oclrA M2 p o0 o1.
  Proof.
    intros RNG hb g0 g M M2 put0 put1 p o0 o o1 HC Hin Hgone Q0 Q1 HF IH ST CE HR Hsh.
    destruct o1 as [l1|]; [exact I|]. cbn [oclrA] in ST |- *.
    destruct o as [l|].
    - rewrite <- (CE ltac:(discriminate) eq_refl). exact ST.
    - cbn [oclrA] in IH. destruct HF as (_ & Hg & HE). destruct HC as (HCf & _).
      pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _ & Am_P & _).
      pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
      assert (CS8 : CS mod 8 = 0) by (unfold IA_CSTK; clear - CC3; Z.div_mod_to_equations; lia).
      apply (obufA_eqon M M2 p o0 IH); [| exact Hg |].
      + intros x Hx.
        destruct (HCf _ (Hin _ Hx)) as (N1 & N2 & N3 & N4 & N5 & _ & N7 & _ & N9 & _).
        destruct o0 as [l0|]; [| destruct Hx].
        pose proof IH as (_ & _ & _ & _ & Am & _).
        apply HE.
        * exact N1.
        * intros Y. apply N2. unfold IA_NFR. lia.
        * exact N3.
        * cbn [obuf_inA] in Hx.
          exact (client_not_shadow CS IA_CSTK p (zlength l0) (bv_unsigned x) Am_C Am ltac:(unfold IA_CSTK; lia) Hx).
        * exact N4.
        * exact N5.
        * intros Y. apply N7. lia.
        * exact (Hgone eq_refl _ Hx).
        * left. exact N9.
      + (* r2 (       , InflHdSA r2): the buffer's shadow bytes, off every range the step may change *)
        intros l0 E0 Hl x Hx. subst o0. cbn [obuf_shA] in Hsh.
        pose proof IH as (Bp0 & _ & _ & _ & Am & _).
        assert (HBe : p + zlength l0 <= CS).
        { destruct (HCf _ (Hin (p + zlength l0 - 1) ltac:(cbn [obuf_inA]; lia)))
            as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L). lia. }
        apply HE.
        * intros Y. exact (client_not_shadow p (zlength l0) FA (sp - FA) (bv_unsigned x) Am Am_F Hl ltac:(lia) Hx).
        * intros Y.
          exact (client_not_shadow p (zlength l0) NF IA_NFR (bv_unsigned x) Am Am_N Hl ltac:(unfold IA_NFR; lia) Hx).
        * intros Y. exact (client_not_shadow p (zlength l0) CS IA_CSTK (bv_unsigned x) Am Am_C Hl ltac:(lia) Hx).
        * intros Y. exact (shadow_rng_apart p (zlength l0) CS IA_CSTK _ ltac:(lia) ltac:(lia) Hl
                             ltac:(unfold IA_CSTK; lia) (or_introl (conj HBe CS8)) Hx Y).
        * intros Y. exact (client_not_shadow p (zlength l0) S 7176 _ Am Am_S Hl Y Hx).
        * intros Y. exact (client_not_shadow p (zlength l0) ZP 112 _ Am Am_Z Hl Y Hx).
        * intros Y. assert (NO0 : 0 < NO) by lia.
          exact (client_not_shadow p (zlength l0) P0 NO (bv_unsigned x) Am (Am_P NO0) Hl ltac:(lia) Hx).
        * intros Y. destruct (hfpA6_amem M _ hb g _ HR Y) as (a & n & Ha & Hu).
          exact (client_not_shadow p (zlength l0) a n _ Am Ha Hl Hu Hx).
        * left. exact (Hsh _ Hx).
  Qed.

  Lemma CLRSA_step : forall RNG hb g0 g g1 M M2 put0 put1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g0 g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g -> 0 <= put0 -> put1 <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g put0 put1 M M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g0 g M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g g1 M2 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g1 = None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g0) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g1 = None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g0) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g1 = None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g0 g1 M2.
  Proof.
    intros RNG hb g0 g g1 M M2 put0 put1 HC K HR Q0 Q1 HF (Ix & In & Ic) (Sx & Sn & Sc) Ex En Ec.
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Shx & Shn & Shc).
    split; [| split].
    - refine (oclrA_step RNG hb g0 g M M2 put0 put1 _ _ _ _ HC (obufA_x_hfp _ hb g0) _ Q0 Q1 HF Ix Sx Ex HR Shx).
      intros E x Hx. exact (hfpA6_gone_x v RNG hb g0 g M x HC K HR Hx E).
    - refine (oclrA_step RNG hb g0 g M M2 put0 put1 _ _ _ _ HC (obufA_n_hfp _ hb g0) _ Q0 Q1 HF In Sn En HR Shn).
      intros E x Hx. exact (hfpA6_gone_n v RNG hb g0 g M x HC K HR Hx E).
    - refine (oclrA_step RNG hb g0 g M M2 put0 put1 _ _ _ _ HC (obufA_c_hfp _ hb g0) _ Q0 Q1 HF Ic Sc Ec HR Shc).
      intros E x Hx. exact (hfpA6_gone_c v RNG hb g0 g M x HC K HR Hx E).
  Qed.

  (** a plain arm's arm_postA (head-erased state) as harm_postA (U's harm_post_of0): no header store *)
  Lemma harm_post_of0A : forall RNG hb g w res M R' M' pc',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ares_w res)) = 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ares_w res)) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w M res R' M' pc' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v w hb g M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.hres_of res (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) g) R' M' pc'.
  Proof.
    intros RNG hb g w res M R' M' pc' HC E0 Q0 Q1 HR HP.
    destruct res as [u w2 | w2 | rc w2]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ares_w] in E0, Q1;
      cbn [arm_postA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.hres_of harm_postA] in HP |- *.
    - destruct HP as (Hpc & HE & HSB & HMF).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.whd_whd0 w2 (ca_hd v) E0), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.is_mode_whd, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ir_put_whd.
      split; [exact Hpc|]. split; [exact HE|]. split; [unfold whd; cbn [w_s]; apply same_blocksA_head; exact HSB|].
      split; [exact (MFRAMEAH_of v hb g _ _ M M' HMF)|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|].
      split; [exact (hrepA6_mframeA RNG hb g _ _ M M' HC HR Q0 Q1 HMF)
             | exact (CLRSA_noclr hb g g M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR_refl g))].
    - destruct HP as (Hpc & HL & HMF).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.whd_whd0 w2 (ca_hd v) E0), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ir_put_whd.
      split; [exact Hpc|]. split; [exact HL|].
      split; [exact (MFRAMEAH_of v hb g _ _ M M' HMF)|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|].
      split; [exact (hrepA6_mframeA RNG hb g _ _ M M' HC HR Q0 Q1 HMF)
             | exact (CLRSA_noclr hb g g M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR_refl g))].
    - destruct HP as (Hpc & HL & HMF).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.whd_whd0 w2 (ca_hd v) E0), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ir_put_whd.
      split; [exact Hpc|]. split; [exact HL|].
      split; [exact (MFRAMEAH_of v hb g _ _ M M' HMF)|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|].
      split; [exact (hrepA6_mframeA RNG hb g _ _ M M' HC HR Q0 Q1 HMF)
             | exact (CLRSA_noclr hb g g M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR_refl g))].
  Qed.
End Fr.

(** F3: the loop's post with the entry frame and CLRSA, narrowed to the final record's frame *)
Lemma hloop_narrowA : forall v w M hb g (Q : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.istop -> bvmap 5 word -> (word -> option byte) -> Prop) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.istop * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.hw),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
  (let '(stop, x') := r in exists R' M', Q stop R' M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hdl_postA v w hb g stop x' R' M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))) M M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g (snd x') M') ->
  let '(stop, x') := r in exists R' M', Q stop R' M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hdl_postA v w hb g stop x' R' M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb (snd x') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))) M M'.
Proof.
  intros v w M hb g Q [stop x'] HR (R' & M' & HQ & HP & HMF & HCL). exists R', M'.
  split; [exact HQ|]. split; [exact HP|]. destruct HP as (_ & _ & HR' & HK').
  exact (MFRAMEAH_narrow v hb g (snd x') _ _ M M' HR HK' HR' HMF HCL).
Qed.

(* ---- the loop ---- *)
Section HLoop.
  Hypothesis ARMSN : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= m <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.SYNC -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.is_hdr m = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA m.
  Hypothesis HARMS : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.is_hdr m = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_stmtA m.

  Definition mstep_hA (flush : Z) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.hw) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.hw + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.istop * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.hw) :=
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.dispatch_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush x with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.HRun _ x' => inl x'
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.HLeave x' => inr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave, x')
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.HRet rc x' => inr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SRet rc, x')
    end.

  Lemma inf_loop_h_mstepA : forall flush x,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.inf_loop_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush x
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.iterZ (64 * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (fst x)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (fst x)) + 64)) (mstep_hA flush) (fun x => (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave, x)) x.
  Proof. reflexivity. Qed.

  (** one step, either kind of arm *)
  Lemma hdl_stepA : forall v RNG u g R M hb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s u) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s u)))) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) hb g M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.dispatch_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v) (u, g)) R' M' pc'.
  Proof using ARMSN HARMS.
    intros v RNG u g R M hb C FP HH HC Hh HE P HR.
    pose proof (pinv_mode_rangeA v (whd u 0) P) as Hm. change (is_mode (w_s (whd u 0))) with (is_mode (w_s u)) in Hm.
    destruct (InflateHmBridge.is_hdr (is_mode (w_s u))) eqn:Eh.
    - destruct (HARMS _ Eh v RNG (whd u 0) R M hb g C FP HH HC eq_refl HE P HR) as (R' & M' & pc' & Hms & HP).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.whd_self u (ca_hd v) Hh) in HP. exists R', M', pc'. split; [exact Hms | exact HP].
    - destruct (ARMSN _ Hm Eh v RNG (whd u 0) R M C FP eq_refl HE P) as (R' & M' & pc' & Hms & HP).
      pose proof (ia_I0 v C) as CI0. pose proof (ia_P0 v C) as CP0.
      destruct (InfcLoop.dispatch_okc ivar_16 (ca_flush v) (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia)
                  (whd u 0) P) as [_ A].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.apostc_res _ _ _ _ _ _ A) as (E0 & P1).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.dispatch_h_plain_hd ivar_16 (ca_flush v) u g (ca_hd v) Hh Eh).
      exists R', M', pc'. split; [exact Hms|].
      exact (harm_post_of0A v C RNG hb g (whd u 0) _ M R' M' pc' HC E0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_put0 _ _ _ _ _ P) P1 HR HP).
  Qed.

  Lemma hloop_simA_n : forall n v RNG hb g0 u g R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hfit g0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s u) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.PHI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) < Z.of_nat n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g0 g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflHdOrd.HORD g0 (u, g) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g0 g M ->
    let '(stop, x') := match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.iterK_nat n (mstep_hA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v)) (u, g) with inl x' => (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave, x') | inr r => r end in
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s u)))) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.stop_pcA stop)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hdl_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd u 0) hb g0 stop x' R' M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r u)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))) M M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g0 (snd x') M'.
  Proof using ARMSN HARMS.
    induction n as [|n IH]; intros v RNG hb g0 u g R M C FP HH HC0 HF0 Hh P Hphi HE HR HK HO HCL.
    { exfalso. pose proof (InfcLoop.PHI_nonneg _ _ _ _ _ P). lia. }
    cbn [iterK_nat]. unfold mstep_hA at 1.
    pose proof (ia_I0 v C) as CI0. pose proof (ia_P0 v C) as CP0.
    assert (HC : hctxA v RNG hb g) by exact (hctxA_hrel v RNG hb g0 g M HC0 HK HR).
    assert (HF : ZiHdKept.hfit g) by exact (ZiHdKept.hfit_hrel g0 g HF0 HK).
    destruct (InfcLoop.dispatch_okc ivar_16 (ca_flush v) (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia)
                (whd u 0) P) as [_ A].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.apostc_res _ _ _ _ _ _ A) as (_ & PB).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_put0 _ _ _ _ _ P) as Pu0. change (ir_put (w_r (whd u 0))) with (ir_put (w_r u)) in Pu0.
    destruct (hdl_stepA v RNG u g R M hb C FP HH HC Hh HE P HR) as (R2 & M2 & pc2 & Hms2 & HPOST).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.hstep_rel ivar_16 (ca_flush v) u g (ca_hd v) Hh) as REL.
    pose proof (ZiHdKept.hk_dispatch_h ivar_16 (ca_flush v) (u, g) I HF) as K1. cbn [snd] in K1.
    pose proof (InflHdOrd.HORD_step ivar_16 (ca_flush v) g0 (u, g) HO) as HO1.
    pose proof (InflHdOrd.clear_entry ivar_16 (ca_flush v) g0 (u, g) HO) as (CEx & CEn & CEc).
    destruct (dispatch_h ivar_16 (ca_flush v) (u, g)) as [[] [u1 g1] | [u1 g1] | rc [u1 g1]];
      destruct (dispatch ivar_16 (ca_flush v) (whd u 0)) as [[] w2 | w2 | rc2 w2];
      cbn [amap InflateHmBridge.hrel fst ZiHdKept.hres_hdr snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ares_w InflHdOrd.hdres_x] in REL, K1, PB, CEx, CEn, CEc;
      try contradiction.
    - (* run: the next arm, from u1 *)
      destruct REL as [_ S]. destruct A as [P2 Hlt].
      destruct HPOST as (Hpc & HE1 & HSB & HMF & Hh1 & HR1 & HCLs).
      pose proof (ZiHdKept.hrel_trans g0 g g1 HK K1) as HK1.
      assert (P1 : pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) (whd u1 0) /\ PHI (whd u1 0) = PHI w2).
      { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.srel_whd0 u1 w2 (ca_hd v) S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_head0 _ _ _ _ _ P2)) as [E | (l & E & D & L)];
          rewrite E;
          [split; [exact P2 | reflexivity] | split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_wl _ _ _ _ w2 l D L P2) | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.PHI_wl]]. }
      destruct P1 as [P1 EPHI].
      assert (Pb1 : ir_put (w_r u1) <= ca_NO v) by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.srel_put _ _ S); exact PB).
      pose proof (CLRSA_step v C RNG hb g0 g g1 M M2 (ir_put (w_r u)) (ir_put (w_r u1)) HC0 HK HR Pu0 Pb1 HMF HCL HCLs
                    CEx CEn CEc) as HCL1.
      specialize (IH v RNG hb g0 u1 g1 R2 M2 C FP HH HC0 HF0 Hh1 P1 ltac:(lia) HE1 HR1 HK1 HO1 HCL1). revert IH.
      destruct (iterK_nat n (mstep_hA (ca_flush v)) (u1, g1)) as [x3|[stop x3]];
        intros (R3 & M3 & Hms3 & (HLP & Hh3 & HR3 & HK3) & HF3 & HCL3);
        exists R3, M3;
        (split; [eapply mstepsF_trans; [rewrite Hpc in Hms2; exact Hms2 | exact Hms3]|]);
        (split; [split; [| split; [exact Hh3 | split; [exact HR3 | exact HK3]]]|]);
        [ exact (loop_postA_reanchor v (whd u 0) (whd u1 0) _ _ R3 M3 (same_blocksA_head _ _ 0 HSB) HLP)
        | split; [exact (MFRAMEAH_trans v hb g0 g0 _ _ _ M M2 M3
                           (MFRAMEAH_widen v hb g g0 _ _ M M2 (hfpA6_hrel M _ hb g0 g HK HR) HMF) HF3 (fun x X => X))
                 | exact HCL3]
        | exact (loop_postA_reanchor v (whd u 0) (whd u1 0) _ _ R3 M3 (same_blocksA_head _ _ 0 HSB) HLP)
        | split; [exact (MFRAMEAH_trans v hb g0 g0 _ _ _ M M2 M3
                           (MFRAMEAH_widen v hb g g0 _ _ M M2 (hfpA6_hrel M _ hb g0 g HK HR) HMF) HF3 (fun x X => X))
                 | exact HCL3] ].
    - (* leave *)
      destruct HPOST as (Hpc & HL & HMF & Hh1 & HR1 & HCLs). exists R2, M2.
      assert (Pb1 : ir_put (w_r u1) <= ca_NO v) by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.srel_put _ _ REL); exact PB).
      split; [rewrite Hpc in Hms2; exact Hms2|].
      split; [split; [exact HL|]; split; [exact Hh1|]; split; [exact HR1 | exact (ZiHdKept.hrel_trans g0 g g1 HK K1)]|].
      split; [exact (MFRAMEAH_widen v hb g g0 _ _ M M2 (hfpA6_hrel M _ hb g0 g HK HR) HMF)|].
      exact (CLRSA_step v C RNG hb g0 g g1 M M2 (ir_put (w_r u)) (ir_put (w_r u1)) HC0 HK HR Pu0 Pb1 HMF HCL HCLs
               CEx CEn CEc).
    - (* return *)
      destruct HPOST as (Hpc & HL & HMF & Hh1 & HR1 & HCLs). exists R2, M2.
      assert (Pb1 : ir_put (w_r u1) <= ca_NO v) by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.srel_put _ _ (proj2 REL)); exact PB).
      split; [rewrite Hpc in Hms2; exact Hms2|].
      split; [split; [exact HL|]; split; [exact Hh1|]; split; [exact HR1 | exact (ZiHdKept.hrel_trans g0 g g1 HK K1)]|].
      split; [exact (MFRAMEAH_widen v hb g g0 _ _ M M2 (hfpA6_hrel M _ hb g0 g HK HR) HMF)|].
      exact (CLRSA_step v C RNG hb g0 g g1 M M2 (ir_put (w_r u)) (ir_put (w_r u1)) HC0 HK HR Pu0 Pb1 HMF HCL HCLs
               CEx CEn CEc).
  Qed.

  (** H1: the loop with the record at ca_hd v <> 0; the frame is over the final record snd x' *)
  Theorem hloop_simA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hloop_stmtA.
  Proof using ARMSN HARMS.
    intros v RNG w R M hb g C FP HH HC HF HE HP HR.
    rewrite inf_loop_h_mstepA, iterZ_nat. cbn [fst].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_head0 _ _ _ _ _ HP) as H0.
    pose proof (InfcLoop.PHI_fuel _ _ _ _ w HP) as Hf. pose proof (InfcLoop.PHI_nonneg _ _ _ _ w HP) as Hn.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.whd_whd0 w (ca_hd v) H0) in HE, HP.
    pose proof (hloop_simA_n (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) v RNG hb g
                  (whd w (ca_hd v)) g R M C FP HH HC HF eq_refl HP
                  ltac:(rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.whd_whd0 w (ca_hd v) H0); lia) HE HR (ZiHdKept.hrel_refl g)
                  (InflHdOrd.HORD_entry g (whd w (ca_hd v))) (CLRSA_noclr hb g g M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR_refl g))) as X.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.whd_whd0 w (ca_hd v) H0) in X.
    (* F3: the frame narrows to the final record *)
    exact (hloop_narrowA v w M hb g
             (fun stop R' M' => mstepsF s6a_segs RNG (mkst R (zw (pca_arm (is_mode (w_s w)))) M s6a_rom)
                                        (mkst R' (zw (stop_pcA stop)) M' s6a_rom)) _ HR X).
  Qed.
End HLoop.
End FXG.
