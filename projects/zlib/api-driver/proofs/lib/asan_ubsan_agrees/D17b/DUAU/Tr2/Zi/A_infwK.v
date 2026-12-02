(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwK.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* g-residue (inflate() G6 case R, the KEEP batch's composition side,          ,           ): what the whole-call
   composition (A_infwJRp) needs to turn InflA_CallH.inflate_callA's keep clause (InflCtx6a r9's scr_keepA) into EXT's
   KEEP and FLAGS premises (A_infwJRx r4b).
   - icv_lbA v LB: v with the live block list LB (the entry's call constants, A_infwEntry.infw_cvA, name none). ictxA,
     IAFP, CMEMA and LMEMA (records) carry over by the lemmas below; every other J6A fact is v's by conversion.
   - frame_blk_aX:          's DUA/FrameShA r2 frame_blk_a (FBLK), spelled out until FrameShA lays; apart_of_blkA: an
     object inside a block of the list misses the fake stack's header cells and flag area.
   - keep_extA: the clause gives FrameA.fk_keep_out over EXT's ranges, given the live blocks' places (A_infwX4.hblA).
   - meta_keptA / flags_extA: the clause gives EXT's FLAGS, given that the body's objects miss the fixed bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbPostA.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation FKBo0 F := (ABase.mkABlock (ABase.ABFake 0) F (AFake_iface.fk_fsize 0)).

(** ** v with a live block list *)
Definition icv_lbA (v : InflCtx6a.icvA) (LB : list ABase.ablock) : InflCtx6a.icvA :=
  InflCtx6a.ICVA (InflCtx6a.ca_sp v) (InflCtx6a.ca_R0 v) (InflCtx6a.ca_ZP v) (InflCtx6a.ca_S v) (InflCtx6a.ca_I0 v)
    (InflCtx6a.ca_P0 v) (InflCtx6a.ca_WB v) (InflCtx6a.ca_NI v) (InflCtx6a.ca_NO v) (InflCtx6a.ca_WN v)
    (InflCtx6a.ca_flush v) (InflCtx6a.ca_TOT0 v) (InflCtx6a.ca_fa v) (InflCtx6a.ca_ff v) (InflCtx6a.ca_opq v)
    (InflCtx6a.ca_NF v) (InflCtx6a.ca_CSP v) (InflCtx6a.ca_SCR v) (InflCtx6a.ca_FK v) (InflCtx6a.ca_L v) LB
    (InflCtx6a.ca_hd v).

Lemma ictxA_lb : forall v LB, InflCtx6a.ictxA v -> InflCtx6a.ictxA (icv_lbA v LB).
Proof. intros [] LB []. constructor; assumption. Qed.

Lemma iafpA_lb : forall v LB RNG, InflCtx6a.IAFP v RNG -> InflCtx6a.IAFP (icv_lbA v LB) RNG.
Proof. intros [] LB RNG []. constructor; assumption. Qed.

Lemma cmemA_lb : forall v LB s c M, InflA_En5a.CMEMA v s c M -> InflA_En5a.CMEMA (icv_lbA v LB) s c M.
Proof. intros [] LB s c M []. constructor; assumption. Qed.

Lemma lmemA_lb : forall v LB w M, InflCtx6a.LMEMA (icv_lbA v LB) w M -> InflCtx6a.LMEMA v w M.
Proof. intros [] LB w M []. constructor; assumption. Qed.

Lemma lmemAN_lb : forall v LB w M, InflCtx6a.LMEMAN (icv_lbA v LB) w M -> InflCtx6a.LMEMAN v w M.
Proof. intros v LB w M (n0 & H). exists n0. exact (lmemA_lb v LB _ M H). Qed.

(* r12 (              ): the same for InflCtx6a's LMEMANS (next and ret's frame slot stale) *)
Lemma lmemANS_lb : forall v LB w M, InflCtx6a.LMEMANS (icv_lbA v LB) w M -> InflCtx6a.LMEMANS v w M.
Proof. intros v LB w M (n0 & rt & H). exists n0, rt. exact (lmemA_lb v LB _ M H). Qed.

(** **          's frame_blk_a (DUA/FrameShA r2), spelled out *)
Section Blk.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.

  Definition frame_blk_aX : Prop :=
    forall L RNG st LB (m : mem) b,
      AMalloc_iface.AHEAP AI L RNG st LB m -> In b LB ->
      ABase.ab_addr b + ABase.ab_size b <= ABase.al_fake L + 88 \/ ABase.al_fake L + 36864 <= ABase.ab_addr b.

  Lemma apart_of_blkA : forall L RNG st (LBk : list ABase.ablock) (m : mem) P n,
    frame_blk_aX -> AMalloc_iface.AHEAP AI L RNG st LBk m -> A_infwX5.inblkA LBk P n ->
    forall a, ABase.al_fake L + 88 <= a < ABase.al_fake L + 36864 -> ~ (P <= a < P + n).
  Proof using .   (*           R-pin (            (b)): the list its proof uses *)
    intros L RNG st LBk m P n FB HP (b & Hb & B1 & B2) a Ha Hin.
    destruct (FB L RNG st LBk m b HP Hb) as [D|D]; lia.
  Qed.
End Blk.

(** ** the keep clause at the entry's call constants with the body's list *)
Section KE.
  Context {rc : runConstT}.
  Variables (R0 : bvmap 5 word) (SP pv S inp outp W n ocap WN flush TOT0 F : Z) (L : ABase.alayout)
            (L0 : list ABase.ablock).
  Local Notation vB := (icv_lbA (A_infwEntry.infw_cvA R0 SP pv S inp outp W n ocap WN flush TOT0 F L) (FKBo0 F :: L0)).

  (** InflA_CallH.inflate_callA's last conjunct there (the loop starts at put 0) *)
  Definition keep_clA (p1 : Z) (m' M' : mem) : Prop :=
    forall x : word, ~ InflA_CallF.bodyXA0 vB 0 p1 (bv_unsigned x) -> InflCtx6a.scr_keepA vB (bv_unsigned x) ->
      ~ (W <= bv_unsigned x < W + WN) -> M' x = m' x.

  (* the callees' stack and its shadow at the entry's constants: CSP = FA *)
  Lemma cs_shA : forall lo, ATOP + 4096 <= lo -> lo + 17152 <= SP -> SP <= 2 ^ 47 ->
    exists qa, InflCtx6a.fa_ofA SP = 32 * qa /\ SP - 703 <= 32 * qa <= SP - 672
      /\ shadow_of (InflCtx6a.fa_ofA SP - InflCtx6a.IA_CSTK) = 4 * qa - 2048 + SHB
      /\ Z.of_nat (nshz (InflCtx6a.fa_ofA SP - InflCtx6a.IA_CSTK) InflCtx6a.IA_CSTK) = 2048.
  Proof using .   (*           R-pin (            (b)): the list its proof uses *)
    intros lo ALO LOSP SPH.
    pose proof (InflMem6a.fa_ofA_bounds SP) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
    pose proof (@ATOP_lo rc) as ALo.
    destruct (IbPostA.mod_ex (InflCtx6a.fa_ofA SP) 32 ltac:(lia) Fa2) as (qa & Eqa).
    exists qa. split; [exact Eqa|]. split; [lia|]. unfold InflCtx6a.IA_CSTK. rewrite Eqa. split.
    - unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace (32 * qa - 16384) with ((4 * qa - 2048) * 8) by lia. rewrite Z.div_mul by lia. reflexivity.
    - replace (32 * qa - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048).
      apply IbPostA.nshz_al8; lia.
  Qed.

  (** KEEP: a byte of a live block of L0, or of a live fake frame's shadow, outside EXT's ranges is kept *)
  Lemma keep_extA : forall (p1 lo : Z) (m' M' : mem),
    keep_clA p1 m' M' -> p1 <= ocap ->
    A_infwX4.hblA L0 F (AFake_iface.fflag L 0 F) ->
    ATOP + 4096 <= lo -> lo + 17152 <= SP -> SP <= 2 ^ 47 ->
    FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, ocap); (W, WN); (F, 64); (shadow_of F, 8)] L0 m' M'.
  Proof using .   (*           R-pin (            (b)): the list its proof uses *)
    intros p1 lo m' M' CL HP1 HBL ALO LOSP SPH a Ha HnW HB.
    assert (UX : bv_unsigned (Z_to_bv 64 a) = a) by exact (wa_unsigned a Ha).
    cbn [MemRel.in_franges] in HnW.
    (* where a lies: a block byte (off the shadow gap, below ATOP), or the shadow of a fake-frame byte below ATOP *)
    assert (PL : (ABase.ablk a (a + 1) /\ a < ATOP) \/ (exists a', ABase.AIMG_HI <= a' < ATOP /\ a = shadow_of a')).
    { destruct HB as [(b & Hb & B) | (a' & (c & A & k & Hb & B) & EA)].
      - left. pose proof (HBL b Hb) as (Bk & Bs & Be & _). split; [apply (ABase.ablk_sub _ _ _ _ Bk); lia | lia].
      - right. exists a'. pose proof (HBL _ Hb) as (Bk & _ & Be & _). cbn [ABase.ab_addr ABase.ab_size] in Bk, Be.
        split; [| exact EA]. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in *. lia. }
    assert (NB : ~ InflA_CallF.bodyXA0 vB 0 p1 a).
    { unfold InflA_CallF.bodyXA0.
      cbn [icv_lbA A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
           InflCtx6a.ca_P0].
      destruct (cs_shA lo ALO LOSP SPH) as (qa & EFA & QA & SC & NC).
      rewrite SC, NC. rewrite EFA. unfold InflCtx6a.IA_CSTK.
      pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
      intros D. destruct PL as [(BK & AT) | (a' & A1 & EA)].
      - unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in BK.
        clear - D HnW BK AT ALo AHi LOSP ALO QA SPH HP1. unfold SHB in *. lia.
      - subst a. pose proof (IbPostA.sh_rng a') as RS.
        clear - D HnW A1 RS ALo AHi LOSP ALO QA SPH HP1. unfold ABase.AIMG_HI, SHB in *. lia. }
    apply CL; rewrite UX; [exact NB | |].
    - right. unfold InflCtx6a.keepA. cbn [icv_lbA A_infwEntry.infw_cvA InflCtx6a.ca_LB].
      destruct HB as [(b & Hb & B) | (a' & (c & A & k & Hb & B) & EA)].
      + left. exists b. split; [right; exact Hb | exact B].
      + right; left. exists a'. split; [exists c, A, k; split; [right; exact Hb | exact B] | exact EA].
    - intros H. apply HnW. do 3 right; left; exact H.
  Qed.

  (** a fixed byte of the fake stack (stack_size_log / needs_gc_, a slot flag) is kept *)
  Lemma meta_keptA : forall (p1 lo : Z) (m' M' : mem),
    keep_clA p1 m' M' -> p1 <= ocap ->
    ATOP + 4096 <= lo -> lo + 17152 <= SP -> SP <= 2 ^ 47 ->
    ABase.al_fake L + 36864 <= F -> F + 64 <= ATOP -> A_infwX1.fgeoA L ->
    (forall a, ABase.al_fake L + 88 <= a < ABase.al_fake L + 36864 ->
       ~ (S <= a < S + 7176) /\ ~ (pv <= a < pv + 112) /\ ~ (outp <= a < outp + ocap) /\ ~ (W <= a < W + WN)) ->
    forall a, InflCtx6a.fk_metaA vB a -> M' (wa a) = m' (wa a).
  Proof using .   (*           R-pin (            (b)): the list its proof uses *)
    intros p1 lo m' M' CL HP1 ALO LOSP SPH FFL FAT (FKB & FKT) APART a HM.
    assert (HR : ABase.al_fake L + 88 <= a < ABase.al_fake L + 36864).
    { unfold InflCtx6a.fk_metaA in HM. cbn [icv_lbA A_infwEntry.infw_cvA InflCtx6a.ca_L] in HM.
      destruct HM as [HM | (c & pos & Hc & Hpos & ->)]; [lia|].
      unfold AFake_iface.fk_flag, AFake_iface.fk_flags. unfold AFake_iface.FK_NCLS, AFake_iface.fk_nframes in *.
      assert (P2 : 2 ^ (15 - c) = 2 * 2 ^ (14 - c)).
      { replace (15 - c) with (Z.succ (14 - c)) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
      assert (P3 : 0 < 2 ^ (14 - c)) by (apply Z.pow_pos_nonneg; lia).
      assert (P4 : 2 ^ (14 - c) <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia).
      change (2 ^ 14) with 16384 in P4. lia. }
    assert (AB : ABase.ablk a (a + 1)).
    { apply (ABase.ablk_sub _ _ _ _ FKB); unfold AFake_iface.FAKESZ; lia. }
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    assert (HA : 0 <= a < 2 ^ 64) by (unfold ABase.ablk, ABase.AIMG_HI in AB; lia).
    destruct (APART a HR) as (N1 & N2 & N3 & N4).
    assert (UX : bv_unsigned (Z_to_bv 64 a) = a) by exact (wa_unsigned a HA).
    unfold wa. apply CL; rewrite UX.
    - unfold InflA_CallF.bodyXA0.
      cbn [icv_lbA A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
           InflCtx6a.ca_P0].
      destruct (cs_shA lo ALO LOSP SPH) as (qa & EFA & QA & SC & NC).
      rewrite SC, NC. rewrite EFA. unfold InflCtx6a.IA_CSTK.
      pose proof (IbPostA.sh_rng F) as RF.
      unfold AFake_iface.FAKESZ in FKT.
      intros D. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in AB.
      clear - D N1 N2 N3 N4 AB HR FFL FAT FKT RF ALo AHi LOSP ALO QA SPH HP1. unfold SHB in *. lia.
    - right. unfold InflCtx6a.keepA. right; right. exact HM.
    - exact N4.
  Qed.

  (** FLAGS, EXT's form *)
  Lemma flags_extA : forall (p1 lo : Z) (m' M' : mem),
    keep_clA p1 m' M' -> p1 <= ocap ->
    ATOP + 4096 <= lo -> lo + 17152 <= SP -> SP <= 2 ^ 47 ->
    ABase.al_fake L + 36864 <= F -> F + 64 <= ATOP -> A_infwX1.fgeoA L ->
    (forall a, ABase.al_fake L + 88 <= a < ABase.al_fake L + 36864 ->
       ~ (S <= a < S + 7176) /\ ~ (pv <= a < pv + 112) /\ ~ (outp <= a < outp + ocap) /\ ~ (W <= a < W + WN)) ->
    (forall a, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 -> M' (wa a) = m' (wa a))
    /\ (forall c pos, 0 <= c < AFake_iface.FK_NCLS -> 0 <= pos < AFake_iface.fk_nframes c ->
          M' (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))).
  Proof using .   (*           R-pin (            (b)): the list its proof uses *)
    intros p1 lo m' M' CL HP1 ALO LOSP SPH FFL FAT FG APART.
    split.
    - intros a Ha. apply (meta_keptA p1 lo m' M' CL HP1 ALO LOSP SPH FFL FAT FG APART a). left. exact Ha.
    - intros c pos Hc Hpos. apply (meta_keptA p1 lo m' M' CL HP1 ALO LOSP SPH FFL FAT FG APART). right.
      exists c, pos. split; [exact Hc|]. split; [exact Hpos | reflexivity].
  Qed.
End KE.
