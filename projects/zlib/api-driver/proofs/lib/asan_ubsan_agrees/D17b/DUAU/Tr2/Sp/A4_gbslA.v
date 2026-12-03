(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               2 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               both twin of                   (template md5         ); made by                         *)
(*         (ASan arm 4 [def_params],           ;                  2 (a)): A4_grdA's / A4A's Section hypothesis GBSLA
   (musl's strlen slack after a gz header's name / comment: U's U_gbsl.GB_SLACK_U over ZtRepA.trepA) PROVED from the
   ASan heap's tail law AMallocTail.ablock_tail8 (r1: the footprint range from the block's start to the tail's end).
   The bytes between a buffer's end and its block's end come from AI_block's wr_at: the heap lies above the image
   (AI_block_bounds: AIMG_HI <= A), where no segment is found and wview is m itself.
   - ablock_upto8: from any x in [A, A + n] to the next multiple of 8, the bytes are known and in RNG from A (U's
     RHeapTailU.RHEAP_rd_upto8);
   - obuf_slackA: one NUL-terminated header buffer (U_hdrslack.obuf_slack's twin);
   - gbsla_proof: GBSLA's statement, for every AI with the tail law. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AMallocTail.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_gbslackA.   (*       , 17b HAND EDITION: gb_slackA's home (ZdGuardStmtA has no 17b text) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
(*              (               ): D17b/DU/Sp/H_sergzw and A_rihT are .v-only in       (not built): their two pure
   lemmas this text uses are restated below (   ) as cstr_splitA / rih_hd_lookup_inA, same statements and proofs. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(**      D17b/DU/Sp/H_sergzw.cstr_split, word for word *)
Lemma cstr_splitA : forall l, In 0 l -> exists rest, l = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.cstr_of l ++ 0 :: rest
  /\ ~ In 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.cstr_of l).
Proof.
  induction l as [|c r IH]; intros H; [destruct H|]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.cstr_of].
  destruct (Z.eqb_spec c 0) as [->|NE].
  - exists r. split; [reflexivity| intros []].
  - destruct H as [E|H]; [exfalso; exact (NE E)|]. destruct (IH H) as (rest & E & N). exists rest.
    split; [cbn [app]; f_equal; exact E|]. intros [E'|X]; [apply NE; exact E'| exact (N X)].
Qed.

(**      D17b/DU/Sp/A_rihT.rih_hd_lookup_in, word for word (stdpp's NoDup / elem_of in this context) *)
Lemma rih_hd_lookup_inA : forall (l : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header)) id g,
  NoDup (map fst l) -> In (id, g) l -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup l id = g.
Proof.
  induction l as [|[i h] l IH]; intros id g ND IN; [destruct IN|]. cbn [map fst] in ND. inversion ND as [|? ? NI ND']; subst.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup]. destruct IN as [E|IN].
  - injection E as -> ->. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; [| apply IH; assumption].
    exfalso. apply (in_map fst) in IN. cbn [fst] in IN.
    first [exact (NI IN)| apply NI; apply elem_of_list_In; exact IN| apply NI; apply list_elem_of_In; exact IN| rewrite elem_of_list_In in NI; exact (NI IN)].
Qed.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation to_ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock.
#[local] Abbreviation ab3_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr.
#[local] Abbreviation ab3_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size.

(** known bytes, one by one, make a byte list *)
Lemma bytes_of_known : forall segs (m : mem) (k : nat) a, 0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
  (forall i, (i < k)%nat -> exists b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (a + Z.of_nat i)) = Some b) ->
  exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at segs m a bs /\ length bs = k.
Proof.
  intros segs m k. induction k as [|k IH]; intros a H0 H1 H.
  - exists []. split; [| reflexivity]. split; [lia|]. split; [cbn [length]; lia|].
    intros i Hi. cbn [length] in Hi. lia.
  - destruct (H 0%nat ltac:(lia)) as (b & Hb). rewrite Z.add_0_r in Hb.
    assert (H' : forall i, (i < k)%nat -> exists b', mrd segs m (wa (a + 1 + Z.of_nat i)) = Some b').
    { intros i Hi. destruct (H (S i) ltac:(lia)) as (b' & E). exists b'.
      replace (a + 1 + Z.of_nat i) with (a + Z.of_nat (S i)) by lia. exact E. }
    destruct (IH (a + 1) ltac:(lia) ltac:(lia) H') as (bs & (B0 & B1 & B2) & L).
    exists (b :: bs). split; [| cbn [length]; lia].
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. exact Hb.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B2. cbn [length] in Hi. lia.
Qed.

(** above the image, a writable byte is a byte of m *)
Lemma heap_byte : forall (m : mem) x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= x < 2 ^ 64 -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None ->
  exists b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = Some b.
Proof.
  intros m x Hx W. unfold AIMG_HI in Hx. unfold mrd. destruct (m (wa x)) as [b|] eqn:E; [exists b; reflexivity|].
  exfalso. apply W. unfold wview. rewrite E. rewrite wa_unsigned by lia.
  rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Section Tail.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis TAIL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMallocTail.ablock_tail8 AI.

  (** from any x in [A, A + n] to the next multiple of 8 *)
  Lemma ablock_upto8 : forall L RNG st LB m p A n x,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.HB p A n) LB -> A <= x <= A + n ->
    exists sl, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m x sl /\ Z.of_nat (length sl) = (- x) mod 8
               /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A (x - A + Z.of_nat (length sl)).
  Proof using TAIL.
    intros L RNG st LB m p A n x AH Hin Hx.
    pose proof (AI_block AI L RNG st LB m p A n AH Hin) as (Hn & _ & _ & _ & _ & WR & _).
    pose proof (AI_block_bounds AI L RNG st LB m (HB p A n) AH Hin) as (B1 & B2 & B3).
    cbn [ab_addr ab_size] in B1, B2, B3.
    pose proof (@ATOP_hi rc) as AH2.
    destruct (TAIL L RNG st LB m p A n AH Hin) as (bt & BT & LBT & RT).
    destruct WR as (W0 & W1 & W2).
    pose proof (Z.mod_pos_bound (- x) 8 ltac:(lia)) as KB.
    pose proof (Z.mod_pos_bound (- (A + n)) 8 ltac:(lia)) as TB.
    assert (INB : forall j, (j < Z.to_nat (A + n - x))%nat -> exists b, mrd asegs m (wa (x + Z.of_nat j)) = Some b).
    { intros j Hj. apply heap_byte; [try unfold AIMG_HI in *; lia|].
      replace (x + Z.of_nat j) with (A + (x - A + Z.of_nat j)) by lia. apply W2. lia. }
    destruct (Z_le_gt_dec (x + (- x) mod 8) (A + n)) as [IN|OUT].
    - destruct (bytes_of_known asegs m (Z.to_nat ((- x) mod 8)) x ltac:(lia) ltac:(lia)
                  (fun j Hj => INB j ltac:(lia))) as (sl & SB & SL).
      exists sl. split; [exact SB|]. split; [lia|].
      eapply rng_sub; [exact RT | lia | lia].
    - assert (EQ : x + (- x) mod 8 = A + n + (- (A + n)) mod 8) by (clear - OUT Hx; Z.div_mod_to_equations; lia).
      destruct (bytes_of_known asegs m (Z.to_nat (A + n - x)) x ltac:(lia) ltac:(lia) INB) as (s1 & SB1 & SL1).
      exists (s1 ++ bt). split.
      + apply bytes_at_app. split; [exact SB1|]. rewrite SL1. replace (x + Z.of_nat (Z.to_nat (A + n - x))) with (A + n)
          by lia. exact BT.
      + rewrite length_app. split; [lia|]. eapply rng_sub; [exact RT | lia | lia].
  Qed.

  (** one NUL-terminated header buffer: musl's slack after it (U_hdrslack.obuf_slack) *)
  Lemma obuf_slackA : forall L RNG st LB (m : mem) LA HA key o lo sp,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> (forall b, In b LA -> In (to_ablock b) LB) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.obuf_cellsA m LA HA key o -> (forall l, o = Some l -> In 0 l) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_gbslackA.gb_slackA RNG m HA key o lo sp.
  Proof using TAIL.
    intros L RNG st LB m LA HA key [l|] lo sp AH INC LO OB NUL; [| exact I].
    destruct OB as (p & Hp & ILA & _ & P0 & PL & _ & _).
    destruct ILA as (blk & Hb & Ep & Esz).
    assert (HbLA : In blk LA).
    { unfold A_hsiteS.pay_arenaA in Hb. rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact Hb. }
    pose proof (INC _ HbLA) as HbLB.
    destruct blk as ((bp & bA) & bn). unfold to_ablock in HbLB. cbn [fst snd] in HbLB.
    unfold ab3_addr, ab3_size in Ep, Esz. cbn [fst snd] in Ep, Esz.
    pose proof (AI_block_bounds AI L RNG st LB m _ AH HbLB) as (B1 & B2 & B3). cbn [ab_addr ab_size] in B1, B2, B3.
    pose proof (@ATOP_al16 rc) as A16.
    destruct (ablock_upto8 L RNG st LB m bp bA bn (p + Z.of_nat (length l)) AH HbLB ltac:(lia))
      as (sl & SB & SL & RS).
    destruct (cstr_splitA l (NUL l eq_refl)) as (rest & El & _).
    assert (LEN : Z.of_nat (length l) = Z.of_nat (length (DslZlib.cstr_of l)) + 1 + Z.of_nat (length rest))
      by (rewrite El at 1; rewrite length_app; cbn [length]; lia).
    pose proof (Z.mod_pos_bound (- (p + Z.of_nat (length l))) 8 ltac:(lia)) as KB.
    exists p, sl. split; [exact Hp|]. split; [exact SB|].
    split; [clear - LEN SL; Z.div_mod_to_equations; lia|].
    split; [lia|].
    split; [eapply rng_sub; [exact RS | lia | lia]|].
    left. clear - SL KB B3 LO A16 Ep Esz. Z.div_mod_to_equations. lia.
  Qed.

  (** GBSLA (A4_grdA / A4A's Section hypothesis), proved *)
  Theorem gbsla_proof : forall L RNG st LB (m : mem) t LA HA id lo sp,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA m t LA HA -> (forall b, In b LA -> In (to_ablock b) LB) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
    In id (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.hdr_nul (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t) id) ->
    (forall a, HA id = Some a -> a + 80 <= lo \/ sp <= a)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_gbslackA.gb_slackA RNG m HA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.hkeyA id 2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t) id)) lo sp
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_gbslackA.gb_slackA RNG m HA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.hkeyA id 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t) id))
         lo sp.
  Proof using TAIL.
    intros L RNG st LB m t LA HA id lo sp AH TR INC LO HIn HN.
    pose proof TR as (_ & _ & HR & ND & _).
    apply in_map_iff in HIn. destruct HIn as ((id' & g) & E & HIg). cbn [fst] in E. subst id'.
    rewrite (rih_hd_lookup_inA _ _ _ ND HIg) in *.
    pose proof (proj1 (Forall_forall _ _) HR _ HIg) as (_ & (s & Hs & IA & _) & _ & ON & OC).
    destruct HN as (NN & NC).
    split; [| split; [exact (obuf_slackA L RNG st LB m LA HA _ _ lo sp AH INC LO ON NN)
                     | exact (obuf_slackA L RNG st LB m LA HA _ _ lo sp AH INC LO OC NC)]].
    intros a Ha. rewrite Ha in Hs. injection Hs as <-. left.
    destruct IA as (blk & Hb & Ep & Esz).
    assert (HbLA : In blk LA).
    { unfold A_hsiteS.pay_arenaA in Hb. rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact Hb. }
    pose proof (INC _ HbLA) as HbLB.
    destruct blk as ((bp & bA) & bn). unfold to_ablock in HbLB. cbn [fst snd] in HbLB.
    unfold ab3_addr, ab3_size in Ep, Esz. cbn [fst snd] in Ep, Esz.
    pose proof (AI_block_bounds AI L RNG st LB m _ AH HbLB) as (B1 & B2 & B3). cbn [ab_addr ab_size] in B1, B2, B3.
    change (Z.of_N SIZEOF_gz_header) with 80 in Esz. lia.
  Qed.
End Tail.
