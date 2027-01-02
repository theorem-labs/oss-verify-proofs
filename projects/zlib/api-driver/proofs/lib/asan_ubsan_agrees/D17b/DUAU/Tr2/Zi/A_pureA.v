(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   DROP (             ,                  ), as the green ASan r2 twin: codesused_okA, syncpoint_okA, validate_okA, undermine_okA marked dropped in place (as ZiPureStmtA r2: inflateCodesUsed / inflateSyncPoint / inflateValidate / inflateUndermine not linked in the r2 pins).
   CARRY (             ,                     ): the proofs of pure_openP, pure_wr_keepWP are the green ASan twin                        's, word for word (its      clear lists; same statements, image-free). *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 13 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_pureA.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* pc-inflate (ASan arm 21's five pure leaves,           ;                released the cut,           placed the leaves
   with pc-inflate): THE PROOFS of DUA/Zi/ZiPureStmtA's five statements. Each composes its machine piece (A_leafF's
   amkA_ok / acuA_ok / aspA_ok / avaA_ok / aumA_ok, the walks of A_leafStmt) with srep_infA's cells:
   - [pure_openP] opens the representation at the call's premises: the SEQ twin, its witnesses, and the machine piece's
     geometry, footprint and live-stream facts;
   - the three read-only calls keep the twin at its witnesses ([pure_keepP]: only the 16-byte frame changes);
   - Validate / Undermine re-establish it at the twin's new wrap / sane word (A_isyncKitA's update lemmas);
   - the model side is U's (ZiMarkU / ZiApiU): SEQ keeps every field each call reads (ZiUpdU's lemmas). NEW.
   zlib 1.4 (                 , the     's        of       ): the twin's relation is                   (SEQ and the
   same requested pair), as ZiRepA.srep_infA_hz now states it. [pure_openP] hands out the SEQr fact and each call
   takes its SEQ part; the read-only calls hand it back unchanged; Undermine keeps the pair; Validate (1.4: the wrap
   word at S + 16 AND the requested wrap at S + 20, the row Api14.inflateValidate14_m) writes both and re-makes the
   pair's equality, with the statement's CARw premise bounding the requested wrap. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq Api14
  InflateCarReq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_leafStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_leafF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiPureStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
Local Notation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).

(** ** small facts *)
(** an interval of the list holds no outside point *)
Lemma outside_inP : forall W x a b, In (a, b) W -> outside W x -> ~ (a <= x < b).
Proof.
  induction W as [|[a' b'] W IH]; intros x a b HI HO; [destruct HI|].
  destruct HI as [E|HI]; [injection E as <- <-; exact (proj1 HO)| exact (IH x a b HI (proj2 HO))].
Qed.

(** a munch keeps every address outside its intervals *)
Lemma munch_atP : forall Wm (m m' : mem) x, munch Wm m m' -> 0 <= x < 2^64 -> outside Wm x ->
  m' (Mem.wa x) = m (Mem.wa x).
Proof. intros Wm m m' x MU Hx HO. apply MU. rewrite Mem.wa_unsigned by exact Hx. exact HO. Qed.

(** a client address's shadow byte lies in the shadow gap, above LowMem and below HighMem *)
Lemma shadow_belowP : forall a, 0 <= a < 2^47 -> 0 <= shadow_of a < HIGHMEM_LO.
Proof.
  intros a Ha. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (0 <= a / 8) by (apply Z.div_pos; lia). assert (a / 8 < 2^44) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.
Lemma shadow_gapP : forall a, 0 <= a < 2^47 -> 2147450880 <= shadow_of a < 17594333495296.
Proof.
  intros a Ha. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (0 <= a / 8) by (apply Z.div_pos; lia). assert (a / 8 < 2^44) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

(** the shadow bytes of client addresses across a munch that misses the shadow gap *)
Lemma shkeepP : forall Wm (m m' : mem), munch Wm m m' ->
  (forall y, 2147450880 <= y < 17594333495296 -> outside Wm y) ->
  forall a, 0 <= a < 2^47 -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)).
Proof.
  intros Wm m m' MU OG a Ha. pose proof (shadow_gapP a Ha) as SG.
  apply (munch_atP Wm m m' _ MU); [lia| apply OG; exact SG].
Qed.

(** the z_stream's cells under agreement on its 112 bytes (A_ighA.zsrepA_keepI's) *)
Local Ltac rwkP AZ := eapply ZiRepLawsA.rw_cells_keepK; [eassumption|]; eapply ZiRepLawsA.agree_on_sub; [exact AZ| |];
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
Lemma zsrepA_keepP : forall mok za zf (m m' : mem) pv S z, ZRepA.zsrepA mok za zf m pv S z ->
  ZiRepLawsA.agree_on m m' pv (pv + 112) -> ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf m m' pv S z ZS AZ.
  destruct ZS as (Zst & Zza & Zzf & Zop & Zti & Zto & Zdt & Zad & (ma & MOK & Zmsg)
                  & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & C5) & R1 & R2 & R3 & R4 & P0 & P8 & P256).
  split; [rwkP AZ|]. split; [rwkP AZ|]. split; [rwkP AZ|]. split; [rwkP AZ|]. split; [rwkP AZ|].
  split; [rwkP AZ|]. split; [rwkP AZ|]. split; [rwkP AZ|].
  split; [exists ma; split; [exact MOK| rwkP AZ]|].
  split; [exists ni, ai, no, ao, rs; split; [rwkP AZ| split; [rwkP AZ| split; [rwkP AZ| split; [rwkP AZ| rwkP AZ]]]]|].
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj P0 (conj P8 P256)))))).
Qed.

(** the twin's facts that do not read the written word *)
Lemma isk_rangesA_wrapP : forall s v, ZiRepA.isk_rangesA s -> -2^31 <= v < 2^31 -> ZiRepA.isk_rangesA (iset_wrap s v).
Proof. intros s v R Hv. destruct s. unfold ZiRepA.isk_rangesA in *. cbn in *. intuition. Qed.
Lemma isk_rangesA_saneP : forall s, ZiRepA.isk_rangesA s -> ZiRepA.isk_rangesA (iset_sane s 1).
Proof. intros s R. destruct s. unfold ZiRepA.isk_rangesA in *. cbn in *. intuition lia. Qed.
Lemma isk_invA_wrapP : forall s v S W pv, ZiRepA.isk_invA s S W pv -> ZiRepA.isk_invA (iset_wrap s v) S W pv.
Proof. intros s v S W pv H. destruct s. exact H. Qed.
Lemma isk_invA_saneP : forall s v S W pv, ZiRepA.isk_invA s S W pv -> ZiRepA.isk_invA (iset_sane s v) S W pv.
Proof. intros s v S W pv H. destruct s. exact H. Qed.
Lemma isk_shA_wrapP : forall m s v S W pv, ZiRepA.isk_shA m s S W pv -> ZiRepA.isk_shA m (iset_wrap s v) S W pv.
Proof. intros m s v S W pv H. destruct s. exact H. Qed.
Lemma isk_shA_saneP : forall m s v S W pv, ZiRepA.isk_shA m s S W pv -> ZiRepA.isk_shA m (iset_sane s v) S W pv.
Proof. intros m s v S W pv H. destruct s. exact H. Qed.
(** zlib 1.4: the same three across a write of the requested wrap (no fact of the twin reads it) *)
Lemma isk_rangesA_reqwrapP : forall s v, ZiRepA.isk_rangesA s -> ZiRepA.isk_rangesA (iset_reqwrap s v).
Proof. intros s v R. destruct s. exact R. Qed.
Lemma isk_invA_reqwrapP : forall s v S W pv, ZiRepA.isk_invA s S W pv -> ZiRepA.isk_invA (iset_reqwrap s v) S W pv.
Proof. intros s v S W pv H. destruct s. exact H. Qed.
Lemma isk_shA_reqwrapP : forall m s v S W pv, ZiRepA.isk_shA m s S W pv -> ZiRepA.isk_shA m (iset_reqwrap s v) S W pv.
Proof. intros m s v S W pv H. destruct s. exact H. Qed.
Lemma reqwrap_wrapP : forall s v, is_reqwrap (iset_wrap s v) = is_reqwrap s.
Proof. intros s v. reflexivity. Qed.

(** the 64-byte windows' shadow holds the shadow in shz0's form (DeflKitF6a.wsr_shzK's text) *)
Lemma wsr_shzP : forall RNG P n, 0 <= P -> 0 < n -> CalleeF6a.win_shad_rng RNG P n ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n HP Hn H.
  assert (D : rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1)).
  { unfold CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in H.
    rewrite ?Z.shiftr_div_pow2 in H by lia. change (2 ^ 3) with 8 in *.
    eapply rng_sub; [exact H | |]; Z.div_mod_to_equations; lia. }
  unfold shadow_of, nshz, SHB. rewrite ?Z.shiftr_div_pow2 by lia.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). exact D.
Qed.

(** a cell list from its head cell and its tail (A_isyncA.rw_cells_consI's) *)
Lemma rw_cells_consP : forall (m : mem) A A' c cs, rw_cells psegs m A [c] -> rw_cells psegs m A' cs ->
  A' = A + Z.of_nat (csize c) -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A A' c cs H1 H2 E. change (c :: cs) with ([c] ++ cs). apply Startup_kit.rw_cells_app. split; [exact H1|].
  cbn [cells_size Nat.add]. rewrite Nat.add_0_r. rewrite <- E. exact H2.
Qed.

(** a cell list's head cell and its tail (the converse) *)
Lemma rw_cells_unconsP : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) ->
  rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply Startup_kit.rw_cells_app in H.
  destruct H as (H1 & H2). cbn [cells_size Nat.add] in H2. rewrite Nat.add_0_r in H2. split; [exact H1| exact H2].
Qed.

(** ISLayout has no read lemma for was (+7168), the scalar list's last 1.3.1 field *)
Lemma isl_wasP : forall (m : mem) S p s,
  ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S p s ->
  MemRel.cell Segs6a.s6a_segs m (S + 7168) 4 (is_was s).
Proof. intros m S p s H. exact (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 31 7168 4%nat _ H eq_refl eq_refl). Qed.
(** zlib 1.4: nor for the requested wrap (+20), the list's row after was *)
Lemma isl_reqwrapP : forall (m : mem) S p s,
  ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S p s ->
  MemRel.cell Segs6a.s6a_segs m (S + 20) 4 (is_reqwrap s).
Proof. intros m S p s H. exact (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 32 20 4%nat _ H eq_refl eq_refl). Qed.

(** ** the representation at a call's premises *)
Section Pure.
Context {rc : runConstT}.

Lemma pure_openP : forall RNG (m : mem) (L : N -> option ablk3) HA pv z ist lo (sp ra : word) fc,
  ZiRepA.srep_infA m L HA pv z ist -> A_irwStmt.zi_preA m lo sp ra fc 16 ->
  A_irwStmt.zi_apartA L pv ist lo sp -> A_irwStmt.zi_fpA RNG m L pv ist sp 16 ->
  exists s' S W h AS nS, ZiSeqR.SEQr ist s'
    /\ ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s' S W h
    /\ A_leafStmt.alfA_geo (bv_unsigned sp) lo pv S /\ A_leafStmt.alfA_fp RNG (bv_unsigned sp) pv S
    /\ A_leafStmt.alfA_live m pv S ZA0 ZF0 (is_mode s')
    /\ (W <> 0 -> W + arr_len (is_window s') <= lo \/ bv_unsigned sp <= W)
    /\ In (AS, AS + nS) (A_irwStmt.strm_ivlsIA L pv ist) /\ AS <= S /\ S + 7176 <= AS + nS.
Proof.
  intros RNG m L HA pv z ist lo sp ra fc SR PRE APT FP.
  destruct PRE as (MI & RT & ST & LOS & LOI & LOH & SPH & SP16 & SZ0 & RA2 & FRM).
  destruct FP as (RIMG & RIMGS & RSTK & FPZ & FPB).
  pose proof SR as (s' & SQR & S & W & h0 & SAt).
  pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.
  pose proof SAt as (ZSR & GZ & SC & LN & WK & CD & WN & RG & BL & WRb & APt & IV & SH).
  pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WIV & _).
  pose proof ZSR as (ZS56 & ZS64 & ZS72 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof SH as (SZP & SZS & SZW).
  pose proof WRb as (WS & WW & WZ).
  pose proof APt as (APS & APW).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH47, SM, APS, APW, SZS, WS.
  pose proof (ZiRepLawsA.SEQ_ids ist s' SQ) as (ESB & EWB & EHD).
  pose proof BL as (GS & GW).
  destruct GS as ([[pS AS] nS] & LS & ES & ESZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in ES, ESZ.
  unfold A_hookStmt.HOOK_HDR_A, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ES, ESZ.
  assert (LS' : L (is_self_blk ist) = Some (pS, AS, nS)) by (rewrite <- ESB; exact LS).
  (* the stream's intervals: the z_stream, the state's block, the window's *)
  assert (INS : In (AS, AS + nS) (A_irwStmt.strm_ivlsIA L pv ist)).
  { unfold A_irwStmt.strm_ivlsIA, A_irwStmt.blk_ivlsIA, LibRepA.inf_blksA. cbn [flat_map]. rewrite LS'.
    cbn [ab3_addr ab3_size fst snd app]. right. left. reflexivity. }
  unfold A_irwStmt.zi_apartA in APT. rewrite Forall_forall in APT.
  pose proof (APT (pv, pv + 112) ltac:(left; reflexivity)) as APV. cbn [fst snd] in APV.
  pose proof (APT (AS, AS + nS) INS) as ASB. cbn [fst snd] in ASB.
  assert (WAP : W <> 0 -> W + arr_len (is_window s') <= lo \/ bv_unsigned sp <= W).
  { intros NW. pose proof GW as GW'. unfold ZRepA.ogrant_atA in GW'.
    destruct (is_window_blk s') as [bw|]; [| exfalso; exact (NW GW')].
    destruct GW' as ([[pW AW] nW] & LW & EW1 & EW2). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in EW1, EW2.
    unfold A_hookStmt.HOOK_HDR_A in EW1, EW2.
    assert (INW : In (AW, AW + nW) (A_irwStmt.strm_ivlsIA L pv ist)).
    { unfold A_irwStmt.strm_ivlsIA, A_irwStmt.blk_ivlsIA, LibRepA.inf_blksA. rewrite <- EWB.
      cbn [flat_map LibRepA.oblkA]. rewrite LS', LW. cbn [ab3_addr ab3_size fst snd app]. right. right. left. reflexivity. }
    pose proof (APT _ INW) as AWB. cbn [fst snd] in AWB. clear - AWB EW1 EW2; lia. }   (* r2 (    ): clear-list lia *)
  (* the footprint of the z_stream and of the state *)
  pose proof (FPZ pv 112 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RPV & RPVW).
  pose proof (FPB (is_self_blk ist) (pS, AS, nS) ltac:(unfold LibRepA.inf_blksA; left; reflexivity) LS' S 7176)
    as KS.
  cbn [ab3_addr ab3_size fst snd] in KS.
  (* r2 (    ): clear-list lia (3.1 s user over the whole context) *)
  destruct (KS ltac:(clear - ES ESZ SI SH47 SM; lia) ltac:(clear - ES ESZ SI SH47 SM; lia)
               ltac:(clear - ES ESZ SI SH47 SM; lia)) as (_ & _ & RS7 & RSW).
  assert (RPV14 : rng RNG (shadow_of pv) 14).
  { pose proof (wsr_shzP RNG pv 112 ltac:(lia) ltac:(lia) RPVW) as K. rewrite (A_isyncKitA.nshz112I pv) in K by lia.
    exact K. }
  assert (RS897 : rng RNG (shadow_of S) 897).
  { pose proof (wsr_shzP RNG S 7176 ltac:(lia) ltac:(lia) RSW) as K.
    rewrite (A_updwinF.nshz_al S 7176) in K by (Z.div_mod_to_equations; lia). exact K. }
  (* the live stream's cells *)
  assert (ZSH : rw_cells psegs m (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)]).
  { apply (rw_cells_consP m (pv + 56) (pv + 64)); [exact ZS56| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    apply (rw_cells_consP m (pv + 64) (pv + 72)); [exact ZS64| exact ZS72| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
  pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as C0. pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as C8m.
  cbn [ISLayout.q_strm is_mode iset_head] in C0, C8m. rewrite Z.add_0_r in C0.
  assert (SMD : rw_cells psegs m S [C8 (wz pv); C4 (wz (is_mode s'))]).
  { apply (rw_cells_consP m S (S + 8)); [eapply A_isyncKitA.cell_rw_C8I; [exact C0| exact WS| lia| lia]
                                       | eapply A_isyncKitA.cell_rw_C4I; [exact C8m| exact WS| lia| lia]
                                       | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
  pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
  assert (RMD : HEAD <= is_mode s' <= SYNC) by tauto. clear RG0. unfold HEAD, SYNC in RMD.
  assert (RZA : 0 < ZA0 < 2 ^ 64) by (cbn [ZRepA.hka_za ZRepA.HKA_FA]; unfold A_hookStmt.A_FA_ZALLOC; lia).
  assert (RZF : 0 < ZF0 < 2 ^ 64) by (cbn [ZRepA.hka_zf ZRepA.HKA_FA]; unfold A_hookStmt.A_FA_ZFREE; lia).
  exists s', S, W, h0, AS, nS.
  split; [exact SQR|]. split; [exact SAt|].
  split.
  { unfold A_leafStmt.alfA_geo. unfold HIGHMEM_LO in LOH |- *.
    assert (S0 : 0 < S) by (clear - SI; lia).
    assert (S8 : S mod 8 = 0) by (clear - S16; Z.div_mod_to_equations; lia).
    split; [clear - LOS; lia|]. split; [exact SP16|]. split; [exact SPH|]. split; [clear - LOS LOH; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact PVM|]. split; [clear - APV; lia|].
    split; [exact PVI|]. split; [exact S0|]. split; [exact S8|]. split; [exact SM|].
    split; [clear - ASB ES ESZ; lia|]. split; [exact SI|]. split; [exact APS| exact LOI]. }
  split.
  { unfold A_leafStmt.alfA_fp. split; [exact RIMG|]. split; [exact RSTK|].
    split; [exact RPV|]. split; [exact RPV14|]. split; [exact RS7| exact RS897]. }
  split.
  { unfold A_leafStmt.alfA_live. split; [exact ZSH|]. split; [exact SMD|]. split; [exact SZP|].
    split; [exact SZS|]. split; [exact RZA|]. split; [exact RZF| lia]. }
  split; [exact WAP|]. split; [exact INS|]. split; clear - ES ESZ; lia.   (* r2 (    ): clear-list lia *)
Qed.

(** the twin at its witnesses across a change of memory off the stream, its blocks and below HighMem *)
Lemma pure_keepP : forall Wm (m m' : mem) L HA pv z s S W h,
  ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s S W h ->
  (forall x, pv <= x < pv + 112 -> outside Wm x) -> (forall x, S <= x < S + 7176 -> outside Wm x) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> outside Wm x) ->
  (forall x, 0 <= x < HIGHMEM_LO -> outside Wm x) ->
  munch Wm m m' -> ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m' L HA pv z s S W h.
Proof.
  intros Wm m m' L HA pv z s S W h SAt OP OS OW OL MU.
  pose proof SAt as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV & _).
  pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WIV & _).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & P256).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH47, SM.
  assert (PV47 : pv + 112 <= 2^47) by (clear - PVM; unfold amem_rng, HIGHMEM_LO, SHB in PVM; lia).
  assert (SH : forall a, 0 <= a < 2^47 -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))).
  { intros a Ha. pose proof (shadow_belowP a Ha) as SB.
    apply (munch_atP Wm m m' _ MU); [unfold HIGHMEM_LO in SB; lia| apply OL; exact SB]. }
  apply (ZiRepLawsA.srep_infA_at_keep m m' L HA pv z s S W h SAt).
  - intros x Hx. apply (munch_atP Wm m m' x MU); [lia| apply OP; exact Hx].
  - intros x Hx. unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in Hx.
    apply (munch_atP Wm m m' x MU); [lia| apply OS; exact Hx].
  - intros NW x Hx. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
    apply (munch_atP Wm m m' x MU); [lia| apply (OW NW); exact Hx].
  - intros a Ha. apply SH. lia.
  - intros a Ha. unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in Ha. apply SH. lia.
  - intros NW a Ha. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM). apply SH. lia.
Qed.

(** the read-only calls' memory facts at the return: only the frame changed *)
Lemma pure_ro_postP : forall (m m' : mem) L HA pv z ist s' S W h lo SP,
  ZiSeqR.SEQr ist s' -> ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s' S W h ->
  A_leafStmt.alfA_geo SP lo pv S -> (W <> 0 -> W + arr_len (is_window s') <= lo \/ SP <= W) -> HIGHMEM_LO <= lo ->
  stk_shz0 psegs m SP 16 -> munch [(SP - 16, SP)] m m' ->
  munch ([] ++ [(lo, SP)]) m m' /\ stk_shz0 psegs m' SP 16 /\ ZiRepA.srep_infA m' L HA pv z ist.
Proof.
  intros m m' L HA pv z ist s' S W h lo SP SQ SAt GEO WAP LOH SZ0 MU.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  unfold HIGHMEM_LO in *.
  split.
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [app outside] in Hx |- *. split; [|exact I]. lia. }
  split.
  { unfold stk_shz0 in *. eapply ZiRepLawsA.shz0_keepK; [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| exact SZ0|].
    intros a Ha. pose proof (shadow_belowP a ltac:(lia)) as SB. unfold HIGHMEM_LO in SB.
    apply (munch_atP _ m m' _ MU); [lia| cbn [outside]; split; [lia| exact I]]. }
  unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
  exists s'. split; [exact SQ|]. exists S, W, h.
  apply (pure_keepP [(SP - 16, SP)] m m' L HA pv z s' S W h SAt); [| | | | exact MU].
  - intros x Hx. cbn [outside]. split; [lia| exact I].
  - intros x Hx. cbn [outside]. split; [lia| exact I].
  - intros NW x Hx. cbn [outside]. split; [| exact I]. specialize (WAP NW). lia.
  - intros x Hx. unfold HIGHMEM_LO in Hx. cbn [outside]. split; [lia| exact I].
Qed.

(** the writing calls' memory facts at the return: the frame and w bytes of the state, at S + o, changed
    (zlib 1.4: inflateValidate writes two words, S + 16 .. S + 24, so the width is a parameter; [pure_wr_keepP]
    below is the 4-byte instance, its statement unchanged) *)
Lemma pure_wr_keepWP : forall (m m' : mem) L HA pv z ist s' S W h AS nS lo SP o w,
  ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s' S W h ->
  A_leafStmt.alfA_geo SP lo pv S -> (W <> 0 -> W + arr_len (is_window s') <= lo \/ SP <= W) ->
  17594333495296 <= lo -> stk_shz0 psegs m SP 16 ->
  In (AS, AS + nS) (A_irwStmt.strm_ivlsIA L pv ist) -> AS <= S -> S + 7176 <= AS + nS ->
  0 <= o -> 0 < w -> o + w <= 7176 ->
  munch [(SP - 16, SP); (S + o, S + o + w)] m m' ->
  munch (A_irwStmt.strm_ivlsIA L pv ist ++ [(lo, SP)]) m m' /\ stk_shz0 psegs m' SP 16
  /\ (forall x, S <= x < S + 7176 -> outside [(S + o, S + o + w)] x -> m' (Mem.wa x) = m (Mem.wa x))
  /\ ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m' pv S z
  /\ (W <> 0 -> ZiRepLawsA.agree_on m m' W (W + arr_len (is_window s')))
  /\ ZiRepA.isk_shA m' s' S W pv.
Proof.
  intros m m' L HA pv z ist s' S W h AS nS lo SP o w SAt GEO WAP LOH SZ0 INS AS1 AS2 O0 W0 O1 MU.
  pose proof SAt as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APt & IV & SH).
  pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WIV & _).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & P256).
  pose proof APt as (APS & APW).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH47, SM, APS, APW.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM' & PVA & PI & S0 & S8 & SM' & SST & SI' & SPV & LI).
  unfold amem_rng, HIGHMEM_LO, SHB in SM, PVM. unfold HIGHMEM_LO in SPL.
  assert (OG : forall y, 2147450880 <= y < 17594333495296 -> outside [(SP - 16, SP); (S + o, S + o + w)] y).
  { intros y Hy. cbn [outside]. split; [clear - Hy SPL; lia| split; [clear - Hy SM O0 O1; lia| exact I]]. }
  pose proof (shkeepP _ m m' MU OG) as SHK.
  split.
  { eapply munch_weaken; [| exact MU]. intros x Hx. apply A_isyncKitA.outside_appI in Hx as [HS HL].
    pose proof (outside_inP _ x _ _ INS HS) as NB. cbn [outside] in HL |- *.
    split; [clear - HL LO; lia| split; [clear - NB AS1 AS2 O0 O1; lia| exact I]]. }
  split.
  { unfold stk_shz0 in *. eapply ZiRepLawsA.shz0_keepK; [clear - SPL; lia| clear - SP16; Z.div_mod_to_equations; lia
                                                        | clear - SPL; lia| exact SZ0|].
    intros a Ha. apply SHK. clear - Ha SPL SPH; lia. }
  split.
  { intros x Hx HO. apply (munch_atP _ m m' x MU); [clear - Hx S0 SH47; lia|]. cbn [outside] in HO |- *.
    split; [clear - Hx SST LO; lia| exact HO]. }
  split.
  { apply (zsrepA_keepP _ _ _ m m' pv S z ZS). intros x Hx. apply (munch_atP _ m m' x MU); [clear - Hx PV0 P256; lia|].
    cbn [outside]. split; [clear - Hx PVA LO; lia| split; [clear - Hx SPV O0 O1; lia| exact I]]. }
  split.
  { intros NW x Hx. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM). specialize (WAP NW). specialize (APW NW).
    apply (munch_atP _ m m' x MU); [clear - Hx WH WT; lia|]. cbn [outside].
    split; [clear - Hx WAP LO; lia| split; [clear - Hx APW O0 O1; lia| exact I]]. }
  unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH |- *. destruct SH as (SZP & SZS & SZW).
  split; [eapply ZiRepLawsA.shz0_keepK; [clear - PV0; lia| exact P8| clear - PV0; lia| exact SZP
                                       | intros a Ha; apply SHK; clear - Ha PV0 PVM; lia]|].
  split; [eapply ZiRepLawsA.shz0_keepK; [clear - S0; lia| clear - S16; Z.div_mod_to_equations; lia| clear - S0; lia
                                       | exact SZS| intros a Ha; apply SHK; clear - Ha S0 SH47; lia]|].
  intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
  eapply ZiRepLawsA.shz_keepK; [clear - WH; lia| clear - W16; Z.div_mod_to_equations; lia
                               | rewrite WL; apply Z.pow_pos_nonneg; clear - WB; lia
                               | exact (SZW NW)| intros a Ha; apply SHK; clear - Ha WH WT; lia].
Qed.

(** the 4-byte instance (Undermine here; A_iprwA's inflatePrime) *)
Lemma pure_wr_keepP : forall (m m' : mem) L HA pv z ist s' S W h AS nS lo SP o,
  ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s' S W h ->
  A_leafStmt.alfA_geo SP lo pv S -> (W <> 0 -> W + arr_len (is_window s') <= lo \/ SP <= W) ->
  17594333495296 <= lo -> stk_shz0 psegs m SP 16 ->
  In (AS, AS + nS) (A_irwStmt.strm_ivlsIA L pv ist) -> AS <= S -> S + 7176 <= AS + nS ->
  0 <= o -> o + 4 <= 7176 ->
  munch [(SP - 16, SP); (S + o, S + o + 4)] m m' ->
  munch (A_irwStmt.strm_ivlsIA L pv ist ++ [(lo, SP)]) m m' /\ stk_shz0 psegs m' SP 16
  /\ (forall x, S <= x < S + 7176 -> outside [(S + o, S + o + 4)] x -> m' (Mem.wa x) = m (Mem.wa x))
  /\ ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m' pv S z
  /\ (W <> 0 -> ZiRepLawsA.agree_on m m' W (W + arr_len (is_window s')))
  /\ ZiRepA.isk_shA m' s' S W pv.
Proof.
  intros m m' L HA pv z ist s' S W h AS nS lo SP o SAt GEO WAP LOH SZ0 INS AS1 AS2 O0 O1 MU.
  exact (pure_wr_keepWP m m' L HA pv z ist s' S W h AS nS lo SP o 4 SAt GEO WAP LOH SZ0 INS AS1 AS2 O0
           ltac:(lia) O1 MU).
Qed.

(** ** inflateMark *)
Theorem mark_okA : ZiPureStmtA.inflateMark_stmtA.
Proof.
  unfold ZiPureStmtA.inflateMark_stmtA, ZiPureStmtA.ILEAF_STACK_A.
  intros RNG m L HA F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv z ist SR PRE APT FP.
  destruct (pure_openP RNG m L HA pv z ist lo sp ra fc SR PRE APT FP)
    as (s' & S & W & h0 & AS & nS & SQR & SAt & GEO & FPA & LIVE & WAP & INS & AS1 & AS2).
  pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.
  destruct PRE as (MI & RT & ST & LOS & LOI & LOH & SPH & SP16 & SZ0 & RA2 & FRM). unfold HIGHMEM_LO in LOH.
  pose proof SAt as (_ & _ & SC & _ & _ & _ & _ & RG & _ & WRb & _ & _ & _).
  pose proof WRb as (WS & _ & _). unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WS.
  pose proof (ISLayout.isl_back _ _ _ _ _ _ _ SC) as CBK. pose proof (ISLayout.isl_length _ _ _ _ _ _ _ SC) as CLN.
  pose proof (isl_wasP _ _ _ _ SC) as CWS.
  cbn [is_back is_length is_was iset_head] in CBK, CLN, CWS.
  assert (LNC : rw_cells psegs m (S + 108) [C4 (wz (is_length s'))])
    by (eapply A_isyncKitA.cell_rw_C4I; [exact CLN| exact WS| lia| lia]).
  assert (BWC : rw_cells psegs m (S + 7164) [C4 (wz (is_back s')); C4 (wz (is_was s'))]).
  { apply (rw_cells_consP m (S + 7164) (S + 7168)); [eapply A_isyncKitA.cell_rw_C4I; [exact CBK| exact WS| lia| lia]
                                                  | eapply A_isyncKitA.cell_rw_C4I; [exact CWS| exact WS| lia| lia]
                                                  | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
  pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
  assert (RBK : -2^31 <= is_back s' < 2^31) by tauto.
  assert (RLN : 0 <= is_length s' < 2^32) by tauto.
  assert (RWS : 0 <= is_was s' < 2^32) by tauto.
  assert (RMD : HEAD <= is_mode s' <= SYNC) by tauto. clear RG0. unfold HEAD, SYNC in RMD.
  (* the model's value from the twin's fields: SEQ keeps back, and length / was where they are live *)
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiUpdU.seq_core3 ist s' SQ) as (EMD & _ & _).
  assert (EBK : is_back s' = is_back ist)
    by (destruct SQ as (E & _); unfold InflateIeq.icoreq in E; injection E; intros; assumption).
  assert (CK : Inflate.inflateStateCheck ist = false).
  { unfold Inflate.inflateStateCheck. rewrite <- EMD. unfold HEAD, SYNC. apply orb_false_iff.
    split; apply Z.ltb_ge; lia. }
  assert (EV : is_back s' * 65536 + A_leafStmt.amk_low (is_mode s') (is_length s') (is_was s')
               = InflateApi2.inflateMark_m ist).
  { pose proof SQ as (_ & _ & LL & _ & LW & _).
    unfold InflateApi2.inflateMark_m, A_leafStmt.amk_low. rewrite CK, EMD, EBK. unfold COPY, MATCH.
    destruct (Z.eqb_spec (is_mode ist) 16195) as [EC|EC].
    - rewrite (LL ltac:(left; unfold InflateIeq.live_length; rewrite EC; reflexivity)). reflexivity.
    - destruct (Z.eqb_spec (is_mode ist) 16204) as [EM|EM]; [|reflexivity].
      rewrite (LL ltac:(left; unfold InflateIeq.live_length; rewrite EM; reflexivity)).
      rewrite (LW ltac:(unfold InflateIeq.live_was; rewrite EM; reflexivity)). reflexivity. }
  assert (RV : -2^63 <= InflateApi2.inflateMark_m ist < 2^63).
  { rewrite <- EV. unfold A_leafStmt.amk_low.
    pose proof (Z.mod_pos_bound (is_was s' - is_length s') (2^32) ltac:(lia)).
    destruct (is_mode s' =? 16195); [|destruct (is_mode s' =? 16204)]; lia. }
  (* the walk *)
  assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (SP := bv_unsigned sp) in *. clearbody SP. subst sp.
  refine (A_leafF.amkA_ok RNG F fc SP lo pv S _ m ZA0 ZF0 (is_mode s') (is_back s') (is_was s') (is_length s')
            ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            GEO FPA ST MI RT LIVE LNC BWC RLN RWS RBK _).
  intros m' b1 b2 b3 b4 b5 b6 b7 MU WM MI' RT' ST'. cbv beta. rewrite EV.
  split; [exact RV|].
  destruct (pure_ro_postP m m' L HA pv z ist s' S W h0 lo SP SQR SAt GEO WAP LOH SZ0 MU) as (MU' & SZ' & SR').
  unfold ZiPureStmtA.zi_retLA.
  exists t0, t1, t2, b1, b2, b3, b4, b5, b6, b7, t3, t4, t5, t6, fc, m'.
  rewrite (MState.unsigned_lit SP) by lia.
  split; [reflexivity|]. split; [exact FRM|]. split; [exact MU'|]. split; [exact WM|]. split; [exact MI'|].
  split; [exact RT'|]. split; [exact ST'|]. split; [exact SZ'| exact SR'].
Qed.

(* r2 (as ZiPureStmtA r2: inflateCodesUsed / inflateSyncPoint / inflateValidate / inflateUndermine not linked in the r2 pins): codesused_okA dropped *)

(* r2 (as ZiPureStmtA r2: inflateCodesUsed / inflateSyncPoint / inflateValidate / inflateUndermine not linked in the r2 pins): syncpoint_okA dropped *)

(* r2 (as ZiPureStmtA r2: inflateCodesUsed / inflateSyncPoint / inflateValidate / inflateUndermine not linked in the r2 pins): validate_okA dropped *)

(* r2 (as ZiPureStmtA r2: inflateCodesUsed / inflateSyncPoint / inflateValidate / inflateUndermine not linked in the r2 pins): undermine_okA dropped *)

End Pure.
