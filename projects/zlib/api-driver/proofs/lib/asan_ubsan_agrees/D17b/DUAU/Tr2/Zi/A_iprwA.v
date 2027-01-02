(*                      (                     ; the             /       ,                     the Both route): D17b/DUAU/Tr2/Zi/
   A_iprwA.v = THE PROOF of the placed AU call law                                  (Theorem prime_okA), composing my AU
   walk                     with the placed AU kits            (        ) and                (        ). Base: the 11-15
   Both text D17b/Both/DUA/Zi/A_iprwA.v (           , unreplayed, replay check 0, md5         ) by the shared bundle
                                        (3ceb6036) with                 (d420cb18), then                (48f63fe4) with
                   (2cd803a4): 0 REVIEW lines,            (fea33865) 0, retarget changed 0 lines. Names and statements
   kept. One change, proof only (     speed): in pr_wr_keepR every lia over the facts it uses (clear - ..). *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              2 border Require(s) re-pointed at the twin's D17b/ texts, 5 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_iprwA.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*            (ASan arm 19's inflatePrime,           ;            arm 19 goes with arm 15's pure pair): THE PROOF of
   A_iprwStmt.inflatePrime_stmtA, in A_pureA's form: pc-inflate's machine piece A_primeF.aprA_ok composed with
   srep_infA's cells.
   - [A_pureA.pure_openP] opens the representation at the call's premises (the 16-byte frame);
   - a refused call (bits > 16, or state->bits + bits > 32) keeps the twin (A_pureA.pure_ro_postP);
   - the others write hold / bits at S + 96 .. S + 108 ([pr_wr_keepR], A_pureA.pure_wr_keepP's for the 12 bytes), and the
     twin takes the same two stores (ZiUpdU.seq_upd_hold_bits);
   - the model: the walk's apr_hold / apr_bits are InflateApi2.inflatePrime_m's ([prime_okR]; U's ZiApiU.prime_hold
     keeps the sum below 2^32). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_leafStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_primeStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_primeF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iprwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiApiU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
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
(** a cell list from its head cell and its tail, and back (A_isyncA's) *)
Lemma rw_cells_consP : forall (m : mem) A A' c cs, rw_cells psegs m A [c] -> rw_cells psegs m A' cs ->
  A' = A + Z.of_nat (csize c) -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A A' c cs H1 H2 E. change (c :: cs) with ([c] ++ cs). apply Startup_kit.rw_cells_app. split; [exact H1|].
  cbn [cells_size Nat.add]. rewrite Nat.add_0_r. rewrite <- E. exact H2.
Qed.
Lemma rw_cells_headP : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) -> rw_cells psegs m A [c].
Proof. intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply Startup_kit.rw_cells_app in H. exact (proj1 H). Qed.
Lemma rw_cells_tailP : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) ->
  rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply Startup_kit.rw_cells_app in H.
  destruct H as [_ H]. cbn [cells_size Nat.add] in H. rewrite Nat.add_0_r in H. exact H.
Qed.

(** ** the model: a refused call, and the walk's stores as inflatePrime_m's *)
Lemma prime_errR : forall ist bits value, Inflate.inflateStateCheck ist = false ->
  ~ A_primeStmt.apr_ok bits (is_bits ist) -> InflateApi2.inflatePrime_m ist bits value = (ist, Z_STREAM_ERROR).
Proof.
  intros ist bits value CK NOK. unfold A_primeStmt.apr_ok in NOK.
  assert (B0 : 0 < bits) by (destruct (Z_le_gt_dec bits 0); [exfalso; apply NOK; left; lia| lia]).
  assert (B1 : 16 < bits \/ 32 < is_bits ist + bits).
  { destruct (Z_le_gt_dec bits 16); [| left; lia]. destruct (Z_le_gt_dec (is_bits ist + bits) 32); [| right; lia].
    exfalso. apply NOK. right. lia. }
  unfold InflateApi2.inflatePrime_m. rewrite CK.
  rewrite (proj2 (Z.eqb_neq bits 0)) by lia. rewrite (proj2 (Z.ltb_ge bits 0)) by lia.
  destruct (Z.ltb_spec 16 bits); [reflexivity|]. rewrite (proj2 (Z.ltb_lt 32 (is_bits ist + bits))) by lia. reflexivity.
Qed.

(** the shifted value as the walk computes it: below 2^(sb + bits), so the 32- and 64-bit wraps are the identity *)
Lemma prime_sumR : forall hold sb bits value, 0 < bits <= 16 -> 0 <= sb -> sb + bits <= 32 -> 0 <= hold < 2 ^ sb ->
  (hold + (Z.land value (2 ^ bits - 1) * 2 ^ sb) mod 2 ^ 32) mod 2 ^ 64
  = hold + Z.shiftl (Z.land value (Z.ones bits)) sb
  /\ 0 <= hold + Z.shiftl (Z.land value (Z.ones bits)) sb < 2 ^ (sb + bits)
  /\ 2 ^ (sb + bits) <= 2 ^ 32.
Proof.
  intros hold sb bits value B S0 SB H.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiApiU.prime_hold hold value bits sb ltac:(lia) S0 SB H) as HX.
  assert (P32 : 2 ^ (sb + bits) <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
  replace (2 ^ bits - 1) with (Z.ones bits) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones in HX |- * by lia. rewrite Z.shiftl_mul_pow2 in HX |- * by lia.
  assert (XP : 0 <= value mod 2 ^ bits * 2 ^ sb).
  { pose proof (Z.mod_pos_bound value (2 ^ bits) ltac:(lia)). pose proof (Z.pow_pos_nonneg 2 sb ltac:(lia) S0). nia. }
  rewrite (Z.mod_small (value mod 2 ^ bits * 2 ^ sb) (2 ^ 32)) by lia.
  rewrite Z.mod_small by lia. split; [reflexivity| split; lia].
Qed.

Lemma prime_okR : forall ist hold sb bits value, Inflate.inflateStateCheck ist = false ->
  is_hold ist = hold -> is_bits ist = sb -> 0 <= sb -> 0 <= hold < 2 ^ sb -> A_primeStmt.apr_ok bits sb ->
  InflateApi2.inflatePrime_m ist bits value
  = (iset_bits (iset_hold ist (A_primeStmt.apr_hold hold sb bits value)) (A_primeStmt.apr_bits sb bits), Z_OK).
Proof.
  intros ist hold sb bits value CK EH EB S0 H OK. subst hold sb.
  unfold InflateApi2.inflatePrime_m, A_primeStmt.apr_hold, A_primeStmt.apr_bits. rewrite CK.
  destruct (Z.eqb_spec bits 0) as [E|E]; [destruct ist; reflexivity|].
  destruct (Z.ltb_spec bits 0) as [L|L]; [reflexivity|].
  destruct OK as [OK|OK]; [lia|].
  rewrite (proj2 (Z.ltb_ge 16 bits)) by lia. rewrite (proj2 (Z.ltb_ge 32 (is_bits ist + bits))) by lia. cbn [orb].
  destruct (prime_sumR (is_hold ist) (is_bits ist) bits value ltac:(lia) S0 ltac:(lia) H) as (E1 & _).
  rewrite E1. reflexivity.
Qed.

(** the walk's new hold / bits keep srep_infA's ranges *)
Lemma prime_rangesR : forall hold sb bits value, 0 <= hold < 2 ^ 64 -> hold < 2 ^ sb -> 0 <= sb < 64 ->
  A_primeStmt.apr_ok bits sb ->
  0 <= A_primeStmt.apr_hold hold sb bits value < 2 ^ 64 /\ 0 <= A_primeStmt.apr_bits sb bits < 64
  /\ A_primeStmt.apr_hold hold sb bits value < 2 ^ A_primeStmt.apr_bits sb bits.
Proof.
  intros hold sb bits value HR HB SR OK. unfold A_primeStmt.apr_hold, A_primeStmt.apr_bits.
  destruct (Z.eqb_spec bits 0) as [E|E]; [lia|].
  destruct (Z.ltb_spec bits 0) as [L|L]; [cbn; lia|].
  destruct OK as [OK|OK]; [lia|].
  destruct (prime_sumR hold sb bits value ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (E1 & R1 & P32).
  rewrite E1. change (2 ^ 64) with (2 ^ 32 * 2 ^ 32). lia.
Qed.

(** ** the writing calls' memory facts: the frame and hold / bits (S + 96 .. S + 108) changed (A_pureA.pure_wr_keepP's) *)
Lemma pr_wr_keepR : forall (m m' : mem) L HA pv z ist s' S W h AS nS lo SP,
  ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s' S W h ->
  A_leafStmt.alfA_geo SP lo pv S -> (W <> 0 -> W + arr_len (is_window s') <= lo \/ SP <= W) ->
  17594333495296 <= lo -> stk_shz0 psegs m SP 16 ->
  In (AS, AS + nS) (A_irwStmt.strm_ivlsIA L pv ist) -> AS <= S -> S + 7176 <= AS + nS ->
  munch [(SP - 16, SP); (S + 96, S + 108)] m m' ->
  munch (A_irwStmt.strm_ivlsIA L pv ist ++ [(lo, SP)]) m m' /\ stk_shz0 psegs m' SP 16
  /\ (forall x, S <= x < S + 7176 -> outside [(S + 96, S + 108)] x -> m' (Mem.wa x) = m (Mem.wa x))
  /\ ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m' pv S z
  /\ (W <> 0 -> ZiRepLawsA.agree_on m m' W (W + arr_len (is_window s')))
  /\ ZiRepA.isk_shA m' s' S W pv.
Proof.
  intros m m' L HA pv z ist s' S W h AS nS lo SP SAt GEO WAP LOH SZ0 INS AS1 AS2 MU.
  pose proof SAt as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APt & IV & SH).
  pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WIV & _).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & P256).
  pose proof APt as (APS & APW).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH47, SM, APS, APW.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM' & PVA & PI & S0 & S8 & SM' & SST & SI' & SPV & LI).
  unfold amem_rng, HIGHMEM_LO, SHB in SM, PVM. unfold HIGHMEM_LO in SPL.
  assert (OG : forall y, 2147450880 <= y < 17594333495296 -> outside [(SP - 16, SP); (S + 96, S + 108)] y).
  (*                (speed, proof only): every lia below over the facts it uses only (clear - ..). Over the whole
     context each one case-split the eight disjunctive geometry facts (PVA SST SPV WAP SM PVM APS APW): 6 - 20 s user each *)
  { intros y Hy. cbn [outside]. split; [clear - Hy SPL; lia| split; [clear - Hy SM; lia| exact I]]. }
  pose proof (A_pureA.shkeepP _ m m' MU OG) as SHK.
  split.
  { eapply munch_weaken; [| exact MU]. intros x Hx. apply A_isyncKitA.outside_appI in Hx as [HS HL].
    pose proof (A_pureA.outside_inP _ x _ _ INS HS) as NB. cbn [outside] in HL |- *.
    split; [clear - HL LO; lia| split; [clear - NB AS1 AS2; lia| exact I]]. }
  split.
  { unfold stk_shz0 in *.
    eapply ZiRepLawsA.shz0_keepK; [clear - SPL; lia| clear - SP16; Z.div_mod_to_equations; lia| clear; lia| exact SZ0|].
    intros a Ha. apply SHK. clear - Ha SPL SPH; lia. }
  split.
  { intros x Hx HO. apply (A_pureA.munch_atP _ m m' x MU); [clear - Hx S0 SH47; lia|]. cbn [outside] in HO |- *.
    split; [clear - Hx SST LO; lia| exact HO]. }
  split.
  { apply (A_pureA.zsrepA_keepP _ _ _ m m' pv S z ZS). intros x Hx.
    apply (A_pureA.munch_atP _ m m' x MU); [clear - Hx PV0 P256; lia|].
    cbn [outside]. split; [clear - Hx PVA LO; lia| split; [clear - Hx SPV; lia| exact I]]. }
  split.
  { intros NW x Hx. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM). specialize (WAP NW). specialize (APW NW).
    apply (A_pureA.munch_atP _ m m' x MU); [clear - Hx WH WT; lia|]. cbn [outside].
    split; [clear - Hx WAP LO; lia| split; [clear - Hx APW; lia| exact I]]. }
  unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH |- *. destruct SH as (SZP & SZS & SZW).
  split; [eapply ZiRepLawsA.shz0_keepK; [clear - PV0; lia| exact P8| clear; lia| exact SZP
                                       | intros a Ha; apply SHK; clear - Ha PV0 PVM; lia]|].
  split; [eapply ZiRepLawsA.shz0_keepK; [clear - S0; lia| clear - S16; Z.div_mod_to_equations; lia| clear; lia| exact SZS
                                       | intros a Ha; apply SHK; clear - Ha S0 SH47; lia]|].
  intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
  eapply ZiRepLawsA.shz_keepK; [clear - WH; lia| clear - W16; Z.div_mod_to_equations; lia
                               | rewrite WL; apply Z.pow_pos_nonneg; clear - WB; lia
                               | exact (SZW NW)| intros a Ha; apply SHK; clear - Ha WH WT; lia].
Qed.

Section PrA.
Context {rc : runConstT}.

(** ** inflatePrime *)
Theorem prime_okA : A_iprwStmt.inflatePrime_stmtA.
Proof.
  unfold A_iprwStmt.inflatePrime_stmtA, A_iprwStmt.IPR_STACK_A.
  intros RNG m L HA F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv bits value z ist SR PRE APT FP BR VR.
  destruct (A_pureA.pure_openP RNG m L HA pv z ist lo sp ra fc SR PRE APT FP)
    as (s' & S & W & h0 & AS & nS & SQR & SAt & GEO & FPA & LIVE & WAP & INS & AS1 & AS2).
  pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.   (* zlib 1.4: the twin's relation is SEQr *)
  destruct PRE as (MI & RT & ST & LOS & LOI & LOH & SPH & SP16 & SZ0 & RA2 & FRM). unfold HIGHMEM_LO in LOH.
  pose proof SAt as (ZSR & GZ & SC & _ & _ & _ & _ & RG & _ & WRb & _ & IV & _).
  pose proof IV as (S16 & SI & SH47 & _).
  pose proof WRb as (WS & _ & _). unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WS, SH47.
  pose proof (ISLayout.isl_hold _ _ _ _ _ _ _ SC) as CHL. pose proof (ISLayout.isl_bits _ _ _ _ _ _ _ SC) as CBT.
  cbn [is_hold is_bits iset_head] in CHL, CBT.
  pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
  assert (RHL : 0 <= is_hold s' < 2 ^ 64) by tauto.
  assert (RHB : is_hold s' < 2 ^ is_bits s') by tauto.
  assert (RBT : 0 <= is_bits s' < 64) by (split; [tauto| tauto]).
  assert (RMD : HEAD <= is_mode s' <= SYNC) by tauto. clear RG0. unfold HEAD, SYNC in RMD.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiUpdU.seq_core3 ist s' SQ) as (EMD & _ & _).
  assert (EBT : is_bits s' = is_bits ist)
    by (destruct SQ as (E & _); unfold InflateIeq.icoreq in E; injection E; intros; first [assumption| symmetry; assumption]).
  assert (EHL : is_hold s' = is_hold ist)
    by (destruct SQ as (E & _); unfold InflateIeq.icoreq in E; injection E; intros; first [assumption| symmetry; assumption]).
  assert (CK : Inflate.inflateStateCheck ist = false).
  { unfold Inflate.inflateStateCheck. rewrite <- EMD. unfold HEAD, SYNC. apply orb_false_iff.
    split; apply Z.ltb_ge; lia. }
  assert (HB : rw_cells psegs m (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))]).
  { apply (rw_cells_consP _ _ (S + 104)); [| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    - eapply A_isyncKitA.cell_rw_C8I; [exact CHL| exact WS| lia| lia].
    - eapply A_isyncKitA.cell_rw_C4I; [exact CBT| exact WS| lia| lia]. }
  assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (SP := bv_unsigned sp) in *. clearbody SP. subst sp.
  refine (A_primeF.aprA_ok RNG F fc SP lo pv S bits value _ m ZA0 ZF0 (is_mode s') (is_hold s') (is_bits s')
            ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            GEO FPA ST MI RT LIVE HB RHL RBT BR VR _ _).
  - (* refused: the twin kept *)
    intros NOK m' b0 b1 c1 c2 c3 c4 c5 c6 c7 MU WM MI' RT' ST'. cbv beta.
    rewrite EBT in NOK. rewrite (prime_errR ist bits value CK NOK). cbv beta iota.
    destruct (A_pureA.pure_ro_postP m m' L HA pv z ist s' S W h0 lo SP SQR SAt GEO WAP LOH SZ0 MU) as (MU' & SZ' & SR').
    unfold A_irwStmt.zi_retA.
    exists b0, b1, t2, c1, c2, c3, c4, c5, c6, c7, t3, t4, t5, t6, fc, m'.
    rewrite (MState.unsigned_lit SP) by lia.
    split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_STREAM_ERROR; lia|].
    split; [eapply munch_weaken; [| exact MU']; intros x Hx; apply A_isyncKitA.outside_appI in Hx as [_ Hx]; exact Hx|].
    split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|]. split; [exact SZ'| exact SR'].
  - (* hold / bits written *)
    intros OK m' b0 b1 c1 c2 c3 c4 c5 c6 c7 MU WM MI' RT' ST' LIVE' HB'. cbv beta.
    rewrite (prime_okR ist (is_hold s') (is_bits s') bits value CK (eq_sym EHL) (eq_sym EBT) ltac:(lia) ltac:(lia) OK).
    cbv beta iota.
    destruct (prime_rangesR (is_hold s') (is_bits s') bits value RHL RHB RBT OK) as (RVH & RVB & RHV).
    set (vh := A_primeStmt.apr_hold (is_hold s') (is_bits s') bits value) in *.
    set (vb := A_primeStmt.apr_bits (is_bits s') bits) in *.
    destruct (pr_wr_keepR m m' L HA pv z ist s' S W h0 AS nS lo SP SAt GEO WAP LOH SZ0 INS AS1 AS2 MU)
      as (MU' & SZ' & KS & ZS' & AW & SH').
    pose proof (rw_cells_tailP _ _ _ _ HB') as K88. apply rw_cells_headP in HB'. rename HB' into K80.
    replace (S + 96 + Z.of_nat (csize (C8 (wz vh)))) with (S + 104) in K88 by (cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; ring).
    apply A_isyncKitA.c8_cellA in K80; [| lia]. apply A_isyncKitA.c4_cellA in K88; [| lia].
    unfold A_irwStmt.zi_retA.
    exists b0, b1, t2, c1, c2, c3, c4, c5, c6, c7, t3, t4, t5, t6, fc, m'.
    rewrite (MState.unsigned_lit SP) by lia.
    split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; lia|]. split; [exact MU'|]. split; [exact WM|].
    split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|]. split; [exact SZ'|].
    unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
    exists (iset_bits (iset_hold s' vh) vb).
  split; [apply ZiSeqR.seqr_mk; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiUpdU.seq_upd_hold_bits; exact SQ| exact (ZiSeqR.seqr_reqwrap _ _ SQR)
                                | exact (ZiSeqR.seqr_reqbits _ _ SQR)]|].
    exists S, W, h0.
    apply (A_isyncKitA.srep_infA_at_updA m m' L HA pv z z s' (iset_bits (iset_hold s' vh) vb) S W h0 h0 SAt).
    + intros x Hx. apply KS; [lia| cbn [outside]; split; [lia| exact I]].
    + exact AW.
    + exact WM.
    + exact ZS'.
    + cbn [is_head iset_bits iset_hold]. exact GZ.
    + eapply (A_isyncKitA.isl_fupdWA m m' [(S + 96, S + 108)] S _ (iset_head s' h0) _ SC); [lia| lia| exact KS|].
      clear - K80 K88. unfold ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
      A_isyncKitA.fupdW_goA ltac:(first [exact K80| exact K88]).
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiUpdU.isk_ranges_hold_bits _ _ _ RG RVH RVB RHV).
    + exact IV.
    + exact SH'.
Qed.

End PrA.
