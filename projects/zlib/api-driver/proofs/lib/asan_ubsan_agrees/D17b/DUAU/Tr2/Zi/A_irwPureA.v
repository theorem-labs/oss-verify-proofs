(*                                (                        ;                    assignment,        route   ; AU r2 = the
   ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zi/A_irwPureA.v = the AU RELABEL of the green ASan r2 text
                                md5                                  (placed in      ) by                          
                 (          2646537a): path rewrites 9, AddrA. 8, DAImg. 0; REVIEW lines 1 (REVIEW-VOCAB=1: the ArmStmtA
   import; the text uses only ArmStmtA.ab3_addr / ab3_size, image-free projections that the AU ArmStmtA defines; checked by the
   .glob R lines and                      ). Walk-free: it names no zlib function (                     ). An input of the AU
   A_igdwA (                      ). Hand edits after the relabel: none. Statements kept word for word. Symbol plus offset
   only. *)
(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zi/A_irwPureA.v (       , md5                                 ) by               (one statement line: the image footprint premise -> AddrAU.img_lo / img_hi form) +             ; bundle claim                 resetkeep_okA dropped (inflateResetKeep not linked; A_irwStmt.inflateResetKeep_stmtA gone), with the A_irkF import (A_irkF dropped;                     ); its other 21 declarations (18 Lemmas, 3 Definitions) word for word in statement. Decimals kept: ShadowA.SHB and 2^44 + SHB (the runtime shadow bound).         the Require of Zi/A_irF dropped: it was dead already in         (the zlib 1.4 edition moved inflateReset's proof to A_irwA; A_irF occurs only in comments here).     (      rounds p1 / p2: 36.6 -> 5.2 s u): `clear -` lists before six lia / tauto calls, proofs only. Statements unchanged. *)
(* reloc14 c11bce6a81e4eb53dbe79f0c21f2d43d *)
(*            (ASan arm 15's pure pair,           ;           placed arm 15 with           ): THE PROOFS of
   A_irwStmt.inflateResetKeep_stmtA and inflateReset_stmtA. Each composes its machine piece (A_irkF.airkA_ok /
   A_irF.airA_ok, __asan_memset by D6A.AsanCalleeF6a.asan_memset_run6aF_ok) with srep_infA's cells:
   - [rk_openA] opens the representation at the call's premises (A_pureA.pure_openP's, with the 48 / 64-byte frame and
     __asan_memset's window below it): the SEQ twin, its witnesses, and the walk's geometry, footprint and cells; the
     walk reads wrap with lwu, so it takes the int as its 32-bit word (wrap mod 2^32);
   - [rk_memA] moves the walk's write set to the post's: memset's window's shadow is zero before and after, so its bytes
     are kept; the stack's shadow is the window's and the frame's;
   - the twin takes U's reset (                rk_upd / zrk / rk_model / seq_rk, rw_upd / r_model / seq_rw) and is
     re-established at the same witnesses through A_isyncKitA's update lemmas. NEW.
   zlib 1.4 (                 ): this text proves inflateResetKeep_stmtA only (inflateReset is a hook call at 1.4,
   see the note at the end); the twin's relation is                    rk_openA hands it out, resetkeep_okA
   re-makes it (the reset does not write the requested pair). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge MState InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt ZiRepA ZiRepLawsA A_isyncKitA A_updwinF A_rkKitA A_irkStmt A_irStmt A_irwStmt A_pureA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
Local Notation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).

(** ** small facts *)
(** a cell list from its head cell and its tail, and back (A_isyncA's) *)
Lemma rw_cells_consR : forall (m : mem) A A' c cs, rw_cells psegs m A [c] -> rw_cells psegs m A' cs ->
  A' = A + Z.of_nat (csize c) -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A A' c cs H1 H2 E. change (c :: cs) with ([c] ++ cs). apply Startup_kit.rw_cells_app. split; [exact H1|].
  cbn [cells_size Nat.add]. rewrite Nat.add_0_r. rewrite <- E. exact H2.
Qed.
Lemma rw_cells_headR : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) -> rw_cells psegs m A [c].
Proof. intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply Startup_kit.rw_cells_app in H. exact (proj1 H). Qed.
Lemma rw_cells_tailR : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) ->
  rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply Startup_kit.rw_cells_app in H.
  destruct H as [_ H]. cbn [cells_size Nat.add] in H. rewrite Nat.add_0_r in H. exact H.
Qed.
(** H : cells at A from c :: cs  ~>  H1 : the cell c at A, H : cs at A' *)
Ltac peelR H H1 A' :=
  let T := fresh "T" in
  pose proof (rw_cells_tailR _ _ _ _ H) as T; apply rw_cells_headR in H; rename H into H1; rename T into H;
  lazymatch type of H with rw_cells _ _ ?a _ =>
    replace a with A' in H by (cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; ring) end.
(** the goal's cell list from its head and its tail at A' *)
Ltac rwc A' := apply (rw_cells_consR _ _ A'); [| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].

(** ISLayout has no read lemma for dmax (+28) (A_isyncA.isl_dmaxI's) *)
Lemma isl_dmaxR : forall (m : mem) S p s,
  ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S p s ->
  MemRel.cell Segs6a.s6a_segs m (S + 32) 4 (is_dmax s).
Proof.
  intros m S p s H. unfold ISLayout.isl_scalars, ISLayout.isl_layout, ISLayout.isl_vals in H.
  cbn [MemRel.fields] in H. destruct H as (_ & _ & _ & _ & _ & _ & C & _). exact C.
Qed.

(** sixteen zero bytes as two zero words *)
Lemma cb16_c8zR : forall (m : mem) A, rw_cells psegs m A [CB 16 (repeat (Z_to_bv 8 0) 16)] ->
  rw_cells psegs m A [C8 (wz 0); C8 (wz 0)].
Proof.
  intros m A H. eapply InitMem.rw_cells_recast; [exact H| cbn; repeat split; exact I| reflexivity| reflexivity].
Qed.

(** an int's 32-bit word: zero exactly when the int is, the same low bit *)
Lemma w32_zeroR : forall w, -2^31 <= w < 2^31 -> (w mod 2^32 =? 0) = (w =? 0).
Proof.
  intros w Hw. destruct (Z.eqb_spec w 0) as [E|E]; [subst w; reflexivity|].
  apply Z.eqb_neq. intros M. apply E. Z.div_mod_to_equations. lia.
Qed.

(** the shadow of client memory: in the shadow gap, monotone, granule by granule *)
Lemma sh_lowR : forall y, 0 <= y -> 2147450880 <= shadow_of y.
Proof. intros y Hy. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.
Lemma sh_highR : forall y, 0 <= y < 2 ^ 47 -> shadow_of y < 17594333495296.
Proof. intros y Hy. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.
Lemma sh_monoR : forall y y', 0 <= y <= y' -> shadow_of y <= shadow_of y'.
Proof.
  intros y y' Hy. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  pose proof (Z.div_le_mono y y' 8 ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma sh_ltR : forall y P, 0 <= y < P -> P mod 8 = 0 -> shadow_of y < shadow_of P.
Proof. intros y P Hy HP. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

(** off both lists, off their concatenation *)
Lemma outside_appR : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H1 H2; cbn [app outside] in *; [exact H2|].
  destruct H1 as [A B]. split; [exact A| exact (IH W2 x B H2)].
Qed.

(** a point off the struct is off every range inside it *)
Lemma outside_rngR : forall (Wst : list (Z * Z)) S x, Forall (fun iv => S <= fst iv /\ snd iv <= S + 7176) Wst ->
  ~ (S <= x < S + 7176) -> outside Wst x.
Proof.
  induction Wst as [|[l h] Wst IH]; intros S x HF HX; cbn [outside]; [exact I|].
  inversion HF as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [lia| exact (IH S x H2 HX)].
Qed.

(** two zero shadow windows at one place agree byte for byte (the shadow lies above the image) *)
Lemma shz0_bothR : forall (m m' : mem) P len x, shz0 psegs m P len -> shz0 psegs m' P len ->
  AddrAU.img_hi <= shadow_of P -> shadow_of P <= x < shadow_of P + Z.of_nat (nshz P len) ->
  m' (Mem.wa x) = m (Mem.wa x).
Proof.
  intros m m' P len x H H' HI Hx. unfold shz0, u8ro in H, H'.
  destruct H as (H0 & H1 & H). destruct H' as (_ & _ & H'). rewrite repeat_length in H1.
  assert (Hi : (Z.to_nat (x - shadow_of P) < length (repeat (Z_to_bv 8 0) (nshz P len)))%nat)
    by (rewrite repeat_length; lia).
  specialize (H _ Hi). specialize (H' _ Hi).
  rewrite Z2Nat.id in H, H' by lia. replace (shadow_of P + (x - shadow_of P)) with x in H, H' by ring.
  rewrite ref_mrd_overlay in H, H' by (rewrite Mem.wa_unsigned by lia; lia).
  rewrite H, H'. reflexivity.
Qed.

(** ** the call's frame: n bytes with __asan_memset's window below (A_irkStmt.airkA_geo / airkA_fp at n = 48,
    A_irStmt.airA_geo / airA_fp at n = 64) *)
Definition rk_geo (n sp lo pv S : Z) : Prop :=
  lo + n + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - n - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAU.img_hi <= pv
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 7176 /\ (S + 7176 <= lo \/ sp <= S) /\ AddrAU.img_hi <= S
  /\ (pv + 112 <= S \/ S + 7176 <= pv) /\ AddrAU.img_hi <= lo.
Definition rk_fp (n : Z) (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - n - AM_STK) (n + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG S 7176 /\ rng RNG (shadow_of S) 897.
(** the walks' write set outside the struct: the stack window, memset's window's shadow, the z_stream's groups
    (zlib 1.4: four, with data_type at pv + 88, which the 1.4 inflateResetKeep zeroes) *)
Definition rk_W (n sp pv : Z) : list (Z * Z) :=
  [(sp - n - AM_STK, sp); (shadow_of (sp - n - AM_STK), shadow_of (sp - n)); (pv + 16, pv + 24); (pv + 40, pv + 56);
   (pv + 88, pv + 92); (pv + 96, pv + 104)].

Section RkA.
Context {rc : runConstT}.

(** ** the representation at a call's premises *)
(*                   (the strong reset contract, A_irwStmt.inflateReset_stmtA_cur): the opened form, at a GIVEN
   twin and its addresses; rk_openA below is this lemma after opening srep_infA *)
Lemma rk_open_atA : forall RNG (m : mem) (L : N -> option ablk3) HA pv z ist lo (sp ra : word) fc n s' S W h,
  0 < n -> n mod 16 = 0 ->
  ZiSeqR.SEQr ist s' -> ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s' S W h ->
  A_irwStmt.zi_preA m lo sp ra fc (n + AM_STK) ->
  A_irwStmt.zi_apartA L pv ist lo sp -> A_irwStmt.zi_fpA RNG m L pv ist sp (n + AM_STK) ->
  exists AS nS mw,
       rk_geo n (bv_unsigned sp) lo pv S /\ rk_fp n RNG (bv_unsigned sp) pv S
    /\ (W <> 0 -> W + arr_len (is_window s') <= lo \/ bv_unsigned sp <= W)
    /\ In (AS, AS + nS) (A_irwStmt.strm_ivlsIA L pv ist) /\ AS <= S /\ S + 7176 <= AS + nS
    /\ stk_shz0 psegs m (bv_unsigned sp - n) AM_STK
    /\ rw_cells psegs m (pv + 40) [C8 (wz (zs_total_out z)); C8 (wz mw); C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)]
    /\ 0 <= mw < 2 ^ 64
    /\ Callee6a.asan_win m (pv + 40) 16 /\ CalleeF6a.win_shad_rng RNG (pv + 40) 16
    /\ A_irkStmt.airk_state0 m pv S (is_mode s') (is_last s') (is_wrap s' mod 2 ^ 32) (is_havedict s') (is_flags s')
         (is_dmax s') (is_total s') h (is_hold s') (is_bits s')
         (ISLayout.codeptr_addr ZiRepA.LENFIX_A ZiRepA.DISTFIX_A S (is_lencode s'))
         (ISLayout.codeptr_addr ZiRepA.LENFIX_A ZiRepA.DISTFIX_A S (is_distcode s'))
         (S + 1384 + 4 * is_next s') (is_sane s') (is_back s')
    /\ rw_cells psegs m (S + 72) [C4 (wz (is_wsize s')); C4 (wz (is_whave s')); C4 (wz (is_wnext s'))].
Proof.
  intros RNG m L HA pv z ist lo sp ra fc n s' S W h0 N0 N16 SQR SAt PRE APT FP.
  destruct PRE as (MI & RT & ST & LOS & LOI & LOH & SPH & SP16 & SZ0 & RA2 & FRM).
  destruct FP as (RIMG & RIMGS & RSTK & FPZ & FPB).
  pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.   (* zlib 1.4: the twin's relation is SEQr *)
  pose proof SAt as (ZSR & GZ & SC & LN & WK & CD & WN & RG & BL & WRb & APt & IV & SH).
  pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WIV & _).
  pose proof ZSR as (ZS56 & ZS64 & ZS72 & _ & _ & ZTO & _ & _ & (ma & EMA & ZMS) & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof WRb as (WS & WW & WZ).
  pose proof APt as (APS & APW).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH47, SM, APS, APW, WS.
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
    pose proof (APT _ INW) as AWB. cbn [fst snd] in AWB. clear - AWB EW1 EW2; lia. }
  (* the footprint of the z_stream and of the state *)
  pose proof (FPZ pv 112 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RPV & RPVW).
  pose proof (FPZ (pv + 40) 16 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & AWN & _ & WSR).
  pose proof (FPB (is_self_blk ist) (pS, AS, nS) ltac:(unfold LibRepA.inf_blksA; left; reflexivity) LS' S 7176)
    as KS.
  cbn [ab3_addr ab3_size fst snd] in KS.
  destruct (KS ltac:(clear - ES ESZ; lia) ltac:(clear - ES ESZ; lia) ltac:(clear; lia)) as (_ & _ & RS7 & RSW).
  assert (RPV14 : rng RNG (shadow_of pv) 14).
  { pose proof (A_pureA.wsr_shzP RNG pv 112 ltac:(lia) ltac:(lia) RPVW) as K.
    rewrite (A_isyncKitA.nshz112I pv) in K by lia. exact K. }
  assert (RS897 : rng RNG (shadow_of S) 897).
  { pose proof (A_pureA.wsr_shzP RNG S 7176 ltac:(lia) ltac:(lia) RSW) as K.
    rewrite (A_updwinF.nshz_al S 7176) in K by (clear - S16 SI; Z.div_mod_to_equations; lia). exact K. }
  (* the z_stream's cells from total_out to zfree; strm->msg as its word *)
  assert (ZO : rw_cells psegs m (pv + 40) [C8 (wz (zs_total_out z)); C8 (wz (bv_unsigned (wz ma))); C8 (wz S);
                                           C8 (wz ZA0); C8 (wz ZF0)]).
  { rewrite Z_to_bv_bv_unsigned.
    rwc (pv + 48); [exact ZTO|]. rwc (pv + 56); [exact ZMS|]. rwc (pv + 64); [exact ZS56|].
    rwc (pv + 72); [exact ZS64| exact ZS72]. }
  (* the state's cells the walk reads and writes *)
  pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as C0. pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as C8m.
  pose proof (ISLayout.isl_last _ _ _ _ _ _ _ SC) as C12. pose proof (ISLayout.isl_wrap _ _ _ _ _ _ _ SC) as C16.
  pose proof (ISLayout.isl_havedict _ _ _ _ _ _ _ SC) as C20. pose proof (ISLayout.isl_flags _ _ _ _ _ _ _ SC) as C24.
  pose proof (isl_dmaxR _ _ _ _ SC) as C28.
  pose proof (ISLayout.isl_total _ _ _ _ _ _ _ SC) as C40. pose proof (ISLayout.isl_head _ _ _ _ _ _ _ SC) as C48.
  pose proof (ISLayout.isl_wsize _ _ _ _ _ _ _ SC) as C60. pose proof (ISLayout.isl_whave _ _ _ _ _ _ _ SC) as C64.
  pose proof (ISLayout.isl_wnext _ _ _ _ _ _ _ SC) as C68.
  pose proof (ISLayout.isl_hold _ _ _ _ _ _ _ SC) as C80. pose proof (ISLayout.isl_bits _ _ _ _ _ _ _ SC) as C88.
  pose proof (ISLayout.isl_lencode _ _ _ _ _ _ _ SC) as C104.
  pose proof (ISLayout.isl_distcode _ _ _ _ _ _ _ SC) as C112.
  pose proof (ISLayout.isl_next _ _ _ _ _ _ _ SC) as C144.
  pose proof (ISLayout.isl_sane _ _ _ _ _ _ _ SC) as C7144. pose proof (ISLayout.isl_back _ _ _ _ _ _ _ SC) as C7148.
  cbn [ISLayout.q_strm is_mode is_last is_wrap is_havedict is_flags is_dmax is_total is_head is_wsize is_whave is_wnext
       is_hold is_bits is_lencode is_distcode is_next is_sane is_back iset_head]
    in C0, C8m, C12, C16, C20, C24, C28, C40, C48, C60, C64, C68, C80, C88, C104, C112, C144, C7144, C7148.
  rewrite Z.add_0_r in C0.
  pose proof (A_isyncKitA.cell_eqm32A m (S + 16) _ (is_wrap s' mod 2 ^ 32) C16 ltac:(rewrite Z.mod_mod by lia; reflexivity))
    as C16'.
  exists AS, nS, (bv_unsigned (wz ma)).
  split.
  { unfold rk_geo. unfold HIGHMEM_LO in LOH |- *.
    assert (S0 : 0 < S) by (clear - SI; lia).
    assert (S8 : S mod 8 = 0) by (clear - S16; Z.div_mod_to_equations; lia).
    split; [clear - LOS; lia|]. split; [exact SP16|]. split; [exact SPH|]. split; [clear - LOS LOH; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact PVM|]. split; [clear - APV; lia|].
    split; [exact PVI|]. split; [exact S0|]. split; [exact S8|]. split; [exact SM|].
    split; [clear - ASB ES ESZ; lia|]. split; [exact SI|]. split; [exact APS| exact LOI]. }
  split.
  { unfold rk_fp. split; [exact RIMG|].
    split; [replace (bv_unsigned sp - n - AM_STK) with (bv_unsigned sp - (n + AM_STK)) by lia; exact RSTK|].
    split; [exact RPV|]. split; [exact RPV14|]. split; [exact RS7| exact RS897]. }
  split; [exact WAP|]. split; [exact INS|]. split; [clear - ES ESZ; lia|]. split; [clear - ES ESZ; lia|].
  split.
  { unfold stk_shz0 in *. unfold Callee6a.AM_STK in *.
    eapply (ShadowKitA.shz0_sub psegs m (bv_unsigned sp - (n + 4096)) (n + 4096)); [| | | | | exact SZ0];
      unfold HIGHMEM_LO in LOH; clear - N0 LOS LOH SPH; lia. }
  split; [exact ZO|].
  split; [pose proof (bv_unsigned_in_range 64 (wz ma)) as Hb; unfold bv_modulus in Hb;
          change (2 ^ Z.of_N 64) with (2 ^ 64) in Hb; exact Hb|].
  split; [exact AWN|]. split; [exact WSR|].
  split.
  { unfold A_irkStmt.airk_state0.
    (* zlib 1.4: two groups, S .. S + 20 and S + 24 .. S + 36 (the requested wrap at S + 20 lies between) *)
    split.
    { rwc (S + 8); [eapply A_isyncKitA.cell_rw_C8I; [exact C0| exact WS| lia| lia]|].
      rwc (S + 12); [eapply A_isyncKitA.cell_rw_C4I; [exact C8m| exact WS| lia| lia]|].
      rwc (S + 16); [eapply A_isyncKitA.cell_rw_C4I; [exact C12| exact WS| lia| lia]|].
      eapply A_isyncKitA.cell_rw_C4I; [exact C16'| exact WS| lia| lia]. }
    split.
    { rwc (S + 28); [eapply A_isyncKitA.cell_rw_C4I; [exact C20| exact WS| lia| lia]|].
      rwc (S + 32); [eapply A_isyncKitA.cell_rw_C4I; [exact C24| exact WS| lia| lia]|].
      eapply A_isyncKitA.cell_rw_C4I; [exact C28| exact WS| lia| lia]. }
    split.
    { rwc (S + 56); [eapply A_isyncKitA.cell_rw_C8I; [exact C40| exact WS| lia| lia]|].
      eapply A_isyncKitA.cell_rw_C8I; [exact C48| exact WS| lia| lia]. }
    split.
    { rwc (S + 104); [eapply A_isyncKitA.cell_rw_C8I; [exact C80| exact WS| lia| lia]|].
      eapply A_isyncKitA.cell_rw_C4I; [exact C88| exact WS| lia| lia]. }
    split.
    { rwc (S + 128); [eapply A_isyncKitA.cell_rw_C8I; [exact C104| exact WS| lia| lia]|].
      eapply A_isyncKitA.cell_rw_C8I; [exact C112| exact WS| lia| lia]. }
    split; [eapply A_isyncKitA.cell_rw_C8I; [exact C144| exact WS| lia| lia]|].
    rwc (S + 7164); [eapply A_isyncKitA.cell_rw_C4I; [exact C7144| exact WS| lia| lia]|].
    eapply A_isyncKitA.cell_rw_C4I; [exact C7148| exact WS| lia| lia]. }
  rwc (S + 76); [eapply A_isyncKitA.cell_rw_C4I; [exact C60| exact WS| lia| lia]|].
  rwc (S + 80); [eapply A_isyncKitA.cell_rw_C4I; [exact C64| exact WS| lia| lia]|].
  eapply A_isyncKitA.cell_rw_C4I; [exact C68| exact WS| lia| lia].
Qed.

Lemma rk_openA : forall RNG (m : mem) (L : N -> option ablk3) HA pv z ist lo (sp ra : word) fc n,
  0 < n -> n mod 16 = 0 ->
  ZiRepA.srep_infA m L HA pv z ist -> A_irwStmt.zi_preA m lo sp ra fc (n + AM_STK) ->
  A_irwStmt.zi_apartA L pv ist lo sp -> A_irwStmt.zi_fpA RNG m L pv ist sp (n + AM_STK) ->
  exists s' S W h AS nS mw, ZiSeqR.SEQr ist s'
    /\ ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s' S W h
    /\ rk_geo n (bv_unsigned sp) lo pv S /\ rk_fp n RNG (bv_unsigned sp) pv S
    /\ (W <> 0 -> W + arr_len (is_window s') <= lo \/ bv_unsigned sp <= W)
    /\ In (AS, AS + nS) (A_irwStmt.strm_ivlsIA L pv ist) /\ AS <= S /\ S + 7176 <= AS + nS
    /\ stk_shz0 psegs m (bv_unsigned sp - n) AM_STK
    /\ rw_cells psegs m (pv + 40) [C8 (wz (zs_total_out z)); C8 (wz mw); C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)]
    /\ 0 <= mw < 2 ^ 64
    /\ Callee6a.asan_win m (pv + 40) 16 /\ CalleeF6a.win_shad_rng RNG (pv + 40) 16
    /\ A_irkStmt.airk_state0 m pv S (is_mode s') (is_last s') (is_wrap s' mod 2 ^ 32) (is_havedict s') (is_flags s')
         (is_dmax s') (is_total s') h (is_hold s') (is_bits s')
         (ISLayout.codeptr_addr ZiRepA.LENFIX_A ZiRepA.DISTFIX_A S (is_lencode s'))
         (ISLayout.codeptr_addr ZiRepA.LENFIX_A ZiRepA.DISTFIX_A S (is_distcode s'))
         (S + 1384 + 4 * is_next s') (is_sane s') (is_back s')
    /\ rw_cells psegs m (S + 72) [C4 (wz (is_wsize s')); C4 (wz (is_whave s')); C4 (wz (is_wnext s'))].
Proof.
  intros RNG m L HA pv z ist lo sp ra fc n N0 N16 SR PRE APT FP.
  destruct SR as (s' & SQR & S & W & h0 & SAt).
  destruct (rk_open_atA RNG m L HA pv z ist lo sp ra fc n s' S W h0 N0 N16 SQR SAt PRE APT FP) as (AS & nS & mw & K).
  exists s', S, W, h0, AS, nS, mw. exact (conj SQR (conj SAt K)).
Qed.

(** ** the walk's write set as the post's: the memset window's shadow kept (zero before and after), the stack's shadow
    rebuilt from the window's and the frame's; the stream's bytes off the walk's groups kept *)
Lemma rk_memA : forall (m m' : mem) L HA pv z ist s' S W h AS nS lo SP n Wst,
  ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s' S W h ->
  rk_geo n SP lo pv S -> 0 < n -> n mod 16 = 0 -> (W <> 0 -> W + arr_len (is_window s') <= lo \/ SP <= W) ->
  stk_shz0 psegs m SP (n + AM_STK) ->
  In (AS, AS + nS) (A_irwStmt.strm_ivlsIA L pv ist) -> AS <= S -> S + 7176 <= AS + nS ->
  Forall (fun iv => S <= fst iv /\ snd iv <= S + 7176) Wst ->
  munch (rk_W n SP pv ++ Wst) m m' -> stk_shz0 psegs m' (SP - n) AM_STK ->
  munch (A_irwStmt.strm_ivlsIA L pv ist ++ [(lo, SP)]) m m' /\ stk_shz0 psegs m' SP (n + AM_STK)
  /\ (forall x, S <= x < S + 7176 -> outside Wst x -> m' (Mem.wa x) = m (Mem.wa x))
  /\ (forall x, pv <= x < pv + 112 -> ~ (pv + 16 <= x < pv + 24) -> ~ (pv + 40 <= x < pv + 56) ->
        ~ (pv + 88 <= x < pv + 92) -> ~ (pv + 96 <= x < pv + 104) -> m' (Mem.wa x) = m (Mem.wa x))
  /\ (W <> 0 -> ZiRepLawsA.agree_on m m' W (W + arr_len (is_window s')))
  /\ (W <> 0 -> shz psegs m' W (arr_len (is_window s'))).
Proof.
  intros m m' L HA pv z ist s' S W h AS nS lo SP n Wst SAt GEO N0 N16 WAP SZ0 INS AS1 AS2 WIN MU SZ1.
  pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & APt & IV & SH).
  pose proof IV as (S16 & SI & SH47 & _ & _ & _ & _ & WIV & _).
  pose proof SH as (_ & _ & SZW).
  pose proof APt as (_ & APW).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH47, APW.
  clear SAt IV SH APt.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & _ & S0 & S8 & SM & SST & _ & SPV & _).
  unfold amem_rng, HIGHMEM_LO, SHB in SM, PVM. unfold HIGHMEM_LO in SPL.
  unfold stk_shz0, Callee6a.AM_STK in *.
  pose proof (A_rkKitA.shStkF n SP ltac:(clear - N0; lia) N16 SP16 SPL SPH) as (NSH & ESH & SHL & SHH).
  remember (SP - n - 4096) as P eqn:EP.
  assert (P8 : P mod 8 = 0) by (rewrite EP; clear - SP16 N16; Z.div_mod_to_equations; lia).
  assert (SZa : shz0 psegs m P 4096).
  { eapply (ShadowKitA.shz0_sub psegs m (SP - (n + 4096)) (n + 4096)); [| | | | | exact SZ0];
      clear - EP SPL SPH N0; lia. }
  (* memset's window's shadow is zero before and after, so its bytes are kept *)
  assert (SHW : forall x, shadow_of P <= x < shadow_of (SP - n) -> m' (Mem.wa x) = m (Mem.wa x)).
  { intros x Hx. apply (shz0_bothR m m' P 4096 x SZa SZ1); clear - Hx NSH ESH SHL; lia. }
  (* every other byte off the walk's write set is kept *)
  assert (OFF : forall x, 0 <= x < 2 ^ 64 -> ~ (P <= x < SP) ->
                  ~ (shadow_of P <= x < shadow_of (SP - n)) -> ~ (pv + 16 <= x < pv + 24) -> ~ (pv + 40 <= x < pv + 56) ->
                  ~ (pv + 88 <= x < pv + 92) ->
                  ~ (pv + 96 <= x < pv + 104) -> ~ (S <= x < S + 7176) -> m' (Mem.wa x) = m (Mem.wa x)).
  { intros x Hx H1 H2 H3 H4 H4b H5 H6. apply (A_pureA.munch_atP _ m m' x MU Hx).
    apply outside_appR; [| exact (outside_rngR Wst S x WIN H6)].
    unfold rk_W, Callee6a.AM_STK. rewrite <- EP. cbn [outside]. clear - H1 H2 H3 H4 H4b H5; tauto. }
  (* a client byte is off memset's window's shadow *)
  assert (CL : forall x, (0 <= x < 2147450880 \/ 17594333495296 <= x) -> ~ (shadow_of P <= x < shadow_of (SP - n))).
  { intros x Hx. pose proof (sh_highR (SP - n) ltac:(clear - SPL SPH N0 EP; lia)) as HH. clear - Hx SHL HH. lia. }
  split.
  { intros a Ha.
    assert (EA : a = Mem.wa (bv_unsigned a)) by (unfold Mem.wa; symmetry; apply Z_to_bv_bv_unsigned).
    pose proof (bv_unsigned_in_range 64 a) as AR. unfold bv_modulus in AR. change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
    rewrite EA. remember (bv_unsigned a) as x eqn:EX. clear EA EX.
    pose proof (A_pureA.outside_inP _ x _ _ INS (proj1 (A_isyncKitA.outside_appI _ _ x Ha))) as NB.
    apply A_isyncKitA.outside_appI in Ha as [HS HL]. cbn [outside] in HL. destruct HL as [HL _].
    unfold A_irwStmt.strm_ivlsIA in HS. cbn [outside] in HS. destruct HS as [NP _].
    destruct (Z_lt_le_dec x (shadow_of P)) as [X1|X1]; [| destruct (Z_lt_le_dec x (shadow_of (SP - n))) as [X2|X2]].
    - apply OFF; clear - AR HL NP NB X1 AS1 AS2 LO EP; lia.
    - apply SHW. clear - X1 X2. lia.
    - apply OFF; clear - AR HL NP NB X2 AS1 AS2 LO EP; lia. }
  split.
  { (* the stack's shadow: memset's window's (the walk's post) and the frame's (kept) *)
    assert (SZf : shz0 psegs m' (SP - n) n).
    { eapply ZiRepLawsA.shz0_keepK; [clear - SPL N0 EP; lia| clear - SP16 N16; Z.div_mod_to_equations; lia
                                    | clear - N0; lia| |].
      - eapply (ShadowKitA.shz0_sub psegs m (SP - (n + 4096)) (n + 4096)); [| | | | | exact SZ0];
          clear - EP SPL SPH N0; lia.
      - intros a Ha. pose proof (sh_highR a ltac:(clear - Ha SPL SPH N0 EP; lia)) as A1.
        pose proof (sh_lowR a ltac:(clear - Ha SPL N0 EP; lia)) as A2.
        pose proof (sh_monoR (SP - n) a ltac:(clear - Ha SPL N0 EP; lia)) as A3.
        apply OFF; clear - A1 A2 A3 PVM SM SPL EP LO; lia. }
    replace (SP - (n + 4096)) with P by (clear - EP; lia). replace (n + 4096) with (4096 + n) by lia.
    apply (ShadowKitA.shz0_app psegs m' P 4096 n); [clear - EP SPL N0; lia| lia| clear - N0; lia| exact P8| |
                                                   clear - EP SPH N0; lia| exact SZ1|].
    - rewrite EP. clear - SP16 N16. Z.div_mod_to_equations. lia.
    - replace (P + 4096) with (SP - n) by (clear - EP; lia). exact SZf. }
  split.
  { intros x Hx HO. apply (A_pureA.munch_atP _ m m' x MU); [clear - Hx SH47 S0; lia|].
    apply outside_appR; [| exact HO]. pose proof (CL x ltac:(clear - Hx SM; lia)) as C.
    unfold rk_W, Callee6a.AM_STK. rewrite <- EP. cbn [outside].
    repeat split; try exact I; clear - Hx C SST LO EP SPV; lia. }
  split.
  { intros x Hx H1 H2 H2b H3. pose proof (CL x ltac:(clear - Hx PVM; lia)) as C.
    apply OFF; clear - Hx H1 H2 H2b H3 C PVA LO EP SPV PVM; lia. }
  split.
  { intros NW x Hx. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM). specialize (WAP NW).
    destruct (APW NW) as (APW1 & APW2). unfold amem_rng, HIGHMEM_LO, SHB in WAM.
    pose proof (CL x ltac:(clear - Hx WAM; lia)) as C.
    apply OFF; clear - Hx C WAP APW1 APW2 WT WH LO EP; lia. }
  intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM). specialize (WAP NW).
  pose proof (Z.pow_pos_nonneg 2 (is_wbits s') ltac:(lia) ltac:(clear - WB; lia)) as LP. rewrite <- WL in LP.
  eapply ZiRepLawsA.shz_keepK; [clear - WH; lia| clear - W16; Z.div_mod_to_equations; lia| exact LP| exact (SZW NW)|].
  intros a Ha. pose proof (sh_highR a ltac:(clear - Ha WH WT; lia)) as A1. pose proof (sh_lowR a ltac:(clear - Ha WH; lia)) as A2.
  destruct WAP as [WA|WA].
  - pose proof (sh_ltR a P ltac:(clear - Ha WA WH LO EP; lia) P8) as A3.
    apply OFF; clear - A1 A2 A3 PVM SM SPL EP LO; lia.
  - pose proof (sh_monoR SP a ltac:(clear - Ha WA SPL N0 EP; lia)) as A3.
    pose proof (sh_monoR (SP - n) SP ltac:(clear - SPL N0 EP; lia)) as A4.
    apply OFF; clear - A1 A2 A3 A4 PVM SM SPL EP LO; lia.
Qed.

(** the z_stream after the reset: the counters and msg cleared, adler := wrap & 1 when wrap is set (the walk reads the
    int as its 32-bit word) *)
Lemma zrk_fieldsR : forall ist s' z, -2^31 <= is_wrap s' < 2^31 -> is_wrap s' = is_wrap ist ->
  zs_total_in (ZiResetU.zrk ist z) = 0 /\ zs_total_out (ZiResetU.zrk ist z) = 0
  /\ zs_msg (ZiResetU.zrk ist z) = MSG_NULL /\ zs_data_type (ZiResetU.zrk ist z) = 0   (* zlib 1.4: data_type := 0 *)
  /\ zs_adler (ZiResetU.zrk ist z)
     = (if is_wrap s' mod 2 ^ 32 =? 0 then zs_adler z else Z.land (is_wrap s' mod 2 ^ 32) 1).
Proof.
  intros ist s' z RW EW. unfold ZiResetU.zrk. cbv zeta.
  rewrite <- EW, (w32_zeroR (is_wrap s') RW), ZiResetU.land1_mod32.
  destruct (is_wrap s' =? 0); cbn [negb ZIface.zs_set_total_in ZIface.zs_set_total_out ZIface.zs_set_msg
                                   ZIface.zs_set_data_type
                                   ZIface.zs_set_adler zs_total_in zs_total_out zs_msg zs_data_type zs_adler];
    repeat split; reflexivity.
Qed.

(** the z_stream after its counters, msg, data_type and adler are written (A_isyncKitA.zsrepA_updA's, with the
    data_type cell at pv + 88 given at the new memory: zlib 1.4's inflateResetKeep stores it) *)
Lemma zsrepA_upd_dtR : forall mok za zf (m m' : mem) pv S z z'' (ni ai : word),
  ZRepA.zsrepA mok za zf m pv S z ->
  (forall x, pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 88 \/ pv + 92 <= x < pv + 96 \/ pv + 104 <= x < pv + 112 ->
             m' (Mem.wa x) = m (Mem.wa x)) ->
  rw_cells psegs m' pv [C8 ni] -> rw_cells psegs m' (pv + 8) [C4 ai] ->
  rw_cells psegs m' (pv + 16) [C8 (wz (zs_total_in z''))] ->
  rw_cells psegs m' (pv + 40) [C8 (wz (zs_total_out z''))] ->
  (exists ma, mok (zs_msg z'') ma /\ rw_cells psegs m' (pv + 48) [C8 (wz ma)]) ->
  rw_cells psegs m' (pv + 88) [C4 (wz (zs_data_type z''))] ->
  rw_cells psegs m' (pv + 96) [C8 (wz (zs_adler z''))] ->
  -2^31 <= zs_data_type z'' < 2^31 ->
  0 <= zs_total_in z'' < 2^64 -> 0 <= zs_total_out z'' < 2^64 -> 0 <= zs_adler z'' < 2^64 ->
  ZRepA.zsrepA mok za zf m' pv S z''.
Proof.
  intros mok za zf m m' pv S z z'' ni ai ZS AG CNI CAI TI TO MS DT AD RD R1 R2 R3.
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & _ & _ & _ & (ni0 & ai0 & no & ao & rs & _ & _ & CNO & CAO & CRS)
                  & _ & _ & _ & _ & PV0 & PV8 & PVH).
  assert (K : forall off cs, rw_cells psegs m (pv + off) cs ->
             (24 <= off /\ off + Z.of_nat (cells_size cs) <= 40) \/ (56 <= off /\ off + Z.of_nat (cells_size cs) <= 88)
             \/ (104 <= off /\ off + Z.of_nat (cells_size cs) <= 112) ->
             rw_cells psegs m' (pv + off) cs).
  { intros off cs H O. eapply ZiRepLawsA.rw_cells_keepK; [exact H|]. intros x Hx. apply AG. lia. }
  unfold ZRepA.zsrepA.
  split; [apply K; [exact CST| cbn; lia]|]. split; [apply K; [exact CZA| cbn; lia]|].
  split; [apply K; [exact CZF| cbn; lia]|]. split; [apply K; [exact COP| cbn; lia]|].
  split; [exact TI|]. split; [exact TO|]. split; [exact DT|].
  split; [exact AD|]. split; [exact MS|].
  split.
  { exists ni, ai, no, ao, rs.
    split; [change (pv + 0x0) with (pv + 0); rewrite Z.add_0_r; exact CNI|].
    split; [exact CAI|].
    split; [apply K; [exact CNO| cbn; lia]|]. split; [apply K; [exact CAO| cbn; lia]| apply K; [exact CRS| cbn; lia]]. }
  repeat split; lia.
Qed.

(** ** inflateResetKeep: r2 (          ,                     ) *)
(* resetkeep_okA, the proof of A_irwStmt.inflateResetKeep_stmtA over A_irkF.airkA_ok, is DROPPED: the r2 ASan pin does
   not link inflateResetKeep (inlined into inflateReset),      's Tr2 A_irwStmt has no inflateResetKeep_stmtA and its
   A_irkStmt no airkA, so A_irkF is dropped too. The helpers above (rk_openA, rk_memA, peelR, ...) stay word for word:
   A_irwA, A_ir2wA and A_igdwA use them. *)

(** ** inflateReset: the window counters cleared, then inflateResetKeep's stores *)
(* zlib 1.4 (                 ): the pure proof of inflateReset that stood here (reset_okA, over A_irF.airA_ok at a
   64-byte frame and the row InflateApi2.inflateReset_m) is retired with its statement: at 1.4
   A_irwStmt.inflateReset_stmtA is a HOOK call (the row InflateSync.inflateResetH_m, a 144-byte frame, the zfree hook
   when wbits differs from reqbits), and its lift is a separate text in A_ir2wA's form. The 1.3.1 proof is in the
   aside copy. rk_openA and rk_memA above stay: inflateResetKeep here, and A_igdwA / A_ir2wA open with rk_openA. *)

End RkA.
