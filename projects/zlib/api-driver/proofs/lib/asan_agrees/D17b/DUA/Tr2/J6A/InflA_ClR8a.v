(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, mechanical part: ivar_ref -> ivar_16 (6) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR8a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, CODELENS over the relation, part 8 (       ,           ): the kit for the loop's end (the LENS
   and DISTS calls, the BAD exits, LEN_'s entry).
   - memory: LMEMA across ret's store (frame 296) and a temporary's store (frame 240); MFRAMEA's algebra (refl, trans,
     inflate_table's frame, MFRAMEA0 from MFRAMEA with the scratch ranges kept); arm_postA along a prefix of the arm.
   - the model: LXA across a mode / ret / msg change out of a mode other than HEAD and BAD; cdA (the bounds the calls
     take, from pinvc: lens / ndist ranges, the lens values, the arrays' lengths and ARRB) and ir_ret = 0 at CODELENS;
     pinvc along codelens_while (InfcArms5.CB); dispatch at CODELENS and LEN_; the state after a call (it_state)
     against J6U's cd_S1 / cd_S2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcArms5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Mem.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

  (** every range LMEMA reads but the output and the VAR cells is apart from ret's slot *)
  Lemma ia_rd_r_f296 : forall a n, ia_rd_r v a n -> disj_franges [(FA + 288, 8)] a n.
  Proof using C.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_r, ia_frd_v in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - lia.
    - exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sI v C x ltac:(lia))) ltac:(lia)).
    - destruct H.
    - exact (proj1 (proj2 (ia_d_sW v C x ltac:(lia))) ltac:(lia)).
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS FA (sp - FA) P len x Am_F' (ia_shz_am v C P len HinP HL) HL ltac:(lia) Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS FA (sp - FA) NF IA_NFR x Am_F' Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

  (** ret written to frame 296 (any new C locals with next, put, out kept): rt is ret as the register holds it *)
  Lemma lmemA_ret : forall (w : iw) (r' : iregs) (M : word -> option byte) (rt : Z),
    LMEMA v w M -> ir_next r' = ir_next (w_r w) -> ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) ->
    0 <= ir_put (w_r w) <= NO -> rt mod 2 ^ 64 = ir_ret r' mod 2 ^ 64 ->
    LMEMA v (wset_r w r') (wbytes M (zw (FA + 288)) (Z_to_le_bytes 8 rt)).
  Proof using C.
    intros w r' M rt HM En Ep Eo Hput Ert.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (Am_C & Am_F & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (HA : agree_out [(FA + 288, 8)] M (wbytes M (zw (FA + 288)) (Z_to_le_bytes 8 rt))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes' in Hx. lia. }
    apply (lmemA_rgen v w (wset_r w r') M _ _ C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx));
      cbn [wset_r w_s w_c w_r].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. apply (la_map_f _ _ _ HM).
      cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
    - exact ia_rd_r_f296.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS FA (sp - FA) CS IA_CSTK y Am_F' Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
    - reflexivity.
    - reflexivity.
    - intros M0 H. exact H.
    - rewrite Ep. eapply cells_agree_out; [exact HA | | lia | lia | lia | exact (la_out _ _ _ HM)].
      intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (proj1 (proj2 (ia_d_sP v C x ltac:(lia))) ltac:(lia)).
    - rewrite Ep. apply cell_write_other; [exact (la_putc _ _ _ HM) | lia | zg | lia
                                          | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
    - rewrite En. apply cell_write_other; [exact (la_nextc _ _ _ HM) | lia | zg | lia
                                          | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
    - rewrite Eo. apply cell_write_other; [exact (la_outc _ _ _ HM) | lia | zg | lia
                                          | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
    - apply (cell_mod s6a_segs _ (FA + 288) 8 rt); [apply cell_write_same; [lia | zg]|].
      change (8 * Z.of_nat 8) with 64. symmetry. exact Ert.
  Qed.

  (** a store into one of the frame's temporaries (0, 8, 16, 240, 504 .. 528).
      zlib 1.4 (                 , InflHead6a.ia_rd_tmp): the temporaries are 0, 112, 488 and 504 .. 528 *)
  Lemma lmemA_tmp : forall (w : iw) (M : word -> option byte) (o x : Z), LMEMA v w M -> 0 <= o ->
    (o + 8 <= 8 \/ (112 <= o /\ o + 8 <= 120) \/ (488 <= o /\ o + 8 <= 496) \/ (504 <= o /\ o + 8 <= 528)) ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v w (wbytes M (zw (FA + o)) (Z_to_le_bytes 8 x)).
  Proof using C.
    intros w M o x HM Ho0 Ho Hput.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    destruct (ia_rd_tmp v C o Ho0 Ho) as (DJ & DJs).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    assert (HA : agree_out [(FA + o, 8)] M (wbytes M (zw (FA + o)) (Z_to_le_bytes 8 x))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes' in Hy. lia. }
    apply (lmemA_agree v w M _ [(FA + o, 8)] C HM HA (fun y Hy => wbytes_grows _ _ _ y Hy)); [| exact DJ | | exact Hput].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. apply (la_map_f _ _ _ HM).
      cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
    - exact (stk_shz0_agree s6a_segs _ M _ CSP IA_CSTK HA DJs Stk).
  Qed.

  (** ** MFRAMEA's algebra *)
  Lemma mfA_refl : forall p M, MFRAMEA v p p M M.
  Proof using. intros p M. split; [lia|]. split; [intros x H; exact H | intros; reflexivity]. Qed.

  Lemma mfA_trans : forall p0 p1 p2 M1 M2 M3,
    MFRAMEA v p0 p1 M1 M2 -> MFRAMEA v p1 p2 M2 M3 -> MFRAMEA v p0 p2 M1 M3.
  Proof using.
    intros p0 p1 p2 M1 M2 M3 (L1 & G1 & E1) (L2 & G2 & E2). split; [lia|]. split; [intros x H; exact (G2 x (G1 x H))|].
    intros x A B C' D E F G H. rewrite (E2 x A B C' D E F ltac:(lia) H). exact (E1 x A B C' D E F ltac:(lia) H).
  Qed.

  Lemma mfa0_trans2 : forall p0 p1 p2 M1 M2 M3,
    MFRAMEA0 v p0 p1 M1 M2 -> MFRAMEA0 v p1 p2 M2 M3 -> MFRAMEA0 v p0 p2 M1 M3.
  Proof using.
    intros p0 p1 p2 M1 M2 M3 (L1 & G1 & E1) (L2 & G2 & E2). split; [lia|]. split; [intros x H; exact (G2 x (G1 x H))|].
    intros x A B C' D E F G. rewrite (E2 x A B C' D E F ltac:(lia)). exact (E1 x A B C' D E F ltac:(lia)).
  Qed.

  (** inflate_table's frame (itcall_ia's last conjunct; r2, KEEP: with keepA's bytes) is one of MFRAMEA's *)
  Lemma mfA_itc : forall p M M' pb, (forall x : word, M x <> None -> M' x <> None) ->
    (forall x : word, ~ in_franges (ca_SCR v) (bv_unsigned x) -> ~ (CS <= bv_unsigned x < CSP)
       -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
       -> ~ in_franges [(S + 808, 7160 - 808); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x)
    /\ (forall x : word, keepA v (bv_unsigned x)
       -> ~ in_franges [(S + 808, 7160 - 808); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x) ->
    S <= pb -> pb + 4 <= S + 7176 -> MFRAMEA v p p M M'.
  Proof using.
    intros p M M' pb HG (HE & HK) H1 H2. split; [lia|]. split; [exact HG|].
    intros x X1 X2 X3 X4 X5 X6 X7 [X8|X8].
    - apply HE; [exact X8 | exact X3 | exact X4 |]. cbn [in_franges]. lia.
    - apply HK; [exact X8 |]. cbn [in_franges]. lia.
  Qed.

  (** MFRAMEA with the scratch ranges kept is MFRAMEA0 *)
  Lemma mfa0_scr : forall p0 p1 M M', MFRAMEA v p0 p1 M M' ->
    (forall x : word, in_franges (ca_SCR v) (bv_unsigned x) -> M' x = M x) -> MFRAMEA0 v p0 p1 M M'.
  Proof using.
    intros p0 p1 M M' (Hp & HG & HE) HS. split; [exact Hp|]. split; [exact HG|].
    intros x A B C' D E F G. destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbRt6a.in_franges_dec (ca_SCR v) (bv_unsigned x)) as [I|I];
      [exact (HS x I) | exact (HE x A B C' D E F G (or_introl I))].
  Qed.

  Lemma sbA_refl : forall s, same_blocksA s s.
  Proof using. intros s. split; [reflexivity | split; reflexivity]. Qed.
  Lemma sbA_trans : forall s1 s2 s3, same_blocksA s1 s2 -> same_blocksA s2 s3 -> same_blocksA s1 s3.
  Proof using.
    intros s1 s2 s3 (A1 & B1 & C1) (A2 & B2 & C2). split; [congruence|]. split; [congruence|]. nia.
  Qed.

  (** arm_postA of a later walk state, for the arm's entry *)
  Lemma arm_postA_chain : forall w0 w1 M0 M1 res R' M' pc',
    same_blocksA (w_s w0) (w_s w1) -> MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w1)) M0 M1 ->
    arm_postA v w1 M1 res R' M' pc' -> arm_postA v w0 M0 res R' M' pc'.
  Proof using.
    intros w0 w1 M0 M1 res R' M' pc' SB MF H. destruct res as [u w'|w'|rc w']; cbn [arm_postA] in *.
    - destruct H as (P & E & SB' & MF'). split; [exact P|]. split; [exact E|].
      split; [exact (sbA_trans _ _ _ SB SB') | exact (mfA_trans _ _ _ _ _ _ MF MF')].
    - destruct H as (P & (L1 & L2 & L3 & L4) & MF'). split; [exact P|].
      split; [split; [exact L1|]; split; [exact L2|]; split; [exact (sbA_trans _ _ _ SB L3) | exact L4]
             | exact (mfA_trans _ _ _ _ _ _ MF MF')].
    - destruct H as (P & (L1 & L2 & L3 & L4) & MF'). split; [exact P|].
      split; [split; [exact L1|]; split; [exact L2|]; split; [exact (sbA_trans _ _ _ SB L3) | exact L4]
             | exact (mfA_trans _ _ _ _ _ _ MF MF')].
  Qed.

  (** LXA across a change of mode / ret / msg (the window, wrap, flags, havedict fields kept) out of a mode other than
      HEAD and BAD *)
  Lemma LXA_chg : forall s c r s' c' r', LXA v (mkW s c r) -> is_mode s <> HEAD -> is_mode s <> BAD ->
    is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_flags s' = is_flags s -> is_havedict s' = is_havedict s ->
    live_modeA (is_mode s') -> bk_okA (is_mode s') (is_back s') -> is_mode s' <> FLAGS ->
    ir_in r' = ir_in r -> - 2 ^ 31 <= ir_ret r' < 2 ^ 31 -> -1 <= ic_msg c' <= 27 -> LXA v (mkW s' c' r').
  Proof using.
    intros s c r s' c' r' HX N1 N2 E1 E2 Ef Eh Hl Hb Nf Ei Hr Hm.
    unfold LXA in *. cbn [w_s w_c w_r] in *.
    destruct HX as (Xwrap & (Xwb & Xwn) & Xlive & Xflags & Xin & Xret & Xmsg & Xhd & Xbk & Xfg).
    rewrite E1, E2, Ef, Eh, Ei.
    split; [exact Xwrap|].
    split; [split; [destruct Xwb as [(_ & [M|M]) | W8]; [contradiction | contradiction | right; exact W8] | exact Xwn]|].
    split; [exact Hl|].
    split; [destruct Xflags as [X|[(_ & [M|M] & _)|X]]; [left; exact X | contradiction | contradiction
                                                        | right; right; exact X]|].
    split; [exact Xin|]. split; [exact Hr|]. split; [exact Hm|]. split; [exact Xhd|]. split; [exact Hb|].
    intros X. contradiction.
  Qed.
End Mem.

(** ** the model *)

(* the bounds inflate_table's two calls take *)
Definition cdA (s : inflate_state) : Prop :=
  257 <= is_nlen s <= 286 /\ 1 <= is_ndist s <= 30
  /\ (forall i, 0 <= i < is_nlen s + is_ndist s -> 0 <= arr_get (is_lens s) i <= 15)
  /\ arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
  /\ ARRB (is_lens s) (is_work s) (is_codes s).

Lemma cdA_of_pinv : forall NI NO WN TOT0 s c r, pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = CODELENS ->
  is_nlen s + is_ndist s <= is_have s -> cdA s /\ ir_ret r = 0.
Proof.
  intros NI NO WN TOT0 s c r HP Hmode Hge. destruct HP as (_ & PL & PS & PX & _). cbn [w_s w_c w_r] in PL, PS, PX.
  destruct PS as (_ & _ & (Alens & Awork & Acodes) & _ & _ & QC & _). destruct (QC Hmode) as (QN & QD & QH & _ & QL15).
  unfold LRNGq in PL. cbv zeta in PL. cbn [w_s w_c w_r] in PL. destruct PL as (SR & _).
  pose proof SR as X. unfold SRNGq in X. do 26 (destruct X as [_ X]). destruct X as (AB & _).
  unfold xinv in PX. cbv zeta in PX. cbn [w_s w_c w_r] in PX. destruct PX as (XR & _).
  split.
  - unfold cdA. split; [lia|]. split; [lia|]. split; [intros i Hi; apply QL15; lia|].
    split; [exact Alens|]. split; [exact Awork|]. split; [exact Acodes | exact AB].
  - destruct XR as [XR|XR]; [exact XR | rewrite Hmode in XR; cbv in XR; discriminate].
Qed.

(* pinvc along codelens_while, to an end that is not BAD *)
Lemma cw_pinvc : forall NI NO WN TOT0, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  forall (k : nat) (w w' : iw), pinvc NI NO WN TOT0 w -> is_mode (w_s w) = CODELENS ->
  codelens_while k w = ARun tt w' -> is_mode (w_s w') <> BAD -> pinvc NI NO WN TOT0 w'.
Proof.
  intros NI NO WN TOT0 NI32 NO32. induction k as [|k IH]; intros w w' PI Hm E NB.
  - cbn [codelens_while] in E. cbv beta delta [aret] in E. injection E as <-. exact PI.
  - cbn [codelens_while] in E. cbv beta iota delta [abind gs aret] in E. revert E.
    destruct (Z.ltb_spec (is_have (w_s w)) (is_nlen (w_s w) + is_ndist (w_s w))) as [Hl|Hg]; intros E;
      cbv beta iota in E; [| injection E as <-; exact PI].
    pose proof (InfcArms5.CB NI NO WN TOT0 NI32 NO32 w PI Hm Hl) as X. revert E X.
    destruct (codelens_body w) as [[|] w1 | w1 | rc w1]; intros E X; cbv beta iota in E;
      [| | discriminate E | discriminate E].
    + destruct X as (P1 & _ & _ & T1 & _). exact (IH w1 w' P1 (proj1 (T1 eq_refl)) E NB).
    + injection E as <-. destruct X as (_ & _ & _ & _ & F1 & _). exfalso. exact (NB (F1 eq_refl)).
Qed.

Lemma disp_CODELENS : forall flush w, is_mode (w_s w) = CODELENS ->
  dispatch ivar_16 flush w = arm_CODELENS ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma disp_LEN_ : forall flush w, is_mode (w_s w) = LEN_ -> dispatch ivar_16 flush w = arm_LEN_ ivar_16 w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma arm_CODELENS_badA : forall flush w0 w,
  codelens_while 321 w0 = ARun tt w -> is_mode (w_s w) = BAD -> arm_CODELENS ivar_16 flush w0 = ARun tt w.
Proof.
  intros flush w0 w HW HB. unfold arm_CODELENS. unfold abind at 1. rewrite HW.
  cbv beta iota delta [abind gs]. rewrite HB. reflexivity.
Qed.

Lemma arm_CODELENS_leaveA : forall flush w0 w',
  codelens_while 321 w0 = ALeave w' -> arm_CODELENS ivar_16 flush w0 = ALeave w'.
Proof. intros flush w0 w' HW. unfold arm_CODELENS. unfold abind at 1. rewrite HW. reflexivity. Qed.

(* the state after LENS's call (next, lencode, lenbits stored before it) and after DISTS's *)
Lemma it_state_S1 : forall s r1,
  it_state (iset_lenbits (iset_lencode (iset_next s 0) (CDyn 0)) 9) true r1 = cd_S1 s r1.
Proof. intros s r1. destruct s. reflexivity. Qed.

Lemma it_state_S2 : forall s1 r2,
  it_state (iset_distbits (iset_distcode s1 (CDyn (is_next s1))) 6) false r2 = cd_S2 s1 r2.
Proof. intros s1 r2. destruct s1. reflexivity. Qed.

(* the end's result keeps put inside the output (from dispatch_okc at the arm's entry) *)
Definition res_put_le (NO : Z) (res : ares unit) : Prop :=
  match res with ARun _ w' | ALeave w' | ARet _ w' => ir_put (w_r w') <= NO end.
End FXG.
