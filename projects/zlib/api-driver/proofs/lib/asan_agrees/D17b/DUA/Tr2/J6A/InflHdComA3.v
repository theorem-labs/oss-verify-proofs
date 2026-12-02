(*             (claim                   , resumed on            's YES          ;     speed edition 2, SUPERSEDES
   3500be5c866ecfe8be91669127baca48): proof only: LiaFastL step 3 with flia_lin first (`#[local] Ltac Stdlib.micromega.Lia.lia ::= first
   [ solve [LiaFastL.flia_lin] | LiaFastL.lia_fast ]`; it also reaches the lias inside iaA_feed); each LXA_chg premise
   sweep as one branch per premise (the branch that closed it in       hdcnp2, word for word); the cell_write_other
   side-goal closer sends a byte-list length goal straight to its rewrite branch (same-load variant rounds hdcn1 -
   hdcn3) *)
(*             (claim                   ,            's          ;     speed edition, SUPERSEDES                                 , the text of
                ): proof only: in the LXA_chg premise sweep the ret-range premise is taken from HX1 by its position (the
   6th conjunct of LXA) before the tauto branch, which stays the fallback (that tauto took 156 s on it) *)
(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                                    (                    ): 2 call(s) lose a Section variable the placed r2 lemma no longer uses (its closed form drops it): (icm_fin0 M3 R3 FA S ZP fb); (icm_finl M3 R3 FA S ZP fb). Nothing else. *)
(*         (H3, inflate() on ASan, COMMENT with the header record,           ): harm_COMMENT_simAT :
   InflArmT6a.harm_stmtAT COMMENT, the twin of           's                over the ASan walks. The model steps are
             's J6U/InflHdComM; HCRC's code is InflHdHcrcA1.hcrc_coreAh; the chain is InflHdChainA.harm_postA_chain.
   - FCOMMENT clear: head->comment := NULL (+ 0x29ac .. InflGzComA2.icm_skiph), mode := HCRC, hcrc_coreAh on the record
     with the comment cleared (hrepA6_nullc; the buffer keeps its bytes: CLRSA_nullc);
   - FCOMMENT set, no input: icm_dry, inf_leave (InflHdLoopA.harm_post_of0A);
   - the scan: icm_entry, InflHdComA2.cmh_loop (scan_store with the stores), InflGzComA4.com_join on the state with
     state->length := the scan's length, then on a 0 byte icm_fin0 and hcrc_coreAh, else icm_finl and inf_leave.
   zlib 1.4 (                  , as       's 1.4 InflGzComA5.com_coreA): STATEMENT CHANGE of hcom_coreAh (citers:
   harm_COMMENT_simAT here and InflHdNamA3, mine): the frame-488 cell (S + 108) >> 3 where 1.3.1 had frame 504 =
   (S + 92) >> 3, the frame-504 cell (S + 56) >> 3 where 1.3.1 had getr R 1 = (S + 48) >> 3; flags at S + 28; the
   entry stores only next (frame 496), left stays in t4; hcrc_coreAh takes the frame-504 cell; next past the pad from
   InflArmN6a.NPA_of_pinvc; InflA_LlLib in place of InflA_ClR11a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lv3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdComA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzCom1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzComM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzHcrc3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHd2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflHdOrd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHdComM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHdCom2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= first [ solve [LiaFastL.flia_lin] | LiaFastL.lia_fast ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* ---- the model's small facts ---- *)
Lemma gzh_setc_same : forall g, gzh_set_comment g (gzh_comment g) = g.
Proof. intros []; reflexivity. Qed.

(** InflHdCom3.hc_sr_length_h's text (that file is J6U's arm) *)
Lemma hc_sr_length_hA : forall s, SRNGq s -> 0 <= is_length s < 2 ^ 32.
Proof. intros s H. do 14 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

Lemma hbuf_kept_refl : forall o, ZiHdKept.hbuf_kept o o.
Proof. intros [l|]; cbn; [exists l; split; reflexivity | exact I]. Qed.

(** the comment kept or cleared: hrel; a present comment kept present: NOCLR *)
Lemma hrel_setc : forall g o, ZiHdKept.hbuf_kept (gzh_comment g) o -> ZiHdKept.hrel g (gzh_set_comment g o).
Proof.
  intros [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd] o K. cbn [gzh_set_comment gzh_comment] in *.
  unfold ZiHdKept.hrel. cbn [gzh_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max].
  split; [apply ZiHdKept.bk_refl|]. split; [apply ZiHdKept.bk_refl|].
  split; [| split; [reflexivity | split; reflexivity]].
  destruct o as [l'|]; [| exact I]. destruct K as (l & -> & E). exists l. split; [reflexivity | left; exact E].
Qed.

Lemma noclr_setc : forall g o, (gzh_comment g <> None -> o <> None) -> InflHdS.NOCLR g (gzh_set_comment g o).
Proof.
  intros [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd] o K. unfold InflHdS.NOCLR. cbn in *.
  split; [intros E; exact E|]. split; [intros E; exact E|].
  intros E. destruct gc as [l|]; [| reflexivity]. exfalso. exact (K ltac:(discriminate) E).
Qed.

(** CLRSA when the step cleared only the comment, its bytes kept *)
Lemma CLRSA_nullc : forall hb g M', obufA M' (hba_c hb) (gzh_comment g) -> CLRSA hb g (gzh_set_comment g None) M'.
Proof.
  intros hb [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd] M' B. unfold CLRSA, oclrA.
  cbn [gzh_set_comment gzh_extra gzh_name gzh_comment] in *.
  split; [destruct gx; exact I | split; [destruct gn; exact I | exact B]].
Qed.

(** HCRC keeps put and a present comment (InflHdOrd's, over InflHdS.hres_w) *)
Lemma hcrc_put : forall x, ir_put (w_r (fst (InflHdS.hres_w (harm_HCRC x)))) = ir_put (w_r (fst x)).
Proof. intros x. exact (InflHdOrd.hkp_HCRC x). Qed.
Lemma hcrc_kc : forall x, gzh_comment (snd x) <> None -> gzh_comment (snd (InflHdS.hres_w (harm_HCRC x))) <> None.
Proof. intros x. exact (InflHdOrd.hkn_c_HCRC x). Qed.

Section CH.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Abbreviation H := (ca_hd v).

  (** the record after head->comment := NULL *)
  Lemma hrepA6_nullc : forall hb g (M : word -> option byte),
    hctxA v RNG hb g -> hrepA6 M H hb g ->
    hrepA6 (wbytes M (zw (H + 56)) (Z_to_le_bytes 8 0)) H hb (gzh_set_comment g None).
  Proof using.
    intros hb g M HC HR.
    destruct HC as (_ & Sx & Sn & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_comment] in *.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done] in *.
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    set (M' := wbytes M (zw (H + 56)) (Z_to_le_bytes 8 0)).
    assert (HA : agree_out [(H + 56, 8)] M M').
    { unfold M'. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (Hg : forall x, M x <> None -> M' x <> None) by (intros x Hx; unfold M'; apply wbytes_grows, Hx).
    assert (DS : forall a n, a + n <= H + 56 \/ H + 64 <= a -> disj_franges [(H + 56, 8)] a n).
    { intros a n A x Hx Hin. cbn [in_franges] in Hin. lia. }
    assert (DB : forall p o, sep H 80 (match o with Some l => p | None => H end)
                                      (match o with Some l => zlength l | None => 0 end) ->
                 forall x, in_franges [(H + 56, 8)] x -> ~ obuf_inA p o x).
    { intros p [l|] Hs x Hx Hin; cbn [in_franges obuf_inA] in *; [unfold sep in Hs; lia | exact Hin]. }
    assert (FC : forall y, in_franges [(H + 56, 8)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists H, 80. cbn [in_franges] in Hy. split; [exact Ham | lia]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done optrA].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(H + 56, 8)] M M' H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (client_not_shadow H 80 H 80 y Ham Ham ltac:(lia) ltac:(lia) Hy). }
    repeat match goal with
           | |- cell _ _ (H + 56) _ _ /\ _ => split; [unfold M'; apply cell_write_same; [lia | cbn; lia]|]
           | |- cell _ _ _ _ _ /\ _ =>
               split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | eassumption]|]
           | |- (_ <= _ < _) /\ _ => split; [assumption|]
           end.
    split; [| split; [| exact I]].
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | exact (DB _ _ Sx) | exact (obuf_shA0_client _ M _ _ Bx FC)].
    - eapply obufA_agree; [exact Bn | exact HA | exact Hg | exact (DB _ _ Sn) | exact (obuf_shA0_client _ M _ _ Bn FC)].
  Qed.

  (** COMMENT's code from its entry with the record H <> 0 (com_coreA's seam, plus frame 504 for the stores) *)
  Lemma hcom_coreAh : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte)
                             hb g,
    H <> 0 -> hctxA v RNG hb g -> hrepA6 M H hb g -> is_mode s = COMMENT -> ck_tabs_shz0 M ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) -> cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    RGA v (mkW s c r) -> 0 <= is_check s < 2 ^ 64 -> is_head s = 0 -> 0 <= is_length s < 2 ^ 32 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm COMMENT)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ harm_postA v (mkW s c r) hb g M (harm_COMMENT (mkW (iset_head s H) c r, g)) R' M' pc'.
  Proof using C FP.
    intros s c r R M hb g HH0 HC HR Hm TB HMN HX HF HV C488 C504 RG Hck Hhd0 Hlr.
    pose proof HMN as (n0 & HM). cbn [wset_r w_r] in HM.
    set (r0 := irset_next r n0) in HM.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia). clear Xwrap.
    assert (NH : is_mode s <> HEAD) by (rewrite Hm; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hm; cbv; discriminate).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (is_flags s)); [exact CF|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    set (fl := is_flags s mod 2 ^ 32) in CF32.
    assert (Hfl : 0 <= fl < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    set (fb := (fl / 256) mod 256).
    assert (Hfb : 0 <= fb < 256) by (apply Z.mod_pos_bound; lia).
    assert (C25 : cell s6a_segs M (S + 29) 1 fb).
    { replace (S + 29) with (S + 28 + 1) by lia. apply (cell_mod s6a_segs M _ 1 (fl / 256)); [exact (cell_b1A _ _ _ CF32)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. unfold fb. apply Z.mod_mod. lia. }
    assert (EF16 : Z.land fb 16 = 0 <-> Z.land (is_flags s) 4096 = 0).
    { rewrite <- (hcA_land_mod32 (is_flags s) 4096) by lia. fold fl.
      exact (InflGzCom1.flagb1_bit fl 4 ltac:(lia)). }
    assert (H1' : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504).
    assert (C488' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C488).
    assert (F22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite F22, ShadowSym.shadow_of_div; reflexivity).
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C472. unfold BAD in C472.
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    (* ---- the record ---- *)
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & ZH & _).
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    pose proof HC as (HD & _ & _ & Scs & _ & _ & _ & _ & _ & _ & RH & RHs & _).
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia) Hhal ltac:(lia) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    replace (pca_arm COMMENT) with icm_A by (vm_compute; reflexivity).
    destruct (Z.eq_dec (Z.land (is_flags s) 4096) 0) as [Fc0|Fc1].
    { (* ======== FCOMMENT clear: head->comment := NULL, mode := HCRC, HCRC's code ======== *)
      rewrite (InflHdComM.harm_COMMENT_skip_h s c r g H HH0 Fc0).
      pose proof (proj2 EF16 Fc0) as FB0.
      pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
      assert (DHF : H + 80 <= FA \/ FA + 640 <= H).
      { pose proof (hc_apart H 80 FA sp ltac:(lia) ltac:(lia)
                      (fun x Hx => proj1 (HD x ltac:(left; lia)))) as Y. lia. }
      assert (DHS : H + 80 <= S \/ S + 7176 <= H).
      { exact (hc_apart H 80 S (S + 7176) ltac:(lia) ltac:(lia)
                 (fun x Hx => proj1 (proj2 (proj2 (proj2 (HD x ltac:(left; lia))))))). }
      assert (WH : forall y : word, H + 56 <= bv_unsigned y < H + 64 -> M y <> None) by (intros y Hy; apply Hmap; lia).
      pose proof (icm_skiph M R FA S ZP fb) as W. iaA_feed W. specialize (W H). iaA_feed W.
      destruct W as (R1 & MS1 & Fr1).
      set (Ma := wbytes M (zw (H + 56)) (Z_to_le_bytes 8 0)) in MS1.
      set (M1 := wbytes Ma (zw (S + 8)) (Z_to_le_bytes 4 16188)) in MS1.
      assert (C5041 : cell s6a_segs M1 (FA + 504) 8 (Z.shiftr (S + 56) 3)).
      { rewrite Z.shiftr_div_pow2 by lia. unfold M1, Ma.
        apply cell_write_other; [apply cell_write_other; [exact H1' | ..] | ..];
          first [ (lazymatch goal with |- context [length _] => fail | |- _ => lia end)
                | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia ]. }
      clear DHF DHS.
      set (s1 := iset_mode s HCRC). set (g1 := gzh_set_comment g None).
      pose proof (lmemA_hfp v C RNG (mkW s c r0) hb g M (H + 56) (Z_to_le_bytes 8 0) HM HC HR
                    ltac:(intros x Hx; rewrite length_Z_to_le_bytes' in Hx; cbn in Hx; left; lia)
                    ltac:(intros x Hx; apply Hmap; rewrite length_Z_to_le_bytes' in Hx; cbn in Hx; lia)
                    ltac:(lia) ltac:(rewrite length_Z_to_le_bytes'; cbn; lia)
                    ltac:(change (ir_put (w_r (mkW s c r0))) with (ir_put r); lia)) as HMa.
      fold Ma in HMa.
      pose proof (lmemA_upd_mode v (mkW s c r0) Ma HCRC C HMa
                    ltac:(change (ir_put (w_r (mkW s c r0))) with (ir_put r); lia)) as HM1.
      cbn [wset_s w_s w_c w_r] in HM1. change (Z_to_le_bytes 4 HCRC) with (Z_to_le_bytes 4 16188) in HM1. fold M1 in HM1.
      assert (HMN1 : LMEMAN v (mkW s1 c r) M1) by (exists n0; exact HM1).
      assert (HX1 : LXA v (mkW s1 c r)).
      { apply (LXA_chg v s c r _ _ _ HX NH NB);
          [ reflexivity
                | reflexivity
                | reflexivity
                | reflexivity
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, HCRC, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, HCRC, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold HCRC, FLAGS; lia)
                | reflexivity
                | lia
                | lia ]. }
      pose proof (hctxA_setc v RNG hb g None HC I) as HC1. fold g1 in HC1.
      pose proof (hrepA6_nullc hb g M HC HR) as HRa. fold Ma g1 in HRa.
      pose proof (hrepA6_S v C RNG hb g1 Ma (S + 8) (Z_to_le_bytes 4 16188) HC1 HRa ltac:(lia)
                    ltac:(rewrite length_Z_to_le_bytes'; cbn; lia)) as HR1. fold M1 in HR1.
      (* the frame, and the comment's bytes kept *)
      assert (HMF1 : MFRAMEAH v hb g (ir_put r) (ir_put r) M M1).
      { unfold M1. apply (mfah_wb v hb g _ M Ma); [| | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
        - unfold Ma. apply (mfah_wb v hb g _ M M); [exact (MFRAMEAH_of v hb g _ _ _ _ (mfA_refl v _ M)) | | lia
                                                  | rewrite length_Z_to_le_bytes'; cbn; lia].
          intros x Hx. right. left. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. lia.
        - intros x Hx. left. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. lia. }
      assert (AG1 : agree_out [(H + 56, 8); (S + 8, 4)] M M1).
      { unfold M1, Ma. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
          intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
        - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
      assert (DBc : forall x, H <= x < H + 80 -> ~ obuf_inA (hba_c hb) (gzh_comment g) x).
      { intros x Hx Hin. revert Scs Hin. destruct (gzh_comment g) as [l|]; cbn [obuf_inA]; [unfold sep; lia | intros _ []]. }
      assert (Bc1 : obufA M1 (hba_c hb) (gzh_comment g)).
      { pose proof (hrepA6_obufs M H hb g HR) as (_ & _ & Bc).
        apply (obufA_agree [(H + 56, 8); (S + 8, 4)] M M1 _ _ Bc AG1
                 (fun x Hx => wbytes_grows _ _ _ x (wbytes_grows _ _ _ x Hx))).
        - intros y Hy Hin. cbn [in_franges] in Hy. destruct Hy as [Hy|[Hy|[]]].
          + exact (DBc y ltac:(lia) Hin).
          + destruct (HD y (obufA_c_hfp H hb g y Hin)) as (_ & _ & _ & N4 & _). apply N4. lia.
        - apply (obuf_shA0_client _ M _ _ Bc). intros y Hy. cbn [in_franges] in Hy. destruct Hy as [Hy|[Hy|[]]].
          + exists H, 80. split; [exact Ham | lia].
          + exists S, 7176. split; [exact AmS | lia]. }
      destruct (hcrc_coreAh v C RNG FP s1 c r R1 M1 hb g1 HH0 HC1 HR1 eq_refl HMN1 HX1
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  C5041 RG Hck Hhd0)
        as (R2 & M2 & pc2 & MS2 & HP2).
      exists R2, M2, pc2. split.
      { replace icm_H with (pca_arm HCRC) in MS1 by (vm_compute; reflexivity).
        eapply mstepsF_trans; [exact MS1 | exact MS2]. }
      apply (harm_postA_chain v C RNG (mkW s c r) (mkW s1 c r) hb g g1 M M1 (harm_HCRC (mkW (iset_head s1 H) c r, g1))
               R2 M2 pc2 HC (hrel_setc g None I) HR1
               ltac:(cbn [w_r]; lia) ltac:(rewrite hcrc_put; cbn [fst w_r]; lia)
               ltac:(split; [reflexivity | split; reflexivity]) HMF1 (CLRSA_nullc hb g M1 Bc1) HP2).
      - intros _ _. unfold g1. destruct g; reflexivity.
      - intros _ _. unfold g1. destruct g; reflexivity.
      - intros N _. exfalso. apply N. unfold g1. destruct g; reflexivity. }
    pose proof (fun E => Fc1 (proj1 EF16 E)) as FB1.
    pose proof (la_retc _ _ _ HM) as C296. change (ir_ret (w_r (mkW s c r0))) with (ir_ret r) in C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368.
    destruct (Z.eq_dec (ir_have r) 0) as [Hh0'|Hh1].
    { (* ======== FCOMMENT set, no input: inf_leave, the record untouched ======== *)
      rewrite (InflHdComM.harm_COMMENT_dry_h s c r g H Fc1 Hh0').
      pose proof (icm_dry M R FA S ZP fb) as W. iaA_feed W. specialize (W (ir_ret r mod 2 ^ 64)).
      assert (G24 : getr R 27 = zw 0) by (rewrite V24, Hh0'; reflexivity).
      iaA_feed W. destruct W as (R1 & MS1 & B27 & Fr1).
      exists R1, M, pca_leave. split; [exact MS1|].
      refine (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r)) M R1 M pca_leave HC Hhd0
                ltac:(cbn [w_r]; lia) ltac:(cbn [InflHd2.ares_w w_r]; lia) HR _).
      cbn [arm_postA]. split; [reflexivity|]. split; [| apply mfA_refl].
      split; [exact HMN|]. split; [exact HX|]. split; [apply sbA_refl|].
      cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
      split; [iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; repeat split; assumption|].
      rewrite B27. apply zw_neg_mod. }
    (* ======== the scan, with the stores ======== *)
    destruct (scan_store (ic_input c) (ir_next r) (ir_have r) true (is_length s) (gzh_comment g) (gzh_comm_max g))
      as [[[copy len] len'] buf'] eqn:Esc.
    assert (Kbuf : gzh_comment g <> None -> buf' <> None).
    { intros Hn. pose proof (InflHdOrd.scan_store_some (ic_input c) (ir_next r) (ir_have r) true (is_length s)
                               (gzh_comment g) (gzh_comm_max g) Hn) as Y. rewrite Esc in Y. exact Y. }
    rewrite (InflHdComM.harm_COMMENT_scan_h s c r g H HH0 copy len len' buf' Fc1 Hh1 Esc).
    rewrite InflHdCom2.scan_store_ss in Esc.
    assert (W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof (icm_entry M R FA S ZP fb) as W. iaA_feed W. specialize (W (I0 + ir_next r) (ir_have r)).
    iaA_feed W. destruct W as (R1 & MS1 & E11 & E12 & E13 & E14 & E27 & Fr1).
    set (M1 := wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r))) in MS1.
    pose proof (lmemA_next v (mkW s c r0) r _ C HM eq_refl eq_refl eq_refl
                  ltac:(change (ir_put (w_r (mkW s c r0))) with (ir_put r); lia)) as HM1.
    cbn [wset_r] in HM1. fold M1 in HM1.
    assert (AGe : agree_out [(FA + 496, 8)] M M1).
    { unfold M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (TB1 : ck_tabs_shz0 M1).
    { apply (ck_tabs_client M M1 [(FA + 496, 8)]); [| exact AGe | exact TB].
      intros y Hy. exists FA, 640. cbn [in_franges] in Hy. split; [exact AmF | lia]. }
    assert (C488a : cell s6a_segs M1 (FA + 488) 8 ((S + 108) / 2 ^ 3)).
    { eapply (cell_agree_out _ _ M M1); [exact AGe | | lia | lia | exact C488'].
      intros y Hy Hin. cbn [in_franges] in Hin. lia. }
    assert (C504a : cell s6a_segs M1 (FA + 504) 8 ((S + 56) / 2 ^ 3)).
    { eapply (cell_agree_out _ _ M M1); [exact AGe | | lia | lia | exact H1'].
      intros y Hy Hin. cbn [in_franges] in Hin. lia. }
    assert (HL1 : cmL v r 0 R1).
    { unfold cmL, cmA, LFIXCA. repeat match goal with |- _ /\ _ => split end;
        first [ assumption | (iaA_keepr; assumption) | (rewrite E11; f_equal; lia) | (iaA_keepr; rewrite V21; f_equal; lia)
              | (rewrite E12; f_equal; lia) | match goal with |- ?G => idtac "HL1" G end ]. }
    assert (MF1 : MFRAMEA v (ir_put r) (ir_put r) M M1).
    { apply MFRAMEA_of0. unfold M1.
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    pose proof (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r) M M1 HC HR ltac:(lia) ltac:(lia) MF1) as HR1.
    assert (HI1 : cmhI v s c r hb g M (is_length s) (gzh_comment g) M1).
    { split; [rewrite InflHdCom2.iset_length_same; exact HM1|].
      split; [rewrite gzh_setc_same; exact HR1|].
      split; [exact (MFRAMEAH_of v hb g _ _ _ _ MF1)|].
      split; [apply hbuf_kept_refl|]. split; [exact Hlr|].
      split; [exact TB1|]. split; [exact C488a | exact C504a]. }
    destruct (cmh_loop v C RNG FP (Z.to_nat (ir_have r)) s c r 0 0 (is_length s) (gzh_comment g) hb g R1 M M1
                copy len len' buf' HH0 HC RG ltac:(lia) ltac:(lia) HL1 HI1 ltac:(rewrite Z.sub_0_r; exact Esc))
      as (R2 & M2 & MS2 & HA2 & H22 & HI2 & Hcp & Hln).
    destruct HI2 as (HM2 & HR2 & HMF2 & K2 & Hlr2 & TB2 & C488b & C504b).
    set (s' := iset_length s len') in *.
    destruct (com_join v C RNG FP s' c r copy len R2 M2 HM2 HX RG TB2 Hck HA2 H22 ltac:(lia) Hln C504b)
      as (R3 & M3 & MS3 & HJ3 & HM3 & MF3 & C5 & Hck3).
    assert (C5' : cell s6a_segs M3 (FA + 504) 8 (Z.shiftr (S + 56) 3))
      by (rewrite Z.shiftr_div_pow2 by lia; exact C5).
    set (s1 := InflGzComM.cm_s1 s' c r copy) in *. set (r1 := InflGzComM.cm_r1 r copy).
    set (g2 := gzh_set_comment g buf') in *.
    assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1h : is_havedict s1 = is_havedict s)
      by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1d : is_head s1 = 0)
      by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s'); exact Hhd0).
    assert (SB1 : same_blocksA s s1)
      by (subst s1; unfold InflGzComM.cm_s1, same_blocksA; destruct (hcrc_on s'); (split; [reflexivity | split; reflexivity])).
    assert (E1h : ir_have r1 = ir_have r - copy) by (unfold r1, InflGzComM.cm_r1; cbn; apply wrap32_id; lia).
    assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
    pose proof (rga_cm_r1 v C s c r copy RG ltac:(lia)) as RG1.
    pose proof HJ3 as (HF3 & J7 & J30 & J24 & J26 & J19 & J21 & J27 & J22 & J1).
    pose proof HF3 as (K2' & K8 & K9 & K18 & K25 & K23 & K20 & K28 & K29 & K31 & K3 & K4 & K10).
    pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
    pose proof (ia_fs v _ M3 472 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C488c. unfold BAD in C488c.
    pose proof (ia_fs v _ M3 360 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C368c. rewrite ShadowSym.shadow_of_div in C368c.
    pose proof (la_retc _ _ _ HM3) as C296c. cbn [w_r] in C296c.
    pose proof (cell_mod s6a_segs M3 (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296c
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296c'.
    assert (WS8c : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M3 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM3); lia).
    (* the record across com_join, the frame from the arm's entry *)
    pose proof (hctxA_setc v RNG hb g buf' HC K2) as HC2. fold g2 in HC2.
    pose proof (hrepA6_mframeA v C RNG hb g2 (ir_put r) (ir_put r) M2 M3 HC2 HR2 ltac:(lia) ltac:(lia)
                  (MFRAMEA_of0 v _ _ _ _ MF3)) as HR3.
    assert (HMF3 : MFRAMEAH v hb g (ir_put r) (ir_put r) M M3)
      by exact (MFRAMEAH_trans v hb g g _ _ _ M M2 M3 HMF2
                  (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF3)) (fun x Hx => Hx)).
    pose proof (noclr_setc g buf' Kbuf) as NOC. fold g2 in NOC.
    assert (HMr1 : forall s'' M', LMEMA v (mkW s'' c r) M' -> LMEMAN v (mkW s'' c r1) M').
    { intros s'' M' K. exists (ir_next r). cbn [wset_r w_r].
      exact (lmemA_rset v (mkW s'' c r) (irset_next r1 (ir_next r)) M' K eq_refl eq_refl eq_refl eq_refl). }
    assert (HX1 : LXA v (mkW s1 c r1)).
    { apply (LXA_chg v s c r s1 c r1 HX NH NB); first [ exact Es1w | exact Es1b | exact Es1f | exact Es1h
        | (rewrite Es1m; unfold live_modeA; rewrite Hm; cbv; discriminate)
        | (rewrite Es1m, Es1k; unfold bk_okA; rewrite Hm; split; intros Y; discriminate Y)
        | (rewrite Es1m, Hm; cbv; discriminate) | reflexivity | lia
        | (unfold r1, InflGzComM.cm_r1; cbn [ir_ret irset_next irset_have]; lia) ]. }
    destruct (Z.eq_dec len 0) as [L0|L1].
    - (* ======== the comment ends here: mode := HCRC, HCRC's code ======== *)
      subst len. cbn [Z.eqb negb].
      pose proof (icm_fin0 M3 R3 FA S ZP) as W. iaA_feed W. specialize (W (ir_have r) copy). iaA_feed W.
      destruct W as (R4 & MS4 & D24 & Fr4).
      set (s2 := iset_mode s1 HCRC).
      pose proof (lmemA_upd_mode v (mkW s1 c r) M3 HCRC C HM3 ltac:(cbn [w_r]; lia)) as HM4.
      cbn [wset_s w_s w_c w_r] in HM4. change (Z_to_le_bytes 4 HCRC) with (Z_to_le_bytes 4 16188) in HM4.
      set (M4 := wbytes M3 (zw (S + 8)) (Z_to_le_bytes 4 16188)) in HM4.
      assert (HX2 : LXA v (mkW s2 c r1)).
      { apply (LXA_chg v s1 c r1 _ _ _ HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB));
          [ reflexivity
                | reflexivity
                | reflexivity
                | reflexivity
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, HCRC, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, HCRC, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold HCRC, FLAGS; lia)
                | reflexivity
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; destruct Y as (_ & _ & _ & _ & _ & Yr & _);
                   exact Yr)
                | lia ]. }
      pose proof (hrepA6_S v C RNG hb g2 M3 (S + 8) (Z_to_le_bytes 4 16188) HC2 HR3 ltac:(lia)
                    ltac:(rewrite length_Z_to_le_bytes'; cbn; lia)) as HR4. fold M4 in HR4.
      assert (HMF4 : MFRAMEAH v hb g (ir_put r) (ir_put r) M M4).
      { unfold M4. apply (mfah_wb v hb g _ M M3); [exact HMF3 | | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
        intros x Hx. left. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. lia. }
      destruct (hcrc_coreAh v C RNG FP s2 c r1 R4 M4 hb g2 HH0 HC2 HR4 eq_refl (HMr1 s2 _ HM4) HX2
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; try assumption; rewrite J1, ShadowSym.shadow_of_div;
                        reflexivity)
                  ltac:(unfold LVARSA; cbn [w_r]; rewrite E1n, E1h; iaA_keepr;
                        repeat split; first [assumption | rewrite J21; f_equal; lia | exact D24])
                  ltac:(unfold M4; apply cell_write_other; [exact C5' | ..];
                        first [ (lazymatch goal with |- context [length _] => fail | |- _ => lia end)
                | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia ]) (RG1 s2)
                  ltac:(cbn [is_check iset_mode s2]; exact Hck3) ltac:(cbn [is_head iset_mode s2]; exact Es1d))
        as (R5 & M5 & pc5 & MS5 & HP5).
      exists R5, M5, pc5. split.
      { replace icm_H with (pca_arm HCRC) in MS4 by (vm_compute; reflexivity).
        eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3|].
        eapply mstepsF_trans; [exact MS4 | exact MS5]. }
      apply (harm_postA_chain v C RNG (mkW s c r) (mkW s2 c r1) hb g g2 M M4
               (harm_HCRC (mkW (iset_head s2 H) c r1, g2)) R5 M5 pc5 HC (hrel_setc g buf' K2) HR4
               ltac:(cbn [w_r]; change (ir_put r1) with (ir_put r); lia)
               ltac:(rewrite hcrc_put; cbn [fst w_r]; change (ir_put r1) with (ir_put r); lia)
               SB1 HMF4 (CLRSA_noclr hb g g2 M4 NOC) HP5).
      + intros _ _. unfold g2. destruct g; reflexivity.
      + intros _ _. unfold g2. destruct g; reflexivity.
      + intros N E. exfalso. exact (hcrc_kc (mkW (iset_head s2 H) c r1, g2) N E).
    - (* ======== the comment goes on: inf_leave ======== *)
      rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
      pose proof (icm_finl M3 R3 FA S ZP) as W. iaA_feed W. specialize (W (ir_have r) copy len (ir_ret r mod 2 ^ 64)).
      iaA_feed W. destruct W as (R4 & MS4 & D24 & D27 & Fr4).
      exists R4, M3, pca_leave. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3 | exact MS4]. }
      cbn [harm_postA]. rewrite hc_whd0 by (cbn [w_s]; exact Es1d).
      split; [reflexivity|].
      split.
      { split; [exact (HMr1 s1 M3 HM3)|]. split; [exact HX1|]. split; [exact SB1|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
        split; [iaA_keepr; repeat split; try assumption; rewrite J1, ShadowSym.shadow_of_div; reflexivity|].
        split; [rewrite E1n, E1h; iaA_keepr; repeat split; first [assumption | rewrite J21; f_equal; lia | exact D24]|].
        rewrite D27. change (ir_ret r1) with (ir_ret r). apply zw_neg_mod. }
      split; [unfold whd; cbn [w_r]; change (ir_put r1) with (ir_put r); exact HMF3|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|].
      split; [exact HR3 | exact (CLRSA_noclr hb g g2 M3 NOC)].
  Qed.
End CH.

Lemma dispatch_h_COMMENT : forall flush s c r g H, is_mode s = COMMENT ->
  dispatch_h ivar_16 flush (whd (mkW s c r) H, g) = harm_COMMENT (mkW (iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with COMMENT by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

(** COMMENT's arm with the gz_header record, crc32's tables' shadow at its entry (InflArmT6a,           route (a)) *)
Theorem harm_COMMENT_simAT : harm_stmtAT COMMENT.
Proof.
  intros v RNG w R M hb g TB C FP HH0 HC Hm HE HP HR. destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_COMMENT (ca_flush v) s c r g (ca_hd v) Hm).
  destruct HE as (HM & HX & (HF & HV & _ & _) & C488 & C504).
  (* zlib 1.4 (driver world): next past the pad is pinvc's own bound (InflArmN6a.NPA_of_pinvc) *)
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ HP) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. InflArmLib6.open_pinv HP.
  assert (Hhd0 : is_head s = 0) by (clear - SR; unfold SRNGq in SR; tauto).
  exact (hcom_coreAh v C RNG FP s c r R M hb g HH0 HC HR Hm TB (LMEMAN_of v _ M HM) HX HF HV C488 C504 RG
           (InflGzHcrc3.hc_sr_check s SR) Hhd0 (hc_sr_length_hA s SR)).
Qed.
End FXG.
