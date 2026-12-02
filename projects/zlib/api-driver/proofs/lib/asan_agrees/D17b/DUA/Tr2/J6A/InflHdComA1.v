(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (H3, inflate() on ASan, COMMENT with the header record,           ): the record's facts across COMMENT's
   stores with head = H <> 0, the twins of           's J6U/InflHd3 (the stores). InflHdComA2 holds the byte loop.
   - hfp_img / ia_rd_hfp: a record byte is above the image and apart from every range LMEMA reads;
   - lmemA_hfp / mfah_wb: a store inside the record keeps LMEMA; a store in the state or the record is one of
     MFRAMEAH's;
   - obufA_st1 / hrepA6_stc: the record after comment[i] := b; hrepA6_S: after a store in the state;
   - hctxA_setc: hctxA with the comment kept or cleared. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHd3 InflHdCom2.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** a record byte lies above the image *)
Lemma hfp_img : forall M H hb g x, hrepA6 M H hb g -> hfpA6 H hb g x -> AddrA.img_hi <= x.
Proof.
  intros M H hb g x HH Hx.
  destruct HH as (_ & _ & _ & Himg & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & Bn & Bc).
  destruct Hx as [Hx|[Hx|[Hx|Hx]]]; [lia | | |].
  - destruct (gzh_extra g) as [l|]; cbn [obufA obuf_inA] in Bx, Hx; [| contradiction].
    destruct Bx as (_ & _ & _ & B & _). lia.
  - destruct (gzh_name g) as [l|]; cbn [obufA obuf_inA] in Bn, Hx; [| contradiction].
    destruct Bn as (_ & _ & _ & B & _). lia.
  - destruct (gzh_comment g) as [l|]; cbn [obufA obuf_inA] in Bc, Hx; [| contradiction].
    destruct Bc as (_ & _ & _ & B & _). lia.
Qed.

(** one byte stored inside a present buffer *)
Lemma obufA_st1 : forall M p l i b, obufA M p (Some l) -> 0 <= i < zlength l -> 0 <= b < 256 ->
  obufA (wbytes M (zw (p + i)) (Z_to_le_bytes 1 b)) p (Some (buf_upd l i [b])).
Proof.
  intros M p l i b HB Hi Hb. cbn [obufA] in *. destruct HB as (P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  set (M1 := wbytes M (zw (p + i)) (Z_to_le_bytes 1 b)).
  assert (Hag : agree_out [(p + i, 1)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes' in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall x, M x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows, Hx).
  rewrite (InflHd3.zlength_upd1 l i b Hi).
  split; [exact P0|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
  split; [rewrite InflHd3.buf_upd1_eq; apply InflHd3.Forall_upd1; [exact P5 | lia]|].
  split.
  - intros j Hj. rewrite InflHd3.buf_upd1_eq, InflHd3.nth_upd1 by (unfold zlength in *; lia).
    destruct (Z.eq_dec j i) as [-> | Nj].
    + rewrite Nat.eqb_refl. rewrite Z.mul_1_l. subst M1. apply cell_write_same; cbn; lia.
    + replace (Nat.eqb (Z.to_nat j) (Z.to_nat i)) with false by (symmetry; apply Nat.eqb_neq; lia).
      subst M1. apply cell_write_other; [exact (P6 j Hj) | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                         | rewrite length_Z_to_le_bytes'; cbn; lia].
  - split; [intros x Hx; apply Hg, P7, Hx|].
    split; [intros Hn; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.InflHdFrA.asan_win_grow M M1 p (zlength l) (P8 Hn) Hg)|].
    intros Hn. apply (shz_agree s6a_segs [(p + i, 1)] M M1 p (zlength l) ltac:(lia) Hn Hag); [| exact (P9 Hn)].
    intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    assert (Am1 : amem_rng (p + i) 1) by (unfold amem_rng in *; lia).
    exact (client_not_shadow p (zlength l) (p + i) 1 y P4 Am1 Hn Hin Hy).
Qed.

Section HC.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Abbreviation H := (ca_hd v).

  (** a record byte is apart from every range LMEMA reads (InflHdHcrcA1.ia_rd_hrec, for the whole footprint) *)
  Lemma ia_rd_hfp : forall M hb g, hctxA v RNG hb g -> hrepA6 M H hb g ->
    forall a n, ia_rd v a n -> forall x, hfpA6 H hb g x -> ~ (a <= x < a + n).
  Proof using C.
    intros M hb g HC HR a n Hrd x Hx Hin.
    destruct HC as (HD & _).
    destruct (HD x Hx) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10).
    pose proof (hfp_img M H hb g x HR Hx) as Hi.
    destruct (hfpA6_amem M H hb g x HR Hx) as (a0 & n0 & Ha0 & Hx0).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    unfold ia_rd in Hrd.
    destruct Hrd as [R1|[R1|[R1|[R1|[R1|[R1|[R1|[R1|R1]]]]]]]].
    - lia.
    - apply N1. unfold ia_frd in R1. lia.
    - apply N5. lia.
    - apply N4. lia.
    - apply N6. lia.
    - apply N7. lia.
    - apply N8. lia.
    - destruct R1 as (P & len & HinP & HL & -> & ->).
      exact (client_not_shadow P len a0 n0 x (ia_shz_am v C P len HinP HL) Ha0 HL Hx0 Hin).
    - destruct R1 as [-> ->].
      exact (client_not_shadow NF IA_NFR a0 n0 x Am_N Ha0 ltac:(unfold IA_NFR; lia) Hx0
               ltac:(rewrite (ia_nfr8 v C); exact Hin)).
  Qed.

  (** a store inside the record keeps LMEMA *)
  Lemma lmemA_hfp : forall (w : iw) hb g (M : word -> option byte) (a : Z) (bs : list byte),
    LMEMA v w M -> hctxA v RNG hb g -> hrepA6 M H hb g ->
    (forall x, a <= x < a + Z.of_nat (length bs) -> hfpA6 H hb g x) ->
    (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> M x <> None) -> 0 <= a ->
    a + Z.of_nat (length bs) <= 2 ^ 64 -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v w (wbytes M (zw a) bs).
  Proof using C.
    intros w hb g M a bs HM HC HR Hin Hmap Ha Hab Hput.
    pose proof (ia_am v C) as (Am_C & _).
    assert (HA : agree_out [(a, Z.of_nat (length bs))] M (wbytes M (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros y Hy. cbn [in_franges]. lia. }
    apply (lmemA_agree v w M _ [(a, Z.of_nat (length bs))] C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)); [| | | exact Hput].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | lia |]. intros y Hy. apply Hmap. lia.
    - intros a' n' Hrd y Hy Hy'. cbn [in_franges] in Hy'. destruct Hy' as [Hy'|[]].
      exact (ia_rd_hfp M hb g HC HR a' n' Hrd y (Hin y Hy') Hy).
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hy'. cbn [in_franges] in Hy'. destruct Hy' as [Hy'|[]].
      destruct (hfpA6_amem M H hb g y HR (Hin y Hy')) as (a0 & n0 & Ha0 & Hy0).
      exact (client_not_shadow CS IA_CSTK a0 n0 y Am_C Ha0 ltac:(unfold IA_CSTK; lia) Hy0 Hy).
  Qed.

  (** a store in the state or in the record is one of MFRAMEAH's *)
  Lemma mfah_wb : forall hb g p (M0 M : word -> option byte) (a : Z) (bs : list byte),
    MFRAMEAH v hb g p p M0 M ->
    (forall x, a <= x < a + Z.of_nat (length bs) -> (S <= x < S + 7176) \/ hfpA6 H hb g x) -> 0 <= a ->
    a + Z.of_nat (length bs) <= 2 ^ 64 -> MFRAMEAH v hb g p p M0 (wbytes M (zw a) bs).
  Proof using.
    intros hb g p M0 M a bs (Hp & HG & HE) Hin Ha Hab.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7 A8 A9. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7 A8 A9) | lia | lia |].
    intros Hx. destruct (Hin _ Hx) as [Y|Y]; [exact (A5 Y) | exact (A8 Y)].
  Qed.

  (** the record across a store in the state *)
  Lemma hrepA6_S : forall hb g (M : word -> option byte) (a : Z) (bs : list byte),
    hctxA v RNG hb g -> hrepA6 M H hb g -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    hrepA6 (wbytes M (zw a) bs) H hb g.
  Proof using C.
    intros hb g M a bs HC HR H1 H2.
    pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof HR as (Hh0 & _ & _ & _ & Ham & _).
    assert (HA : agree_out [(a, Z.of_nat (length bs))] M (wbytes M (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros y Hy. cbn [in_franges]. lia. }
    destruct HC as (HD & _).
    apply (hrepA6_agree _ M _ H hb g HR HA (fun x Hx => wbytes_grows _ _ _ x Hx)).
    - intros x Hin Hfp. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      destruct (HD x Hfp) as (_ & _ & _ & N4 & _). apply N4. lia.
    - intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      assert (Am1 : amem_rng a (Z.of_nat (length bs))) by (unfold amem_rng in *; lia).
      exact (client_not_shadow H 80 a (Z.of_nat (length bs)) y Ham Am1 ltac:(lia) Hin Hy).
    - apply (obufs_shA_of _ M H hb g HR). intros q o Bo _.
      apply (obuf_shA0_client _ M q o Bo). intros y Hy. exists S, 7176. cbn [in_franges] in Hy. split; [exact Am_S | lia].
  Qed.

  (** the record after comment[i] := b *)
  Lemma hrepA6_stc : forall hb g (M : word -> option byte) l i b,
    hctxA v RNG hb g -> hrepA6 M H hb g -> gzh_comment g = Some l -> 0 <= i < zlength l -> 0 <= b < 256 ->
    hrepA6 (wbytes M (zw (hba_c hb + i)) (Z_to_le_bytes 1 b)) H hb (gzh_set_comment g (Some (buf_upd l i [b]))).
  Proof using.
    intros hb g M l i b HC HR Ec Hi Hb.
    destruct HC as (_ & Sx & Sn & Sc & _ & _ & _ & P1 & P2 & P3 & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd]. cbn [gzh_comment gzh_set_comment] in *. subst gc.
    cbn [gzh_extra gzh_name gzh_comment] in Sx, Sn, Sc, P1, P2, P3.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done optrA] in *.
    pose proof Bc as Bc0. cbn [obufA] in Bc0. destruct Bc0 as (P0' & P1' & P2' & P3' & P4' & _).
    set (M1 := wbytes M (zw (hba_c hb + i)) (Z_to_le_bytes 1 b)).
    assert (HA : agree_out [(hba_c hb + i, 1)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes' in Ha; cbn in Ha |- *; lia. }
    assert (Hg : forall x, M x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows, Hx).
    unfold sep in Sc.
    assert (DS : forall a n, H <= a -> a + n <= H + 80 -> disj_franges [(hba_c hb + i, 1)] a n).
    { intros a n A1 A2 y Hy Hin. cbn in Hin. unfold zlength in *. lia. }
    assert (FC : forall y, in_franges [(hba_c hb + i, 1)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists (hba_c hb), (zlength l). cbn [in_franges] in Hy. split; [exact P4' | lia]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done optrA].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(hba_c hb + i, 1)] M M1 H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      assert (Am1 : amem_rng (hba_c hb + i) 1) by (unfold amem_rng in *; unfold zlength in *; lia).
      exact (client_not_shadow H 80 (hba_c hb + i) 1 y Ham Am1 ltac:(lia) Hin Hy). }
    repeat match goal with
           | |- cell _ _ _ _ _ /\ _ =>
               split; [eapply (cell_agree_out _ _ M M1); [exact HA | apply DS; cbn; lia | lia | cbn; lia | eassumption]|]
           | |- (_ <= _ < _) /\ _ => split; [assumption|]
           end.
    split; [| split].
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | | exact (obuf_shA0_client _ M _ _ Bx FC)].
      intros a Hin Hbx. cbn in Hin. destruct gx as [lx|]; cbn in Hbx, P2; [| contradiction]. unfold sep, zlength in *. lia.
    - eapply obufA_agree; [exact Bn | exact HA | exact Hg | | exact (obuf_shA0_client _ M _ _ Bn FC)].
      intros a Hin Hbn. cbn in Hin. destruct gn as [ln|]; cbn in Hbn, P3; [| contradiction]. unfold sep, zlength in *. lia.
    - exact (obufA_st1 M (hba_c hb) l i b Bc Hi Hb).
  Qed.

  (** hctxA with the comment kept *)
  Lemma hctxA_setc : forall hb g o, hctxA v RNG hb g -> ZiHdKept.hbuf_kept (gzh_comment g) o ->
    hctxA v RNG hb (gzh_set_comment g o).
  Proof using.
    intros hb g o HC K. apply (hctxA_kept3 v RNG hb g _); [| exact HC].
    unfold ZiHdKept.hbufs_kept. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_comment gzh_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max] in *.
    split; [destruct gx as [lx|]; cbn; [exists lx; split; reflexivity | exact I]|].
    split; [destruct gn as [ln|]; cbn; [exists ln; split; reflexivity | exact I]|].
    split; [exact K|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End HC.
End FXG.
