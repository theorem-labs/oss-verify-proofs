(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* A2 (             )            (RELEASE work,             's cut                                 ): the BOTH image's
   twin of                   , a MIDDLE text (no machine step of its own). WHAT CHANGES AGAINST THE TEMPLATE: the Requires
   of bound texts take `.Both.`; the premise on flush's register of its two call lemmas is `getr R 19 = zw flush` (the
   template: `getr R 22`). *)
(*              (inflate() G6 the header layer, H4 piece (a),           ): InflA_CallA.call_loopA and
   InflA_CallF.call_stopA with a gz_header (ca_hd v <> 0), the twins of J6U/InflHd6C.call_loop_h.
   - hrepA6_entry: the record crosses the entry (InflA_En7a.ia_entry), which writes only en_F and the state's mode word;
     hctxA puts the record apart from them, and the layout (LayoutA) puts the record and its struct's shadow apart from
     each other's ranges.
   - call_loopAh: stack_malloc's return, the entry, then H1's header loop (InflHdSA.hloop_stmtA, a Section hypothesis)
     to the loop's stop, with hdl_postA and MFRAMEAH over the final record.
   - call_stopAh: the same with one frame fact for the whole body, bodyXAH = CallF's bodyXA plus the final record's
     footprint (and bodyXAH0 for scr_keepA's bytes).
   rT (          ,                  (1)): the loop is InflArmT6a.hloop_stmtAT (r1), the crc tables' T-variant. Its
   KEEP premise at the loop's entry memory comes from a KEEP premise CKK at stack_malloc's return (the form ENT-H's
   KEEP clause gives, put <= NO) through body_keepAH: the entry's change set and the loop's frame lie inside bodyXAH.
   rH (g-residue,           ,              (c)): the loop is InflHdLoopATH.hloop_stmtATH HPS, the heap fact read
   through next to the tables' shadow; its premise hpkAH is CKK's twin over MFRAMEAH (at the instance
   A_infwDispI.KHH_I after A_infwHPA.HP_enI). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdLoopATH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the record across the entry's change set *)
Section Entry.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation S := (ca_S v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Lemma nshz_NF : Z.of_nat (nshz NF IA_NFR) = 8.
  Proof.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    unfold nshz, IA_NFR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
  Qed.

  Lemma hrepA6_entry : forall RNG M M1 hb g,
    hctxA v RNG hb g -> hrepA6 M (ca_hd v) hb g -> agree_out (en_F v ++ [(S + 8, 4)]) M M1 ->
    (forall x, M x <> None -> M1 x <> None) -> hrepA6 M1 (ca_hd v) hb g.
  Proof.
    intros RNG M M1 hb g HC HR AG GR.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_sp v C) as (Csp1 & _).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _ & Am_S & _).
    pose proof nshz_NF as N8.
    destruct HC as (HCf & _).
    pose proof HR as (Hh0 & Hhal & Hh80 & _ & Ham & _).
    assert (NF8 : NF mod 8 = 0) by (clear - CN3; Z.div_mod_to_equations; lia).
    assert (SEP : (ca_hd v + 80 <= NF /\ NF mod 8 = 0) \/ (NF + IA_NFR <= ca_hd v /\ ca_hd v mod 8 = 0)).
    { destruct (Z_le_gt_dec (ca_hd v + 80) NF) as [L|L]; [left; split; [exact L | exact NF8]|].
      destruct (Z_le_gt_dec (NF + IA_NFR) (ca_hd v)) as [L2|L2]; [right; split; [exact L2 | exact Hhal]|].
      exfalso. destruct (HCf (Z.max (ca_hd v) NF) ltac:(left; lia)) as (_ & N2 & _). apply N2. unfold IA_NFR in *. lia. }
    apply (hrepA6_agree _ M M1 (ca_hd v) hb g HR AG GR).
    - intros x Hin Hfp. destruct (HCf x Hfp) as (N1 & N2 & N3 & N4 & _).
      unfold en_F in Hin. cbn [app in_franges] in Hin.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]].
      + apply N1. lia.
      + apply N2. unfold IA_NFR. lia.
      + destruct (hfpA6_amem M _ hb g x HR Hfp) as (a & n & Ha & Hx).
        apply (client_not_shadow NF IA_NFR a n x Am_N Ha ltac:(unfold IA_NFR; lia) Hx). rewrite N8. exact Hin.
      + apply N3. lia.
      + apply N4. lia.
    - intros y Hy Hin. unfold en_F in Hin. cbn [app in_franges] in Hin.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]].
      + exact (client_not_shadow (ca_hd v) 80 FA (sp - FA) y Ham Am_F ltac:(lia) Hin Hy).
      + exact (client_not_shadow (ca_hd v) 80 NF IA_NFR y Ham Am_N ltac:(lia) ltac:(unfold IA_NFR; lia) Hy).
      + apply (shadow_rng_apart (ca_hd v) 80 NF IA_NFR y ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold IA_NFR; lia)
                 SEP Hy).
        rewrite N8. exact Hin.
      + exact (client_not_shadow (ca_hd v) 80 CS IA_CSTK y Ham Am_C ltac:(lia) ltac:(lia) Hy).
      + (*                    (zlib 1.4): the state block is 7,176 bytes (ia_am's amem_rng S 7176; 1.3.1: 7160) *)
        exact (client_not_shadow (ca_hd v) 80 S 7176 y Ham Am_S ltac:(lia) ltac:(lia) Hy).
    - (* r2 (       , InflHdSA r2): the buffers' shadow, off each range of the entry's change set *)
      apply (obufs_shA_of _ M _ hb g HR). intros p [l|] Bo Hin; [| exact I]. cbn [obufA obuf_inA obuf_shA0] in *.
      destruct Bo as (Bp0 & _ & _ & _ & Bam & _). intros Hl y Hy Hf.
      assert (SEPB : p + zlength l <= NF \/ NF + IA_NFR <= p).
      { destruct (Z_le_gt_dec (p + zlength l) NF) as [L|L]; [left; exact L|].
        destruct (Z_le_gt_dec (NF + IA_NFR) p) as [L2|L2]; [right; exact L2|].
        exfalso. destruct (HCf (Z.max p NF) (Hin (Z.max p NF) ltac:(lia))) as (_ & N2 & _). apply N2.
        unfold IA_NFR in *. lia. }
      unfold en_F in Hf. cbn [app in_franges] in Hf.
      destruct Hf as [Hf|[Hf|[Hf|[Hf|[Hf|[]]]]]].
      + exact (client_not_shadow p (zlength l) FA (sp - FA) y Bam Am_F Hl Hf Hy).
      + exact (client_not_shadow p (zlength l) NF IA_NFR y Bam Am_N Hl ltac:(unfold IA_NFR; lia) Hy).
      + rewrite <- N8 in Hf. destruct SEPB as [B1|B1].
        * exact (shadow_rng_apart p (zlength l) NF IA_NFR y ltac:(lia) ltac:(lia) Hl ltac:(unfold IA_NFR; lia)
                   (or_introl (conj B1 NF8)) Hy Hf).
        * exact (shadow_rng_apart_end NF IA_NFR p (zlength l) y ltac:(lia) ltac:(lia) ltac:(unfold IA_NFR; lia) Hl B1
                   ltac:(unfold IA_NFR; clear - NF8; Z.div_mod_to_equations; lia) Hf Hy).
      + exact (client_not_shadow p (zlength l) CS IA_CSTK y Bam Am_C Hl Hf Hy).
      + exact (client_not_shadow p (zlength l) S 7176 y Bam Am_S Hl ltac:(lia) Hy).   (* 1.4: 7176 (1.3.1: 7160) *)
  Qed.
End Entry.

Section CallAh.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPHTH : InflHdLoopATH.hloop_stmtATH HPS.   (* rH: the T-variant loop with the heap fact read through *)
  Hypothesis HDN : ca_hd v <> 0.   (* the record's case: H1's loop statement asks it *)
  Variable hb : hbufsA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation NI := (ca_NI v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v). Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation flush := (ca_flush v). Local Abbreviation ZA := (ca_fa v). Local Abbreviation ZF := (ca_ff v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** what the body may change: CallF's bodyXA, and the final record's footprint *)
  Definition bodyXAH (g' : gz_header) (put0 put1 : Z) (x : Z) : Prop :=
    bodyXA v put0 put1 x \/ hfpA6 (ca_hd v) hb g' x.
  Definition bodyXAH0 (g' : gz_header) (put0 put1 : Z) (x : Z) : Prop :=
    bodyXA0 v put0 put1 x \/ hfpA6 (ca_hd v) hb g' x.

  Lemma body_keepAH0 : forall (M M1 M2 : word -> option byte) (g' : gz_header) (put0 put1 : Z),
    agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> MFRAMEAH v hb g' put0 put1 M1 M2 ->
    forall x : word, ~ bodyXAH0 g' put0 put1 (bv_unsigned x) -> scr_keepA v (bv_unsigned x) -> M2 x = M x.
  Proof.
    intros M M1 M2 g' put0 put1 HA (_ & _ & HF) x Hx HK. unfold bodyXAH0, bodyXA0 in Hx.
    rewrite (HF x); [| intros Y; apply Hx; left; left; exact Y | intros Y; apply Hx; left; do 2 right; left; exact Y
                     | intros Y; apply Hx; left; do 4 right; left; exact Y
                     | intros Y; apply Hx; left; do 5 right; left; exact Y
                     | intros Y; apply Hx; left; do 6 right; left; exact Y
                     | intros Y; apply Hx; left; do 7 right; left; exact Y | intros Y; apply Hx; left; do 8 right; exact Y
                     | intros Y; apply Hx; right; exact Y | exact HK].
    apply HA. unfold en_F. cbn [app in_franges]. intros Y.
    destruct Y as [Y|[Y|[Y|[Y|[Y|[]]]]]]; apply Hx; left.
    - left; lia.
    - right; left; exact Y.
    - do 3 right; left; exact Y.
    - do 4 right; left; lia.
    - do 6 right; left; lia.
  Qed.

  Lemma body_keepAH : forall (M M1 M2 : word -> option byte) (g' : gz_header) (put0 put1 : Z),
    agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> MFRAMEAH v hb g' put0 put1 M1 M2 ->
    forall x : word, ~ bodyXAH g' put0 put1 (bv_unsigned x) -> M2 x = M x.
  Proof.
    intros M M1 M2 g' put0 put1 HA HF x Hx. apply (body_keepAH0 M M1 M2 g' put0 put1 HA HF x).
    - intros [Y|Y]; apply Hx; [left; exact (bodyXA_of0 v _ _ _ Y) | right; exact Y].
    - left. intros Y. apply Hx. left. unfold bodyXA. do 9 right. exact Y.
  Qed.

  (** rT: the crc tables' zero shadow in every memory the body may reach from M with the output's put within NO (the
      form ENT-H's KEEP clause gives) *)
  Definition ckkAH (M : word -> option byte) (g : gz_header) (put0 : Z) : Prop :=
    forall (M2 : word -> option byte) (p : Z), p <= NO ->
      (forall x : word, ~ bodyXAH g put0 p (bv_unsigned x) -> M2 x = M x) ->
      (forall x, M x <> None -> M2 x <> None) -> Ck6aStmt.ck_tabs_shz0 M2.

  (** rH: the heap fact in every memory reached from M by the entry's change and then a header-loop frame with
      put <= NO (InflA_CallF.hpkA's twin over MFRAMEAH) *)
  Definition hpkAH (RNG : footprint) (M : word -> option byte) (g : gz_header) (put0 : Z) : Prop :=
    forall (M1 M2 : word -> option byte) (p : Z), p <= NO ->
      agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
      MFRAMEAH v hb g put0 p M1 M2 -> HPS v RNG M2.

  (** from stack_malloc's return, the entry and the header loop, to the loop's stop (call_loopA's twin) *)
  Lemma call_loopAh : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (R : bvmap 5 word)
                             (M : word -> option byte) (g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.CMEMA v s c M ->
    (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    (*                    (zlib 1.4, as InflA_CallA / CallF): flush in x22, SHB in x21 (1.3.1: x21 / x25) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4 ->
    (FK = 0 /\ NF = FA - 64 /\ CSP = FA - 64 \/ 0 < FK /\ NF = FK /\ CSP = FA) ->
    0 < ZA -> 0 < ZF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c = 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c = NI - 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c = NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hfit g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
    ckkAH M g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) ->   (* rT *)
    hpkAH RNG M g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) ->   (* rH *)
    let '(stop, x') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.inf_loop_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v), g) in
    exists R2 M2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.en_SMRET) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.stop_pcA stop)) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hdl_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) hb g stop x' R2 M2
      /\ exists M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En6a.en_F v ++ [(S + 8, 4)]) M M1 /\ (forall x, M x <> None -> M1 x <> None)
                    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb (snd x') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))) M1 M2.
  Proof.
    intros RNG s c R M g FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK HZA HZF Hm Hhold Hbits Hni Hno Hai Hao HX HP
      HC HF HR CKK HPK.
    destruct (ia_entry v RNG s c R M C FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK HZA HZF Hm Hhold Hbits
                Hni Hno Hai Hao)
      as (R1 & M1 & MS1 & HM1 & HR1 & C488 & C504 & AG1 & GR1).   (* 1.4: frames 488 and 504 (InflA_CallA) *)
    assert (HE1 : ENTRYA v (W1A s c) R1 M1).
    { split; [exact HM1|]. split; [exact HX|]. split; [exact HR1|]. split; [exact C488 | exact C504]. }
    pose proof (hrepA6_entry v C RNG M M1 hb g HC HR AG1 GR1) as HRe.
    (* rT: the loop's KEEP premise at M1, from CKK at M across the entry's change set and the loop's frame *)
    pose proof (LOOPHTH v RNG (W1A s c) R1 M1 hb g
                  (fun p M2 Hp HMF => CKK M2 p Hp (body_keepAH M M1 M2 g _ p AG1 HMF)
                                        (fun x Hx => proj1 (proj2 HMF) x (GR1 x Hx)))
                  (fun p M2 Hp HMF => HPK M1 M2 p Hp AG1 GR1 HMF)
                  C FP HDN HC HF HE1 HP HRe) as L.
    destruct (inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g)) as [stop x'].
    destruct L as (R2 & M2 & MS2 & HLP & HMF).
    exists R2, M2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
    split; [exact HLP|]. exists M1. split; [exact AG1|]. split; [exact GR1 | exact HMF].
  Qed.

  (** stack_malloc's return to the loop's stop, with the body's frame fact (call_stopA's twin) *)
  Lemma call_stopAh : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (R : bvmap 5 word)
                             (M : word -> option byte) (g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.CMEMA v s c M ->
    (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    (*                    (zlib 1.4, as InflA_CallA / CallF): flush in x22, SHB in x21 (1.3.1: x21 / x25) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4 ->
    0 < FK -> NF = FK -> CSP = FA ->
    0 < ZA -> 0 < ZF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c = 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c = NI - 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c = NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hfit g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g ->
    ckkAH M g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) ->   (* rT *)
    hpkAH RNG M g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) ->   (* rH *)
    let '(stop, x') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.inf_loop_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v), g) in
    exists R2 M2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.en_SMRET) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.stop_pcA stop)) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hdl_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) hb g stop x' R2 M2
      /\ (forall x : word, ~ bodyXAH (snd x') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))) (bv_unsigned x) ->
                           M2 x = M x)
      /\ (forall x, M x <> None -> M2 x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))
      /\ (forall x : word, ~ bodyXAH0 (snd x') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x'))) (bv_unsigned x) ->
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.scr_keepA v (bv_unsigned x) -> M2 x = M x).
  Proof.
    intros RNG s c R M g FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK0 HKN HKC HZA HZF Hm Hhold Hbits Hni Hno Hai
      Hao HX HP HC HF HR CKK HPK.
    pose proof (call_loopAh RNG s c R M g FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4
                  (or_intror (conj HK0 (conj HKN HKC))) HZA HZF Hm Hhold Hbits Hni Hno Hai Hao HX HP HC HF HR CKK HPK)
      as L.
    destruct (inf_loop_h ivar_16 flush (whd (W1A s c) (ca_hd v), g)) as [stop x'].
    destruct L as (R2 & M2 & MS & HLP & M1 & AG1 & GR1 & HMF).
    exists R2, M2. split; [exact MS|]. split; [exact HLP|].
    split; [exact (body_keepAH M M1 M2 _ _ _ AG1 HMF)|].
    pose proof HMF as (Hp & GR2 & _).
    split; [intros x Hx; exact (GR2 x (GR1 x Hx))|]. split; [exact Hp|].
    exact (body_keepAH0 M M1 M2 _ _ _ AG1 HMF).
  Qed.
End CallAh.
End FXG.
