(*                      (                          ; api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/P_serkKT.v = THE PLAIN
   SERIALIZER WALK KIT ON r2, shared by the K_INF and K_DEF walks. It is the w2 D17b/DP/Sp/P_serkK.v          (unchanged below
   this header except as listed) with its two r2-red imports cut. The DU helpers H_sergz / H_serkinfB walk the 11-15 UBSan
   image (AddrU.f_ser_gzhead is gone on r2) and do not build on r2. Changes:
   - Require: H_sergz and H_serkinfB dropped; the 11-15 D17b/DslSpec/LibRepP -> D17b/DP/Tr2/LibRepP (rw_cells_agree, the
     same statement);
   - two pure lemmas they gave, restated under local names (   ): u64_words'P = H_sergz.u64_words' (         l.292-294) and
     ser_i64_long = H_serkinfB.ser_i64_long (         l.129-134), their 11-15 proofs; pu64fd / pi64ld use them;
   - appended from the w2 D17b/DP/Sp/P_sergz.v 925dca56 (red on r2 for the same reason; the public-only r2 serializer has
     no gz header): pcells_byte, zlen_acc_byte (l.43-66), Ltac sh22, pbyte_fold, pbyte_cap (l.95-104), word for word; and
     zlen_acc_app from the w2 D17b/DP/Sp/P_sergzk.v 365d9916 (l.74-78), which zlen_acc_byte uses;
   - moved here from           's P_serkinfB (         l.39, l.41-44), word for word: SERWINP (:= AddrP.d_ser_win) and
     prpres_of_munch_k (PSpPres is imported for rpres), so that the K_DEF tail (         ) needs no K_INF text.
   No address and no instruction of the r2 pin is named here (the walks that use the kit name them).
   ---- the w2 text's header: ----
           (Part D,           ): the plain serializers' walk kit (dsl_serialize kinds 3 / 4 on the set-15 PLAIN image): H_serkdK's
   tactics and H_serkinfB's frame / message lemmas over DPImg, P_seru32's dsl_ser_u32 and P_serraw's S cells; and the inline tag
   byte's post (the plain build folds the tag 'I' / 'D' and the state tag 1 itself: one byte, or the flag at the 4 MiB cap). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP ZtHrepP.   (*                       (   ): the Tr2/Sp twins, not the 11-15 D17b/DP ones *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fold H_serbytes H_serstr H_serkit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres P_zmisc P_serraw P_seru32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_zmsgstr.   (*                       (   ): the        twin, not the 11-15            one *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** from           's r2 D17b/DP/Sp/P_serkinfB.v          (l.39, l.41-44), word for word, kept in the kit so that the K_DEF
    tail need not load the K_INF walk (         's ask): dsl.c's static ser_win, and a munching call as client preservation *)
Definition SERWINP : Z := AddrP.d_ser_win.

Lemma prpres_of_munch_k : forall LB SP (X : Z -> Prop) W m m', munch W m m' -> wmono psegs m m' ->
  (forall a, 0 <= a < 2^64 -> ~ X a -> outside W a) -> rpres LB SP X m m'.
Proof. intros LB SP X W m m' MU WM COV a Ha _ NX. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. apply COV; assumption. Qed.

(** (H_sergz.u64_words', restated,    ) ld then sext.w when zstep knows the value is in range: [bv_swrap 32 (x + 0)] *)
Lemma u64_words'P : forall x, 0 <= x < 2^64 ->
  DslState.ser_u32 (bv_swrap 32 (x + 0)) ++ DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 32) = DslState.ser_u64 x.
Proof. intros x Hx. rewrite Z.add_0_r, H_serstr.ser_u32_swrap, (H_serkit.ld_hi x Hx), H_serkit.ser_u64_split. reflexivity. Qed.

(** (H_serkinfB.ser_i64_long, restated,    ) a long as two words (inflateMark's result) *)
Lemma ser_i64_long : forall v, DslState.ser_i64 v = DslState.ser_u32 v ++ DslState.ser_u32 ((v mod 2^64) / 2^32).
Proof.
  intros v. unfold DslState.ser_i64, m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (le_bytes 8 (v mod 2^64)) with (DslState.ser_u64 (v mod 2^64)). rewrite H_serkit.ser_u64_split. f_equal.
  apply H_serstr.ser_u32_mod. apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

Lemma pro_cells_xport : forall W m m' A cs, ro_cells psegs m A cs -> munch W m m' -> disjoint_from W A (Z.of_nat (cells_size cs)) ->
  ro_cells psegs m' A cs.
Proof.
  intros W m m' A cs [WF BY] MU D. split; [exact WF|]. eapply bytes_at_transport; [exact BY| exact MU|].
  rewrite cells_bytes_length by exact WF. exact D.
Qed.

(** strm->msg's cases (H_serkinfB.zmsgU_cases_k over ZRepP.zmsgP and P_zmisc's string table) *)
Lemma zmsgP_cases_k : forall msg ma, zmsgP msg = Some ma ->
  (msg = MSG_NULL /\ ma = 0)
  \/ (exists e, -6 <= e <= 2 /\ msg = MSG_ERR e /\ ma = zerr_ptr e /\ msg <> MSG_NULL /\ 0 < ma)
  \/ (10 <= msg <= 27 /\ ma = zlit_addrP msg /\ 0 < ma).
Proof.
  intros msg ma H. unfold zmsgP in H.
  destruct (Z.eqb_spec msg MSG_NULL) as [E0|N0]; [injection H as <-; left; split; [exact E0| reflexivity]|]. right.
  Local Ltac zc k E N0 :=
    left; injection E as <-; exists k; split; [unfold Z_NEED_DICT, Z_STREAM_END, Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR; lia|];
    split; [assumption|]; split; [vm_compute; reflexivity|]; split; [exact N0| lia].
  destruct (Z.eqb_spec msg (MSG_ERR Z_NEED_DICT)) as [E|N1]; [zc Z_NEED_DICT H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_STREAM_END)) as [E|N2]; [zc Z_STREAM_END H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_ERRNO)) as [E|N3]; [zc Z_ERRNO H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_STREAM_ERROR)) as [E|N4]; [zc Z_STREAM_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_DATA_ERROR)) as [E|N5]; [zc Z_DATA_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_MEM_ERROR)) as [E|N6]; [zc Z_MEM_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_BUF_ERROR)) as [E|N7]; [zc Z_BUF_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR (-6))) as [E|N8]; [zc (-6) H N0|].
  right.
  destruct ((10 <=? msg) && (msg <=? 27)) eqn:R; [injection H as <-| discriminate H].
  apply andb_prop in R as [R R']. apply Z.leb_le in R. apply Z.leb_le in R'.
  split; [lia|]. split; [reflexivity|].
  assert (C : msg = 10 \/ msg = 11 \/ msg = 12 \/ msg = 13 \/ msg = 14 \/ msg = 15 \/ msg = 16 \/ msg = 17
              \/ msg = 18 \/ msg = 19 \/ msg = 20 \/ msg = 21 \/ msg = 22 \/ msg = 23 \/ msg = 24 \/ msg = 25
              \/ msg = 26 \/ msg = 27) by lia.
  clear R R'. repeat (destruct C as [->|C]); try subst msg; cbv; reflexivity.
Qed.

(** a header's representation depends only on its footprint (H_serkinfB.hrep_frame over ZtHrepP) *)
Lemma phrep_frame : forall m m' HA id g, hrep m HA id g -> (forall a, hfp HA id g a -> m' (wa a) = m (wa a)) -> hrep m' HA id g.
Proof.
  intros m m' HA id g (Hid & (s0 & Hs & GC) & OE & ON & OC) AG.
  assert (AGS : forall a, s0 <= a < s0 + 80 -> m' (wa a) = m (wa a)).
  { intros a Ha. apply AG. exists (s0, Z.of_N SIZEOF_gz_header). split; [unfold head_ranges; rewrite Hs; left; reflexivity| cbn; lia]. }
  assert (AGB : forall k o, (forall r, In r (obuf_range HA (hkey id k) o) -> In r (head_ranges HA (id, g))) ->
            obuf_cells0 m HA (hkey id k) o -> obuf_cells0 m' HA (hkey id k) o).
  { intros k [l|] IN OB; [| exact I]. destruct OB as (p & Hp & RW & R). exists p. split; [exact Hp|]. split; [| exact R].
    eapply DP.Tr2.LibRepP.rw_cells_agree; [exact RW|]. intros x Hx. apply AG. exists (p, Z.of_nat (length l)). split.
    - apply IN. unfold obuf_range. rewrite Hp. left; reflexivity.
    - cbn [fst snd]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.zbytes in Hx. cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r in Hx. lia. }
  split; [exact Hid|]. split.
  - exists s0. split; [exact Hs|]. destruct GC as (G0 & G8 & GB & ex & nm & cm & GR). split; [exact G0|]. split; [exact G8|]. split; [exact GB|].
    exists ex, nm, cm. decompose [and] GR.
    repeat match goal with |- _ /\ _ => split end; try assumption;
      (eapply DP.Tr2.LibRepP.rw_cells_agree; [eassumption| intros x Hx; apply AGS; cbn [cells_size csize Nat.add] in Hx; lia]).
  - split; [| split].
    + apply (AGB 1); [| exact OE]. intros r Hr. unfold head_ranges. rewrite Hs. cbn [app]. right. apply in_or_app. left. exact Hr.
    + apply (AGB 2); [| exact ON]. intros r Hr. unfold head_ranges. rewrite Hs. cbn [app]. right. apply in_or_app. right. apply in_or_app. left. exact Hr.
    + apply (AGB 3); [| exact OC]. intros r Hr. unfold head_ranges. rewrite Hs. cbn [app]. right. apply in_or_app. right. apply in_or_app. right. exact Hr.
Qed.

(** (U_serraw.to_bytes_unsigned_sr, restated) *)
Lemma pto_bytes_unsigned : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.

(** strm->msg's string as dsl_ser_str writes it: the model's ser_msg (H_serkinfB.msg_fold over the plain image) *)
Lemma pmsg_fold : forall m z ma, mem_inv psegs m -> zmsgP (zs_msg z) = Some ma ->
  DslState.ser_str (if ma =? 0 then None else Some (map bv_unsigned (to_bytes (zmsg (zs_msg z))))) = DslZlib.ser_msg z.
Proof.
  intros m z ma MI ZM. unfold DslZlib.ser_msg. destruct (Z.eq_dec ma 0) as [EM|NM].
  - pose proof (proj1 (zmsgPr2_null _ _ ZM) EM) as EN. rewrite EN, EM. reflexivity.
  - replace (ma =? 0) with false by (symmetry; apply Z.eqb_neq; exact NM).
    replace (zs_msg z =? MSG_NULL) with false
      by (symmetry; apply Z.eqb_neq; intros X; exact (NM (proj2 (zmsgPr2_null _ _ ZM) X))).
    pose proof (zmsgPr2_str m _ ma MI ZM NM) as (_ & _ & _ & _ & _ & EFB).
    rewrite (pto_bytes_unsigned _ EFB). reflexivity.
Qed.

(** the post of an inline tag byte: at [pc], S extended by [out], a0 / a1 / a3 anything, the rest kept (a2 = n survives) *)
Definition ptag_post (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (pc A : Z) (s out : list Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x10 x11 x13 : word) (m' : mem),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 pc) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ pscells m' A (s ++ out).

(* ===================================================================== *)
(** ** the walk tactics (H_serkdK's, over the plain image)                *)
(* ===================================================================== *)
(** after a munching call: drop what its post gives again, carry the rest across its footprint *)
Ltac pxkd mo mn MU WM :=
  repeat match goal with
  | H : mem_inv psegs mo |- _ => clear H
  | H : pscells mo _ _ |- _ => clear H
  | H : rw_cells psegs mo _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => clear H
  | H : stk psegs mo ?l ?hh |- _ =>
      first [ let T := fresh "STx" in
              assert (T : stk psegs mn l hh) by (eapply stk_transport_disjoint; [exact H| exact MU| exact WM| cbn; lia]); clear H
            | clear H ]
  | H : rw_cells psegs mo ?X ?cs |- _ =>
      first [ let T := fresh "RC" in
              assert (T : rw_cells psegs mn X cs) by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; lia]); clear H
            | clear H ]
  | H : ro_cells psegs mo ?X ?cs |- _ =>
      first [ let T := fresh "RO" in
              assert (T : ro_cells psegs mn X cs) by (eapply pro_cells_xport; [exact H| exact MU| cbn; lia]); clear H
            | clear H ]
  end.

Ltac psc_exactd := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => exact H end.

(** fold a call's footprint into the walk's (from the segment's entry memory) *)
Ltac pmaccd MU WM :=
  match type of MU with munch _ ?mo ?mn =>
  match goal with
  | MUA : munch [(?a, ?b); (?c, ?d)] ?m0 mo, WMA : wmono psegs ?m0 mo |- _ =>
      let T1 := fresh "MUA" in let T2 := fresh "WMA" in
      assert (T1 : munch [(a, b); (c, d)] m0 mn)
        by (eapply munch_trans; [exact MUA| eapply munch_weaken; [| exact MU]]; unfold sub_fp; cbn [outside];
            intros ? HX; decompose [and] HX; repeat split; try exact I; lia);
      assert (T2 : wmono psegs m0 mn) by (eapply wmono_trans; [exact WMA| exact WM]);
      clear MUA WMA MU WM
  end end.

(** one dsl_ser_u32(S, v) call at sp = SP returning to dsl_serialize + off *)
Ltac pu32d SP off :=
  eapply evt_cut;
  [ eapply (p_dsl_ser_u32_spec SP); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| psc_exactd] |];
  let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
  let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
  intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
  unfold pscells in SCn;
  rewrite (ret_pc_even (addr! (AddrP.f_dsl_serialize + off))) by (cbn; lia);
  match type of MUn with munch _ ?mo _ => pxkd mo mN MUn WMn end;
  pmaccd MUn WMn.

(** a block lemma's post (ptag_post or the gz posts): the same bookkeeping *)
Ltac pblkd :=
  let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
  let MIn := fresh "MI" in let SCn := fresh "SC" in
  intros ms PO;
  first [ destruct PO as (? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & SCn)
        | destruct PO as (? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & SCn)
        | destruct PO as (? & ? & ? & mN & -> & MUn & WMn & MIn & SCn) ];
  unfold pscells in SCn;
  match type of MUn with munch _ ?mo _ => pxkd mo mN MUn WMn end;
  pmaccd MUn WMn.

(** fold the words just written into the model's field (S's cells, unfolded) *)
Ltac pw32d := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
               first [rewrite H_serkit.lw_lo in H| rewrite H_serkit.ld_lo in H| rewrite Z.add_0_r, H_serstr.ser_u32_swrap in H] end.
Ltac pi64fd t := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                  rewrite <- app_assoc in H; rewrite (H_serkit.i64_words t) in H by lia end.
Ltac pu64fd x := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                  rewrite <- app_assoc in H; first [rewrite (H_serkit.u64_words x) in H by lia| rewrite (u64_words'P x) in H by lia] end.
(** the generic word equality: whatever zstep's normal form, [ser_u32 a = ser_u32 b] by arithmetic mod 2^32 *)
Ltac pm32d :=
  apply H_serstr.ser_u32_mod;
  unfold sx32, bv_signed, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus;
  rewrite ?Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
  change (2 ^ Z.of_N 64) with 18446744073709551616; change (2 ^ Z.of_N 32) with 4294967296;
  change (Z.div 18446744073709551616 2) with 9223372036854775808; change (Z.div 4294967296 2) with 2147483648;
  change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2^16) with 65536; change (2^31) with 2147483648; change (2^32) with 4294967296; change (2^64) with 18446744073709551616;
  Z.div_mod_to_equations; lia.
Ltac pschd H := match goal with X : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => let Y := fresh in rename X into H end.
(** an int field written as two words (low word, sign word) *)
Ltac pi64d t := let H := fresh "SCx" in pschd H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 t) in H
      by (rewrite (H_serkit.ser_i64_split t) by lia; destruct (Z.ltb_spec t 0); f_equal; pm32d) end.
(** a u64 field written as two words *)
Ltac pu64d x := let H := fresh "SCx" in pschd H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_u64 x) in H
      by (rewrite H_serkit.ser_u64_split; f_equal; pm32d) end.
(** a long field (ld, then srai 32) written as two words *)
Ltac pi64ld v := let H := fresh "SCx" in pschd H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 v) in H
      by (rewrite ser_i64_long; f_equal; pm32d) end.
(** a non-negative int written as two words (the mode: low word, then 0) *)
Ltac pmoded t := let H := fresh "SCx" in pschd H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 t) in H
      by (rewrite (H_serkit.ser_i64_split t) by lia; replace (t <? 0) with false by (symmetry; apply Z.ltb_ge; lia); f_equal; pm32d) end.
(** a u32 field written as one word *)
Ltac pu32gd x := let H := fresh "SCx" in pschd H;
  match type of H with context [?p ++ DslState.ser_u32 ?a] =>
    replace (DslState.ser_u32 a) with (DslState.ser_u32 x) in H by pm32d end.

(* ===================================================================== *)
(** ** from the w2 D17b/DP/Sp/P_sergz.v          (l.43-66, l.95-104), word for word: the inline byte *)
(* ===================================================================== *)
(** one inline byte: folded (the count below the cap) or the truncation flag raised (the count at the cap) *)
Lemma pcells_byte : forall (m : mem) (A : Z) (s acc : list Z) (b hv : Z),
  acc = firstn (Z.to_nat 4194304) s ->
  ((zlength acc < 4194304 /\ Z_to_bv 64 hv = Z_to_bv 64 (Z.lxor (fnv64 acc) b * 1099511628211)
    /\ rw_cells psegs m A [C8 (Z_to_bv 64 hv); C8 (Z_to_bv 64 (zlength acc + 1));
                           C4 (Z_to_bv 64 (if zlength s <=? 4194304 then 0 else 1))])
   \/ (zlength acc = 4194304
       /\ rw_cells psegs m A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 1)])) ->
  pscells m A (s ++ [b]).
Proof.
  intros m A s acc b hv -> CASES. unfold pscells.
  eapply (p_cells_conv (Z.to_nat 4194304) m A s [b] 1); [rewrite Z2Nat.id by lia; reflexivity| reflexivity| lia|].
  destruct CASES as [(R & HV & C)|(E & C)].
  - left. split; [lia|].
    replace (Z_to_bv 64 (fnv64 (firstn (Z.to_nat 4194304) s ++ [b]))) with (Z_to_bv 64 hv); [exact C|].
    rewrite HV. symmetry. rewrite H_serbytes.fnv64_snoc. unfold fnv_step, m64, ones64, fnv_prime.
    change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia. reflexivity.
  - right. exists 0. split; [lia|]. split; [lia|].
    change (firstn (Z.to_nat 0) [b]) with (@nil Z). rewrite app_nil_r, Z.add_0_r. exact C.
Qed.

(** (the w2 D17b/DP/Sp/P_sergzk.v          l.74-78, word for word: S's count after a list) *)
Lemma zlen_acc_app : forall (s bz : list Z),
  zlength (firstn (Z.to_nat 4194304) (s ++ bz)) = Z.min 4194304 (zlength (firstn (Z.to_nat 4194304) s) + zlength bz).
Proof.
  intros s bz. unfold zlength. rewrite !length_firstn, length_app. lia.
Qed.

(** S's count after one more byte *)
Lemma zlen_acc_byte : forall (s acc : list Z) (b : Z), acc = firstn (Z.to_nat 4194304) s ->
  zlength (firstn (Z.to_nat 4194304) (s ++ [b])) = Z.min 4194304 (zlength acc + 1).
Proof. intros s acc b ->. rewrite zlen_acc_app. reflexivity. Qed.

(** the cap test of an inline byte: [c >> 22] is 0 below the cap, 1 at it *)
Ltac sh22 := change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia;
             rewrite ?Z.shiftr_div_pow2 in * by lia; Z.div_mod_to_equations; lia.

(** an inline byte, below the cap (the hash cell's value checked by [tac]) and at it *)
Ltac pbyte_fold s acc b EACC tac :=
  match goal with H : rw_cells psegs _ ?A [C8 (Z_to_bv 64 ?hv); C8 (Z_to_bv 64 (zlength acc + 1)); C4 _] |- _ =>
    apply (pcells_byte _ A s acc b hv EACC); left; split; [lia| split; [tac| exact H]] end.
Ltac pbyte_cap s acc b EACC :=
  match goal with H : rw_cells psegs _ ?A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 1)] |- _ =>
    apply (pcells_byte _ A s acc b (fnv64 acc) EACC); right; split; [lia| exact H] end.
