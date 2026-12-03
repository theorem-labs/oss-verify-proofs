(* [comment removed for export]








 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate AdlerModel
     DeflInitLib DeflateInv DeflInvInit RefDeflateRel RefDeflatePost DeflInvCore DeflInvBk DeflInvMain.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate AdlerModel DeflInitLib DeflateInv DeflInvInit RefDeflateRel RefDeflatePost DeflInvCore DeflInvBk DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require FunctionalExtensionality.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14 DeflateLz.   (* zlib 1.4 (      ): the Bridge14 block *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation HK := (hooksD req_zc G0).

(* ===================================================================== *)
(** ** The hooks from a ghost state: the i-th call ticks [tk i], is denied iff the schedule bit at that tick is set *)
(* ===================================================================== *)
Section Ghost.
  Variables (t sc : Z) (cf : list Z).
  Definition tk (i : nat) : Z := ticks i t.
  Definition den (i : nat) : bool := aef_bit sc (sched_ext cf) (tk i).
  Definition gr (i : nat) : option (N * (Z -> Z)) := if den i then None else Some (Z.to_N (tk i), G0 (tk i)).
  Definition ev (i : nat) (r : Z) : zev := if den i then ZD (tk i) else ZA (Z.to_N (tk i)) r.
  Definition gh (i : nat) (L : list zev) : zghost := mkG (tk i) sc cf L.

  Lemma zalloc_gh : forall i L items size,
    zalloc HK items size (gh i L) = Prog.MRet (gr i, gh (S i) (ev i (req_zc items size) :: L)).
  Proof.
    intros i L items size. unfold gh. rewrite (zalloc_run req_zc G0). cbn [zg_tick zg_sched32 zg_cfg zg_log]. unfold gr, ev, den, tk. cbn [ticks].
    destruct (aef_bit sc (sched_ext cf) (ticks i t)); reflexivity.
  Qed.

  Lemma deflateEnd_core_gh : forall i L s,
    deflateEnd_core HK s (gh i L) = Prog.MRet ((if ds_status s =? BUSY_STATE then Z_DATA_ERROR else Z_OK), gh i (dend_frees s ++ L)).
  Proof.
    intros i L s. unfold deflateEnd_core, dend_frees, try_free, ofree.
    destruct (ds_pending_buf_blk s) as [bb|]; destruct (ds_head_blk s) as [bh|]; destruct (ds_prev_blk s) as [bp|];
      destruct (ds_window_blk s) as [bw|]; reflexivity.
  Qed.
  Lemma deflateEnd_gh : forall i L s zc,
    deflateEnd_m HK s zc (gh i L)
    = Prog.MRet (if deflateStateCheck s then (zret0 (zc_strm zc) Z_STREAM_ERROR, gh i L)
                 else (zret0 (zc_strm zc) (if ds_status s =? BUSY_STATE then Z_DATA_ERROR else Z_OK), gh i (dend_frees s ++ L))).
  Proof.
    intros i L s zc. unfold deflateEnd_m. destruct (deflateStateCheck s); [reflexivity|].
    rewrite (sbind_run _ _ _ _ _ (deflateEnd_core_gh i L s)). reflexivity.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** deflateInit2_ with compress2's parameters *)
  (* ------------------------------------------------------------------- *)
  Section Init.
    Variables (zc : ZCall) (lvl : Z) (L0 : list zev).
    Hypothesis Hok : di_bad lvl Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY = false.
    Let cs := cs_init zc.
    Definition RS : Z := req_zc 1 SIZEOF_deflate_state.
    Definition RW : Z := req_zc 32768 2.
    Definition RB : Z := req_zc 16384 LIT_BUFS.
    (** the five calls' events, newest first *)
    Definition dinit_evs : list zev := [ev 4 RB; ev 3 RW; ev 2 RW; ev 1 RW; ev 0 RS].
    Definition s1 : deflate_state := s_setup (G0 (tk 0)) (Z.to_N (tk 0)) cs (di_wrap MAX_WBITS) (di_wb9 MAX_WBITS) DEF_MEM_LEVEL.
    Definition s5 : deflate_state := s_pb (s_lbs (s_hd (s_prv (s_win s1 (gr 1)) (gr 2)) (gr 3)) DEF_MEM_LEVEL) (gr 4).
    (** the stream a full grant builds *)
    Definition sOK : deflate_state :=
      sLM (G0 (tk 0)) (G0 (tk 1)) (G0 (tk 2)) (G0 (tk 3)) (G0 (tk 4))
          (Z.to_N (tk 0)) (Z.to_N (tk 1)) (Z.to_N (tk 2)) (Z.to_N (tk 3)) (Z.to_N (tk 4))
          cs (di_wrap MAX_WBITS) (di_wb9 MAX_WBITS) DEF_MEM_LEVEL (di_level lvl) Z_DEFAULT_STRATEGY Z_DEFLATED.

    Lemma init_granted : den 0 = false ->
      deflateInit2_m HK zc lvl Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY (gh 0 L0)
      = dinit_k5 HK cs (di_level lvl) Z_DEFLATED Z_DEFAULT_STRATEGY s5 (gh 5 (dinit_evs ++ L0)).
    Proof.
      intros F0. unfold deflateInit2_m. rewrite Hok. unfold dinit_body.
      rewrite (sbind_run _ _ _ _ _ (zalloc_gh 0 L0 1 SIZEOF_deflate_state)). unfold gr at 1. rewrite F0.
      unfold dinit_k1. rewrite (sbind_run _ _ _ _ _ (zalloc_gh 1 _ _ _)).
      unfold dinit_k2. rewrite (sbind_run _ _ _ _ _ (zalloc_gh 2 _ _ _)).
      unfold dinit_k3. rewrite (sbind_run _ _ _ _ _ (zalloc_gh 3 _ _ _)).
      unfold dinit_k4. rewrite (sbind_run _ _ _ _ _ (zalloc_gh 4 _ _ _)).
      unfold dinit_evs, s5, s1, RS, RW, RB.
      rewrite ?s_lbs_lit_bufsize, ?s_prv_hash_size, ?s_win_hash_size, ?s_win_w_size, ?s_setup_w_size, ?s_setup_hash_size. reflexivity.
    Qed.

    Lemma k5_ok : den 1 = false -> den 2 = false -> den 3 = false -> den 4 = false -> forall L,
      dinit_k5 HK cs (di_level lvl) Z_DEFLATED Z_DEFAULT_STRATEGY s5 (gh 5 L)
      = Prog.MRet ((Some sOK, zret_of_cs (ds_strm sOK) Z_OK), gh 5 L).
    Proof.
      intros F1 F2 F3 F4 L. unfold s5, gr. rewrite F1, F2, F3, F4.
      unfold dinit_k5. rewrite s5_window_blk, s5_prev_blk, s5_head_blk, s5_pending_buf_blk. cbv beta iota delta [option_map fst].
      assert (EQ : sIF (G0 (tk 0)) (G0 (tk 1)) (G0 (tk 2)) (G0 (tk 3)) (G0 (tk 4)) (Z.to_N (tk 0)) (Z.to_N (tk 1)) (Z.to_N (tk 2)) (Z.to_N (tk 3)) (Z.to_N (tk 4))
                       cs (di_wrap MAX_WBITS) (di_wb9 MAX_WBITS) DEF_MEM_LEVEL (di_level lvl) Z_DEFAULT_STRATEGY Z_DEFLATED
                   = s_fin (s_pb (s_lbs (s_hd (s_prv (s_win s1 (Some (Z.to_N (tk 1), G0 (tk 1)))) (Some (Z.to_N (tk 2), G0 (tk 2))))
                       (Some (Z.to_N (tk 3), G0 (tk 3)))) DEF_MEM_LEVEL) (Some (Z.to_N (tk 4), G0 (tk 4)))) (di_level lvl) Z_DEFAULT_STRATEGY Z_DEFLATED)
        by (unfold sIF, sI5, sI1, s1; reflexivity).
      rewrite <- EQ. rewrite deflateReset_sIF by (pose proof (di_wrap_range MAX_WBITS); lia). reflexivity.
    Qed.

    Lemma k5_fail : den 1 || den 2 || den 3 || den 4 = true -> forall L,
      dinit_k5 HK cs (di_level lvl) Z_DEFLATED Z_DEFAULT_STRATEGY s5 (gh 5 L)
      = Prog.MRet ((None, zret_of_cs (cset_msg cs (MSG_ERR Z_MEM_ERROR)) Z_MEM_ERROR), gh 5 (dend_frees (s_fail s5) ++ L)).
    Proof.
      intros F L. unfold dinit_k5. unfold s5 at 1 2 3 4. rewrite s5_window_blk, s5_prev_blk, s5_head_blk, s5_pending_buf_blk.
      assert (E : forall x, ds_strm (s_fail x) = cset_msg (ds_strm x) (MSG_ERR Z_MEM_ERROR)) by (intros x; destruct x; reflexivity).
      assert (E5 : ds_strm s5 = cs) by (unfold s5; rewrite s5_strm; unfold s1; apply s_setup_strm).
      unfold gr in F |- *.
      destruct (den 1), (den 2), (den 3), (den 4); cbn in F; try discriminate F; cbv beta iota delta [option_map fst];
        rewrite (sbind_run _ _ _ _ _ (deflateEnd_core_gh 5 L _)); unfold sret; rewrite E, E5; reflexivity.
    Qed.

    Lemma init_fail0 : den 0 = true ->
      deflateInit2_m HK zc lvl Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY (gh 0 L0)
      = Prog.MRet ((None, zret_of_cs cs Z_MEM_ERROR), gh 1 (ev 0 RS :: L0)).
    Proof.
      intros F0. unfold deflateInit2_m. rewrite Hok. unfold dinit_body.
      rewrite (sbind_run _ _ _ _ _ (zalloc_gh 0 L0 1 SIZEOF_deflate_state)). unfold gr at 1. rewrite F0. reflexivity.
    Qed.
  End Init.
End Ghost.

(* ===================================================================== *)
(** ** A balanced shape: allocations, then their frees in reverse order (LIFO) *)
(* ===================================================================== *)
Fixpoint frees_of (es : list zev) : list zev :=
  match es with [] => [] | ZA b _ :: es' => frees_of es' ++ [ZF b] | _ :: es' => frees_of es' end.
Definition allocs_only (es : list zev) : Prop := Forall (fun e => match e with ZF _ => False | _ => True end) es.

Lemma rapply_lifo : forall es tail ps (bs : list (N * (bptr * Z))), allocs_only es -> (nZA es <= length ps)%nat ->
  rapply (es ++ frees_of es ++ tail) ps bs = rapply tail (skipn (nZA es) ps) bs.
Proof.
  induction es as [|e es IH]; intros tail ps bs HA Hn; cbn in *; [reflexivity|].
  apply Forall_cons_iff in HA as [He HA]. destruct e as [b r| tk'| b]; [| | destruct He].
  - destruct ps as [|p ps]; cbn in Hn; [lia|]. cbn. rewrite <- app_assoc. rewrite (IH ([ZF b] ++ tail) ps) by (auto; lia).
    cbn. rewrite N.eqb_refl. reflexivity.
  - apply IH; [exact HA| exact Hn].
Qed.
Lemma nZA_frees_of es : nZA (frees_of es) = 0%nat.
Proof. induction es as [|[b r| tk'| b] es IH]; cbn; rewrite ?nZA_app, ?IH; cbn; lia. Qed.

Lemma balanced_lifo : forall (l es : list zev), allocs_only es -> rev l = es ++ frees_of es -> balanced l.
Proof.
  intros l es HA E ps bs Hn. rewrite E. rewrite <- nZA_rev, E, nZA_app, nZA_frees_of, Nat.add_0_r in Hn.
  rewrite <- (app_nil_r (frees_of es)), (rapply_lifo es [] ps bs HA Hn). reflexivity.
Qed.

(* ===================================================================== *)
(** ** compress2's deflate loop keeps the deep invariant (DeflInvMain.deflate_DI) *)
(* ===================================================================== *)
Section Loop.
  Variables (source : list Z) (B : list N) (DL : Z).
  Hypothesis Hsrc : bytesZ source.

  Record CI (x : c2st) : Prop := mkCI {
    ci_dwf : dwf (c2_s x);  ci_DI : DI (c2_s x);  ci_lbs : 512 <= ds_lit_bufsize (c2_s x) * 4;
    ci_ad : DADLER2 (ds_wrap (c2_s x)) (zs_adler (c2_z x));
    ci_z : 0 <= zs_total_in (c2_z x) < 2^64 /\ 0 <= zs_total_out (c2_z x) < 2^64 /\ 0 <= zs_adler (c2_z x) < 2^64
           /\ - 2^31 <= zs_data_type (c2_z x) < 2^31;
    ci_left : 0 <= c2_left x;  ci_ao : 0 <= c2_avail_out x < 2^32;  ci_ai : 0 <= c2_avail_in x < 2^32;
    ci_sl : 0 <= c2_sourceLen x;  ci_pos : 0 <= c2_in_pos x;
    ci_out : bytesZ (c2_out_rev x);
    ci_blks : def_blks (c2_s x) = B;
    (*            (pf m0068): the output's LENGTH bookkeeping *)
    ci_len : zlength (c2_out_rev x) + c2_avail_out x + c2_left x = DL;
    ci_tot : DL < 2^63 -> zs_total_out (c2_z x) = zlength (c2_out_rev x);
    ci_rc : - 2^31 <= c2_err x < 2^31 }.

  Lemma zlength_rev_append {A} (l acc : list A) : zlength (List.rev_append l acc) = zlength l + zlength acc.
  Proof. unfold zlength. rewrite rev_append_rev, length_app, length_rev. lia. Qed.
  Lemma zlength_zfirstn_le {A} (n : Z) (l : list A) : 0 <= n -> zlength (zfirstn n l) <= n.
  Proof. intros Hn. unfold zfirstn, zlength. rewrite length_firstn. lia. Qed.
  Lemma bytes_zfirstn_zskipn n k (l : list Z) : bytesZ l -> bytesZ (zfirstn n (zskipn k l)).
  Proof. intros H. unfold zfirstn, zskipn. apply bytes_ok_firstn, bytes_ok_skipn. exact H. Qed.
  Lemma bytes_rev_append (a b : list Z) : bytesZ a -> bytesZ b -> bytesZ (List.rev_append a b).
  Proof. intros Ha Hb. rewrite rev_append_rev. apply Forall_app. split; [apply Forall_rev; exact Ha| exact Hb]. Qed.

  Theorem c2_body_CI : forall x, CI x -> CI (compress2_body source x).
  Proof.
    intros x C. destruct C as [Hdwf HDI Hlbs Had Hz Hleft Hao Hai Hsl Hpos Hout Hblks Hlen0 Htot Hrc0].
    unfold compress2_body.
    set (ao := if c2_avail_out x =? 0 then (if C2_MAX <? c2_left x then C2_MAX else c2_left x) else c2_avail_out x).
    set (left' := if c2_avail_out x =? 0 then c2_left x - (if C2_MAX <? c2_left x then C2_MAX else c2_left x) else c2_left x).
    set (ai := if c2_avail_in x =? 0 then (if C2_MAX <? c2_sourceLen x then C2_MAX else c2_sourceLen x) else c2_avail_in x).
    set (sl' := if c2_avail_in x =? 0 then c2_sourceLen x - (if C2_MAX <? c2_sourceLen x then C2_MAX else c2_sourceLen x) else c2_sourceLen x).
    replace (if c2_avail_out x =? 0 then _ else _) with (ao, left') by (subst ao left'; destruct (c2_avail_out x =? 0); reflexivity).
    replace (if c2_avail_in x =? 0 then _ else _) with (ai, sl') by (subst ai sl'; destruct (c2_avail_in x =? 0); reflexivity).
    assert (Hao' : 0 <= ao < 2^32) by (subst ao; unfold C2_MAX; destruct (c2_avail_out x =? 0); [destruct (Z.ltb_spec 4294967295 (c2_left x))|]; lia).
    assert (Hai' : 0 <= ai < 2^32) by (subst ai; unfold C2_MAX; destruct (c2_avail_in x =? 0); [destruct (Z.ltb_spec 4294967295 (c2_sourceLen x))|]; lia).
    assert (Hleft' : 0 <= left') by (subst left'; unfold C2_MAX; destruct (c2_avail_out x =? 0); [destruct (Z.ltb_spec 4294967295 (c2_left x))|]; lia).
    assert (Hsl' : 0 <= sl') by (subst sl'; unfold C2_MAX; destruct (c2_avail_in x =? 0); [destruct (Z.ltb_spec 4294967295 (c2_sourceLen x))|]; lia).
    assert (Hsum : ao + left' = c2_avail_out x + c2_left x) by (subst ao left'; destruct (Z.eqb_spec (c2_avail_out x) 0) as [E|NE]; [rewrite E|]; lia).
    clearbody ao left' ai sl'.
    set (zc := mkZCall (zfirstn ai (zskipn (c2_in_pos x) source)) ao (c2_z x)).
    set (flush := if negb (sl' =? 0) then Z_NO_FLUSH else Z_FINISH).
    assert (Hzc : zcall_ok zc).
    { subst zc. unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [exact Hz|]. split; [exact Hao'|].
      split; [pose proof (zlength_zfirstn_le ai (zskipn (c2_in_pos x) source) ltac:(lia)); lia| apply bytes_zfirstn_zskipn; exact Hsrc]. }
    assert (Hfl : 0 <= flush < 16) by (subst flush; unfold Z_NO_FLUSH, Z_FINISH; destruct (negb (sl' =? 0)); lia).
    pose proof (deflate_DI (c2_s x) zc flush Hlbs Hdwf HDI Hzc Hfl Had) as [OK _].
    unfold deflate_m. unfold deflate_okG in OK. cbv zeta in OK.
    destruct (deflate_core (set_strm (c2_s x) (cstrm_of_call zc)) flush) as [s1 rc] eqn:Ecore. cbn [fst snd] in OK.
    destruct OK as (_ & Hdwf1 & [Had1 HDI1] & HK & HP).
    destruct HP as ((P1 & P2 & P3) & (P4 & P5) & P6 & P7 & P8 & P9).
    destruct HK as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
    subst zc. cbn [zc_input zc_avail_out zc_strm] in *.
    pose proof (zlength_zfirstn_le ai (zskipn (c2_in_pos x) source) ltac:(lia)) as Hlen.
    pose proof (zlength_nonneg (cs_out_rev (ds_strm s1))) as Hol.
    constructor; cbn [c2_s c2_z c2_left c2_avail_out c2_avail_in c2_sourceLen c2_in_pos c2_out_rev zr_strm zr_consumed zr_output zr_rc zret_of_cs zstrm_of_cs
                      zs_total_in zs_total_out zs_adler zs_data_type].
    - exact Hdwf1.
    - exact HDI1.
    - rewrite K8. exact Hlbs.
    - exact Had1.
    - exact P7.
    - exact Hleft'.
    - unfold cs_output. rewrite zlength_rev_append. cbn [zlength length Z.of_nat]. rewrite zlength_nil. lia.
    - lia.
    - exact Hsl'.
    - lia.
    - unfold cs_output. apply bytes_rev_append; [| exact Hout]. apply bytes_rev_append; [exact P8| constructor].
    - rewrite <- Hblks. unfold def_blks. rewrite K1, K2, K3, K4, K5. reflexivity.
    - rewrite zlength_rev_append. unfold cs_output. rewrite zlength_rev_append, zlength_nil. lia.
    - intros HDL. rewrite zlength_rev_append. unfold cs_output. rewrite zlength_rev_append, zlength_nil, P6, (Htot HDL).
      pose proof (zlength_nonneg (c2_out_rev x)). pose proof (zlength_nonneg (cs_out_rev (ds_strm s1))). rewrite wrap64_id; lia.
    - cbn [c2_err]. exact P9.
  Qed.

  Theorem c2_loop_CI : forall fuel x, CI x -> CI (compress2_loop fuel source x).
  Proof.
    induction fuel as [|f IH]; intros x C; cbn [compress2_loop]; [exact C|].
    pose proof (c2_body_CI x C) as C'. destruct (c2_err (compress2_body source x) =? Z_OK); [apply IH; exact C'| exact C'].
  Qed.
End Loop.

(* ===================================================================== *)
(** ** compress2 from a ghost state: the whole run *)
(* ===================================================================== *)
Lemma di_level_range lvl : di_bad lvl Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY = false -> 0 <= di_level lvl <= 9.
Proof.
  unfold di_bad, di_chk. intros H.
  destruct (Z.ltb_spec (di_level lvl) 0); [exfalso| destruct (Z.ltb_spec 9 (di_level lvl)); [exfalso| lia]];
    revert H; vm_compute; discriminate.
Qed.
Lemma di_wrap_15 : di_wrap MAX_WBITS = 1.  Proof. reflexivity. Qed.
Lemma di_wb9_15 : di_wb9 MAX_WBITS = 15.   Proof. reflexivity. Qed.

Lemma def_blks_eq5 : forall s s' b1 b2 b3 b4, def_blks s = def_blks s' ->
  ds_window_blk s' = Some b1 -> ds_prev_blk s' = Some b2 -> ds_head_blk s' = Some b3 -> ds_pending_buf_blk s' = Some b4 ->
  ds_self_blk s = ds_self_blk s' /\ ds_window_blk s = Some b1 /\ ds_prev_blk s = Some b2 /\ ds_head_blk s = Some b3 /\ ds_pending_buf_blk s = Some b4.
Proof.
  intros s s' b1 b2 b3 b4 E E1 E2 E3 E4. unfold def_blks in E. rewrite E1, E2, E3, E4 in E. revert E.
  destruct (ds_window_blk s), (ds_prev_blk s), (ds_head_blk s), (ds_pending_buf_blk s); cbn [oblk app]; intros E; try discriminate E;
    injection E; intros; subst; repeat split; try assumption; reflexivity.
Qed.

(** the output's length bookkeeping (pf m0085: the arm copies min(dlen', cap) bytes of sc_out): never more than destLen
    bytes, and *destLen = their number *)
Definition compress_shape (dl : Z) (a : Z * list Z * Z) : Prop :=
  let '(rc, out, dl') := a in zlength out <= dl /\ dl' = zlength out /\ - 2^31 <= rc < 2^31.

Section Run.
  Variables (t sc : Z) (cf : list Z) (dl : Z) (inb : list Z) (lvl : Z).
  #[local] Abbreviation GH := (gh t sc cf).
  #[local] Abbreviation DEN := (den t sc cf).
  #[local] Abbreviation GR := (gr t sc cf).
  #[local] Abbreviation EV := (ev t sc cf).
  #[local] Abbreviation TK := (tk t).
  Let zc0 := mkZCall [] 0 zstrm0.
  #[local] Abbreviation EVS := (dinit_evs t sc cf).
  #[local] Abbreviation S5 := (s5 t sc cf zc0).
  #[local] Abbreviation SOK := (sOK t zc0 lvl).
  (** the five events, oldest first *)
  Definition dinit_issue : list zev := [EV 0 RS; EV 1 RW; EV 2 RW; EV 3 RW; EV 4 RB].

  Lemma rev_dinit_evs : rev EVS = dinit_issue.  Proof. reflexivity. Qed.
  Lemma req_RS : 1 <= RS <= LIBREQ_MAX.  Proof. vm_compute. split; discriminate. Qed.
  Lemma req_RW : 1 <= RW <= LIBREQ_MAX.  Proof. vm_compute. split; discriminate. Qed.
  Lemma req_RB : 1 <= RB <= LIBREQ_MAX.  Proof. vm_compute. split; discriminate. Qed.
  Lemma ev_reqT i r : 1 <= r <= LIBREQ_MAX -> req_okT (EV i r).
  Proof. intros Hr. unfold ev. destruct (DEN i); cbn; [exact I| exact Hr]. Qed.
  Lemma ev_alloc i r : match EV i r with ZF _ => False | _ => True end.
  Proof. unfold ev. destruct (DEN i); exact I. Qed.
  Lemma dinit_issue_reqT : Forall req_okT dinit_issue.
  Proof. unfold dinit_issue. repeat constructor; apply ev_reqT; first [apply req_RS| apply req_RW| apply req_RB]. Qed.
  Lemma dinit_issue_allocs : allocs_only dinit_issue.
  Proof. unfold allocs_only, dinit_issue. repeat constructor; apply ev_alloc. Qed.
  Lemma nZA_ev i r l : (nZA (EV i r :: l) <= S (nZA l))%nat.
  Proof. unfold ev. destruct (DEN i); cbn; lia. Qed.
  Lemma dinit_issue_nZA : (nZA dinit_issue <= 5)%nat.
  Proof.
    unfold dinit_issue. pose proof (nZA_ev 0 RS [EV 1 RW; EV 2 RW; EV 3 RW; EV 4 RB]). pose proof (nZA_ev 1 RW [EV 2 RW; EV 3 RW; EV 4 RB]).
    pose proof (nZA_ev 2 RW [EV 3 RW; EV 4 RB]). pose proof (nZA_ev 3 RW [EV 4 RB]). pose proof (nZA_ev 4 RB []). cbn [nZA] in *. lia.
  Qed.

  (** the frees of a state whose block fields are the grants, oldest state first *)
  Lemma frees_of_evs : forall S, DEN 0 = false ->
    ds_self_blk S = Z.to_N (TK 0) -> ds_window_blk S = option_map fst (GR 1) -> ds_prev_blk S = option_map fst (GR 2) ->
    ds_head_blk S = option_map fst (GR 3) -> ds_pending_buf_blk S = option_map fst (GR 4) ->
    rev (dend_frees S) = frees_of dinit_issue.
  Proof.
    intros S F0 E0 E1 E2 E3 E4. unfold dend_frees, dinit_issue, ev, gr, ofree in *. rewrite E0, E1, E2, E3, E4, F0.
    destruct (DEN 1), (DEN 2), (DEN 3), (DEN 4); reflexivity.
  Qed.

  Lemma s5_is_sG5 : S5 = sG5 (G0 (TK 0)) (Z.to_N (TK 0)) (cs_init zc0) (di_wrap MAX_WBITS) (di_wb9 MAX_WBITS) DEF_MEM_LEVEL (GR 1) (GR 2) (GR 3) (GR 4).
  Proof. reflexivity. Qed.

  (** the fresh stream satisfies the loop invariant (mz's DeflInitLib / DeflInvInit facts about [sLM]) *)
  Lemma CI_init : di_bad lvl Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY = false -> 0 <= dl ->
    CI (def_blks SOK) dl (mkC2 SOK (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) dl (zlength inb) 0 0 0 [] Z_OK).
  Proof.
    intros Hbad Hdl. pose proof (di_level_range lvl Hbad) as Hlv.
    unfold sOK. cbv zeta.   (* expose [sLM ..]: never let unification unfold mz's staged state against the folded name (hangs) *)
    assert (A1 : 9 <= di_wb9 MAX_WBITS <= 15) by (rewrite di_wb9_15; lia).
    assert (A2 : 1 <= DEF_MEM_LEVEL <= 9) by (unfold DEF_MEM_LEVEL; lia).
    assert (A4 : 0 <= Z_DEFAULT_STRATEGY <= 4) by (unfold Z_DEFAULT_STRATEGY; lia).
    assert (A5 : Z_DEFLATED = 8) by reflexivity.
    assert (A6 : 0 <= di_wrap MAX_WBITS <= 2) by (rewrite di_wrap_15; lia).
    pose proof (sizes_LM (G0 (TK 0)) (G0 (TK 1)) (G0 (TK 2)) (G0 (TK 3)) (G0 (TK 4)) (Z.to_N (TK 0)) (Z.to_N (TK 1)) (Z.to_N (TK 2)) (Z.to_N (TK 3)) (Z.to_N (TK 4))
                  (cs_init zc0) (di_wrap MAX_WBITS) (di_wb9 MAX_WBITS) DEF_MEM_LEVEL (di_level lvl) Z_DEFAULT_STRATEGY Z_DEFLATED)
      as (_ & _ & SZ3 & _ & _ & _ & _ & _ & SZ9 & _).
    pose proof (zret_LM (G0 (TK 0)) (G0 (TK 1)) (G0 (TK 2)) (G0 (TK 3)) (G0 (TK 4)) (Z.to_N (TK 0)) (Z.to_N (TK 1)) (Z.to_N (TK 2)) (Z.to_N (TK 3)) (Z.to_N (TK 4))
                  (cs_init zc0) (di_wrap MAX_WBITS) (di_wb9 MAX_WBITS) DEF_MEM_LEVEL (di_level lvl) Z_DEFAULT_STRATEGY Z_DEFLATED Z_OK eq_refl eq_refl)
      as (_ & _ & _ & ZR4 & ZR5 & ZR6 & ZR7).
    unfold rk_adler' in ZR6. rewrite di_wrap_15 in ZR6, SZ9. cbn [Z.eqb Pos.eqb] in ZR6.
    constructor; cbn [c2_s c2_z c2_left c2_avail_out c2_avail_in c2_sourceLen c2_in_pos c2_out_rev c2_err].
    - apply dwf_LM; assumption.
    - apply DI_LM; assumption.
    - rewrite SZ3. unfold DEF_MEM_LEVEL. rewrite Z.shiftl_1_l. change (2 ^ (8 + 6)) with 16384. lia.
    - rewrite SZ9, ZR6. split; [lia| intros _; apply adler_canon_1].
    - rewrite ZR4, ZR5, ZR6, ZR7. unfold Z_UNKNOWN. lia.
    - exact Hdl.
    - lia.
    - lia.
    - apply zlength_nonneg.
    - lia.
    - constructor.
    - reflexivity.
    - rewrite zlength_nil. lia.
    - intros _. rewrite zlength_nil. exact ZR5.
    - unfold Z_OK. lia.
  Qed.

  (** THE RUN: sched/cfg untouched, <= 5 ticks, allocations with library-sized requests then frees only; for well-formed arguments
      the frees undo exactly the allocations and the output is a byte list *)
  Theorem compress2_run :
    exists a g', compress2_m HK dl inb lvl (GH 0 []) = Prog.MRet (a, g')
      /\ zg_sched32 g' = sc /\ zg_cfg g' = cf
      /\ (exists k, zg_tick g' = ticks k t /\ (k <= 5)%nat)
      /\ (exists es fr, allocs_only es /\ Forall req_okT es /\ (nZA es <= 5)%nat /\ frees_onlyZ fr /\ rev (zg_log g') = es ++ fr
           /\ (0 <= dl -> bytesZ inb -> fr = frees_of es /\ compress_res a /\ (dl < 2^63 -> compress_shape dl a))).
  Proof.
    unfold compress2_m.
    destruct (di_bad lvl Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY) eqn:Hbad.
    { (* bad parameters: no call at all *)
      unfold deflateInit2_m. rewrite Hbad. cbn [sbind sret].
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log gh]. split; [reflexivity|]. split; [reflexivity|].
      split; [exists 0%nat; split; [reflexivity| lia]|].
      exists [], []. repeat split; try constructor; try (cbn; lia). all: rewrite ?zlength_nil in *; unfold ZIface.zlength, Z_STREAM_ERROR, Z_MEM_ERROR, Z_OK in *; cbn in *; lia. }
    destruct (DEN 0) eqn:F0.
    { (* the state block denied *)
      rewrite (sbind_run _ _ _ _ _ (init_fail0 t sc cf zc0 lvl [] Hbad F0)). cbn [sret].
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log gh]. split; [reflexivity|]. split; [reflexivity|].
      split; [exists 1%nat; split; [reflexivity| lia]|].
      exists [EV 0 RS], []. unfold ev. rewrite F0. repeat split; try (repeat constructor); try (cbn; lia). all: rewrite ?zlength_nil in *; unfold ZIface.zlength, Z_STREAM_ERROR, Z_MEM_ERROR, Z_OK in *; cbn in *; lia. }
    (* the state block granted: the four array calls are made *)
    pose proof (init_granted t sc cf zc0 lvl [] Hbad F0) as HI. rewrite app_nil_r in HI.
    destruct (DEN 1 || DEN 2 || DEN 3 || DEN 4) eqn:F.
    { (* some array block denied: cleanup, Z_MEM_ERROR *)
      rewrite (k5_fail t sc cf zc0 lvl F EVS) in HI. rewrite (sbind_run _ _ _ _ _ HI). cbn [sret].
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log gh]. split; [reflexivity|]. split; [reflexivity|].
      split; [exists 5%nat; split; [reflexivity| lia]|].
      exists dinit_issue, (rev (dend_frees (s_fail S5))). split; [apply dinit_issue_allocs|]. split; [apply dinit_issue_reqT|]. split; [apply dinit_issue_nZA|].
      split; [apply frees_onlyZ_rev, frees_only_Z, dend_frees_only|].
      split; [rewrite rev_app_distr, rev_dinit_evs; reflexivity|].
      intros Hdl _. split; [| split; [constructor| intros _; cbn; rewrite ?zlength_nil; unfold Z_MEM_ERROR; cbn; lia]].
      pose proof (s_fail_facts (G0 (TK 0)) (Z.to_N (TK 0)) (cs_init zc0) (di_wrap MAX_WBITS) (di_wb9 MAX_WBITS) DEF_MEM_LEVEL (GR 1) (GR 2) (GR 3) (GR 4))
        as (_ & W1 & W2 & W3 & W4 & W0 & _).
      rewrite s5_is_sG5. apply frees_of_evs; assumption. }
    (* all five granted: the stream, the pure loop, deflateEnd *)
    apply Bool.orb_false_elim in F as [F F4]. apply Bool.orb_false_elim in F as [F F3]. apply Bool.orb_false_elim in F as [F1 F2].
    rewrite (k5_ok t sc cf zc0 lvl F1 F2 F3 F4 EVS) in HI. rewrite (sbind_run _ _ _ _ _ HI). cbv beta iota.
    set (x := compress2_loop _ inb _).
    unfold sbind. rewrite (deflateEnd_gh t sc cf 5 EVS (c2_s x) (mkZCall [] 0 (c2_z x))).
    pose proof (di_level_range lvl Hbad) as Hlv.
    pose proof (blks_LM (G0 (TK 0)) (G0 (TK 1)) (G0 (TK 2)) (G0 (TK 3)) (G0 (TK 4)) (Z.to_N (TK 0)) (Z.to_N (TK 1)) (Z.to_N (TK 2)) (Z.to_N (TK 3)) (Z.to_N (TK 4))
                  (cs_init zc0) (di_wrap MAX_WBITS) (di_wb9 MAX_WBITS) DEF_MEM_LEVEL (di_level lvl) Z_DEFAULT_STRATEGY Z_DEFLATED) as (B0 & B1 & B2 & B3 & B4).
    destruct (deflateStateCheck (c2_s x)) eqn:Hchk.
    - (* (never for well-formed arguments) End refuses: no frees *)
      cbn [sret]. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log gh]. split; [reflexivity|]. split; [reflexivity|].
      split; [exists 5%nat; split; [reflexivity| lia]|].
      exists dinit_issue, []. split; [apply dinit_issue_allocs|]. split; [apply dinit_issue_reqT|]. split; [apply dinit_issue_nZA|].
      split; [constructor|]. split; [rewrite rev_dinit_evs, app_nil_r; reflexivity|].
      intros Hdl Hinb. exfalso.
      (* the deep invariant says the state check passes *)
      pose proof (CI_init Hbad Hdl) as C0.
      assert (CX : CI (def_blks SOK) dl x) by (apply c2_loop_CI; [exact Hinb| exact C0]).
      pose proof (cf_check _ (proj1 (ci_DI _ _ _ CX))) as CHK. rewrite CHK in Hchk. discriminate Hchk.
    - cbn [sret]. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log gh]. split; [reflexivity|]. split; [reflexivity|].
      split; [exists 5%nat; split; [reflexivity| lia]|].
      exists dinit_issue, (rev (dend_frees (c2_s x))). split; [apply dinit_issue_allocs|]. split; [apply dinit_issue_reqT|]. split; [apply dinit_issue_nZA|].
      split; [apply frees_onlyZ_rev, frees_only_Z, dend_frees_only|].
      split; [rewrite rev_app_distr, rev_dinit_evs; reflexivity|].
      intros Hdl Hinb.
      pose proof (CI_init Hbad Hdl) as C0.
      assert (CX : CI (def_blks SOK) dl x) by (apply c2_loop_CI; [exact Hinb| exact C0]).
      split; [| split].
      + destruct (def_blks_eq5 _ _ _ _ _ _ (ci_blks _ _ _ CX) B1 B2 B3 B4) as (E0 & E1 & E2 & E3 & E4). rewrite B0 in E0.
        apply frees_of_evs; [exact F0| exact E0| | | |]; unfold gr; rewrite ?F1, ?F2, ?F3, ?F4; cbn [option_map fst]; assumption.
      + unfold compress_res. apply bytes_rev_append; [exact (ci_out _ _ _ CX)| constructor].
      + intros HDL. unfold compress_shape. rewrite zlength_rev_append, zlength_nil, (ci_tot _ _ _ CX HDL).
        pose proof (ci_len _ _ _ CX). pose proof (ci_left _ _ _ CX). pose proof (ci_ao _ _ _ CX). pose proof (ci_rc _ _ _ CX).
        split; [lia|]. split; [lia|]. unfold Z_OK, Z_STREAM_END in *. destruct (c2_err x =? 1); lia.
  Qed.
End Run.

(* ===================================================================== *)
(** ** zlib 1.4 (      ,           ): the Api14 rows of deflateInit2_ / compress2 / compress under the driver's hooks

    At zlib 1.4 deflateInit2_ / compress2 / compress are the rows Api14.deflateInit2_14_m / compress2_14_m /
    compress14_m. The driver's zalloc hands out ZERO-FILLED blocks ([G0 = fun _ _ => 0]), so 1.4's state built from
    zeros is 1.3.1's state built from the block's bytes, and on that fresh state (gzhead 0, matches 0) 1.4's
    deflateReset gives 1.3.1's state: its extra stores (gzhead := 0, matches := 0, block_start, lookahead, the match
    fields) rewrite values lm_init sets anyway.  So under [hooksD req G0] the 1.4 rows ARE the 1.3.1 rows
    ([deflateInit2_14_G0], [compress2_14_G0], [compress14_G0], and as zliftD terms the [zliftD_*14] equations).
    THIS BLOCK IS THE RECORD of that: the arms (DslSpec/ZArmsGen, ZArmsD) and every layer's statement for these
    three calls name deflateInit2_m / compress2_m / compress_m, and by this block that is the 1.4 behaviour.
    (                  -        the arms named the Api14 rows and the facts texts rewrote with this block; undone,
    because every layer text would have had to cite it, and it needs spec/zmodel/DeflInitLib, whose line 10
    redefines Zify's euclidean-division flag for every text that loads it: the P / U / A arm texts do not.)

    WHY HERE and not in ZLogFacts (where this block was for one hour,           ): ZLogFacts is under texts that
    never loaded DeflInitLib (DU/Sp/H_sergz, A_sites: their `lia` on `x mod 2 = 0` then failed). This text imported
    DeflInitLib before, at the same place in its Require order. *)
(* ===================================================================== *)
Section Bridge14.
Local Opaque arr_fill arr_set.

Lemma lm_init14_eq : forall s, Api14.lm_init14 s = DeflateLz.lm_init (set_matches s 0).
Proof.
  intros s. unfold Api14.lm_init14, Api14.lm_init14_c, DeflateLz.lm_init. cbv zeta.
  assert (E : forall x, ds_level (DeflateLz.clear_hash (set_window_size x (2 * ds_w_size x))) = ds_level x)
    by (intros x; destruct x; reflexivity).
  rewrite E. change (ds_level (set_matches s 0)) with (ds_level s).
  destruct (DeflateLz.configuration_table (ds_level s)) as [[[g l] n] c].
  destruct s. reflexivity.
Qed.

(** on a state that passes deflateStateCheck with wrap >= 0, no gzip header and matches = 0, 1.4's reset is 1.3.1's *)
Lemma deflateReset14_fresh : forall s, deflateStateCheck s = false -> 0 <= ds_wrap s -> ds_gzhead s = 0 -> ds_matches s = 0 ->
  Api14.deflateReset14 s = deflateReset s.
Proof.
  intros s CK W G M.
  unfold Api14.deflateReset14, Api14.deflateResetKeep14, deflateReset, deflateResetKeep, Api14.rk_prefix. rewrite CK.
  cbv zeta. cbv beta iota.
  change (Z.eqb Z_OK Z_OK) with true. cbv beta iota.
  rewrite lm_init14_eq, !DeflInitLib.lm_init_LM.
  repeat lazymatch goal with |- context [Z.ltb (ds_wrap ?x) 0] =>
    replace (Z.ltb (ds_wrap x) 0) with false by (symmetry; apply Z.ltb_ge; change (ds_wrap x) with (ds_wrap s); exact W) end.
  cbv beta iota.
  (* both sides to their normal form first (DeflInitLib.vals_nf): the unifier, left to compare the two setter chains,
     backtracks at every level *)
  destruct s. simpl in G, M. subst. DeflInitLib.vals_nf. reflexivity.
Qed.

(** what the driver's zalloc returns: a refusal, or a zero-filled block *)
Lemma zalloc_G0_cases : forall req items size g, exists r g1,
  zalloc (hooksD req G0) items size g = Prog.MRet (r, g1) /\ (r = None \/ exists b, r = Some (b, fun _ : Z => 0)).
Proof.
  intros req items size g. rewrite (zalloc_run req G0). cbv zeta.
  destruct (aef_bit _ _ _); eexists; eexists; (split; [reflexivity|]); [left; reflexivity| right; eexists; reflexivity].
Qed.

Lemma dinit14_k5_eq : forall req cs lvl method st s5 g,
  (forall bw bp bh bb, ds_window_blk s5 = Some bw -> ds_prev_blk s5 = Some bp -> ds_head_blk s5 = Some bh ->
     ds_pending_buf_blk s5 = Some bb -> Api14.deflateReset14 (s_fin s5 lvl st method) = deflateReset (s_fin s5 lvl st method)) ->
  Api14.dinit14_k5 (hooksD req G0) cs lvl method st s5 g = dinit_k5 (hooksD req G0) cs lvl method st s5 g.
Proof.
  intros req cs lvl method st s5 g H. unfold Api14.dinit14_k5, dinit_k5.
  destruct (ds_window_blk s5) eqn:E1; destruct (ds_prev_blk s5) eqn:E2; destruct (ds_head_blk s5) eqn:E3;
    destruct (ds_pending_buf_blk s5) eqn:E4.
  (*                        (               , P2 base speed;          's lead; proof-only): the all-Some case (the first
     goal) by the hypothesis first; a reflexivity tried there failed slowly (deflateReset14 against deflateReset, unfolded:
     34.7 s) *)
  1: rewrite (H _ _ _ _ eq_refl eq_refl eq_refl eq_refl); reflexivity.
  all: reflexivity.
Qed.

Lemma dinit14_body_G0 : forall req cs lvl method wrp wb9 ml st g, 0 <= wrp <= 2 ->
  Api14.dinit14_body (hooksD req G0) cs lvl method wrp wb9 ml st g = dinit_body (hooksD req G0) cs lvl method wrp wb9 ml st g.
Proof.
  intros req cs lvl method wrp wb9 ml st g Hw.
  unfold Api14.dinit14_body, dinit_body.
  destruct (zalloc_G0_cases req 1 SIZEOF_deflate_state g) as (r0 & g1 & E0 & C0).
  rewrite (sbind_run _ _ _ _ _ E0), (sbind_run _ _ _ _ _ E0).
  destruct C0 as [->|(b0 & ->)]; [reflexivity|]. cbv beta iota.
  set (S1 := s_setup (fun _ : Z => 0) b0 cs wrp wb9 ml).
  unfold Api14.dinit14_k1, dinit_k1.
  destruct (zalloc_G0_cases req (ds_w_size S1) 2 g1) as (rw & g2 & E1 & C1).
  rewrite (sbind_run _ _ _ _ _ E1), (sbind_run _ _ _ _ _ E1).
  unfold Api14.dinit14_k2, dinit_k2.
  destruct (zalloc_G0_cases req (ds_w_size (s_win S1 rw)) 2 g2) as (rp & g3 & E2 & C2).
  rewrite (sbind_run _ _ _ _ _ E2), (sbind_run _ _ _ _ _ E2).
  unfold Api14.dinit14_k3, dinit_k3.
  destruct (zalloc_G0_cases req (ds_hash_size (s_prv (s_win S1 rw) rp)) 2 g3) as (rh & g4 & E3 & C3).
  rewrite (sbind_run _ _ _ _ _ E3), (sbind_run _ _ _ _ _ E3).
  unfold Api14.dinit14_k4, dinit_k4.
  destruct (zalloc_G0_cases req (ds_lit_bufsize (s_lbs (s_hd (s_prv (s_win S1 rw) rp) rh) ml)) LIT_BUFS g4) as (rb & g5 & E4 & C4).
  rewrite (sbind_run _ _ _ _ _ E4), (sbind_run _ _ _ _ _ E4).
  apply dinit14_k5_eq. intros bw bp bh bb Ew Ep Eh Eb.
  rewrite DeflInitLib.s5_window_blk in Ew. rewrite DeflInitLib.s5_prev_blk in Ep.
  rewrite DeflInitLib.s5_head_blk in Eh. rewrite DeflInitLib.s5_pending_buf_blk in Eb.
  destruct C1 as [->|(xw & ->)]; [discriminate Ew|]. destruct C2 as [->|(xp & ->)]; [discriminate Ep|].
  destruct C3 as [->|(xh & ->)]; [discriminate Eh|]. destruct C4 as [->|(xb & ->)]; [discriminate Eb|].
  unfold S1.
  apply deflateReset14_fresh.
  - unfold deflateStateCheck.
    lazymatch goal with |- context [ds_status ?x] => replace (ds_status x) with INIT_STATE by reflexivity end. reflexivity.
  - lazymatch goal with |- 0 <= ds_wrap ?x => replace (ds_wrap x) with wrp by reflexivity end. lia.
  - reflexivity.
  - reflexivity.
Qed.

Lemma deflateInit2_14_G0 : forall req zc level method wb ml st g,
  Api14.deflateInit2_14_m (hooksD req G0) zc level method wb ml st g = deflateInit2_m (hooksD req G0) zc level method wb ml st g.
Proof.
  intros req zc level method wb ml st g. unfold Api14.deflateInit2_14_m, deflateInit2_m.
  destruct (di_bad level method wb ml st); [reflexivity|].
  apply dinit14_body_G0. apply DeflInitLib.di_wrap_range.
Qed.

Lemma compress2_14_G0 : forall req dl inb lvl g,
  Api14.compress2_14_m (hooksD req G0) dl inb lvl g = compress2_m (hooksD req G0) dl inb lvl g.
Proof.
  intros req dl inb lvl g. unfold Api14.compress2_14_m, compress2_m. cbv zeta. unfold sbind.
  rewrite deflateInit2_14_G0. reflexivity.
Qed.

Lemma compress14_G0 : forall req dl inb g,
  Api14.compress14_m (hooksD req G0) dl inb g = compress_m (hooksD req G0) dl inb g.
Proof. intros req dl inb g. unfold Api14.compress14_m, compress_m. apply compress2_14_G0. Qed.

(** [zliftD] reads its entry point only at the logging hooks *)
Lemma zliftD_ext : forall {St ptr T H : Type} (dmalloc : Z -> Monad.M St (option ptr)) (dfree : ptr -> Monad.M St unit)
    {A} (req garb : Z -> Z -> Z) (m m' : zhooks zghost -> SM zghost A),
  (forall g, m (hooksD req garb) g = m' (hooksD req garb) g) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req garb m = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req garb m'.
Proof.
  intros St ptr T H dmalloc dfree A req garb m m' E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD. f_equal.
  apply FunctionalExtensionality.functional_extensionality. intros d. rewrite E. reflexivity.
Qed.

Lemma zliftD_dinit14 : forall {St ptr T H : Type} (dmalloc : Z -> Monad.M St (option ptr)) (dfree : ptr -> Monad.M St unit)
    req zc level method wb ml st,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req G0 (fun hk => Api14.deflateInit2_14_m hk zc level method wb ml st)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req G0 (fun hk => deflateInit2_m hk zc level method wb ml st).
Proof. intros. apply zliftD_ext. intros g. apply deflateInit2_14_G0. Qed.

(** the def_new arm's own form (the flag picks the plain parameters or the chosen ones) *)
Lemma zliftD_dinit14_if : forall {St ptr T H : Type} (dmalloc : Z -> Monad.M St (option ptr)) (dfree : ptr -> Monad.M St unit)
    req (pl : bool) zc level method wb ml st zc' level' method' wb' ml' st',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req G0
    (fun hk => if pl then Api14.deflateInit2_14_m hk zc level method wb ml st
               else Api14.deflateInit2_14_m hk zc' level' method' wb' ml' st')
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req G0
      (fun hk => if pl then deflateInit2_m hk zc level method wb ml st else deflateInit2_m hk zc' level' method' wb' ml' st').
Proof. intros. apply zliftD_ext. intros g. destruct pl; apply deflateInit2_14_G0. Qed.

Lemma zliftD_compress2_14 : forall {St ptr T H : Type} (dmalloc : Z -> Monad.M St (option ptr)) (dfree : ptr -> Monad.M St unit)
    req dl inb lvl,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req G0 (fun hk => Api14.compress2_14_m hk dl inb lvl)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req G0 (fun hk => compress2_m hk dl inb lvl).
Proof. intros. apply zliftD_ext. intros g. apply compress2_14_G0. Qed.

Lemma zliftD_compress14 : forall {St ptr T H : Type} (dmalloc : Z -> Monad.M St (option ptr)) (dfree : ptr -> Monad.M St unit)
    req dl inb,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req G0 (fun hk => Api14.compress14_m hk dl inb)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req G0 (fun hk => compress_m hk dl inb).
Proof. intros. apply zliftD_ext. intros g. apply compress14_G0. Qed.

(** the arm's own form (arm 1: the flag picks compress2 or compress) *)
Lemma zliftD_compress14_if : forall {St ptr T H : Type} (dmalloc : Z -> Monad.M St (option ptr)) (dfree : ptr -> Monad.M St unit)
    req (f2 : bool) dl inb lvl,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req G0
    (fun hk => if f2 then Api14.compress2_14_m hk dl inb lvl else Api14.compress14_m hk dl inb)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=T) (H:=H) dmalloc dfree req G0 (fun hk => if f2 then compress2_m hk dl inb lvl else compress_m hk dl inb).
Proof. intros. apply zliftD_ext. intros g. destruct f2; [apply compress2_14_G0| apply compress14_G0]. Qed.
End Bridge14.

(* ===================================================================== *)
(** ** THE PREMISE of the top assembly: [ZArmsFacts12.LOGC2_stmt] *)
(* ===================================================================== *)
Lemma frees_onlyZ_reqT l : frees_onlyZ l -> Forall req_okT l.
Proof. intros H. induction H as [|e l He H IH]; constructor; [destruct e; [destruct He| exact I| exact I]| exact IH]. Qed.
Lemma frees_onlyZ_nZA l : frees_onlyZ l -> nZA l = 0%nat.
Proof. intros H. induction H as [|e l He H IH]; [reflexivity|]. destruct e; [destruct He| exact IH| exact IH]. Qed.
Lemma frees_of_onlyZ es : frees_onlyZ (frees_of es).
Proof.
  induction es as [|[b r| tk'| b] es IH]; cbn; [constructor| | exact IH| exact IH].
  apply Forall_app. split; [exact IH| repeat constructor].
Qed.

Theorem LOGC2 : LOGC2_stmt.
Proof.
  split.
  - intros dl inb lvl t sc cf a g' E.
    destruct (compress2_run t sc cf dl inb lvl) as (a0 & g0 & E0 & _ & _ & _ & es & fr & HA & HR & Hn & HF & HL & _).
    change (gh t sc cf 0 []) with (mkG t sc cf []) in E0. rewrite E0 in E. injection E; intros <- <-.
    split.   (* J3 (e): the requests, and the per-call count (log_reqsN 5) *)
    + rewrite <- (rev_involutive (zg_log g0)), HL, rev_app_distr. apply Forall_app. split; apply Forall_rev; [apply frees_onlyZ_reqT; exact HF| exact HR].
    + rewrite <- nZA_rev, HL, nZA_app, (frees_onlyZ_nZA _ HF). lia.
  - intros dl inb lvl Hdl Hinb [t sc cf lg] Hlg. cbn [zg_log] in Hlg. subst lg.
    destruct (compress2_run t sc cf dl inb lvl) as (a0 & g0 & E0 & Hsc & Hcf & (k & Htk & Hk) & es & fr & HA & HR & Hn & HF & HL & HB).
    destruct (HB Hdl Hinb) as (Hfr & Hres & _). subst fr.
    exists a0, g0. split; [exact E0|]. split; [| exact Hres].
    constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log].
    + exact Hsc.
    + exact Hcf.
    + exists k. split; [exact Htk| lia].
    + rewrite <- (rev_involutive (zg_log g0)), HL, rev_app_distr. apply Forall_app. split; apply Forall_rev; [apply frees_onlyZ_reqT, frees_of_onlyZ| exact HR].
    + rewrite <- nZA_rev, HL, nZA_app, (frees_onlyZ_nZA _ (frees_of_onlyZ es)). lia.
    + apply (balanced_lifo (zg_log g0) es HA HL).
Qed.

(** the output-length facts for the arm's copy (pf m0085) *)
Theorem compress2_shape_run : forall t sc cf dl inb lvl a g',
  0 <= dl < 2^63 -> bytesZ inb ->
  compress2_m HK dl inb lvl (mkG t sc cf []) = Prog.MRet (a, g') -> compress_shape dl a.
Proof.
  intros t sc cf dl inb lvl a g' Hdl Hinb E.
  destruct (compress2_run t sc cf dl inb lvl) as (a0 & g0 & E0 & _ & _ & _ & es & fr & _ & _ & _ & _ & _ & HB).
  change (gh t sc cf 0 []) with (mkG t sc cf []) in E0. rewrite E0 in E. injection E; intros <- <-.
  destruct (HB ltac:(lia) Hinb) as (_ & _ & HS). apply HS. lia.
Qed.

