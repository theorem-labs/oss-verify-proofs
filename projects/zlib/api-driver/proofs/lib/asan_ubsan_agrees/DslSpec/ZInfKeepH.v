(* [comment removed for export]




 *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate GzHeader InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvW InflateCarReq.   (* zlib 1.4: CARq (Require only) *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the world half of a header-loop result *)
Definition res_x {A} (r : hres A) : hw :=
  match r with HRun _ x => x | HLeave x => x | HRet _ x => x end.

Section KeepPH.
  Context {T : Type}.
  Variable pi : inflate_state -> T.
  Variable G : inflate_state -> Prop.
  Variable PM : Z -> Prop.
  Hypothesis G_pi : forall s s', pi s' = pi s -> G s -> G s'.
  Hypothesis p_mode : forall s v, PM v -> G s -> pi (iset_mode s v) = pi s.
  Hypothesis PM_lits : forall v, In v MODES -> PM v.
  Hypothesis G_PM : forall s, G s -> PM (is_mode s).
  Hypothesis p_last : forall s v, pi (iset_last s v) = pi s.
  Hypothesis p_flags : forall s v, pi (iset_flags s v) = pi s.
  Hypothesis p_dmax : forall s v, pi (iset_dmax s v) = pi s.
  Hypothesis p_check : forall s v, pi (iset_check s v) = pi s.
  Hypothesis p_total : forall s v, pi (iset_total s v) = pi s.
  Hypothesis p_hold : forall s v, pi (iset_hold s v) = pi s.
  Hypothesis p_bits : forall s v, pi (iset_bits s v) = pi s.
  Hypothesis p_length : forall s v, pi (iset_length s v) = pi s.
  Hypothesis p_offset : forall s v, pi (iset_offset s v) = pi s.
  Hypothesis p_extra : forall s v, pi (iset_extra s v) = pi s.
  Hypothesis p_lencode : forall s v, pi (iset_lencode s v) = pi s.
  Hypothesis p_distcode : forall s v, pi (iset_distcode s v) = pi s.
  Hypothesis p_lenbits : forall s v, pi (iset_lenbits s v) = pi s.
  Hypothesis p_distbits : forall s v, pi (iset_distbits s v) = pi s.
  Hypothesis p_ncode : forall s v, pi (iset_ncode s v) = pi s.
  Hypothesis p_nlen : forall s v, pi (iset_nlen s v) = pi s.
  Hypothesis p_ndist : forall s v, pi (iset_ndist s v) = pi s.
  Hypothesis p_have : forall s v, pi (iset_have s v) = pi s.
  Hypothesis p_next : forall s v, pi (iset_next s v) = pi s.
  Hypothesis p_lens : forall s v, pi (iset_lens s v) = pi s.
  Hypothesis p_work : forall s v, pi (iset_work s v) = pi s.
  Hypothesis p_codes : forall s v, pi (iset_codes s v) = pi s.
  Hypothesis p_back : forall s v, pi (iset_back s v) = pi s.
  Hypothesis p_was : forall s v, pi (iset_was s v) = pi s.
  Hypothesis p_wbits : (forall s v, pi (iset_wbits s v) = pi s) \/ (forall s, G s -> (is_wbits s =? 0) = false)
                       \/ (forall s v, G s -> 8 <= v <= 23 -> pi (iset_wbits s v) = pi s).

  #[local] Abbreviation kP := (keepsP pi G).
  (** ZInfKeep's AM-level facts at these hypotheses *)
  Let kP_NEEDBITS := keepsP_NEEDBITS pi G G_pi.
  Let kP_set_mode := keepsP_set_mode pi G PM p_mode.
  Let kP_go_bad := keepsP_go_bad pi G PM G_pi p_mode PM_lits.
  Let kP_crc_input := keepsP_crc_input pi G p_check.
  Let kP_CRC2 := keepsP_CRC2 pi G p_check.
  Let kP_CRC4 := keepsP_CRC4 pi G p_check.
  Let kP_set_adler_check := keepsP_set_adler_check pi G G_pi p_check.
  Let kP_dispatch := dispatch_keepsP pi G PM G_pi p_mode PM_lits G_PM p_last p_flags p_dmax p_check p_total p_hold p_bits p_length p_offset
                       p_extra p_lencode p_distcode p_lenbits p_distbits p_ncode p_nlen p_ndist p_have p_next p_lens p_work p_codes p_back p_was p_wbits.

  (** the judgement on the header loop's actions *)
  Definition keepsPH {A} (m : AMH A) : Prop :=
    forall w h, G (w_s w) -> pi (w_s (fst (res_x (m (w, h))))) = pi (w_s w).

  (* ---- kit ---- *)
  Lemma kH_lift : forall {A} (m : AM A), kP m -> keepsPH (hlift m).
  Proof. intros A m K w h Hg. unfold hlift. pose proof (K w Hg) as E. unfold res_w in E. destruct (m w); exact E. Qed.
  Lemma kH_ret : forall {A} (a : A), keepsPH (hret a).
  Proof. intros A a w h Hg; reflexivity. Qed.
  Lemma kH_leave : forall {A}, keepsPH (@hleave A).
  Proof. intros A w h Hg; reflexivity. Qed.
  Lemma kH_bind : forall {A B} (m : AMH A) (f : A -> AMH B), keepsPH m -> (forall a, keepsPH (f a)) -> keepsPH (hbind m f).
  Proof.
    intros A B m f Hm Hf w h Hg. unfold hbind. specialize (Hm w h Hg).
    destruct (m (w, h)) as [a [w' h']|[w' h']|rc [w' h']]; cbn in Hm |- *; [| exact Hm | exact Hm].
    rewrite <- Hm. apply Hf. exact (G_pi _ _ Hm Hg).
  Qed.
  Lemma kH_hgs_bind : forall {A B} (g : inflate_state -> A) (f : A -> AMH B),
    (forall s, G s -> keepsPH (f (g s))) -> keepsPH (hbind (hgs g) f).
  Proof. intros A B g f Hf w h Hg. unfold hbind. cbn [hgs fst]. apply (Hf (w_s w) Hg w h Hg). Qed.
  Lemma kH_hgs : forall {A} (f : inflate_state -> A), keepsPH (hgs f).
  Proof. intros A f w h Hg; reflexivity. Qed.
  Lemma kH_hgr : forall {A} (f : iregs -> A), keepsPH (hgr f).
  Proof. intros A f w h Hg; reflexivity. Qed.
  Lemma kH_hgw : keepsPH hgw.
  Proof. intros w h Hg; reflexivity. Qed.
  Lemma kH_hgh : keepsPH hgh.
  Proof. intros w h Hg; reflexivity. Qed.
  Lemma kH_hus : forall f, (forall s, G s -> pi (f s) = pi s) -> keepsPH (hus f).
  Proof. intros f Hf. unfold hus. apply kH_lift. apply keepsP_us. exact Hf. Qed.
  Lemma kH_hur : forall f, keepsPH (hur f).
  Proof. intros f w h Hg; reflexivity. Qed.
  Lemma kH_head_upd : forall f, keepsPH (head_upd f).
  Proof. intros f w h Hg. unfold head_upd. destruct (is_head (w_s w) =? 0); reflexivity. Qed.
  Lemma kH_if : forall {A} (b : bool) (m1 m2 : AMH A), keepsPH m1 -> keepsPH m2 -> keepsPH (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
  Lemma kH_bind_BITS : forall {B} n (f : Z -> AMH B), (forall b, 0 <= b -> keepsPH (f b)) -> keepsPH (hbind (hlift (BITS n)) f).
  Proof. intros B n f Hf w h Hg. unfold hbind, hlift, BITS, gr. apply Hf; [apply BITSv_nonneg| exact Hg]. Qed.
  Lemma kH_bind_BITS4 : forall {B} (f : Z -> AMH B), (forall b, 0 <= b < 16 -> keepsPH (f b)) -> keepsPH (hbind (hlift (BITS 4)) f).
  Proof. intros B f Hf w h Hg. unfold hbind, hlift, BITS, gr. apply Hf; [split; [apply BITSv_nonneg| apply BITSv_4_lt]| exact Hg]. Qed.

  (** the mode literal obligations *)
  Local Ltac PMtac := repeat match goal with |- PM (if ?c then _ else _) => destruct c end;
                      apply PM_lits; cbv; repeat (first [left; reflexivity| right]).
  (** the AM atoms met under [hlift] *)
  Local Ltac katom :=
    lazymatch goal with
    | |- kP (NEEDBITS _) => apply kP_NEEDBITS
    | |- kP HOLD => apply keepsP_HOLD
    | |- kP (BITS _) => apply keepsP_BITS
    | |- kP (DROPBITS _) => apply keepsP_DROPBITS
    | |- kP INITBITS => apply keepsP_INITBITS
    | |- kP (set_mode _) => apply kP_set_mode; PMtac
    | |- kP (go_bad _) => apply kP_go_bad
    | |- kP (CRC2 _) => apply kP_CRC2
    | |- kP (CRC4 _) => apply kP_CRC4
    | |- kP (crc_input _) => apply kP_crc_input
    | |- kP (set_adler_check _) => apply kP_set_adler_check
    | |- kP (aux _ _) => apply keepsP_aux; intros ? ?; cbn beta; first [apply p_dmax| apply p_back]
    | |- kP (dispatch _ _) => apply kP_dispatch
    end.
  (** ONE syntactic step on an AMH goal *)
  Local Ltac hkstep :=
    cbv zeta;
    lazymatch goal with
    | |- keepsPH (hlift _) => apply kH_lift; katom
    | |- keepsPH (hus _) => apply kH_hus; intros ? ?; cbn beta; first [apply p_length| apply p_flags| apply p_check]
    | |- keepsPH (hur _) => apply kH_hur
    | |- keepsPH (head_upd _) => apply kH_head_upd
    | |- keepsPH (hgs _) => apply kH_hgs
    | |- keepsPH (hgr _) => apply kH_hgr
    | |- keepsPH hgw => apply kH_hgw
    | |- keepsPH hgh => apply kH_hgh
    | |- keepsPH (hret _) => apply kH_ret
    | |- keepsPH hleave => apply kH_leave
    | |- keepsPH (if _ then _ else _) => apply kH_if
    | |- keepsPH (match ?x with _ => _ end) => destruct x
    | |- keepsPH (hbind (hlift (BITS _)) _) => apply kH_bind_BITS; intros ? ?
    | |- keepsPH (hbind _ _) => apply kH_bind; [| intros ?]
    end.
  Local Ltac hkbase := repeat hkstep.

  Section Arms.
    Variable iv : ivariant.
    Variable flush : Z.

    Lemma kH_HCRC : keepsPH harm_HCRC.
    Proof. unfold harm_HCRC. hkbase. Qed.
    Lemma kH_name_like : forall flag getb getmax setb, keepsPH (hname_like flag getb getmax setb).
    Proof. intros flag getb getmax setb. unfold hname_like. hkbase. Qed.
    Lemma kH_COMMENT : keepsPH harm_COMMENT.
    Proof. unfold harm_COMMENT. apply kH_bind; [apply kH_name_like| intros ok]. hkbase. apply kH_HCRC. Qed.
    Lemma kH_NAME : keepsPH harm_NAME.
    Proof. unfold harm_NAME. apply kH_bind; [apply kH_name_like| intros ok]. hkbase. apply kH_COMMENT. Qed.
    Lemma kH_EXTRA : keepsPH harm_EXTRA.
    Proof. unfold harm_EXTRA. hkbase. all: apply kH_NAME. Qed.
    Lemma kH_EXLEN : keepsPH harm_EXLEN.
    Proof. unfold harm_EXLEN. hkbase. all: apply kH_EXTRA. Qed.
    Lemma kH_OS : keepsPH harm_OS.
    Proof. unfold harm_OS. hkbase. all: apply kH_EXLEN. Qed.
    Lemma kH_TIME : keepsPH harm_TIME.
    Proof. unfold harm_TIME. hkbase. all: apply kH_OS. Qed.
    Lemma kH_FLAGS : keepsPH harm_FLAGS.
    Proof. unfold harm_FLAGS. hkbase. all: apply kH_TIME. Qed.
    (** the one arm that writes [is_wbits]: as ZInfKeep.keepsP_arm_HEAD, three ways *)
    Lemma kH_HEAD : keepsPH (harm_HEAD iv).
    Proof.
      unfold harm_HEAD. destruct p_wbits as [PW|[GW|PW3]].
      - hkbase. all: try (apply kH_hus; intros ? ?; cbn beta; apply PW). all: apply kH_FLAGS.
      - (* the zlib adoption conditional reads the state read just before the check (patch 20) *)
        apply kH_hgs_bind. intros s Gs. cbn beta. rewrite !(GW s Gs). cbn iota.
        repeat (first [ lazymatch goal with |- keepsPH (hbind (hgs (fun s0 => s0)) _) =>
                          apply kH_hgs_bind; intros ?s1 ?Gs1; cbn beta; rewrite ?(GW _ Gs1); cbn iota end
                      | hkstep ]).
        all: apply kH_FLAGS.
      - assert (L15 : forall s, keepsPH (if is_wbits s =? 0 then hus (fun s0 => iset_wbits s0 15) else hret tt)).
        { intros s. apply kH_if; [apply kH_hus; intros s0 G0; apply (PW3 s0 15 G0); lia| apply kH_ret]. }
        assert (Llen : forall s b, 0 <= b < 16 -> keepsPH (if is_wbits s =? 0 then hus (fun s0 => iset_wbits s0 (b + 8)) else hret tt)).
        { intros s b Hb. apply kH_if; [apply kH_hus; intros s0 G0; apply (PW3 s0 (b + 8) G0); lia| apply kH_ret]. }
        apply kH_hgs_bind. intros s Gs. cbn beta.
        repeat (first [ apply L15 | (apply Llen; assumption)
                      | lazymatch goal with |- keepsPH (hbind (hlift (BITS 4)) _) => apply kH_bind_BITS4; intros ? ? end
                      | hkstep ]).
        all: apply kH_FLAGS.
    Qed.

    Theorem dispatch_h_keepsPH : keepsPH (dispatch_h iv flush).
    Proof.
      unfold dispatch_h. apply kH_bind; [apply kH_hgs | intros s].
      repeat (apply kH_if; [first [ apply kH_HEAD | apply kH_FLAGS | apply kH_TIME | apply kH_OS | apply kH_EXLEN | apply kH_EXTRA
                                  | apply kH_NAME | apply kH_COMMENT | apply kH_HCRC ] |]).
      apply kH_lift. apply kP_dispatch.
    Qed.

    (** the header loop *)
    Theorem inf_loop_h_keepsPH : forall x, G (w_s (fst x)) ->
      pi (w_s (fst (snd (inf_loop_h iv flush x)))) = pi (w_s (fst x)) /\ G (w_s (fst (snd (inf_loop_h iv flush x)))).
    Proof.
      intros x Hg. unfold inf_loop_h. rewrite iterZ_nat.
      set (stepH := fun x0 : hw => match dispatch_h iv flush x0 with
                                    | HRun _ x' => inl x' | HLeave x' => inr (SLeave, x') | HRet rc x' => inr (SRet rc, x') end).
      assert (STEP : forall x0, G (w_s (fst x0)) ->
                pi (w_s (fst (match stepH x0 with inl x' => x' | inr (_, x') => x' end))) = pi (w_s (fst x0))).
      { intros [w0 h0] G0. subst stepH. cbn beta. pose proof (dispatch_h_keepsPH w0 h0 G0) as K. unfold res_x in K. cbn [fst] in K |- *.
        destruct (dispatch_h iv flush (w0, h0)) as [a x'|x'|rc x']; exact K. }
      assert (ITER : forall k x0, G (w_s (fst x0)) ->
                pi (w_s (fst (match iterK_nat k stepH x0 with inl x' => x' | inr (_, x') => x' end))) = pi (w_s (fst x0))).
      { induction k as [|k IH]; intros x0 G0; cbn [iterK_nat]; [reflexivity|].
        pose proof (STEP x0 G0) as K. destruct (stepH x0) as [x'|[st x']]; [| exact K].
        rewrite <- K. apply IH. exact (G_pi _ _ K G0). }
      pose proof (ITER (Z.to_nat (64 * (ic_avail_in (w_c (fst x)) + ic_avail_out (w_c (fst x)) + 64))) x Hg) as K.
      destruct (iterK_nat _ stepH x) as [x'|[st x']]; cbn [snd]; (split; [exact K| exact (G_pi _ _ K Hg)]).
    Qed.
  End Arms.
End KeepPH.

(* ======================================================================== *)
(** ** The instance arm 20 needs: block ids + head kept, (wbits, mode) legality kept, on ANY stream (header attached or not) *)
(* ======================================================================== *)
(** legal window bits: "from the header" (0) or 8..23 (the issued inflate.c; pc-inflate           ); legal mode *)
(* zlib 1.4 (      ,           ): and the REQUESTED pair's facts (OIdef.OI_D's third clause, the lead's
   InflateCarReq.CARq: 1.4's inflateReset restores wbits from reqbits and wrap from reqwrap), as the bool [carqb];
   inflate()'s loop never writes the pair, so the instance below is unchanged *)
Definition carqb (s : inflate_state) : bool :=
  ((is_reqbits s =? 0) || ((8 <=? is_reqbits s) && (is_reqbits s <=? 23)))
  && (negb (is_reqbits s =? 0) || negb (is_reqwrap s =? 0))
  && (is_reqbits s <=? 15)
  && (negb (Z.land (is_reqwrap s) 3 =? 0) || (is_reqwrap s =? 0)).
Lemma carqb_iff : forall s, carqb s = true <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq s.
Proof.
  intros s. unfold carqb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvW.WBH.
  rewrite !andb_true_iff, !orb_true_iff, !negb_true_iff, andb_true_iff, !Z.eqb_eq, !Z.eqb_neq, !Z.leb_le.
  split.
  - intros (((A & B) & C) & D).
    split; [exact A| split; [intros E; destruct B as [B|B]; [contradiction| exact B]| split; [exact C|]]].
    intros E. destruct D as [D|D]; [contradiction| exact D].
  - intros (A & B & C & D).
    split; [split; [split; [exact A|]| exact C]|].
    + destruct (Z.eq_dec (is_reqbits s) 0) as [E|E]; [right; exact (B E)| left; exact E].
    + destruct (Z.eq_dec (Z.land (is_reqwrap s) 3) 0) as [E|E]; [right; exact (D E)| left; exact E].
Qed.
Definition wlb (s : inflate_state) : bool :=
  (((is_wbits s =? 0) || ((8 <=? is_wbits s) && (is_wbits s <=? 23))) && carqb s) && pmode s.
Definition iko (s : inflate_state) : N * option N * Z * bool := (is_self_blk s, is_window_blk s, is_head s, wlb s).
Definition gko (s : inflate_state) : Prop := wlb s = true.

Lemma gko_iko : forall s s', iko s' = iko s -> gko s -> gko s'.
Proof. intros s s' E Hg. unfold iko in E. injection E as _ _ _ E4. unfold gko. rewrite E4. exact Hg. Qed.
Lemma iko_mode : forall s v, mode_okb v = true -> gko s -> iko (iset_mode s v) = iko s.
Proof.
  intros s v Hv Hg. unfold iko, wlb, carqb, pmode in *. unfold gko, wlb, carqb, pmode in Hg. destruct s; cbn in *.
  apply andb_prop in Hg as [W M]. rewrite W, M, Hv. reflexivity.
Qed.
Lemma gko_PM : forall s, gko s -> mode_okb (is_mode s) = true.
Proof. intros s Hg. unfold gko, wlb, pmode in Hg. apply andb_prop in Hg as [_ M]. exact M. Qed.
Lemma iko_wbits : forall s v, gko s -> 8 <= v <= 23 -> iko (iset_wbits s v) = iko s.
Proof.
  intros s v Hg Hv. unfold iko, wlb, carqb, pmode in *. unfold gko, wlb, carqb, pmode in Hg. destruct s; cbn in *.
  apply andb_prop in Hg as [W M]. apply andb_prop in W as [W R]. rewrite W, R, M.
  replace ((v =? 0) || ((8 <=? v) && (v <=? 23))) with true by (symmetry; apply Bool.orb_true_intro; right; apply andb_true_intro; split; apply Z.leb_le; lia).
  reflexivity.
Qed.
Local Ltac ik := intros s v; destruct s; reflexivity.
Lemma ik_last : forall s v, iko (iset_last s v) = iko s. Proof. ik. Qed.
Lemma ik_flags : forall s v, iko (iset_flags s v) = iko s. Proof. ik. Qed.
Lemma ik_dmax : forall s v, iko (iset_dmax s v) = iko s. Proof. ik. Qed.
Lemma ik_check : forall s v, iko (iset_check s v) = iko s. Proof. ik. Qed.
Lemma ik_total : forall s v, iko (iset_total s v) = iko s. Proof. ik. Qed.
Lemma ik_hold : forall s v, iko (iset_hold s v) = iko s. Proof. ik. Qed.
Lemma ik_bits : forall s v, iko (iset_bits s v) = iko s. Proof. ik. Qed.
Lemma ik_length : forall s v, iko (iset_length s v) = iko s. Proof. ik. Qed.
Lemma ik_offset : forall s v, iko (iset_offset s v) = iko s. Proof. ik. Qed.
Lemma ik_extra : forall s v, iko (iset_extra s v) = iko s. Proof. ik. Qed.
Lemma ik_lencode : forall s v, iko (iset_lencode s v) = iko s. Proof. ik. Qed.
Lemma ik_distcode : forall s v, iko (iset_distcode s v) = iko s. Proof. ik. Qed.
Lemma ik_lenbits : forall s v, iko (iset_lenbits s v) = iko s. Proof. ik. Qed.
Lemma ik_distbits : forall s v, iko (iset_distbits s v) = iko s. Proof. ik. Qed.
Lemma ik_ncode : forall s v, iko (iset_ncode s v) = iko s. Proof. ik. Qed.
Lemma ik_nlen : forall s v, iko (iset_nlen s v) = iko s. Proof. ik. Qed.
Lemma ik_ndist : forall s v, iko (iset_ndist s v) = iko s. Proof. ik. Qed.
Lemma ik_have : forall s v, iko (iset_have s v) = iko s. Proof. ik. Qed.
Lemma ik_next : forall s v, iko (iset_next s v) = iko s. Proof. ik. Qed.
Lemma ik_lens : forall s v, iko (iset_lens s v) = iko s. Proof. ik. Qed.
Lemma ik_work : forall s v, iko (iset_work s v) = iko s. Proof. ik. Qed.
Lemma ik_codes : forall s v, iko (iset_codes s v) = iko s. Proof. ik. Qed.
Lemma ik_back : forall s v, iko (iset_back s v) = iko s. Proof. ik. Qed.
Lemma ik_was : forall s v, iko (iset_was s v) = iko s. Proof. ik. Qed.

Theorem inf_loop_h_keepsO : forall iv flush x, gko (w_s (fst x)) ->
  iko (w_s (fst (snd (inf_loop_h iv flush x)))) = iko (w_s (fst x)) /\ gko (w_s (fst (snd (inf_loop_h iv flush x)))).
Proof.
  intros iv flush x Hg.
  exact (inf_loop_h_keepsPH iko gko (fun v => mode_okb v = true) gko_iko iko_mode MODES_PM gko_PM
           ik_last ik_flags ik_dmax ik_check ik_total ik_hold ik_bits ik_length ik_offset ik_extra ik_lencode
           ik_distcode ik_lenbits ik_distbits ik_ncode ik_nlen ik_ndist ik_have ik_next ik_lens ik_work ik_codes ik_back ik_was
           (or_intror (or_intror iko_wbits)) iv flush x Hg).
Qed.
