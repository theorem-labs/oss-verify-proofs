(** * J2M3.M3All — J2-M3's cross-class composition: [M3_face] from the four configuration classes (            ,
      2026-11-03; plan                          )

    THE INVARIANT.  [m3_all wbits t fed := m3_side t /\ (invS \/ invH \/ invR \/ invL)]: M3's own class-free facts
    ([m3_side]: [m3_rt], [lf_fin], the configuration constants [rt_cfg]) beside ONE class's M2 invariant.  Which
    class's invariant holds is not tied to the configuration: a FINISH-state disjunct of a class invariant (M2Inv's
    [m2_closing], [m1_fin], [m1_dead]) does not read the class, so after deflateParams at a FINISH state the state
    stays in the invariant it was in.  The init and open disjuncts carry their class's configuration.

    THE COMPOSITION, generic over the four class invariants (Section [All]): each class gives its M2 pieces (start,
    keep, Z_BLOCK keep: the owners') and three M3 pieces about deflateParams (mine, with the owners' first
    directions inside [exit]):
    - [exit]: across [params_set] (under [params_case]) a class state stays in its class invariant, or reaches the
      class-free fresh form [m3_fresh] (from an init state) or the boundary form [m3_bnd] (from an open state at a
      block boundary);
    - [bnd]: under [params_case] the change is either the no-flush one (the same strategy and function) or happens
      at a block boundary with no lookahead (what [m3_side]'s keep needs);
    - [entry]: [m3_fresh] / [m3_bnd] at a configuration of the class give the class invariant.
    [m3_side] is kept by every deflate call, by [params_set] at those points, and holds at deflateInit2.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession
  ZRTreeState DfArm J2M1.M1Session J2M1.M1ClsHR J2M1.M1Start.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Ledger M2Pend M2Small M2Inv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Lf M3Sf0 M3Sf0Pk M3Bnd M3BndK M3Fresh.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsPl RtParamsLf RtParamsBs RtParamsBsD
  RtParamsIns RtParamsInsD RtParamsMl RtParamsSt.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. M3's class-free facts                                                 *)
(* ========================================================================== *)

(** The configuration constants every class's state reads (deflateInit2 at windowBits 15 / 31, memLevel 8). *)
Definition rt_cfg (t : DSt) : Prop :=
  GeomOk2 (d_cfg t) 15 15 /\ dg_sym_end (d_cfg t) = 49149 /\ dg_w_bits (d_cfg t) = 15
  /\ dg_pending_buf_size (d_cfg t) = 65536.

(** r1: [rt_ist] (RtParamsSt): room is never negative at an init status, so deflateParams' own Z_BLOCK call at
    any state is an M2 call or a no-op ([block_of_keep]). *)
Definition m3_side (t : DSt) : Prop := m3_rt t /\ lf_fin t /\ rt_cfg t /\ rt_ist t.

(** params_case's first disjunct: no flush, the same strategy and compression function. *)
Definition pc_same (lv sg : Z) (t : DSt) : Prop :=
  sg = dg_strategy (d_cfg t) /\ dfn_eqb (cfg_func (dg_level (d_cfg t))) (cfg_func lv) = true.

Lemma lf_any : forall t flush c t1, deflate flush t = DfRet c t1 -> m2_flush flush ->
  forall st, (d_status t = st -> d_lastflush t <> -2) -> (d_status t1 = st -> d_lastflush t1 <> -2).
Proof.
  intros t flush c t1 Hd Hf st Hl Hb.
  destruct (deflate_lf _ _ _ _ Hd) as [E | [E | E]].
  - subst t1. exact (Hl Hb).
  - rewrite E. exact (m2_flush_not_m2 flush Hf).
  - rewrite E. lia.
Qed.

Theorem side_deflate : forall flush t c t1, deflate flush t = DfRet c t1 -> m2_flush flush ->
  m3_side t -> m3_side t1.
Proof.
  intros flush t c t1 Hd Hf ((Rm0 & Rpl & Rml & Rlf & Rbs & Rins) & Hfin & Hc & Hist).
  pose proof (deflate_cfg _ _ _ _ Hd) as Ec.
  assert (W2 : 2 <= dg_w_size (d_cfg t)).
  { destruct Hc as (G & _). pose proof (go_ws_lo _ (g2_geom _ _ _ G)). lia. }
  split; [|split; [|split]].
  - refine (conj (deflate_m0 _ _ _ _ Hd Rm0) (conj (deflate_pl _ _ _ _ Hd Rpl) (conj (deflate_ml _ _ _ _ Hd Rml)
             (conj _ (conj (deflate_bs _ _ _ _ Hd Rbs) (deflate_ins _ _ _ _ W2 Hd Rins)))))).
    exact (lf_any t flush c t1 Hd Hf BUSY_STATE Rlf).
  - exact (lf_any t flush c t1 Hd Hf FINISH_STATE Hfin).
  - unfold rt_cfg. rewrite Ec. exact Hc.
  - exact (deflate_ist _ _ _ _ Hd Hist).
Qed.

Theorem side_call : forall t extra ao flush c t1, rt_op_step (RtCall extra ao flush) t = DfRet c t1 ->
  m2_flush flush -> 0 < ao -> m3_side t -> m3_side t1.
Proof.
  intros t extra ao flush c t1 Hs Hf Ha H. cbn [rt_op_step] in Hs.
  apply (side_deflate _ _ _ _ Hs Hf).
  destruct H as ((Rm0 & Rpl & Rml & Rlf & Rbs & Rins) & Hfin & Hc & _).
  split; [|split; [exact Hfin|split; [exact Hc|]]].
  - exact (conj Rm0 (conj Rpl (conj Rml (conj Rlf (conj (bs_strm _ _ Rbs) (ins_strm _ _ Rins)))))).
  - unfold next_call_rt. apply ist_strm. cbn. lia.
Qed.

(** [params_set] keeps [m3_side] when the change is the no-flush one or happens at a boundary. *)
Theorem side_params : forall lv sg t, m3_side t ->
  pc_same lv sg t \/ (ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t)) ->
  m3_side (params_set lv sg t).
Proof.
  intros lv sg t ((Rm0 & Rpl & Rml & Rlf & Rbs & Rins) & Hfin & Hc & Hist) Hb.
  destruct (params_set_keeps lv sg t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  pose proof (params_set_frame lv sg t) as F.
  split; [|split; [|split; [|exact (params_ist lv sg t Hist)]]].
  - refine (conj (params_m0 lv sg t Rm0) (conj _ (conj (params_ml lv sg t Rml) (conj _ (conj _ (params_ins lv sg t Rins)))))).
    + apply params_pl; [exact Rpl|]. intros Us Un.
      destruct Hb as [(Es & Ef) | (La & _)]; [|exact (proj2 (f2_lt3 t Rpl Rml La))].
      exfalso. apply Un. destruct Us as (U1 & U2 & U3 & U4). unfold uses_slow.
      rewrite ps_level_eq, ps_strategy_eq. rewrite Es.
      assert (Fn : cfg_func lv = DfSlow).
      { rewrite U4 in Ef. destruct (cfg_func lv); cbn in Ef; try discriminate Ef; reflexivity. }
      split; [|split; [exact U2|split; [exact U3|exact Fn]]].
      intros E0. rewrite E0 in Fn. vm_compute in Fn. discriminate Fn.
    + intros Hb'. rewrite K5. rewrite K3 in Hb'. exact (Rlf Hb').
    + apply params_bs_r4; [exact Rbs|].
      destruct Hb as [(Es & Ef) | (_ & Ess)]; [right; exact (conj Es Ef)|].
      left. split; [exact Ess|]. exact (proj1 (bd_of_inv t Rbs Ess)).
  - intros Hb'. rewrite K5. rewrite K3 in Hb'. exact (Hfin Hb').
  - destruct Hc as (G & Y & Wb & Pb).
    destruct F as (_ & F2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & F12 & _).
    split; [exact (geomok2_frame _ _ _ _ (params_set_frame lv sg t) G)|].
    split; [rewrite (dg_frame_symend _ _ (params_set_frame lv sg t)); exact Y|].
    split; [rewrite F2; exact Wb | rewrite F12; exact Pb].
Qed.

(** At deflateInit2 (windowBits 15 / 31, memLevel 8). *)
Theorem side_start : forall level wbits strategy t0, (wbits = 15 \/ wbits = 31) ->
  defl_new level Z_DEFLATED wbits 8 strategy = Some t0 -> m3_side t0.
Proof.
  intros level wbits strategy t0 Hw Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hnew].
  injection Hnew as <-.
  destruct (m1_init2 level wbits strategy g Hw Eg) as (Eq & _ & _).
  assert (G : GeomOk2 g 15 15) by (rewrite Eq; apply m1_geom2).
  assert (St : d_status (deflate_reset g (dg_wrap g)) <> BUSY_STATE
               /\ d_status (deflate_reset g (dg_wrap g)) <> FINISH_STATE).
  { cbn [deflate_reset d_status].
    destruct (Z.eqb (dg_wrap g) 2); unfold GZIP_STATE, INIT_STATE, BUSY_STATE, FINISH_STATE; split; discriminate. }
  split; [|split; [|split; [|intros _;
    assert (A : zs_availout (d_strm (deflate_reset g (dg_wrap g))) = 0) by reflexivity; lia]]].
  - refine (conj (m0_init g _) (conj (pl_init g _) (conj (ml_init g _) (conj _ (conj (bs_init g _) (ins_init g _ _)))))).
    + intros Hb. exfalso. exact (proj1 St Hb).
    + pose proof (go_ws_lo _ (g2_geom _ _ _ G)). lia.
  - intros Hb. exfalso. exact (proj2 St Hb).
  - unfold rt_cfg. cbn [d_cfg deflate_reset]. split; [exact G|].
    rewrite Eq. destruct Hw as [-> | ->]; vm_compute; (split; [reflexivity | split; reflexivity]).
Qed.

(* ========================================================================== *)
(** ** 2. The four classes of configurations                                    *)
(* ========================================================================== *)

Definition cfg_S (g : DeflGeom) : Prop := 1 <= dg_level g <= 9 /\ m1_strat_ok (dg_strategy g).
Definition cfg_H (g : DeflGeom) : Prop := 1 <= dg_level g <= 9 /\ dg_strategy g = Z_HUFFMAN_ONLY.
Definition cfg_R (g : DeflGeom) : Prop := 1 <= dg_level g <= 9 /\ dg_strategy g = Z_RLE.
Definition cfg_L (g : DeflGeom) : Prop := dg_level g = 0.

Lemma cfg_cover : forall g, 0 <= dg_level g <= 9 -> 0 <= dg_strategy g <= Z_FIXED ->
  cfg_S g \/ cfg_H g \/ cfg_R g \/ cfg_L g.
Proof.
  intros g Hl Hs. unfold cfg_S, cfg_H, cfg_R, cfg_L, m1_strat_ok, Z_FILTERED, Z_FIXED, Z_HUFFMAN_ONLY, Z_RLE in *.
  destruct (Z.eq_dec (dg_level g) 0) as [E|E]; [right; right; right; exact E|].
  assert (Hl1 : 1 <= dg_level g <= 9) by lia.
  destruct (Z.eq_dec (dg_strategy g) 2) as [E2|E2]; [right; left; exact (conj Hl1 E2)|].
  destruct (Z.eq_dec (dg_strategy g) 3) as [E3|E3]; [right; right; left; exact (conj Hl1 E3)|].
  left. split; [exact Hl1|]. lia.
Qed.

Lemma ps_cfg_ranges : forall lv sg t, 0 <= lv <= 9 -> 0 <= sg <= Z_FIXED ->
  0 <= dg_level (d_cfg (params_set lv sg t)) <= 9 /\ 0 <= dg_strategy (d_cfg (params_set lv sg t)) <= Z_FIXED.
Proof. intros lv sg t Hl Hs. rewrite ps_level_eq, ps_strategy_eq. split; assumption. Qed.

(** deflateInit2's class booleans cover every configuration it accepts. *)
Lemma start_cover : forall level wbits strategy t0, (wbits = 15 \/ wbits = 31) ->
  defl_new level Z_DEFLATED wbits 8 strategy = Some t0 ->
  m1_sf0_b level strategy = true \/ m1_x_b Z_HUFFMAN_ONLY level strategy = true
  \/ m1_x_b Z_RLE level strategy = true \/ m1_l0_b level strategy = true.
Proof.
  intros level wbits strategy t0 Hw Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hnew].
  destruct (m1_init2 level wbits strategy g Hw Eg) as (_ & Hl & Hs).
  unfold m1_sf0_b, m1_x_b, m1_l0_b, Z_FILTERED, Z_FIXED, Z_HUFFMAN_ONLY, Z_RLE.
  destruct (Z.eqb_spec (zdefl_level level) 0) as [E|E]; [right; right; right; reflexivity|].
  replace (1 <=? zdefl_level level) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
  destruct (Z.eqb_spec strategy 2) as [E2|E2]; [right; left; reflexivity|].
  destruct (Z.eqb_spec strategy 3) as [E3|E3]; [right; right; left; reflexivity|].
  left. destruct (Z.eqb_spec strategy 0); [reflexivity|].
  destruct (Z.eqb_spec strategy 1); [reflexivity|].
  destruct (Z.eqb_spec strategy 4); [reflexivity|]. exfalso. lia.
Qed.

(* ========================================================================== *)
(** ** 3. The composition                                                       *)
(* ========================================================================== *)

(** The boundary form with stored mode's parked-slide counter in range: level 0's open state reads it (pc-inflate's
    m2_open0 r2), and every class gives it at its boundary (off level 0 it is 0, F1). *)
Definition m3_bndm (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m3_bnd wbits t fed /\ 0 <= ts_matches (d_ts t) <= 2.

Lemma matches_params_range : forall lv sg t, 0 <= ts_matches (d_ts t) <= 2 ->
  0 <= ts_matches (d_ts (params_set lv sg t)) <= 2.
Proof.
  intros lv sg t H. unfold params_set. cbv zeta.
  destruct (negb (Z.eqb (dg_level (d_cfg t)) lv)).
  - destruct ((Z.eqb (dg_level (d_cfg t)) 0) && negb (Z.eqb (ts_matches (d_ts t)) 0)).
    + destruct t as [c st lf w ts l sm]. destruct ts. cbn. lia.
    + destruct t as [c st lf w ts l sm]. exact H.
  - destruct t as [c st lf w ts l sm]. exact H.
Qed.

Lemma bndm_params : forall wbits t fed lv sg, m3_bnd wbits t fed -> 0 <= ts_matches (d_ts t) <= 2 ->
  m3_bndm wbits (params_set lv sg t) fed.
Proof.
  intros wbits t fed lv sg H M. exact (conj (m3_bnd_params wbits t fed lv sg H) (matches_params_range lv sg t M)).
Qed.

(** Off level 0 the counter is 0 (F1, [rt_m0]). *)
Lemma matches_lz : forall t, m3_side t -> dg_level (d_cfg t) <> 0 -> 0 <= ts_matches (d_ts t) <= 2.
Proof. intros t ((Rm0 & _) & _) L. rewrite (Rm0 L). lia. Qed.

(** A class invariant's BUSY states (its open states) have room never negative. *)
Definition busy_avo (inv : Z -> DSt -> list Z -> Prop) : Prop :=
  forall wbits t fed, inv wbits t fed -> d_status t <> FINISH_STATE -> d_status t <> INIT_STATE ->
    d_status t <> GZIP_STATE -> 0 <= zs_availout (d_strm t).

(** deflateParams' own Z_BLOCK call keeps any M2 invariant, beside [m3_side]: no room or a FINISH state is a no-op,
    otherwise it is M2's [RtCall [] avail_out Z_BLOCK] (room from [rt_ist] at an init status, from the class
    state otherwise). *)
Lemma block_of_keep : forall inv, sess_keep m2_op inv m1_ended -> busy_avo inv ->
  forall wbits t fed c t', inv wbits t fed -> m3_side t -> deflate Z_BLOCK t = DfRet c t' -> inv wbits t' fed.
Proof.
  intros inv HK HA wbits t fed c t' Hi Hs Hd.
  assert (X : (Z.ltb Z_BLOCK Z_BLOCK || Z.ltb Z_BLOCK 0) = false) by reflexivity.
  destruct (Z.eq_dec (zs_availout (d_strm t)) 0) as [E0|E0].
  - unfold deflate in Hd. rewrite X in Hd.
    destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb Z_BLOCK Z_FINISH)).
    + injection Hd as _ <-. exact Hi.
    + rewrite E0 in Hd. cbn [Z.eqb] in Hd. injection Hd as _ <-. exact Hi.
  - destruct (Z.eq_dec (d_status t) FINISH_STATE) as [Ef|Ef].
    + unfold deflate in Hd. rewrite X in Hd.
      destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb Z_BLOCK Z_FINISH)) eqn:Eq.
      * injection Hd as _ <-. exact Hi.
      * exfalso. rewrite Ef in Eq. vm_compute in Eq. discriminate Eq.
    + assert (Ha : 0 <= zs_availout (d_strm t)).
      { destruct Hs as (_ & _ & _ & Hist).
        destruct (Z.eq_dec (d_status t) INIT_STATE) as [Ei|Ei]; [exact (Hist (or_introl Ei))|].
        destruct (Z.eq_dec (d_status t) GZIP_STATE) as [Eg|Eg]; [exact (Hist (or_intror Eg))|].
        exact (HA wbits t fed Hi Ef Ei Eg). }
      assert (Ht : next_call_rt t (zs_in (d_strm t) ++ []) (zs_availout (d_strm t)) = t).
      { rewrite app_nil_r. unfold next_call_rt. destruct t as [? ? ? ? ? ? []]. reflexivity. }
      assert (Ho : m2_op (RtCall [] (zs_availout (d_strm t)) Z_BLOCK)).
      { unfold m2_op, rt_call_ok. split; [constructor|]. split; [lia|].
        unfold m2_flush. right; right; right; right; right. reflexivity. }
      assert (Hst : rt_op_step (RtCall [] (zs_availout (d_strm t)) Z_BLOCK) t = DfRet c t').
      { cbn [rt_op_step]. rewrite Ht. exact Hd. }
      destruct (HK wbits t fed _ c t' Hi Ho Hst) as [Hi1 _]. cbn [op_fed] in Hi1. rewrite app_nil_r in Hi1. exact Hi1.
Qed.

Section All.
Variables invS invH invR invL : Z -> DSt -> list Z -> Prop.

Definition m3_cls (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  invS wbits t fed \/ invH wbits t fed \/ invR wbits t fed \/ invL wbits t fed.

(** r2: the framing is carried here (the class-free forms do not read it). *)
Definition m3_all (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  (wbits = 15 \/ wbits = 31) /\ m3_side t /\ m3_cls wbits t fed.

(** The pieces, per class [inv] at configurations [cfg] with deflateInit2 boolean [b]. *)
Definition ClassPieces (inv : Z -> DSt -> list Z -> Prop) (cfg : DeflGeom -> Prop) (b : Z -> Z -> bool) : Prop :=
  sess_start_cls inv b true
  /\ sess_keep m2_op inv m1_ended
  /\ busy_avo inv
  /\ (forall wbits t fed lv sg, inv wbits t fed -> m3_side t -> 0 <= lv <= 9 -> 0 <= sg <= Z_FIXED ->
        params_case lv sg t ->
        inv wbits (params_set lv sg t) fed \/ m3_fresh wbits (params_set lv sg t) fed
        \/ m3_bndm wbits (params_set lv sg t) fed)
  /\ (forall wbits t fed lv sg, inv wbits t fed -> m3_side t -> params_case lv sg t ->
        pc_same lv sg t \/ (ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t)))
  /\ (forall wbits t fed, (wbits = 15 \/ wbits = 31) -> (m3_fresh wbits t fed \/ m3_bndm wbits t fed) ->
        m3_side t -> cfg (d_cfg t) -> inv wbits t fed).

Hypothesis PS : ClassPieces invS cfg_S m1_sf0_b.
Hypothesis PH : ClassPieces invH cfg_H (m1_x_b Z_HUFFMAN_ONLY).
Hypothesis PR : ClassPieces invR cfg_R (m1_x_b Z_RLE).
Hypothesis PL : ClassPieces invL cfg_L m1_l0_b.

Lemma all_start : sess_start m3_all.
Proof.
  intros level wbits strategy t0 Hw Hnew. split; [exact Hw|].
  split; [exact (side_start level wbits strategy t0 Hw Hnew)|].
  destruct PS as (SS & _). destruct PH as (SH & _). destruct PR as (SR & _). destruct PL as (SL & _).
  destruct (start_cover level wbits strategy t0 Hw Hnew) as [B | [B | [B | B]]].
  - left. exact (SS level wbits strategy t0 B Hw Hnew).
  - right; left. exact (SH level wbits strategy t0 B Hw Hnew).
  - right; right; left. exact (SR level wbits strategy t0 B Hw Hnew).
  - right; right; right. exact (SL level wbits strategy t0 B Hw Hnew).
Qed.

Lemma all_keep : sess_keep m2_op m3_all m1_ended.
Proof.
  intros wbits t fed o c t1 (Hw & Hs & Hc) Ho Hst.
  assert (Hs1 : m3_side t1).
  { destruct o as [extra ao flush | lv sg]; [|destruct Ho].
    destruct Ho as (_ & Ha & Hf). exact (side_call t extra ao flush c t1 Hst Hf Ha Hs). }
  destruct PS as (_ & KS & _). destruct PH as (_ & KH & _). destruct PR as (_ & KR & _).
  destruct PL as (_ & KL & _).
  destruct Hc as [I | [I | [I | I]]].
  - destruct (KS wbits t fed o c t1 I Ho Hst) as [I1 E1].
    split; [split; [exact Hw | split; [exact Hs1 | left; exact I1]] | exact E1].
  - destruct (KH wbits t fed o c t1 I Ho Hst) as [I1 E1].
    split; [split; [exact Hw | split; [exact Hs1 | right; left; exact I1]] | exact E1].
  - destruct (KR wbits t fed o c t1 I Ho Hst) as [I1 E1].
    split; [split; [exact Hw | split; [exact Hs1 | right; right; left; exact I1]] | exact E1].
  - destruct (KL wbits t fed o c t1 I Ho Hst) as [I1 E1].
    split; [split; [exact Hw | split; [exact Hs1 | right; right; right; exact I1]] | exact E1].
Qed.

Lemma all_block : M2_block_keep m3_all.
Proof.
  intros wbits t fed c t' (Hw & Hs & Hc) Hd. split; [exact Hw|].
  split; [exact (side_deflate Z_BLOCK t c t' Hd ltac:(unfold m2_flush; right;
    right; right; right; right; reflexivity) Hs)|].
  destruct PS as (_ & KS & BS & _). destruct PH as (_ & KH & BH & _). destruct PR as (_ & KR & BR & _).
  destruct PL as (_ & KL & BL & _).
  destruct Hc as [I | [I | [I | I]]].
  - left. exact (block_of_keep _ KS BS wbits t fed c t' I Hs Hd).
  - right; left. exact (block_of_keep _ KH BH wbits t fed c t' I Hs Hd).
  - right; right; left. exact (block_of_keep _ KR BR wbits t fed c t' I Hs Hd).
  - right; right; right. exact (block_of_keep _ KL BL wbits t fed c t' I Hs Hd).
Qed.

(** Where a class-free form lands: the class of the new configuration. *)
Lemma all_entry : forall wbits t fed, (wbits = 15 \/ wbits = 31) ->
  (m3_fresh wbits t fed \/ m3_bndm wbits t fed) -> m3_side t ->
  0 <= dg_level (d_cfg t) <= 9 -> 0 <= dg_strategy (d_cfg t) <= Z_FIXED -> m3_cls wbits t fed.
Proof.
  intros wbits t fed Hw H Hs Hl Hg.
  destruct PS as (_ & _ & _ & _ & _ & ES). destruct PH as (_ & _ & _ & _ & _ & EH).
  destruct PR as (_ & _ & _ & _ & _ & ER). destruct PL as (_ & _ & _ & _ & _ & EL).
  destruct (cfg_cover (d_cfg t) Hl Hg) as [C | [C | [C | C]]].
  - left. exact (ES wbits t fed Hw H Hs C).
  - right; left. exact (EH wbits t fed Hw H Hs C).
  - right; right; left. exact (ER wbits t fed Hw H Hs C).
  - right; right; right. exact (EL wbits t fed Hw H Hs C).
Qed.

Lemma all_pk : PK m3_all.
Proof.
  intros wbits t fed lv sg (Hw & Hs & Hc) Hlv Hsg Hpc.
  assert (Hr : 0 <= dg_level (d_cfg (params_set lv sg t)) <= 9 /\
               0 <= dg_strategy (d_cfg (params_set lv sg t)) <= Z_FIXED) by exact (ps_cfg_ranges lv sg t Hlv Hsg).
  destruct Hr as [Hl' Hg'].
  (* one class at a time: its exit, then the class-free form's entry *)
  assert (Go : forall inv cfg b, ClassPieces inv cfg b -> inv wbits t fed ->
            (forall u, inv wbits u fed -> m3_cls wbits u fed) -> m3_all wbits (params_set lv sg t) fed).
  { intros inv cfg b (_ & _ & _ & X & B & _) I Inj.
    assert (Hs' : m3_side (params_set lv sg t)) by exact (side_params lv sg t Hs (B wbits t fed lv sg I Hs Hpc)).
    split; [exact Hw|]. split; [exact Hs'|].
    destruct (X wbits t fed lv sg I Hs Hlv Hsg Hpc) as [I' | F].
    - exact (Inj _ I').
    - exact (all_entry wbits _ fed Hw F Hs' Hl' Hg'). }
  destruct Hc as [I | [I | [I | I]]].
  - exact (Go invS cfg_S m1_sf0_b PS I (fun u J => or_introl J)).
  - exact (Go invH cfg_H _ PH I (fun u J => or_intror (or_introl J))).
  - exact (Go invR cfg_R _ PR I (fun u J => or_intror (or_intror (or_introl J)))).
  - exact (Go invL cfg_L m1_l0_b PL I (fun u J => or_intror (or_intror (or_intror J)))).
Qed.

(** J2-M3: deflateParams at any arguments, between any M2 calls, in a session of any configuration. *)
Theorem m3_face_all : M1_end -> M3_face.
Proof.
  intros He. exact (m3_face_of m3_all m1_ended all_start all_keep all_block all_pk He).
Qed.

End All.
