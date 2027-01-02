(*                               for        (piece             ,            ,    ,    ): the PROOFS of the     theme file
                                (         , md5                                 ) at the CONCRETE representation librepP of
   D17b/DP/Tr2/LibRepP.v (      md5         ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepWin_r2_proof.
   Form:          's LibRepDef_r2_proof. Section = Tr2/LibRepP's Section LibRepP (Variables + its ten Hypotheses, word for word)
   PLUS the 11-15 trep-level hypotheses the 11-15 discharge used (w2 D17b/DP/Sp/P_ibackO.v l.99-101 = P_ibackO_aux.v l.310-312):
   - WIN_GET : ZtLawsP.TREP_WIN_GET (w2 D17b/DP/ZtLawsP.v), WIN_SET : ZtLawsP.TREP_WIN_SET, WIN_TFP : ZtLawsP.TREP_WIN_TFP.
     In 11-15 they were stated over the concrete ZtRepP.trep / ZtRepP.tfp; Tr2/LibRepP leaves trep / tfp free, so here each is
     the ZtLawsP body over the Section's trep / tfp (same names), with ZtRepP's helpers from       D17b/DP/Tr2/Sp/ZtRepP
     (md5           sc_win_blk, win_bytes, zbytes) and ZtLawsP.ihdr_apart written out as its body. ZtLawsP is not built on r2.
   The 11-15 discharge (from the theme file's header):
   - LR_LBL_REL : LibRepP.lux_lbl_rel (P_ibackO.v l.307);
   - LR_WIN_GET : WIN_GET at LibRepP.lux_trep with sc_win_blk_appP / zbytes_winP (P_ibackO.v l.476-479) and the window bytes
     (ZtInvProjU.zt_win_bytes_of at lux_ztinv, l.541; here ztinv's WIN_BYTES conjunct directly);
   - LR_WIN_SET : P_ibackO_aux.lrx_win_updateP (l.350, with WIN_APARTP l.317 and slot_fp_dom24P l.405), ported below over
     Tr2/LibRepP, its frame premise from the theme's (lib_fp lies in LBL / lib_arena / dsl.c's 88 statics bytes).
   Local copies (   ), each with its 11-15                     , arr_slice_nat_mapP, zbytes_winP, sc_win_blk_appP,
   nodup_app_r24P, nodup_app_l24P, ids_app_ne24P, in_firstn24P, pay_ne_win24P, WIN_APARTP, lrx_win_updateP, slot_fp_dom24P.
   Print Assumptions LR_LBL_REL_ok / LR_WIN_GET_ok / LR_WIN_SET_ok: kernel primitives only (see the .DONE note). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD ZLiftFacts LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepWin_r2.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(**       Tr2/Sp/PA_fr_lib.In_lib_arena (11-15 P_fr_lib.v:126) *)
Lemma In_lib_arena : forall (b : block) LA, In b (lib_arena LA) -> In b LA.
Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

(** 11-15 P_ibackO_aux.v l.152 *)
Lemma arr_slice_nat_mapP : forall {A} (a : parr A) n ofs,
  arr_slice_nat a ofs n = map (fun i => arr_get a (ofs + Z.of_nat i)) (seq 0 n).
Proof.
  intros A a n. induction n as [|n IH]; intros ofs; [reflexivity|].
  cbn [arr_slice_nat seq map]. rewrite Z.add_0_r. f_equal. rewrite IH, <- seq_shift, map_map.
  apply map_ext. intros i. f_equal. lia.
Qed.

(** 11-15 P_ibackO_aux.v l.160 (ZiBackStmtDP.WIN_P written as Z.of_N SC_WIN, as the theme file states the window) *)
Lemma zbytes_winP : forall t, ZtRepP.zbytes (ZtRepP.win_bytes t)
  = CB (Z.to_nat (Z.of_N SC_WIN)) (to_bytes (arr_slice (zt_win t) 0 (Z.of_N SC_WIN))).
Proof.
  intros t. unfold ZtRepP.zbytes, ZtRepP.win_bytes, arr_slice, to_bytes. rewrite arr_slice_nat_mapP.
  replace (Z.to_nat (Z.of_N SC_WIN)) with (N.to_nat SC_WIN) by lia.
  rewrite length_map, length_seq. f_equal; try (rewrite map_map; apply map_ext; intros i; reflexivity).
Qed.

(** 11-15 P_ibackO_aux.v l.171 *)
Lemma sc_win_blk_appP : forall (LA0 : list block) b4 b3 b2 b1, ZtRepP.sc_win_blk (LA0 ++ [b4; b3; b2; b1]) = Some b4.
Proof.
  intros. unfold ZtRepP.sc_win_blk. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 4)%nat with (length LA0) by lia. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

(** 11-15 P_ibackO_aux.v l.262-290 *)
Lemma nodup_app_r24P : forall {A} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof. intros A l1 l2. induction l1 as [|x l1 IH]; intros ND; [exact ND|]. inversion ND; subst. exact (IH ltac:(assumption)). Qed.
Lemma nodup_app_l24P : forall {A} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l1.
Proof.
  intros A l1 l2. induction l1 as [|x l1 IH]; intros ND; [constructor|]. inversion ND as [|y l Hn ND']; subst.
  constructor; [intros Hx; apply Hn; apply in_or_app; left; exact Hx | exact (IH ND')].
Qed.
Lemma ids_app_ne24P : forall (A B : list block) x y, List.NoDup (map blk_id (A ++ B)) -> In x A -> In y B -> blk_id x <> blk_id y.
Proof.
  induction A as [|a A IH]; intros B x y ND Hx Hy E; [destruct Hx|]. cbn [map app] in ND. inversion ND as [|z l Hn ND']; subst.
  destruct Hx as [<-|Hx].
  - apply Hn. rewrite E. apply in_map. apply in_or_app. right. exact Hy.
  - exact (IH B x y ND' Hx Hy E).
Qed.
Lemma in_firstn24P : forall {A} n (l : list A) x, In x (firstn n l) -> In x l.
Proof. intros A n l x H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H. Qed.
Lemma pay_ne_win24P : forall (LA : list block) pb b, List.NoDup (map blk_id LA) ->
  In pb (firstn (length LA - 4) LA) -> nth_error LA (length LA - 4) = Some b -> blk_id pb <> blk_id b.
Proof.
  intros LA pb b ND Hin Hb E. apply In_nth_error in Hin. destruct Hin as (j & Hj).
  rewrite nth_error_firstn in Hj. destruct (Nat.ltb_spec j (length LA - 4)) as [Lj|Lj]; [| discriminate Hj].
  assert (Ej : nth_error (map blk_id LA) j = Some (blk_id pb)) by (rewrite nth_error_map, Hj; reflexivity).
  assert (Ek : nth_error (map blk_id LA) (length LA - 4) = Some (blk_id b)) by (rewrite nth_error_map, Hb; reflexivity).
  assert (Hk : (j < length (map blk_id LA))%nat) by (rewrite length_map; lia).
  pose proof (proj1 (NoDup_nth_error _) ND j (length LA - 4)%nat Hk ltac:(rewrite Ej, Ek, E; reflexivity)) as X. lia.
Qed.

Section LibRepWinProof.
  Context {rc : runConstT}.
  (** Tr2/LibRepP.v Section LibRepP's Variables and Hypotheses, word for word *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegs m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.
  (** 11-15 P_ibackO.v l.99-101: ZtLawsP.TREP_WIN_GET / TREP_WIN_SET / TREP_WIN_TFP (w2 D17b/DP/ZtLawsP.v), over this Section's
      trep / tfp; ZtLawsP.ihdr_apart LA written out *)
  Hypothesis WIN_GET : forall m t LA HA, trep m t LA HA ->
    exists b, ZtRepP.sc_win_blk LA = Some b /\ rw_cells psegs m (blk_addr b + 16) [ZtRepP.zbytes (ZtRepP.win_bytes t)].
  Hypothesis WIN_SET : forall (m m' : mem) t LA HA b w, trep m t LA HA ->
    (forall a, in_block (lib_arena LA) a -> ~ ihdr_range a) -> ZtRepP.sc_win_blk LA = Some b ->
    rw_cells psegs m' (blk_addr b + 16) [ZtRepP.zbytes (ZtRepP.win_bytes (zt_set_win t w))] ->
    (forall a, tfp t LA HA a -> ~ (blk_addr b + 16 <= a < blk_addr b + 16 + Z.of_N SC_WIN) -> m' (wa a) = m (wa a)) ->
    trep m' (zt_set_win t w) LA HA.
  Hypothesis WIN_TFP : forall t w LA HA a, tfp (zt_set_win t w) LA HA a <-> tfp t LA HA a.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  Ltac zlen24P := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

  (** 11-15 P_ibackO_aux.v l.317 WIN_APARTP: no slot's footprint meets sc_win's payload *)
  Lemma WIN_APARTP : forall st LB m d ps LA LBL HA i a b,
      RHEAP st (LB ++ LA ++ LBL) m -> LIBX m d ps LA LBL HA -> (i < 16)%nat -> ZtRepP.sc_win_blk LA = Some b ->
      16 + Z.of_N SC_WIN <= blk_size b ->
      slot_fp (bmap (d_blocks d) LBL) (nth i ps 0) (nth i (d_h d) h_empty) a -> ~ (blk_addr b + 16 <= a < blk_addr b + 16 + Z.of_N SC_WIN).
  Proof.
    intros st LB m d ps LA LBL HA i a b HP LRX Hi WB SZ Ha Hw.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (ND2 : List.NoDup (map blk_id (LA ++ LBL))) by (apply (nodup_app_r24P (map blk_id LB)); rewrite <- map_app; exact ND).
    assert (NDA : List.NoDup (map blk_id LA)) by (rewrite map_app in ND2; exact (nodup_app_l24P _ _ ND2)).
    assert (INb : In b LA) by (eapply nth_error_In; exact WB).
    assert (INb' : In b (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INb).
    assert (OWN : exists bl, In bl (LB ++ LA ++ LBL) /\ blk_id bl <> blk_id b /\ blk_addr bl <= a < blk_addr bl + blk_size bl).
    { pose proof (lux_slot_rep LRX) as SL. destruct (SL i Hi) as (_ & _ & R). unfold slot_fp in Ha.
      assert (PAY : forall pv n, in_lib_arena LA pv n -> pv <= a < pv + n ->
                      exists bl, In bl (LB ++ LA ++ LBL) /\ blk_id bl <> blk_id b /\ blk_addr bl <= a < blk_addr bl + blk_size bl).
      { intros pv n (pb & Hpb & Epv & Hn) Hr. unfold pay_arena in Hpb. exists pb.
        split; [apply in_or_app; right; apply in_or_app; left; exact (in_firstn24P _ _ _ Hpb)|].
        split; [exact (pay_ne_win24P LA pb b NDA Hpb WB) | lia]. }
      assert (LIB : in_block LBL a ->
                    exists bl, In bl (LB ++ LA ++ LBL) /\ blk_id bl <> blk_id b /\ blk_addr bl <= a < blk_addr bl + blk_size bl).
      { intros (bl & Hbl & Rbl). exists bl. split; [apply in_or_app; right; apply in_or_app; right; exact Hbl|].
        split; [intros E; exact (ids_app_ne24P LA LBL b bl ND2 INb Hbl (eq_sym E)) | exact Rbl]. }
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st']|]; [ | | | | destruct Ha].
      - destruct R as (_ & _ & IA). exact (PAY _ _ IA Ha).
      - destruct R as (_ & _ & IA). exact (PAY _ _ IA Ha).
      - destruct R as [IA _]. destruct Ha as [Ha|Ha]; [exact (PAY _ _ IA Ha) | exact (LIB (fp_blks_in_block _ _ _ _ Ha))].
      - destruct R as [IA _]. destruct Ha as [Ha|Ha]; [exact (PAY _ _ IA Ha) | exact (LIB (fp_blks_in_block _ _ _ _ Ha))]. }
    destruct OWN as (bl & INl & NE & Ra).
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INl INb' NE); lia.
  Qed.

  (** 11-15 P_ibackO_aux.v l.350 lrx_win_updateP: a new window, from the window's cells and a frame of the rest of the
      library's footprint *)
  Lemma lrx_win_updateP : forall stH LB m m' (d : DS) ps LA LBL HA (w : arr) b,
    RHEAP stH (LB ++ LA ++ LBL) m -> 16 + Z.of_N SC_WIN <= blk_size b ->
    LIBX m d ps LA LBL HA -> ZtRepP.sc_win_blk LA = Some b -> (forall a, in_block (lib_arena LA) a -> ~ ihdr_range a) ->
    (forall a, blk_addr b + 16 <= a < blk_addr b + 16 + Z.of_N SC_WIN -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
    rw_cells psegs m' (blk_addr b + 16) [ZtRepP.zbytes (ZtRepP.win_bytes (zt_set_win (d_t d) w))] ->
    (forall a, lib_fp tfp d ps LA LBL HA a -> ~ (blk_addr b + 16 <= a < blk_addr b + 16 + Z.of_N SC_WIN) ->
       m' (wa a) = m (wa a)) ->
    arr_len w = Z.of_N SC_WIN -> (forall j, 0 <= arr_get w j < 256) ->
    LIBX m' (sd_t d (zt_set_win (d_t d) w)) ps LA LBL HA.
  Proof.
    intros stH LB m m' d ps LA LBL HA w b HP SZ LRX WB IA WST WC AG WL WG.
    pose proof LRX as LRX0.
    pose proof (lux_statics40 LRX) as (cs & CS & STC). pose proof (lux_fa_ready LRX) as FAR.
    pose proof (lux_trep LRX) as TR. pose proof (lux_slot_rep LRX) as SL. pose proof (lux_lbl_rel LRX) as LR.
    pose proof (lux_perm LRX) as PM. pose proof (lux_strm_tfp LRX) as AP. pose proof (lux_la4 LRX) as L3.
    pose proof (lux_h16 LRX) as LH.
    assert (AGS : forall x, PDSL_STATICS <= x < PDSL_STATICS + 40 -> m' (wa x) = m (wa x)).
    { intros x Hx. apply AG; [left; lia|]. intros Hw. apply (WST x Hw). lia. }
    split.
    { split.
      - exists cs. split; [exact CS|]. eapply rw_cells_agree; [exact STC|]. intros x Hx. apply AGS. rewrite CS in Hx. cbn in Hx. lia.
      - unfold fa_ready1 in *. eapply rw_cells_agree; [exact FAR|]. intros x Hx. apply AGS. cbn in Hx. lia. }
    split.
    { split.
      - cbn [d_t sd_t]. eapply WIN_SET; [exact TR| exact IA| exact WB| exact WC|].
        intros a Ha Hw. apply AG; [right; left; exact Ha| exact Hw].
      - intros i Hi. cbn [d_h d_blocks sd_t]. pose proof (SL i Hi) as SR. unfold slot_rep in *.
        assert (AGi : forall a, slot_fp (bmap (d_blocks d) LBL) (nth i ps 0) (nth i (d_h d) h_empty) a -> m' (wa a) = m (wa a)).
        { intros a Ha. apply AG; [right; right; exists i; split; [exact Hi| exact Ha]|].
          exact (WIN_APARTP stH LB m d ps LA LBL HA i a b HP LRX0 Hi WB SZ Ha). }
        unfold slot_fp in AGi.
        destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; destruct SR as (SK & SH & SR); (split; [exact SK|]); (split; [exact SH|]).
        + destruct SR as (SN & SB & SI). split; [exact SN|]. split; [| exact SI].
          eapply bytes_at_agree; [exact SB|]. intros x Hx. apply AGi. rewrite length_to_bytes in Hx. unfold zlength. lia.
        + destruct SR as (SN & SB & SI). split; [exact SN|]. split; [| exact SI].
          eapply bytes_at_agree; [exact SB|]. intros x Hx. apply AGi. rewrite length_to_bytes in Hx. unfold zlength. lia.
        + destruct SR as (SI & SR). split; [exact SI|]. eapply srep_def_frame; [exact SR|]. intros a Ha. apply AGi. exact Ha.
        + destruct SR as (SI & SR). split; [exact SI|]. eapply srep_inf_frame; [exact SR|]. intros a Ha. apply AGi. exact Ha.
        + exact SR. }
    split; [exact LR|]. split; [exact PM|].
    split.
    { intros i a Hi HL Fa Ta. cbn [d_t sd_t] in Ta. apply (proj1 (WIN_TFP (d_t d) w LA HA a)) in Ta. exact (AP i a Hi HL Fa Ta). }
    split; [exact L3|]. split; [exact LH|]. split; [exact (lux_ps16 LRX)|].
    split; [change (slot_words_apart (d_h d) ps); eapply lux_words_apart; exact LRX|].
    split; [exact (ztinv_set_win d w ltac:(eapply lux_ztinv; exact LRX) WL WG)|].
    split.
    { intros i a bs Hi HB Fa Ta. cbn [d_t sd_t] in Ta. apply (proj1 (WIN_TFP (d_t d) w LA HA a)) in Ta.
      exact (lux_bytes_tfp LRX i a bs Hi HB Fa Ta). }
    exact (lux_def_blk LRX).
  Qed.

  (** 11-15 P_ibackO_aux.v l.405 slot_fp_dom24P: a slot's footprint lies in the library's domain *)
  Lemma slot_fp_dom24P : forall m (d : DS) ps LA LBL HA j a,
    LIBX m d ps LA LBL HA -> (j < 16)%nat -> slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
    (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).
  Proof.
    intros m d ps LA LBL HA j a LRX Hj FP. pose proof (lux_slot_rep LRX) as SL. pose proof (SL j Hj) as (_ & _ & SR). unfold slot_fp in FP.
    destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z ist]|]; [| | | | destruct FP].
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (pay_arena_sub _ _ Hb)|]. zlen24P. pose proof (Nat2Z.is_nonneg (length bs)). lia.
    - destruct SR as (_ & _ & blk & Hb & E & SZ). right. exists blk. split; [exact (pay_arena_sub _ _ Hb)|]. zlen24P. pose proof (Nat2Z.is_nonneg (length bs)). lia.
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
    - destruct SR as [(blk & Hb & E & SZ) _]. destruct FP as [FP|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + right. exists blk. split; [exact (pay_arena_sub _ _ Hb)|]. unfold fp_strm in FP. change (Z.of_N SIZEOF_z_stream) with 112 in *. lia.
      + left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
  Qed.

  (** LR_LBL_REL at librepP (11-15 P_ibackO.v l.307: LibRepP.lux_lbl_rel) *)
  Theorem LR_LBL_REL_ok : LR_LBL_REL_stmt LIB.
  Proof. intros m d ps LA LBL [HA LX]. exact (lux_lbl_rel LX). Qed.

  (** LR_WIN_GET at librepP (11-15 P_ibackO.v l.476-479 and l.541) *)
  Theorem LR_WIN_GET_ok : LR_WIN_GET_stmt LIB.
  Proof.
    intros m d ps LA LBL LA0 p4 A4 b3 b2 b1 [HA LX] ELA.
    destruct (WIN_GET _ _ _ _ (lux_trep LX)) as (bw & BW & WIN).
    rewrite ELA, sc_win_blk_appP in BW. injection BW as <-. cbn [blk_addr fst snd] in WIN.
    rewrite zbytes_winP in WIN.
    pose proof (lux_ztinv srep_def srep_inf trep tfp m d ps LA LBL HA LX) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & WBY & _).
    destruct WBY as [WL WB].
    split; [exact WIN|]. split; [exact WL| exact WB].
  Qed.

  (** LR_WIN_SET at librepP (11-15 P_ibackO.v l.695-708: lrx_win_updateP, its frame from the theme's) *)
  Theorem LR_WIN_SET_ok : LR_WIN_SET_stmt LIB.
  Proof.
    intros stH LB m m' d ps LA LBL LA0 p4 A4 b3 b2 b1 w [HA LX] HP ELA ABO AG WC WL WG.
    exists HA. pose proof ATOP_lo as AL.
    assert (IN4 : In (p4, A4, 32784) (LB ++ LA ++ LBL)).
    { apply in_or_app. right. apply in_or_app. left. rewrite ELA. apply in_or_app. right. left. reflexivity. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN4) as (Q1 & Q2 & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
    eapply (lrx_win_updateP stH LB m m' d ps LA LBL HA w (p4, A4, 32784)).
    - exact HP.
    - cbn [blk_size snd]. change (Z.of_N SC_WIN) with 32768. lia.
    - exact LX.
    - rewrite ELA. apply sc_win_blk_appP.
    - (* ihdr_apart from the heap's block ranges *)
      intros a (b0 & Hb0 & Hr0) IH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0))
        as (Q1' & Q2' & Q3' & Q4' & Q5').
      unfold ihdr_range, PDSL_STATICS in IH. lia.
    - intros a Ha. cbn [blk_addr fst snd] in Ha. change (Z.of_N SC_WIN) with 32768 in Ha. unfold PDSL_STATICS. lia.
    - cbn [blk_addr fst snd]. rewrite zbytes_winP. exact WC.
    - (* lib_fp lies in LBL, lib_arena or dsl.c's 88 statics bytes *)
      intros a Ha NW. cbn [blk_addr fst snd] in NW. apply AG; [| exact NW].
      destruct Ha as [Ha|[Ha|(j & Hj & FPj)]].
      + right. right. lia.
      + destruct (trep_fp _ _ _ _ _ (lux_trep LX) Ha) as [IH|IB]; [right; right; unfold ihdr_range in IH; lia| right; left; exact IB].
      + destruct (slot_fp_dom24P m d ps LA LBL HA j a LX Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
        * left. exists b0. split; [exact Hb0| exact R0].
        * right. left. exists b0. split; [exact Hb0| lia].
    - exact WL.
    - exact WG.
  Qed.
End LibRepWinProof.
