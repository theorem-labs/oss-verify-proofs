(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                (md5         ) with the patch list                          (1 patches). ONE proof site differs from the 1.4 template: where the template opens bm_put as an existential, this text has the 1.3.1-form edition's two lines (                                                        l.153-154; read beside the template with diff -U0: two hunks, this one and whave's offset, which stays the 1.4 one). No statement changes. The first staged twin was red at its first build, tag b3r4. *)
(* ZIB_A, A-CB (g-residue,           ): out()'s writes over the walk's relation on the dsl ASan image. ROOM with a
   full window: whave = wsize (state+64), then out()'s run (IbCb6a.ib_out_run) changes its ra slot and the ctx's out()
   cells; the walk state becomes room_w's with the new out() state. Stated for IBMEM of the state with frame 288's put
   (bput), as STORED's copy loop keeps it (put lives in s2 there). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Out.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  (* ib_rd_swo's ranges are among ib_rd's *)
  Lemma ib_rd_swo_rd : forall a n, ib_rd_swo v a n -> ib_rd v a n.
  Proof.
    intros a n H. unfold ib_rd_swo, ib_rd in *.
    destruct H as [H|[[]|[H|[[]|[H|[[]|H]]]]]].
    - left. lia.
    - right; right; left. lia.
    - right; right; right; right; left. lia.
    - do 6 right. exact H.
  Qed.

  (* every range of ib_rd_swo is apart from out()'s ctx cells *)
  Lemma ib_rd_swo_ctx : forall a n, ib_rd_swo v a n -> disj_franges [(CP + 16, 20); (CP + 40, 8)] a n.
  Proof.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (bx_o_C v C) as OC. pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    intros a n Hrd x Hx Hin. cbn [in_franges] in Hin.
    assert (Hc : CP <= x < CP + 48) by (destruct Hin as [Hin|[Hin|[]]]; lia).
    unfold ib_rd_swo in Hrd.
    destruct Hrd as [H|[[]|[H|[[]|[H|[[]|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + exact (proj1 (proj2 (bx_d_sC v C x Hc)) ltac:(lia)).
    + pose proof (bx_d_ZC v C) as DZC0. lia.
    + destruct H as [H|[]]. destruct Hin as [Hin|[Hin|[]]]; lia.
    + pose proof (bx_d_IC v C) as DIC0. lia.
    + pose proof (bx_d_NC' v C) as DNC0. lia.
    + lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len).
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in CP 48 P len x Am_P AmP HL Hc Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) IB_NFR CP 48 (bc_NF v + 32) Am_N Am_P ltac:(unfold IB_NFR; lia)). lia.
  Qed.

  (** ROOM's flush: whave = wsize, then out()'s run; IBMEM for room_w's state with the new out() state *)
  Lemma ibmem_room : forall (b : ibst) (p0 I0 : Z) (M M2 : word -> option byte) (o' : ZArmsGen.ib_outst),
    IBMEM v (bput b p0) I0 M -> 0 <= is_wsize (w_s (b_w b)) < 2 ^ 31 ->
    (forall x : word, wbytes M (zw (S + 76)) (Z_to_le_bytes 4 (is_wsize (w_s (b_w b)))) x <> None -> M2 x <> None) ->
    (forall x : word, ~ (bc_CSP v - 8 <= bv_unsigned x < bc_CSP v) -> ~ (CP + 16 <= bv_unsigned x < CP + 36) ->
       ~ (CP + 40 <= bv_unsigned x < CP + 48) ->
       M2 x = wbytes M (zw (S + 76)) (Z_to_le_bytes 4 (is_wsize (w_s (b_w b)))) x) ->
    cell s6a_segs M2 (CP + 16) 8 (ZArmsGen.ibo_total o') -> cell s6a_segs M2 (CP + 24) 8 (ZArmsGen.ibo_calls o') ->
    cell s6a_segs M2 (CP + 32) 4 (ZArmsGen.ibo_stopped o') -> cell s6a_segs M2 (CP + 40) 8 (ZArmsGen.ibo_h o') ->
    IBMEM v (bput (mkB (room_w (b_w b)) (b_i b) o') p0) I0 M2.
  Proof.
    intros b p0 I0 M M2 o' HM Hws HG2 HE Ct Cc Cs Ch.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    assert (CST : IB_CSTK = 16384) by reflexivity.
    set (ws := is_wsize (w_s (b_w b))) in *.
    set (M1 := wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) in *.
    set (F := [(S + 76, 4); (bc_CSP v - 8, 8); (CP + 16, 20); (CP + 40, 8)]).
    assert (HA : agree_out F M M2).
    { intros x Hx. subst F. cbn [in_franges] in Hx. rewrite HE by lia. subst M1.
      apply wbytes_inside; rewrite ?length_Z_to_le_bytes; zl. }
    assert (A1 : agree_out [(bc_CSP v - 8, 8); (CP + 16, 20); (CP + 40, 8)] M1 M2).
    { intros x Hx. cbn [in_franges] in Hx. apply HE; lia. }
    assert (HG : forall x : word, M x <> None -> M2 x <> None) by (intros x Hx; apply HG2; subst M1; apply wbytes_grows, Hx).
    (* the old IBMEM's cells outside F *)
    assert (DjF : forall a n, (forall x, a <= x < a + n -> ~ (S + 76 <= x < S + 80) /\ ~ (bc_CSP v - 8 <= x < bc_CSP v)
                                                       /\ ~ (CP + 16 <= x < CP + 36) /\ ~ (CP + 40 <= x < CP + 48)) ->
                    disj_franges F a n).
    { intros a n H x Hx Hin. subst F. cbn [in_franges] in Hin. destruct (H x Hx) as (H1 & H2 & H3 & H4). lia. }
    (* the room state over M1: the old state block and window, whave = wsize *)
    pose proof (ibmem_sf v _ I0 M HM) as SF0. cbn [bput setput bset_w b_w w_s wset_r] in SF0.
    destruct SF0 as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    pose proof (bx_d_SW v C) as DSW.
    assert (SF1 : ib_sfields v (w_s (setput (room_w (b_w b)) p0)) M1).
    { cbn [setput room_w w_s wset_r]. unfold ib_sfields.
      cbn [iset_whave is_mode is_last is_wsize is_whave is_window is_lencode is_distcode is_lenbits is_distbits].
      split; [subst M1; cthru|]. split; [subst M1; cthru|]. split; [subst M1; cthru|]. split; [subst M1; cthru|].
      split; [subst M1; cthru|].
      split; [subst M1; apply cells_write_other; [exact Swin | ..]; rewrite ?length_Z_to_le_bytes; zl|].
      split.
      { intros Hm. destruct (Stabs Hm) as (T1 & T2 & T3 & T4 & T5).
        split; [subst M1; cthru|]. split; [subst M1; cthru|]. split; [subst M1; cthru|]. split; [subst M1; cthru|].
        intros o Ho. subst M1. apply cells_write_other; [exact (T5 o Ho) | ..]; rewrite ?length_Z_to_le_bytes; zl. }
      apply (ibarrs_same v (iset_whave (w_s (b_w b)) ws)); [reflexivity .. |].
      subst M1. apply ibarrs_wbytes; [lia | lia | lia | rewrite length_Z_to_le_bytes; cbn; lia
                                     | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia
                                     | exact Sarrs]. }
    change (bput (mkB (room_w (b_w b)) (b_i b) o') p0) with (mkB (setput (room_w (b_w b)) p0) (b_i b) o').
    apply (ibmem_gen4 v (bput b p0) (setput (room_w (b_w b)) p0) (b_i b) o' I0 I0 M M2 F C HM HA HG).
    - apply (mem_inv_agree F M M2 HA); [| exact (bm_inv _ _ _ _ HM)].
      intros x Hx. subst F. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[]]]]];
        [apply (bm_map_S _ _ _ _ HM) | apply (bm_map_cs _ _ _ _ HM) | apply (bm_map_C _ _ _ _ HM)
        | apply (bm_map_C _ _ _ _ HM)]; lia.
    - intros a n H. subst F.
      intros x Hx Hin. cbn [in_franges] in Hin.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
      + (* zlib 1.4 (unit-d           ): whave at S + 76 (1.3.1: S + 64) *)
        pose proof (ib_rd_sw_S v C 76 4 a n ltac:(lia) ltac:(lia) ltac:(unfold ib_rd_swo, ib_rd_sw in *; tauto) x Hx)
          as Hd. apply Hd. cbn [in_franges]. left. exact Hin.
      + pose proof (ib_rd_cstk v C a n (ib_rd_swo_rd a n H) x Hx) as Hd. apply Hd. unfold StackA.stk_out.
        cbn [in_franges]. left. lia.
      + apply (ib_rd_swo_ctx a n H x Hx). cbn [in_franges]. left. exact Hin.
      + apply (ib_rd_swo_ctx a n H x Hx). cbn [in_franges]. right; left. exact Hin.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. subst F. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
      + apply (no_shadow_in S 7176 (bc_CSP v - IB_CSTK) IB_CSTK y Am_S Am_C ltac:(lia)); [lia | exact Hy].
      + apply (no_shadow_in (bc_CSP v - IB_CSTK) IB_CSTK (bc_CSP v - IB_CSTK) IB_CSTK y Am_C Am_C ltac:(lia));
          [lia | exact Hy].
      + apply (no_shadow_in CP 48 (bc_CSP v - IB_CSTK) IB_CSTK y Am_P Am_C ltac:(lia)); [lia | exact Hy].
      + apply (no_shadow_in CP 48 (bc_CSP v - IB_CSTK) IB_CSTK y Am_P Am_C ltac:(lia)); [lia | exact Hy].
    - apply (sf_agree v _ M1 M2 _ C SF1 A1).
      intros a n H x Hx Hin. cbn [in_franges] in Hin.
      pose proof (bx_d_SC v C) as DSC0. pose proof (bx_d_CW v C) as DCW0.
      destruct H as [H|H].
      * pose proof (proj1 (bx_d_sS v C x ltac:(lia))) as N1. destruct Hin as [Hin|[Hin|[Hin|[]]]]; lia.
      * pose proof (proj1 (bx_d_sW v C x ltac:(lia))) as N1. destruct Hin as [Hin|[Hin|[Hin|[]]]]; lia.
    - (* BOTH (b3 draft): put is an exact frame cell (FA + 328: IbCtx6a's bm_put), the 1.3.1 form *)
      cbn [setput w_r wset_r irset_put ir_put].
      eapply cell_agree_out; [exact HA | | lia | zl | exact (bm_put _ _ _ _ HM)].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      pose proof (bx_d_fC v C) as DfC.
      split; [intros H; exact (proj1 (proj2 (bx_d_sS v C x ltac:(lia))) ltac:(lia))|].
      split; [unfold IB_CSTK in *; lia|].
      split; intros H; exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(lia)).
    - cbn [setput room_w w_r wset_r irset_put irset_left ir_next].
      eapply cell_agree_out; [exact HA | | lia | zl | exact (bm_next _ _ _ _ HM)].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      pose proof (bx_d_NC v C) as DNC. unfold IB_NFR, IB_CSTK in *.
      split; [intros H; exact (proj2 (proj2 (bx_d_sS v C x ltac:(lia))) ltac:(unfold IB_NFR; lia))|].
      split; [lia|].
      split; intros H; exact (proj2 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(unfold IB_NFR; lia)).
    - cbn [setput room_w w_r w_c wset_r irset_put irset_left ir_next ir_have].
      pose proof (bm_in _ _ _ _ HM) as Cin. pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr).
      cbn [bput setput bset_w b_w w_r w_c wset_r irset_put ir_next ir_have] in Cin, Hh0, Hr.
      pose proof (bx_d_IS v C) as DIS0. pose proof (bx_d_NS v C) as DNS0. pose proof (bx_d_IC v C) as DIC0. pose proof (bx_d_NC' v C) as DNC0.
      destruct Hr as [Hr | [Hr | Hr]].
      + intros i Hi. rewrite Hr in Hi. lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx.
        split; [lia|]. split; [intros H0; apply (proj1 (bx_d_sN v C x ltac:(lia))); unfold IB_CSTK in *; lia|]. split; lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx.
        split; [lia|]. split; [intros H0; apply (proj1 (bx_d_sI v C x ltac:(lia))); unfold IB_CSTK in *; lia|]. split; lia.
    - cbn [setput room_w w_r wset_r irset_put irset_left ir_next ir_have].
      pose proof (bm_inrng _ _ _ _ HM) as Hr. cbn [bput setput bset_w b_w w_r wset_r irset_put ir_next ir_have] in Hr.
      exact Hr.
    - destruct (bm_ctx _ _ _ _ HM) as (_ & C8 & _).
      eapply cell_agree_out; [exact HA | | lia | zl | exact C8].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. pose proof (bx_d_SC v C) as DSC0.
      split; [lia|]. split; [intros H0; apply (proj1 (bx_d_sC v C x ltac:(lia))); unfold IB_CSTK in *; lia|]. split; lia.
    - destruct (bm_ctx _ _ _ _ HM) as (_ & _ & C12 & _).
      eapply cell_agree_out; [exact HA | | lia | zl | exact C12].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. pose proof (bx_d_SC v C) as DSC0.
      split; [lia|]. split; [intros H0; apply (proj1 (bx_d_sC v C x ltac:(lia))); unfold IB_CSTK in *; lia|]. split; lia.
    - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
      pose proof (bx_d_IS v C) as DIS0. pose proof (bx_d_IC v C) as DIC0.
      eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Hc].
      apply DjF. intros x Hx. split; [lia|]. split; [intros H0; apply (proj1 (bx_d_sI v C x ltac:(lia))); unfold IB_CSTK in *; lia|]. split; lia.
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma.
      pose proof (bx_d_ZS v C) as DZS0. pose proof (bx_d_ZC v C) as DZC0.
      eapply cell_agree_out; [exact HA | | lia | zl | exact Cm].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      split; [lia|]. split; [intros H0; apply (proj1 (bx_d_sZ v C x ltac:(lia))); unfold IB_CSTK in *; lia|]. split; lia.
    - exact Ct.
    - exact Cc.
    - exact Cs.
    - exact Ch.
  Qed.
End Out.
End FXG.
