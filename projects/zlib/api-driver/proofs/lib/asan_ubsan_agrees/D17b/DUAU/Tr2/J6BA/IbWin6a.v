(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                (md5         ) with the patch list                          (1 patches). ONE proof site differs from the 1.4 template: where the template opens bm_put as an existential, this text has the 1.3.1-form edition's two lines (                                                        l.220-221; diff -U0 against the template: this one hunk). No statement changes. *)
(* ZIB_A, arm group Stored (g-residue,           ): the walk's relation across STORED's copy on the dsl ASan image (the
   twin of             's ibmem_win / ibmem_nx / ibmem_sfree). Three steps, in the order the code makes them:
   __asan_memcpy(W + d, next, n) (Callee6a r3: memory as wbytes at the window, but in the callee's 4 KiB stack window,
   whose stk_shz0 it gives back) gives the model's window the blit; the store of next + k at `next`'s slot moves next /
   have by k; the store of length at state+92 gives the model's length. The window is taken above the image
   (ibctx r6's bx_o_W,                 ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the window's bytes [d, d + n) take the source's, the rest keep theirs (as J6BP/IbMem6p) *)
Lemma blit_get_in : forall (dst src : arr) d so n i, 0 <= d <= i -> i < d + n -> d + n <= arr_len dst ->
  arr_get (arr_blit dst d src so n) i = arr_get src (so + (i - d)).
Proof.
  intros dst src d so n i H1 H2 H3. rewrite arr_get_blit. unfold arr_inb.
  rewrite (proj2 (Z.leb_le d i)), (proj2 (Z.ltb_lt i (d + Z.max 0 n))), (proj2 (Z.leb_le 0 i)),
    (proj2 (Z.ltb_lt i (arr_len dst))) by lia. reflexivity.
Qed.

Lemma blit_get_out : forall (dst src : arr) d so n i, 0 <= n -> i < d \/ d + n <= i ->
  arr_get (arr_blit dst d src so n) i = arr_get dst i.
Proof.
  intros dst src d so n i H1 H2. rewrite arr_get_blit.
  destruct H2 as [H2|H2].
  - rewrite (proj2 (Z.leb_gt d i)) by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_ge i (d + Z.max 0 n))) by lia. rewrite andb_false_r. reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Win.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation NF := (bc_NF v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation CSP := (bc_CSP v).
  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  (** ib_sfields for a model state that agrees on every field it reads but the window, after a change that misses the
      state block's cells it reads (state+92, length, is not one of them); the window's cells given anew *)
  Lemma sf_gen : forall (s s' : inflate_state) (M M' : word -> option byte) (F : franges),
    ib_sfields v s M -> agree_out F M M' ->
    (forall a n, (S + 8 <= a /\ a + n <= S + 16) \/ (S + 72 <= a /\ a + n <= S + 96)
                 \/ (S + 120 <= a /\ a + n <= S + 7164) -> disj_franges F a n) ->
    cells s6a_segs M' W 1 1 WN (arr_get (is_window s')) ->
    is_mode s' = is_mode s -> is_last s' = is_last s -> is_wsize s' = is_wsize s -> is_whave s' = is_whave s ->
    is_lencode s' = is_lencode s -> is_distcode s' = is_distcode s -> is_lenbits s' = is_lenbits s ->
    is_distbits s' = is_distbits s -> is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s ->
    is_wnext s' = is_wnext s -> is_sane s' = is_sane s ->
    ib_sfields v s' M'.
  Proof using C.
    intros s s' M M' F SF HA DJ Win E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    destruct SF as (Smode & Slast & Sws & Swh & Swp & _ & Stabs & Sarrs).
    unfold ib_sfields. rewrite E1, E2, E3, E4.
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Smode]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; left; zl | lia | zl | exact Slast]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; right; left; zl | lia | zl | exact Sws]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; right; left; zl | lia | zl | exact Swh]|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; right; left; zl | lia | zl | exact Swp]|].
    split; [exact Win|].
    split.
    { intros Hm. destruct (Stabs Hm) as (T1 & T2 & T3 & T4 & T5). rewrite E5, E6, E7, E8, E11.
      split; [eapply cell_agree_out; [exact HA | apply DJ; right; right; zl | lia | zl | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; right; right; zl | lia | zl | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; right; right; zl | lia | zl | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; right; right; zl | lia | zl | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DJ; right; right; lia | lia | lia | lia | exact (T5 o Ho)]. }
    destruct Sarrs as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    unfold ibarrs. rewrite E9, E10, E11, E12, E13.
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; right; right; lia | lia | lia | lia | exact Cl]|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; right; right; lia | lia | lia | lia | exact Cw]|].
    split; [eapply cells_agree_out; [exact HA | apply DJ; right; right; lia | lia | lia | lia | exact Cc]|].
    split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
    split; [eapply cell_agree_out; [exact HA | apply DJ; right; left; zl | lia | zl | exact Cn]|].
    eapply cell_agree_out; [exact HA | apply DJ; right; right; zl | lia | zl | exact Cs].
  Qed.

  (* ib_rd_sw's ranges are among ib_rd's *)
  Lemma ib_rd_sw_rd : forall a n, ib_rd_sw v a n -> ib_rd v a n.
  Proof.
    intros a n H. unfold ib_rd_sw, ib_rd in *.
    destruct H as [H|[[]|[H|[[]|[H|[[]|H]]]]]].
    - left. lia.
    - right; right; left. lia.
    - right; right; right; right; left. lia.
    - do 6 right. exact H.
  Qed.

  (** a store into the window misses every range of ib_rd_sw (the window is above the image) *)
  Lemma ib_rd_sw_W : forall o len a n, 0 <= o -> o + len <= WN -> ib_rd_sw v a n ->
    disj_franges [(W + o, len)] a n.
  Proof using C.
    intros o len a n Ho Hl Hrd. pose proof (bx_o_W v C) as WO.
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[[]|[H|[[]|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + exact (proj1 (proj2 (bx_d_sW v C x ltac:(lia))) ltac:(lia)).
    + pose proof (bx_d_ZW v C). lia.
    + pose proof (bx_d_CW v C). lia.
    + pose proof (bx_d_IW v C). lia.
    + pose proof (bx_d_NW v C). lia.
    + lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len' & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len').
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in W WN P len' x Am_W AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) IB_NFR W WN (bc_NF v + 32) Am_N Am_W ltac:(unfold IB_NFR; lia)). lia.
  Qed.

  (** __asan_memcpy(W + d, src, n): IBMEM for the model state with the blit, from Callee6a r3's post (memory as wbytes
      at the window but in the callee's 4 KiB stack window, its stk_shz0 back, growth, mem_inv) *)
  Lemma ibmem_wcpy : forall (b : ibst) (I0 : Z) (M M2 : word -> option byte) (d : Z) (bs : list byte) (src : arr)
                            (so : Z),
    IBMEM v b I0 M -> 0 <= d -> d + Z.of_nat (length bs) <= WN ->
    d + Z.of_nat (length bs) <= arr_len (is_window (w_s (b_w b))) ->
    (forall k, 0 <= k < Z.of_nat (length bs) -> bv_unsigned (nth (Z.to_nat k) bs (Z_to_bv 8 0)) = arr_get src (so + k)) ->
    agree_out (StackA.stk_out CSP Callee6a.AM_STK) (wbytes M (zw (W + d)) bs) M2 ->
    StackA.stk_shz0 s6a_segs M2 CSP Callee6a.AM_STK ->
    (forall x : word, M x <> None -> M2 x <> None) -> Mem.mem_inv s6a_segs M2 ->
    IBMEM v (bset_w b (wset_s (b_w b) (iset_window (w_s (b_w b))
                (arr_blit (is_window (w_s (b_w b))) d src so (Z.of_nat (length bs)))))) I0 M2.
  Proof using C.
    intros b I0 M M2 d bs src so HM Hd0 HdW Hdl Hsrc HA2 Hstk HG Hinv.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2, Csp1.
    unfold IB_CSTK in Am_C, CC'1. unfold IB_NFR in CNF2.
    remember (Z.of_nat (length bs)) as n eqn:En.
    assert (CSPm : CSP mod 8 = 0) by (clear - CC'3; Z.div_mod_to_equations; lia).
    set (F := (W + d, n) :: StackA.stk_out CSP Callee6a.AM_STK).
    assert (HA : agree_out F M M2).
    { intros x Hx. unfold F in Hx. cbn [in_franges] in Hx.
      rewrite (HA2 x ltac:(intros H; apply Hx; right; exact H)).
      apply wbytes_inside; [lia | lia | intros H; apply Hx; left; lia]. }
    (* every range ib_rd names that misses the window misses F *)
    assert (DJW : forall a n', ib_rd v a n' -> (forall x, a <= x < a + n' -> ~ (W <= x < W + WN)) ->
                    disj_franges F a n').
    { intros a n' Hr Hw x Hx Hin. unfold F in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|Hin].
      - exact (Hw x Hx ltac:(lia)).
      - exact (ib_rd_cstk v C a n' Hr x Hx (stk_out_sub CSP x CSPm ltac:(lia) Hin)). }
    assert (DJ : forall a n', ib_rd_sw v a n' -> disj_franges F a n').
    { intros a n' H x Hx Hin. unfold F in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|Hin].
      - exact (ib_rd_sw_W d n a n' Hd0 ltac:(lia) H x Hx (or_introl Hin)).
      - exact (ib_rd_cstk v C a n' (ib_rd_sw_rd a n' H) x Hx (stk_out_sub CSP x CSPm ltac:(lia) Hin)). }
    (* the window's bytes are out of the callee's stack and its shadow *)
    assert (AmC4 : amem_rng (CSP - 4096) 4096) by (unfold amem_rng in *; lia).
    assert (WS : forall x, W <= x < W + WN -> ~ in_franges (StackA.stk_out CSP Callee6a.AM_STK) x).
    { intros x Hx Hin. unfold StackA.stk_out, Callee6a.AM_STK in Hin. cbn [in_franges] in Hin.
      destruct Hin as [Hin|[Hin|[]]].
      - exact (proj1 (bx_d_sW v C x Hx) ltac:(unfold IB_CSTK; lia)).
      - exact (no_shadow_in W WN (CSP - 4096) 4096 x Am_W AmC4 ltac:(lia) Hx Hin). }
    (* the callees' stack's shadow, from its old lower 12 KiB and the callee's upper 4 KiB *)
    assert (Stk16 : StackA.stk_shz0 s6a_segs M2 CSP IB_CSTK).
    { pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      apply (stk16_join M M2 F CSP CSPm ltac:(lia) HA); [| exact Stk | exact Hstk].
      assert (Hm0 : (CSP - 16384) mod 8 = 0).
      { replace (CSP - 16384) with (CSP + (-2048) * 8) by lia. rewrite Z.mod_add by lia. exact CSPm. }
      pose proof (nshz_al (CSP - 16384) 2048 Hm0 ltac:(lia) ltac:(lia)) as E3.
      replace (8 * 2048) with 16384 in E3 by lia.
      pose proof (shadow_of_al (CSP - 16384) 1536 Hm0 ltac:(lia) ltac:(lia)) as E1.
      replace (CSP - 16384 + 8 * 1536) with (CSP - 4096) in E1 by lia.
      intros y Hy Hin. unfold F in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|Hin].
      - apply (no_shadow_in W WN (CSP - 16384) 16384 y Am_W Am_C ltac:(lia) ltac:(lia)). rewrite E3. zl.
      - unfold StackA.stk_out, Callee6a.AM_STK in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
        + apply (no_shadow_in (CSP - 16384) 16384 (CSP - 16384) 16384 y Am_C Am_C ltac:(lia) ltac:(lia)).
          rewrite E3. zl.
        + rewrite E1 in Hin. lia. }
    (* the window's cells: the blit *)
    assert (Win2 : cells s6a_segs M2 W 1 1 WN (arr_get (arr_blit (is_window (w_s (b_w b))) d src so n))).
    { pose proof (bm_win _ _ _ _ HM) as Wc.
      intros i Hi.
      destruct (Z_lt_le_dec i d) as [Lo|Ge]; [|destruct (Z_lt_le_dec i (d + n)) as [In|Hi2]].
      - rewrite blit_get_out by lia.
        eapply cell_agree_out; [exact HA | | lia | zl | exact (Wc i Hi)].
        intros x Hx Hin. unfold F in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|Hin]; [zl | exact (WS x ltac:(zl) Hin)].
      - rewrite blit_get_in by lia.
        pose proof (memcpy_dst_cells s6a_segs M (W + d) bs ltac:(lia) ltac:(lia) (i - d) ltac:(lia)) as Hnew.
        cbv beta in Hnew. replace (W + d + 1 * (i - d)) with (W + 1 * i) in Hnew by lia.
        rewrite Hsrc in Hnew by lia.
        eapply cell_agree_out; [exact HA2 | | lia | zl | exact Hnew].
        intros x Hx Hin. exact (WS x ltac:(zl) Hin).
      - rewrite blit_get_out by lia.
        eapply cell_agree_out; [exact HA | | lia | zl | exact (Wc i Hi)].
        intros x Hx Hin. unfold F in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|Hin]; [zl | exact (WS x ltac:(zl) Hin)]. }
    pose proof (ibmem_sf v b I0 M HM) as SF0.
    assert (SF2 : ib_sfields v (iset_window (w_s (b_w b)) (arr_blit (is_window (w_s (b_w b))) d src so n)) M2).
    { apply (sf_gen (w_s (b_w b)) _ M M2 F SF0 HA); [| exact Win2 | reflexivity ..].
      intros a n' H. apply DJW; [right; right; right; left; lia|].
      intros x Hx Hw. pose proof (bx_d_SW v C). lia. }
    change (bset_w b ?w) with (mkB w (b_i b) (b_o b)).
    apply (ibmem_gen3 v b (wset_s (b_w b) (iset_window (w_s (b_w b)) (arr_blit (is_window (w_s (b_w b))) d src so n))) (b_i b) I0 I0 M M2 F C HM HA HG Hinv DJ Stk16 SF2).
    - (* BOTH (b3 draft): put is an exact frame cell (FA + 328: IbCtx6a's bm_put), the 1.3.1 form *)
      cbn [w_r wset_s].
      eapply cell_agree_out; [exact HA | | lia | zl | exact (bm_put _ _ _ _ HM)].
      apply DJW; [left; left; zl|]. intros x Hx Hw. exact (proj1 (proj2 (bx_d_sW v C x Hw)) ltac:(zl)).
    - cbn [w_r wset_s].
      eapply cell_agree_out; [exact HA | | lia | zl | exact (bm_next _ _ _ _ HM)].
      apply DJW; [right; left; zl|]. intros x Hx Hw. exact (proj2 (proj2 (bx_d_sW v C x Hw)) ltac:(unfold IB_NFR; zl)).
    - cbn [w_r w_c wset_s]. pose proof (bm_in _ _ _ _ HM) as Cin. pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr).
      pose proof (bx_d_IW v C). pose proof (bx_d_NW v C).
      destruct Hr as [Hr | [Hr | Hr]].
      + intros i Hi. rewrite Hr in Hi. lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DJW; [do 7 right; left; lia|]. intros x Hx Hw. lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DJW; [do 6 right; left; lia|]. intros x Hx Hw. lia.
    - exact (bm_inrng _ _ _ _ HM).
    - destruct (bm_ctx _ _ _ _ HM) as (_ & C8 & _). pose proof (bx_d_CW v C).
      eapply cell_agree_out; [exact HA | | lia | zl | exact C8].
      apply DJW; [do 4 right; left; zl|]. intros x Hx Hw. zl.
    - destruct (bm_ctx _ _ _ _ HM) as (_ & _ & C12 & _). pose proof (bx_d_CW v C).
      eapply cell_agree_out; [exact HA | | lia | zl | exact C12].
      apply DJW; [do 4 right; left; zl|]. intros x Hx Hw. zl.
    - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
      pose proof (bx_d_IW v C).
      eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Hc].
      apply DJW; [do 6 right; left; lia|]. intros x Hx Hw. lia.
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma. pose proof (bx_d_ZW v C).
      eapply cell_agree_out; [exact HA | | lia | zl | exact Cm].
      apply DJW; [right; right; left; zl|]. intros x Hx Hw. zl.
  Qed.

  (** the store of next + k at `next`'s slot: next and have move by k (have given as hv' = have - k, so a caller may
      name it in the model's wrap32 form) *)
  Lemma ibmem_adv : forall (b : ibst) (I0 : Z) (M : word -> option byte) (k hv' : Z),
    IBMEM v b I0 M -> 0 <= k <= ir_have (w_r (b_w b)) -> hv' = ir_have (w_r (b_w b)) - k ->
    IBMEM v (bset_w b (wset_r (b_w b) (irset_have (irset_next (w_r (b_w b)) (ir_next (w_r (b_w b)) + k)) hv'))) I0
      (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + k))).
  Proof using C.
    intros b I0 M k hv' HM Hk Hv.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & _).
    unfold IB_NFR in *.
    pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr).
    assert (HA : agree_out [(NF + 32, 8)] M
                   (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + k)))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hx. lia. }
    apply (ibmem_gen v b _ I0 I0 M _ _ C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)).
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply (bm_map_N _ _ _ _ HM). unfold IB_NFR. cbn in Hy. lia.
    - exact (ib_rd_next v C).
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      apply (no_shadow_in (bc_NF v) 64 (bc_CSP v - IB_CSTK) IB_CSTK y Am_N Am_C ltac:(unfold IB_CSTK; lia));
        [lia | exact Hy].
    - reflexivity.
    - reflexivity.
    - cbn [w_r wset_r irset_have irset_next ir_next].
      replace (I0 + (ir_next (w_r (b_w b)) + k)) with (I0 + ir_next (w_r (b_w b)) + k) by lia.
      apply cell_write_same; lia.
    - cbn [w_r w_c wset_r irset_have irset_next ir_next ir_have]. subst hv'.
      pose proof (bm_in _ _ _ _ HM) as Cin.
      intros i Hi. pose proof (Cin (k + i) ltac:(lia)) as Ci. cbv beta in Ci |- *.
      replace (I0 + (ir_next (w_r (b_w b)) + k) + 1 * i) with (I0 + ir_next (w_r (b_w b)) + 1 * (k + i)) by lia.
      replace (ir_next (w_r (b_w b)) + k + i) with (ir_next (w_r (b_w b)) + (k + i)) by lia.
      destruct Hr as [Hr|[Hr|Hr]]; [lia | |].
      + pose proof (proj2 (proj2 (bx_d_sN v C (I0 + ir_next (w_r (b_w b)) + 1 * (k + i)) ltac:(lia)))) as H.
        unfold IB_NFR in H.
        apply cell_write_other; [exact Ci | lia | zl | lia | rewrite length_Z_to_le_bytes; zl |].
        rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
        destruct (Z_lt_le_dec (I0 + ir_next (w_r (b_w b)) + 1 * (k + i)) (NF + 32)); [left; lia|].
        right. apply Z.nlt_ge. intros Hlt. apply H. lia.
      + pose proof (proj2 (proj2 (bx_d_sI v C (I0 + ir_next (w_r (b_w b)) + 1 * (k + i)) ltac:(lia)))) as H.
        unfold IB_NFR in H.
        apply cell_write_other; [exact Ci | lia | zl | lia | rewrite length_Z_to_le_bytes; zl |].
        rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
        destruct (Z_lt_le_dec (I0 + ir_next (w_r (b_w b)) + 1 * (k + i)) (NF + 32)); [left; lia|].
        right. apply Z.nlt_ge. intros Hlt. apply H. lia.
    - cbn [w_r w_c wset_r irset_have irset_next ir_next ir_have]. subst hv'.
      split; [lia|].
      destruct (Z.eq_dec (ir_have (w_r (b_w b)) - k) 0) as [Z0|Z0]; [left; exact Z0|].
      right. destruct Hr as [Hr|[Hr|Hr]]; [lia | left; lia | right; lia].
  Qed.

  (** the store of length at state+92: IBMEM for the model state with the new length (any walk state that agrees on
      every field IBMEM reads) *)
  Lemma ibmem_lenst : forall (b : ibst) (w' : iw) (I0 : Z) (M : word -> option byte) (len' : Z),
    IBMEM v b I0 M -> w_s w' = iset_length (w_s (b_w b)) len' ->
    ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_next (w_r w') = ir_next (w_r (b_w b)) ->
    ir_have (w_r w') = ir_have (w_r (b_w b)) -> ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    IBMEM v (bset_w b w') I0 (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 len')).
  Proof using C.
    intros b w' I0 M len' HM Ews Ep En Eh Ei.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    set (M' := wbytes M (zw (S + 108)) (Z_to_le_bytes 4 len')).
    assert (HA : agree_out [(S + 108, 4)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
    apply (ibmem_sstore v b w' I0 M M' C HM (fun x Hx => wbytes_grows _ _ _ x Hx)).
    - intros x Hx _. apply HA. cbn [in_franges]. lia.
    - rewrite Ews. apply (sf_gen (w_s (b_w b)) _ M M' _ (ibmem_sf v b I0 M HM) HA); try reflexivity.
      + intros a n H x Hx Hin. cbn [in_franges] in Hin. lia.
      + cbn [iset_length is_window]. pose proof (bm_win _ _ _ _ HM) as Wc. pose proof (bx_d_SW v C).
        eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Wc].
        intros x Hx Hin. cbn [in_franges] in Hin. lia.
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma. pose proof (bx_d_ZS v C).
      eapply cell_agree_out; [exact HA | | lia | zl | exact Cm].
      intros x Hx Hin. cbn [in_franges] in Hin. zl.
    - exact Ep.
    - exact En.
    - exact Eh.
    - exact Ei.
  Qed.
End Win.
End FXG.
