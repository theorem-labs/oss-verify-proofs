(* E24b, IbMem6 (       ): the walk's memory relation across three more kinds of store: one inside the state's
   untracked fields (state+16 .. 60, +80 .. 104, +128 ..), the window's bytes (memcpy into window + d), and ROOM's
   flush (whave = wsize, then out()'s counters). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Section Mem.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** a store into the state's untracked fields *)
  Lemma ibmem_sfree : forall (b : ibst) (I0 : Z) (M : word -> option byte) (a : Z) (bs : list byte),
    IBMEM v b I0 M ->
    (bc_S v + 16 <= a /\ a + Z.of_nat (length bs) <= bc_S v + 72)
    \/ (bc_S v + 96 <= a /\ a + Z.of_nat (length bs) <= bc_S v + 120)
    \/ (bc_S v + 144 <= a /\ a + Z.of_nat (length bs) <= bc_S v + 168) ->
    IBMEM v b I0 (wbytes M (zw a) bs).
  Proof.
    intros b I0 M a bs HM Hz.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold IB_FRAME in *.
    remember (Z.of_nat (length bs)) as n eqn:En.
    set (M' := wbytes M (zw a) bs).
    (* lia meets the context's separation disjunctions in every call: clear what each call does not use *)
    assert (HA : agree_out [(a, n)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | clear - Hz CS1; lia | clear - Hz CS2 En; lia |].
      intros x Hx. cbn [in_franges]. clear - Hx En. lia. }
    assert (HMm : forall x : word, M x <> None -> M' x <> None) by (intros x Hx; apply wbytes_grows, Hx).
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6_LO, ROD6_HI in Hx. cbn [in_franges]. clear - Hx CS1 CS2 OS Hz. lia. }
    assert (DjS : forall a' n', (bc_S v + 8 <= a' /\ a' + n' <= bc_S v + 16) \/ (bc_S v + 72 <= a' /\ a' + n' <= bc_S v + 96)
                                \/ (bc_S v + 120 <= a' /\ a' + n' <= bc_S v + 144)
                                \/ (bc_S v + 168 <= a' /\ a' + n' <= bc_S v + 7176) -> disj_franges [(a, n)] a' n').
    { intros a' n' Ha x Hx. cbn [in_franges]. clear - Ha Hx Hz. lia. }
    assert (DjF : forall a' n', bc_sp v - 256 <= a' -> a' + n' <= bc_sp v -> disj_franges [(a, n)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx Hz DfS. lia. }
    assert (DjZ : forall a' n', bc_ZP v <= a' -> a' + n' <= bc_ZP v + 112 -> disj_franges [(a, n)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx Hz DZS. lia. }
    assert (DjC : forall a' n', bc_CP v <= a' -> a' + n' <= bc_CP v + 48 -> disj_franges [(a, n)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx Hz DSC. lia. }
    assert (DjW : forall a' n', bc_W v <= a' -> a' + n' <= bc_W v + bc_WN v -> disj_franges [(a, n)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx Hz DSW. lia. }
    assert (DjI : forall a' n', (bc_NIN v <= a' /\ a' + n' <= bc_NIN v + bc_NN v)
                                \/ (bc_INP v <= a' /\ a' + n' <= bc_INP v + bc_INN v) -> disj_franges [(a, n)] a' n').
    { intros a' n' Ha x Hx. cbn [in_franges]. clear - Ha Hx Hz DNS DIS. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    constructor; try unfold IB_FRAME in *; fold M'.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mmode].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mlast].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - destruct Mrng1 as [H0|Mr]; [intros j Hj; lia|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Min].
    - eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Mnx].
    - split; [exact Mrng0 | exact Mrng1].
    - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinp]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ctot]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ccal]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cstp]|].
      eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Chh].
    - intros H. destruct (Minp H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct Mzs as (Zm & Zs).
      split; eapply cell_agree_out; [exact HA | apply DjZ; lia | lia | lia | exact Zm
                                     | exact HA | apply DjZ; lia | lia | lia | exact Zs].
    - intros Hm. destruct (Mtab Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact (T5 o Ho)].
    - destruct Mfr as (Fsv & F136 & F80 & F88 & F72 & F64 & F40 & F104 & F128 & F120 & F16 & F24 & F32 & F56 & F112
                       & F8 & F0 & F48 & F96). unfold ibframe. unfold IB_FRAME in *.
      split.
      { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
        assert (Ho : 152 <= o <= 248).
        { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
        eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Fq]. }
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F136]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F80]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F88]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F72]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F64]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F40]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F104]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F128]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F120]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F16]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F24]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F32]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F56]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F112]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F8]|].
      split; [exact I|].   (*                    ibframe's FR + 0 conjunct is True at 1.4 *)
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F48]|].
      eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F96].
    - intros x Hx. apply HMm, MmF, Hx.
    - intros x Hx. apply HMm, MmZ, Hx.
    - intros x Hx. apply HMm, MmS, Hx.
    - intros x Hx. apply HMm, MmW, Hx.
    - intros x Hx. apply HMm, MmC, Hx.
    - eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact Marr].
  Qed.

  (** the window's bytes [d, d + length bs) take bs (memcpy into window + d), the model's window the blit *)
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

  Lemma ibmem_win : forall (b : ibst) (I0 : Z) (M : word -> option byte) (d : Z) (bs : list byte) (src : arr) (so : Z),
    IBMEM v b I0 M -> 0 <= d -> d + Z.of_nat (length bs) <= bc_WN v ->
    d + Z.of_nat (length bs) <= arr_len (is_window (w_s (b_w b))) ->
    (forall k, 0 <= k < Z.of_nat (length bs) -> bv_unsigned (nth (Z.to_nat k) bs (Z_to_bv 8 0)) = arr_get src (so + k)) ->
    IBMEM v (bset_w b (wset_s (b_w b) (iset_window (w_s (b_w b))
                (arr_blit (is_window (w_s (b_w b))) d src so (Z.of_nat (length bs)))))) I0
      (wbytes M (zw (bc_W v + d)) bs).
  Proof.
    intros b I0 M d bs src so HM Hd0 Hdn Hdl Hsrc.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold IB_FRAME in *.
    remember (Z.of_nat (length bs)) as n eqn:En.
    set (M' := wbytes M (zw (bc_W v + d)) bs).
    assert (HA : agree_out [(bc_W v + d, n)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | clear - Hd0 CW1; lia | clear - Hdn CW2 En; lia |].
      intros x Hx. cbn [in_franges]. clear - Hx En. lia. }
    assert (HMm : forall x : word, M x <> None -> M' x <> None) by (intros x Hx; apply wbytes_grows, Hx).
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6_LO, ROD6_HI in Hx. cbn [in_franges]. clear - Hx CW1 CW2 OW Hd0 Hdn. lia. }
    assert (DjS : forall a' n', bc_S v <= a' -> a' + n' <= bc_S v + 7176 -> disj_franges [(bc_W v + d, n)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx Hd0 Hdn DSW. lia. }
    assert (DjF : forall a' n', bc_sp v - 256 <= a' -> a' + n' <= bc_sp v -> disj_franges [(bc_W v + d, n)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx Hd0 Hdn DfW. lia. }
    assert (DjZ : forall a' n', bc_ZP v <= a' -> a' + n' <= bc_ZP v + 112 -> disj_franges [(bc_W v + d, n)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx Hd0 Hdn DZW. lia. }
    assert (DjC : forall a' n', bc_CP v <= a' -> a' + n' <= bc_CP v + 48 -> disj_franges [(bc_W v + d, n)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx Hd0 Hdn DCW. lia. }
    assert (DjI : forall a' n', (bc_NIN v <= a' /\ a' + n' <= bc_NIN v + bc_NN v)
                                \/ (bc_INP v <= a' /\ a' + n' <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_W v + d, n)] a' n').
    { intros a' n' Ha x Hx. cbn [in_franges]. clear - Ha Hx Hd0 Hdn DNW DIW. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    constructor; cbn [b_w bset_w b_i b_o w_s w_c w_r wset_s iset_window is_mode is_last is_wsize is_whave is_window
                      is_lencode is_distcode is_lenbits is_distbits]; try unfold IB_FRAME in *; fold M'.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mmode].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mlast].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - intros i Hi. cbv beta.
      destruct (Z_lt_le_dec i d) as [Lo|Ge]; [|destruct (Z_lt_le_dec i (d + n)) as [In|Hi2]].
      + rewrite blit_get_out by lia.
        eapply cell_agree_out; [exact HA | intros x Hx; cbn [in_franges]; lia | lia | lia | exact (Mwc i Hi)].
      + rewrite blit_get_in by lia.
        pose proof (memcpy_dst_cells s6u_segs M (bc_W v + d) bs ltac:(lia) ltac:(lia) (i - d) ltac:(lia)) as Hnew.
        cbv beta in Hnew. replace (bc_W v + d + 1 * (i - d)) with (bc_W v + 1 * i) in Hnew by lia.
        rewrite Hsrc in Hnew by lia. exact Hnew.
      + rewrite blit_get_out by lia.
        eapply cell_agree_out; [exact HA | intros x Hx; cbn [in_franges]; lia | lia | lia | exact (Mwc i Hi)].
    - destruct Mrng1 as [H0|Mr]; [intros j Hj; lia|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Min].
    - eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Mnx].
    - split; [exact Mrng0 | exact Mrng1].
    - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinp]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ctot]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ccal]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cstp]|].
      eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Chh].
    - intros H. destruct (Minp H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct Mzs as (Zm & Zs).
      split; eapply cell_agree_out; [exact HA | apply DjZ; lia | lia | lia | exact Zm
                                     | exact HA | apply DjZ; lia | lia | lia | exact Zs].
    - intros Hm. destruct (Mtab Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact (T5 o Ho)].
    - destruct Mfr as (Fsv & F136 & F80 & F88 & F72 & F64 & F40 & F104 & F128 & F120 & F16 & F24 & F32 & F56 & F112
                       & F8 & F0 & F48 & F96). unfold ibframe. unfold IB_FRAME in *.
      split.
      { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
        assert (Ho : 152 <= o <= 248).
        { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
        eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Fq]. }
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F136]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F80]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F88]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F72]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F64]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F40]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F104]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F128]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F120]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F16]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F24]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F32]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F56]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F112]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F8]|].
      split; [exact I|].   (*                    ibframe's FR + 0 conjunct is True at 1.4 *)
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F48]|].
      eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F96].
    - intros x Hx. apply HMm, MmF, Hx.
    - intros x Hx. apply HMm, MmZ, Hx.
    - intros x Hx. apply HMm, MmS, Hx.
    - intros x Hx. apply HMm, MmW, Hx.
    - intros x Hx. apply HMm, MmC, Hx.
    - apply (ibarrs_same v (w_s (b_w b))); [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |].
      eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact Marr].
  Qed.

  (** a state that agrees on every field the relation reads (put, left, length, hold, bits ... are not read) *)
  Lemma ibmem_same : forall (b : ibst) (I0 : Z) (M : word -> option byte) (w' : iw),
    IBMEM v b I0 M ->
    is_mode (w_s w') = is_mode (w_s (b_w b)) -> is_last (w_s w') = is_last (w_s (b_w b)) ->
    is_wsize (w_s w') = is_wsize (w_s (b_w b)) -> is_whave (w_s w') = is_whave (w_s (b_w b)) ->
    is_window (w_s w') = is_window (w_s (b_w b)) -> is_lencode (w_s w') = is_lencode (w_s (b_w b)) ->
    is_distcode (w_s w') = is_distcode (w_s (b_w b)) -> is_lenbits (w_s w') = is_lenbits (w_s (b_w b)) ->
    is_distbits (w_s w') = is_distbits (w_s (b_w b)) -> is_codes (w_s w') = is_codes (w_s (b_w b)) ->
    ic_input (w_c w') = ic_input (w_c (b_w b)) -> ic_msg (w_c w') = ic_msg (w_c (b_w b)) ->
    ir_next (w_r w') = ir_next (w_r (b_w b)) -> ir_have (w_r w') = ir_have (w_r (b_w b)) ->
    (is_lens (w_s w') = is_lens (w_s (b_w b)) /\ is_work (w_s w') = is_work (w_s (b_w b))
     /\ is_wnext (w_s w') = is_wnext (w_s (b_w b)) /\ is_sane (w_s w') = is_sane (w_s (b_w b))) ->
    IBMEM v (bset_w b w') I0 M.
  Proof.
    intros b I0 M w' HM E1 E2 E3 E4 E5 E6 E7 E8 E9 E14 E10 E11 E12 E13 (Ea1 & Ea2 & Ea4 & Ea5). destruct HM.
    constructor; cbn [b_w bset_w b_i b_o];
      rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E14, ?E10, ?E11, ?E12, ?E13;
      first [ assumption
            | apply (ibarrs_same v (w_s (b_w b))); [exact Ea1 | exact Ea2 | exact E14 | exact Ea4 | exact Ea5 | assumption] ].
  Qed.

  (** the return code is not in memory *)
  Lemma ibmem_ret : forall (w : iw) (i : ZArmsGen.ib_inst) (o : ZArmsGen.ib_outst) (I0 : Z) (M : word -> option byte)
                           (rc : Z),
    IBMEM v (mkB w i o) I0 M -> IBMEM v (mkB (set_ret w rc) i o) I0 M.
  Proof.
    intros w i o I0 M rc HM. destruct HM.
    constructor; cbn [b_w b_i b_o set_ret w_s w_c w_r wset_r irset_ret ir_next ir_have] in *; assumption.
  Qed.

  (** ROOM's flush: whave = wsize (state + 64), then out()'s counters; left = wsize, put = 0 *)
  Lemma ibmem_room : forall (b : ibst) (I0 : Z) (M M2 : word -> option byte) (o' : ZArmsGen.ib_outst),
    IBMEM v b I0 M ->
    (forall x : word, wbytes M (zw (bc_S v + 76)) (Z_to_le_bytes 4 (is_wsize (w_s (b_w b)))) x <> None -> M2 x <> None) ->
    (forall x : word, ~ (bc_CP v + 16 <= bv_unsigned x < bc_CP v + 36) -> ~ (bc_CP v + 40 <= bv_unsigned x < bc_CP v + 48) ->
       M2 x = wbytes M (zw (bc_S v + 76)) (Z_to_le_bytes 4 (is_wsize (w_s (b_w b)))) x) ->
    cell s6u_segs M2 (bc_CP v + 16) 8 (ZArmsGen.ibo_total o') -> cell s6u_segs M2 (bc_CP v + 24) 8 (ZArmsGen.ibo_calls o') ->
    cell s6u_segs M2 (bc_CP v + 32) 4 (ZArmsGen.ibo_stopped o') -> cell s6u_segs M2 (bc_CP v + 40) 8 (ZArmsGen.ibo_h o') ->
    IBMEM v (mkB (mkW (iset_whave (w_s (b_w b)) (is_wsize (w_s (b_w b)))) (w_c (b_w b))
                      (irset_left (irset_put (w_r (b_w b)) 0) (is_wsize (w_s (b_w b))))) (b_i b) o') I0 M2.
  Proof.
    intros b I0 M M2 o' HM G E Ct Cc Cs Ch.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold IB_FRAME in *.
    set (ws := is_wsize (w_s (b_w b))) in *.
    set (M1 := wbytes M (zw (bc_S v + 76)) (Z_to_le_bytes 4 ws)) in *.
    assert (HA : agree_out [(bc_S v + 76, 4); (bc_CP v + 16, 20); (bc_CP v + 40, 8)] M M2).
    { intros x Hx. cbn [in_franges] in Hx. rewrite E by (clear - Hx; lia). subst M1.
      apply wbytes_inside; rewrite ?length_Z_to_le_bytes; clear - Hx CS1 CS2; lia. }
    assert (HA1 : agree_out [(bc_CP v + 16, 20); (bc_CP v + 40, 8)] M1 M2).
    { intros x Hx. cbn [in_franges] in Hx. apply E; clear - Hx; lia. }
    assert (HMm : forall x : word, M x <> None -> M2 x <> None) by (intros x Hx; apply G; apply wbytes_grows, Hx).
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M2 x = M x).
    { intros x Hx. apply HA. unfold ROD6_LO, ROD6_HI in Hx. cbn [in_franges]. clear - Hx CS1 CS2 OS CC1 OC. lia. }
    assert (DjS : forall a' n', (bc_S v + 8 <= a' /\ a' + n' <= bc_S v + 16) \/ (bc_S v + 72 <= a' /\ a' + n' <= bc_S v + 76)
                                \/ (bc_S v + 80 <= a' /\ a' + n' <= bc_S v + 96) \/ (bc_S v + 120 <= a' /\ a' + n' <= bc_S v + 144)
                                \/ (bc_S v + 120 <= a' /\ a' + n' <= bc_S v + 7176) ->
                  disj_franges [(bc_S v + 76, 4); (bc_CP v + 16, 20); (bc_CP v + 40, 8)] a' n').
    { intros a' n' Ha x Hx. cbn [in_franges]. clear - Ha Hx DSC. lia. }
    assert (DjF : forall a' n', bc_sp v - 256 <= a' -> a' + n' <= bc_sp v ->
                  disj_franges [(bc_S v + 76, 4); (bc_CP v + 16, 20); (bc_CP v + 40, 8)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfS DfC. lia. }
    assert (DjZ : forall a' n', bc_ZP v <= a' -> a' + n' <= bc_ZP v + 112 ->
                  disj_franges [(bc_S v + 76, 4); (bc_CP v + 16, 20); (bc_CP v + 40, 8)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DZS DZC. lia. }
    assert (DjC : forall a' n', bc_CP v <= a' -> a' + n' <= bc_CP v + 16 ->
                  disj_franges [(bc_S v + 76, 4); (bc_CP v + 16, 20); (bc_CP v + 40, 8)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DSC. lia. }
    assert (DjW : forall a' n', bc_W v <= a' -> a' + n' <= bc_W v + bc_WN v ->
                  disj_franges [(bc_S v + 76, 4); (bc_CP v + 16, 20); (bc_CP v + 40, 8)] a' n').
    { intros a' n' H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DSW DCW. lia. }
    assert (DjI : forall a' n', (bc_NIN v <= a' /\ a' + n' <= bc_NIN v + bc_NN v)
                                \/ (bc_INP v <= a' /\ a' + n' <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_S v + 76, 4); (bc_CP v + 16, 20); (bc_CP v + 40, 8)] a' n').
    { intros a' n' Ha x Hx. cbn [in_franges]. clear - Ha Hx DNS DIS DNC DIC. lia. }
    assert (Cwh : cell s6u_segs M2 (bc_S v + 76) 4 ws).
    { eapply cell_agree_out; [exact HA1 | intros x Hx; cbn [in_franges]; clear - Hx DSC; lia | lia | lia |].
      subst M1. apply cell_write_same; lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    constructor; cbn [b_w b_i b_o w_s w_c w_r iset_whave irset_left irset_put is_mode is_last is_wsize is_whave is_window
                      is_lencode is_distcode is_lenbits is_distbits ir_next ir_have]; try unfold IB_FRAME in *.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mmode].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mlast].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - exact Cwh.
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - destruct Mrng1 as [H0|Mr]; [intros j Hj; lia|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Min].
    - eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Mnx].
    - split; [exact Mrng0 | exact Mrng1].
    - destruct Mctx as (Cinp & Cinn & Csrv & _).
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinp]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv]|].
      split; [exact Ct|]. split; [exact Cc|]. split; [exact Cs| exact Ch].
    - intros H. destruct (Minp H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct Mzs as (Zm & Zs).
      split; eapply cell_agree_out; [exact HA | apply DjZ; lia | lia | lia | exact Zm
                                     | exact HA | apply DjZ; lia | lia | lia | exact Zs].
    - intros Hm. destruct (Mtab Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact (T5 o Ho)].
    - destruct Mfr as (Fsv & F136 & F80 & F88 & F72 & F64 & F40 & F104 & F128 & F120 & F16 & F24 & F32 & F56 & F112
                       & F8 & F0 & F48 & F96). unfold ibframe. unfold IB_FRAME in *.
      split.
      { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
        assert (Ho : 152 <= o <= 248).
        { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
        eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Fq]. }
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F136]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F80]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F88]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F72]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F64]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F40]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F104]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F128]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F120]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F16]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F24]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F32]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F56]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F112]|].
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F8]|].
      split; [exact I|].   (*                    ibframe's FR + 0 conjunct is True at 1.4 *)
      split; [eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F48]|].
      eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact F96].
    - intros x Hx. apply HMm, MmF, Hx.
    - intros x Hx. apply HMm, MmZ, Hx.
    - intros x Hx. apply HMm, MmS, Hx.
    - intros x Hx. apply HMm, MmW, Hx.
    - intros x Hx. apply HMm, MmC, Hx.
    - apply (ibarrs_same v (w_s (b_w b))); [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity |].
      eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact Marr].
  Qed.
End Mem.
End FXG.
