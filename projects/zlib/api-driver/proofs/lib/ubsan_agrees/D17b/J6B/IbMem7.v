(* E24b, IbMem7 (       ): the walk's memory relation across a store into the state's lens array (TABLE's order loop,
   zero fill and CODELENS write lens[i] as two bytes at state + 152 + 2 i; the model's arr_set). *)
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

Section Lens.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibarrs_lens : forall (s : inflate_state) (M : word -> option byte) (i x : Z),
    0 < bc_S v -> bc_S v + 7176 < 2 ^ 63 -> 0 <= i < 320 -> 0 <= x < 65536 -> ibarrs v s M ->
    ibarrs v (iset_lens s (arr_set (is_lens s) i x)) (wbytes M (zw (bc_S v + 168 + 2 * i)) (Z_to_le_bytes 2 x)).
  Proof.
    intros s M i x HS HS2 Hi Hx (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    unfold ibarrs. cbn [is_lens is_work is_codes is_wnext is_sane iset_lens].
    split; [rewrite arr_len_set; exact L1|]. split; [exact L2|]. split; [exact L3|].
    split.
    { intros j Hj. pose proof (cells_write_cell s6u_segs M (bc_S v + 168) 2 2 320 (arr_get (is_lens s)) i x Cl
                                 ltac:(cbn; lia) Hi ltac:(lia) ltac:(lia) j Hj) as Cj.
      cbv beta in Cj. destruct (Z.eqb_spec j i) as [->|Hne].
      - rewrite arr_get_set_same by lia. exact Cj.
      - rewrite arr_get_set_other by lia. exact Cj. }
    split; [apply cells_write_other; [exact Cw | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                      | rewrite length_Z_to_le_bytes; lia]|].
    split; [apply cells_write_other; [exact Cc | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                      | rewrite length_Z_to_le_bytes; lia]|].
    split.
    { intros j Hj. destruct (Z.eqb_spec j i) as [->|Hne].
      - rewrite arr_get_set_same by lia. exact Hx.
      - rewrite arr_get_set_other by lia. exact (B1 j Hj). }
    split; [exact B2|]. split; [exact B3|].
    split; [apply cell_write_other; [exact Cn | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; lia
                                     | rewrite length_Z_to_le_bytes; cbn; lia]|].
    apply cell_write_other; [exact Cs | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; lia
                            | rewrite length_Z_to_le_bytes; cbn; lia].
  Qed.

  (** lens[i] = x, two bytes at state + 152 + 2 i; every other cell of the relation is kept *)
  Lemma ibmem_lensw : forall (b : ibst) (I0 : Z) (M : word -> option byte) (i x : Z),
    IBMEM v b I0 M -> 0 <= i < 320 -> 0 <= x < 65536 ->
    IBMEM v (bset_w b (wset_s (b_w b) (iset_lens (w_s (b_w b)) (arr_set (is_lens (w_s (b_w b))) i x)))) I0
      (wbytes M (zw (bc_S v + 168 + 2 * i)) (Z_to_le_bytes 2 x)).
  Proof.
    intros b I0 M i x HM Hi Hx.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold IB_FRAME in *.
    set (a := bc_S v + 168 + 2 * i).
    set (M' := wbytes M (zw a) (Z_to_le_bytes 2 x)).
    assert (HA : agree_out [(a, 2)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | subst a; lia | rewrite length_Z_to_le_bytes; subst a; cbn; lia |].
      rewrite length_Z_to_le_bytes. intros y Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (HMm : forall y : word, M y <> None -> M' y <> None) by (intros y Hy; apply wbytes_grows, Hy).
    assert (Rod : forall y : word, ROD6_LO <= bv_unsigned y < ROD6_HI -> M' y = M y).
    { intros y Hy. apply HA. unfold ROD6_LO, ROD6_HI in Hy. cbn [in_franges]. subst a. clear - Hy CS1 CS2 OS Hi. lia. }
    assert (DjS : forall a' n', (bc_S v + 8 <= a' /\ a' + n' <= bc_S v + 168)
                                \/ (bc_S v + 808 <= a' /\ a' + n' <= bc_S v + 7176) -> disj_franges [(a, 2)] a' n').
    { intros a' n' Ha y Hy. cbn [in_franges]. subst a. clear - Ha Hy Hi. lia. }
    assert (DjF : forall a' n', bc_sp v - 256 <= a' -> a' + n' <= bc_sp v -> disj_franges [(a, 2)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. subst a. clear - H1 H2 Hy Hi DfS. lia. }
    assert (DjZ : forall a' n', bc_ZP v <= a' -> a' + n' <= bc_ZP v + 112 -> disj_franges [(a, 2)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. subst a. clear - H1 H2 Hy Hi DZS. lia. }
    assert (DjC : forall a' n', bc_CP v <= a' -> a' + n' <= bc_CP v + 48 -> disj_franges [(a, 2)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. subst a. clear - H1 H2 Hy Hi DSC. lia. }
    assert (DjW : forall a' n', bc_W v <= a' -> a' + n' <= bc_W v + bc_WN v -> disj_franges [(a, 2)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. subst a. clear - H1 H2 Hy Hi DSW. lia. }
    assert (DjI : forall a' n', (bc_NIN v <= a' /\ a' + n' <= bc_NIN v + bc_NN v)
                                \/ (bc_INP v <= a' /\ a' + n' <= bc_INP v + bc_INN v) -> disj_franges [(a, 2)] a' n').
    { intros a' n' Ha y Hy. cbn [in_franges]. subst a. clear - Ha Hy Hi DNS DIS. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    constructor; cbn [b_w bset_w b_i b_o w_s w_c w_r wset_s iset_lens is_mode is_last is_wsize is_whave is_window
                      is_lencode is_distcode is_lenbits is_distbits is_codes]; try unfold IB_FRAME in *; fold M'.
    - intros y Hy. rewrite (Rod y Hy). exact (Mrod y Hy).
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
    - intros y Hy. apply HMm, MmF, Hy.
    - intros y Hy. apply HMm, MmZ, Hy.
    - intros y Hy. apply HMm, MmS, Hy.
    - intros y Hy. apply HMm, MmW, Hy.
    - intros y Hy. apply HMm, MmC, Hy.
    - subst M' a. apply ibarrs_lens; [lia | lia | exact Hi | exact Hx | exact Marr].
  Qed.
End Lens.
End FXG.
