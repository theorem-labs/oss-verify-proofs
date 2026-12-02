(* E24b, IbMem8 (       ): the walk's memory relation across a call of inflate_table (TABLE / CODELENS): the callee's
   stack below the frame, the state's code-table fields (+104 .. +128), next (+144) and the work / codes arrays
   (+792 .. +7144) change; the arrays take the callee's results; every other cell of the relation is kept. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Definition it_F (v : ibcv) : franges :=
  [(bc_sp v - IB_FRAME - 4096, 4096); (bc_S v + 120, 24); (bc_S v + 160, 8); (bc_S v + 808, 6352)].

Section ItCall.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_itcall : forall (b : ibst) (I0 : Z) (M M' : word -> option byte) (w' : iw),
    IBMEM v b I0 M -> agree_out (it_F v) M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    ir_next (w_r w') = ir_next (w_r (b_w b)) -> ir_have (w_r w') = ir_have (w_r (b_w b)) ->
    ic_input (w_c w') = ic_input (w_c (b_w b)) -> ic_msg (w_c w') = ic_msg (w_c (b_w b)) ->
    is_mode (w_s w') = is_mode (w_s (b_w b)) -> is_last (w_s w') = is_last (w_s (b_w b)) ->
    is_wsize (w_s w') = is_wsize (w_s (b_w b)) -> is_whave (w_s w') = is_whave (w_s (b_w b)) ->
    is_window (w_s w') = is_window (w_s (b_w b)) -> is_mode (w_s w') <> LEN ->
    is_lens (w_s w') = is_lens (w_s (b_w b)) -> is_wnext (w_s w') = is_wnext (w_s (b_w b)) ->
    is_sane (w_s w') = is_sane (w_s (b_w b)) ->
    arr_len (is_work (w_s w')) = 288 -> arr_len (is_codes (w_s w')) = 1444 ->
    cells s6u_segs M' (bc_S v + 808) 2 2 288 (arr_get (is_work (w_s w'))) ->
    cells s6u_segs M' (bc_S v + 1384) 4 4 1444 (arr_get (is_codes (w_s w'))) ->
    (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work (w_s w')) i < 65536) ->
    (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes (w_s w')) i < 2 ^ 32) ->
    IBMEM v (bset_w b w') I0 M'.
  Proof.
    intros b I0 M M' w' HM HA HMm Hnx Hhv Hin Hms Hmo Hla Hws Hwh Hwin HnL Hle Hwn Hsa Lw Lc Cw Cc Bw Bc.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold it_F, IB_FRAME in HA. unfold IB_FRAME in Csp1.
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6_LO, ROD6_HI in Hx. cbn [in_franges]. clear - Hx CS1 CS2 OS Csp1 Csp2. lia. }
    assert (DjS : forall a n, (bc_S v + 8 <= a /\ a + n <= bc_S v + 120) \/ (bc_S v + 144 <= a /\ a + n <= bc_S v + 160)
                              \/ (bc_S v + 168 <= a /\ a + n <= bc_S v + 808) \/ (bc_S v + 7160 <= a /\ a + n <= bc_S v + 7176) ->
                  disj_franges [(bc_sp v - 256 - 4096, 4096); (bc_S v + 120, 24); (bc_S v + 160, 8); (bc_S v + 808, 6352)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx Sb. unfold IB_FRAME in Sb. lia. }
    assert (DjF : forall a n, bc_sp v - 256 <= a -> a + n <= bc_sp v ->
                  disj_franges [(bc_sp v - 256 - 4096, 4096); (bc_S v + 120, 24); (bc_S v + 160, 8); (bc_S v + 808, 6352)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. unfold IB_FRAME in DfS, Sb. clear - H1 H2 Hx DfS Sb. lia. }
    assert (DjC : forall a n, bc_CP v <= a -> a + n <= bc_CP v + 48 ->
                  disj_franges [(bc_sp v - 256 - 4096, 4096); (bc_S v + 120, 24); (bc_S v + 160, 8); (bc_S v + 808, 6352)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. unfold IB_FRAME in DfC. clear - H1 H2 Hx DSC DfC. lia. }
    assert (DjZ : forall a n, bc_ZP v <= a -> a + n <= bc_ZP v + 112 ->
                  disj_franges [(bc_sp v - 256 - 4096, 4096); (bc_S v + 120, 24); (bc_S v + 160, 8); (bc_S v + 808, 6352)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. unfold IB_FRAME in DfZ. clear - H1 H2 Hx DZS DfZ. lia. }
    assert (DjW : forall a n, bc_W v <= a -> a + n <= bc_W v + bc_WN v ->
                  disj_franges [(bc_sp v - 256 - 4096, 4096); (bc_S v + 120, 24); (bc_S v + 160, 8); (bc_S v + 808, 6352)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. unfold IB_FRAME in DfW. clear - H1 H2 Hx DSW DfW. lia. }
    assert (DjI : forall a n, (bc_NIN v <= a /\ a + n <= bc_NIN v + bc_NN v)
                              \/ (bc_INP v <= a /\ a + n <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_sp v - 256 - 4096, 4096); (bc_S v + 120, 24); (bc_S v + 160, 8); (bc_S v + 808, 6352)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. unfold IB_FRAME in DNf, DIf. clear - Ha Hx DNS DIS DNf DIf. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    unfold IB_FRAME in *.
    constructor; cbn [b_w bset_w b_i b_o]; rewrite ?Hnx, ?Hhv, ?Hin, ?Hms, ?Hmo, ?Hla, ?Hws, ?Hwh, ?Hwin;
      try unfold IB_FRAME in *.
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
    - intros Hm. exfalso. apply HnL. rewrite Hmo. exact Hm.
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
    - destruct Marr as (L1 & L2 & L3 & Cl & Cw0 & Cc0 & B1 & B2 & B3 & Cn & Cs).
      unfold ibarrs. rewrite Hle, Hwn, Hsa.
      split; [exact L1|]. split; [exact Lw|]. split; [exact Lc|].
      split; [eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact Cl]|].
      split; [exact Cw|]. split; [exact Cc|]. split; [exact B1|]. split; [exact Bw|]. split; [exact Bc|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Cn]|].
      eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Cs].
  Qed.

  (** go_bad's two stores (msg at ZP + 48, mode = BAD at state + 8) over the relation, for any state: an arm
      states its BAD exit through this, so no conversion ever compares two concrete model states *)
  Lemma ibmem_gobad : forall (b : ibst) (I0 : Z) (M : word -> option byte) (m : Z),
    IBMEM v b I0 M ->
    IBMEM v (bset_w b (wset_s (wset_c (b_w b) (icset_msg (w_c (b_w b)) m)) (iset_mode (w_s (b_w b)) BAD))) I0
      (wbytes (wbytes M (zw (bc_ZP v + 48)) (Z_to_le_bytes 8 (ib_msg_addr m))) (zw (bc_S v + 8)) (Z_to_le_bytes 4 BAD)).
  Proof.
    intros b I0 M m HM.
    pose proof C as C'.
    destruct C' as [_ _ CZ CS _ _ _ _ _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'. destruct HM' as [_ _ Mlast _ _ _ _ _ _ _ _ _ _ _ _ _ MmZ MmS _ _ _].
    apply (ibmem_upd v C b I0 M); [exact HM | | | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                                  | reflexivity | | | | | repeat split].
    - unfold ib_updF.
      apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes;
                               intros y Hy; cbn [in_franges]; lia].
      apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |
                               rewrite length_Z_to_le_bytes; intros y Hy; cbn [in_franges]; lia].
    - intros y Hy. apply wbytes_grows, wbytes_grows, Hy.
    - cbn [w_s wset_s iset_mode is_mode]. apply cell_write_same; lia.
    - cbn [w_s wset_s wset_c iset_mode is_last].
      apply cell_write_other; [apply cell_write_other; [exact Mlast | ..] | ..]; rewrite ?length_Z_to_le_bytes; lia.
    - cbn [w_c wset_s wset_c icset_msg ic_msg].
      apply cell_write_other; [apply cell_write_same; lia | ..]; rewrite ?length_Z_to_le_bytes; lia.
    - cbn [w_s wset_s iset_mode is_mode]. intros E. discriminate E.
  Qed.
End ItCall.
End FXG.
