(* E24b, IbLib6 (       ): the patterns every inflateBack arm shares: in()'s refusal exit (in_fail), and (next) the
   PULL step across ib_in. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (G06):         's step 1 *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** in() answered 0 (        , Exits, 0x1194): s2 = 0, next = Z_NULL, ret = Z_BUF_ERROR, then inf_leave *)
Definition ifl_C : cfg := CFG [] [] [] [pcb_leave] [].

Lemma in_fail_run : forall (M : word -> option byte) (R : bvmap 5 word) (FR : Z),
  getr R 2 = zw FR -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
                (mkst R' (zw pcb_leave) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 0)) s6u_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 26 = zw (-5)
    /\ (forall q, reg_in q [18; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR H2 HFR HFRa WF.
  unfold pcb_leave. symex_pc_lit.
  symex s6u_segs ifl_C 10%nat (@nil bool) (@nil (option expr)) [(2, EVar 32%nat)] [(32%nat, 2^63)]
    NoRegions [FR] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity| exact Hfr].
Qed.

(** an 8-byte store as two 4-byte ones (TYPE's fixed tables store lenbits / distbits together); copied from
    J6U/InflArmLib6 (Z_to_le_bytes_add, wbytes_sd_split), which this file does not import *)
Lemma ib_le_bytes_add : forall n k z,
  Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add app Z.of_nat Z.mul]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.
Lemma ib_wbytes_sd_split : forall m a v,
  wbytes m (zw a) (Z_to_le_bytes 8 v)
  = wbytes (wbytes m (zw a) (Z_to_le_bytes 4 v)) (zw (a + 4)) (Z_to_le_bytes 4 (Z.shiftr v 32)).
Proof.
  intros m a v. change 8%nat with (4 + 4)%nat. rewrite ib_le_bytes_add, (AllocSim.wbytes_app m (zw a)).
  rewrite length_Z_to_le_bytes. change 4%nat with (Z.to_nat 4) at 3. rewrite <- (zw_add_nat a 4). reflexivity.
Qed.

(** ** The walk's memory across a serving in() (PULL with have = 0, ib_in answering bs <> []) *)
Section Pull.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Local Ltac cw2 H :=
    try unfold IB_FRAME in *; apply cell_write_other; [apply cell_write_other; [exact H| ..]| ..];
    rewrite ?length_Z_to_le_bytes; lia.

  Lemma ibmem_pull : forall (b : ibst) (I0 : Z) (M : word -> option byte) (bs : list Z),
    IBMEM v b I0 M -> ir_have (w_r (b_w b)) = 0 -> b_i b = (false, bs) -> bs <> [] ->
    IBMEM v (mkB (refill (b_w b) bs) (true, bs) (b_o b)) (bc_INP v)
      (wbytes (wbytes M (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1)) (zw (bc_sp v - IB_FRAME + 144))
              (Z_to_le_bytes 8 (bc_INP v))).
  Proof.
    intros b I0 M bs HM Hh0 Hbi Hne.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW (NI1 & NI2 & NI3 & _) DNf DNZ DNS DNC DNW].
    clear DZS DZW DSW DIZ DIS DIW DNf DNZ DNS DNC DNW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct (Minp ltac:(rewrite Hbi; reflexivity)) as [Hlen Minc]. rewrite Hbi in Hlen. cbn [snd] in Hlen.
    rewrite Hbi in Minc. cbn [snd] in Minc.
    destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
    destruct Mfr as (Fsv & F136 & F80 & F88 & F72 & F64 & F40 & F104 & F128 & F120 & F16 & F24 & F32 & F56 & F112
                     & F8 & F0 & F48 & F96).
    unfold IB_FRAME in *.
    assert (Rest : rest_in (b_w b) = []) by (unfold rest_in; rewrite Hh0; reflexivity).
    constructor; cbn [b_w b_i b_o refill wset_r wset_c w_s w_c w_r icset_input ic_input irset_have irset_next
                      ir_next ir_have fst snd]; try rewrite Rest; cbn [app]; try unfold IB_FRAME in *.
    - (* rod *)
      intros x Hx. unfold ROD6_LO, ROD6_HI in Hx.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia. apply Mrod. unfold ROD6_LO, ROD6_HI. exact Hx.
    - cw2 Mmode.
    - cw2 Mlast.
    - cw2 Mws.
    - cw2 Mwh.
    - cw2 Mwin.
    - apply cells_write_other; [apply cells_write_other; [exact Mwc| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia.
    - rewrite Z.add_0_r, Hlen. intros j Hj. cbv beta. rewrite Z.add_0_l.
      (*     (G06): lia on the input / ctx / frame facts only; the original line as the fallback *)
      first [ solve [ clear - Minc Hj Hlen CI1 CI2 CI3 CC1 CC2 CC3 Csp1 Csp2 Csp3 Csp4 DIf DIC NI1 NI2 NI3;
                      apply cell_write_other; [apply cell_write_other; [apply Minc; lia| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia ]
            | apply cell_write_other; [apply cell_write_other; [apply Minc; lia| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia ].
    - rewrite Z.add_0_r. apply cell_write_same; lia.
    - rewrite Hlen. split; [lia| right; lia].
    - rewrite Hbi in Cinn, Csrv. cbn [fst snd] in Cinn, Csrv |- *.
      split; [cw2 Cinp|]. split; [cw2 Cinn|].
      split; [apply cell_write_other; [apply cell_write_same; lia| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [cw2 Ctot|]. split; [cw2 Ccal|]. split; [cw2 Cstp| cw2 Chh].
    - intros H. discriminate H.
    - destruct Mzs as (Zm & Zs). split; [cw2 Zm| cw2 Zs].
    - intros Hm. destruct (Mtab Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [cw2 T1|]. split; [cw2 T2|]. split; [cw2 T3|]. split; [cw2 T4|].
      intros o Ho. apply cells_write_other; [apply cells_write_other; [exact (T5 o Ho) | ..] | ..];
        rewrite ?length_Z_to_le_bytes; lia.
    - split.
      { intros q o Hin. pose proof (Fsv q o Hin) as Fq.
        assert (Ho : 152 <= o <= 248).
        { clear - Hin. cbn in Hin. repeat (destruct Hin as [Hin|Hin]; [injection Hin as _ <-; lia|]). contradiction. }
        unfold IB_FRAME in *.
        (*     (G06): the frame slot against the two writes needs only its offset, sp's and the ctx's ranges *)
        first [ solve [ clear - Fq Ho Csp1 Csp2 Csp3 Csp4 CC1 CC2 CC3 DfC; cw2 Fq ] | cw2 Fq ]. }
      split; [cw2 F136|]. split; [cw2 F80|]. split; [cw2 F88|]. split; [cw2 F72|]. split; [cw2 F64|].
      split; [cw2 F40|]. split; [cw2 F104|]. split; [cw2 F128|]. split; [cw2 F120|]. split; [cw2 F16|].
      split; [cw2 F24|]. split; [cw2 F32|]. split; [cw2 F56|]. split; [cw2 F112|]. split; [cw2 F8|].
      split; [exact I| split; [cw2 F48 | cw2 F96]].   (*                    ibframe's FR + 0 conjunct is True at 1.4 *)
    - intros x Hx. apply wbytes_grows, wbytes_grows, MmF, Hx.
    - intros x Hx. apply wbytes_grows, wbytes_grows, MmZ, Hx.
    - intros x Hx. apply wbytes_grows, wbytes_grows, MmS, Hx.
    - intros x Hx. apply wbytes_grows, wbytes_grows, MmW, Hx.
    - intros x Hx. apply wbytes_grows, wbytes_grows, MmC, Hx.
    - arrs_w Marr.
  Qed.
End Pull.

(** ** PULLBYTE's run (have <> 0): one byte off the unread input; the machine's next (FR + 144) moves with it *)
Definition pull1 (w : iw) : iw :=
  wset_r w (mkIR (ir_next (w_r w) + 1) (wrap32 (ir_have (w_r w) - 1)) (ir_put (w_r w)) (ir_left (w_r w))
                 (wrap64 (ir_hold (w_r w) + shl64 (arr_get (ic_input (w_c w)) (ir_next (w_r w))) (ir_bits (w_r w))))
                 (wrap32 (ir_bits (w_r w) + 8)) (ir_in (w_r w)) (ir_out (w_r w)) (ir_ret (w_r w))).

Section Pull1.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_pull1 : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> 0 < ir_have (w_r (b_w b)) ->
    IBMEM v (bset_w b (pull1 (b_w b))) I0
      (wbytes M (zw (bc_sp v - IB_FRAME + 144)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
  Proof.
    intros b I0 M HM Hh.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold IB_FRAME in *.
    set (M' := wbytes M (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
    assert (HA : agree_out [(bc_sp v - 256 + 144, 8)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia|].
      rewrite length_Z_to_le_bytes. intros x Hx. cbn [in_franges]. lia. }
    assert (HMm : forall x : word, M x <> None -> M' x <> None) by (intros x Hx; apply wbytes_grows, Hx).
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6_LO, ROD6_HI in Hx. cbn [in_franges]. clear - Hx Csp1. lia. }
    assert (DjS : forall a n, bc_S v <= a -> a + n <= bc_S v + 7176 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfS. lia. }
    assert (DjZ : forall a n, bc_ZP v <= a -> a + n <= bc_ZP v + 112 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfZ. lia. }
    assert (DjC : forall a n, bc_CP v <= a -> a + n <= bc_CP v + 48 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfC. lia. }
    assert (DjW : forall a n, bc_W v <= a -> a + n <= bc_W v + bc_WN v ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfW. lia. }
    assert (DjI : forall a n, (bc_NIN v <= a /\ a + n <= bc_NIN v + bc_NN v)
                              \/ (bc_INP v <= a /\ a + n <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DNf DIf. lia. }
    assert (DjF : forall a n, (bc_sp v - 256 <= a /\ a + n <= bc_sp v - 256 + 144)
                              \/ (bc_sp v - 256 + 152 <= a /\ a + n <= bc_sp v) ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    assert (Hh1 : wrap32 (ir_have (w_r (b_w b)) - 1) = ir_have (w_r (b_w b)) - 1) by (apply wrap32_id; lia).
    constructor; cbn [b_w bset_w b_i b_o pull1 w_s w_c w_r wset_r ir_next ir_have]; rewrite ?Hh1;
      try unfold IB_FRAME in *; fold M'.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mmode].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mlast].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - intros j Hj. cbv beta. pose proof (Min (j + 1) ltac:(lia)) as Mj. cbv beta in Mj.
      replace (I0 + (ir_next (w_r (b_w b)) + 1) + 1 * j) with (I0 + ir_next (w_r (b_w b)) + 1 * (j + 1)) by lia.
      replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (j + 1)) by lia.
      eapply cell_agree_out; [exact HA | apply DjI; lia | lia | lia | exact Mj].
    - subst M'. rewrite Z.add_assoc. apply cell_write_same; lia.
    - split; lia.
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

  (* the same store at FR + 144, for any new (next, have, input) over the same memory: a new I0' places them *)
  Lemma ibmem_nx : forall (b : ibst) (I0 I0' : Z) (M : word -> option byte) (w' : iw),
    IBMEM v b I0 M ->
    w_s w' = w_s (b_w b) -> ic_msg (w_c w') = ic_msg (w_c (b_w b)) ->
    cells s6u_segs M (I0' + ir_next (w_r w')) 1 1 (ir_have (w_r w'))
          (fun j => arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)) ->
    0 <= ir_have (w_r w') ->
    (ir_have (w_r w') = 0
     \/ (bc_NIN v <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= bc_NIN v + bc_NN v)
     \/ (bc_INP v <= I0' + ir_next (w_r w') /\ I0' + ir_next (w_r w') + ir_have (w_r w') <= bc_INP v + bc_INN v)) ->
    IBMEM v (bset_w b w') I0'
      (wbytes M (zw (bc_sp v - IB_FRAME + 144)) (Z_to_le_bytes 8 (I0' + ir_next (w_r w')))).
  Proof.
    intros b I0 I0' M w' HM Es Ems Hin Hh0 Hrng.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold IB_FRAME in *.
    set (M' := wbytes M (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 (I0' + ir_next (w_r w')))).
    assert (HA : agree_out [(bc_sp v - 256 + 144, 8)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia|].
      rewrite length_Z_to_le_bytes. intros x Hx. cbn [in_franges]. lia. }
    assert (HMm : forall x : word, M x <> None -> M' x <> None) by (intros x Hx; apply wbytes_grows, Hx).
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6_LO, ROD6_HI in Hx. cbn [in_franges]. clear - Hx Csp1. lia. }
    assert (DjS : forall a n, bc_S v <= a -> a + n <= bc_S v + 7176 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfS. lia. }
    assert (DjZ : forall a n, bc_ZP v <= a -> a + n <= bc_ZP v + 112 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfZ. lia. }
    assert (DjC : forall a n, bc_CP v <= a -> a + n <= bc_CP v + 48 -> disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfC. lia. }
    assert (DjW : forall a n, bc_W v <= a -> a + n <= bc_W v + bc_WN v ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DfW. lia. }
    assert (DjI : forall a n, (bc_NIN v <= a /\ a + n <= bc_NIN v + bc_NN v)
                              \/ (bc_INP v <= a /\ a + n <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DNf DIf. lia. }
    assert (DjF : forall a n, (bc_sp v - 256 <= a /\ a + n <= bc_sp v - 256 + 144)
                              \/ (bc_sp v - 256 + 152 <= a /\ a + n <= bc_sp v) ->
                  disj_franges [(bc_sp v - 256 + 144, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    clear Min Mnx Mrng.
    constructor; cbn [b_w bset_w b_i b_o]; rewrite ?Es, ?Ems; try unfold IB_FRAME in *; fold M'.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mmode].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mlast].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - destruct Hrng as [H0|Hr]; [intros j Hj; lia|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hin].
    - subst M'. apply cell_write_same; lia.
    - split; [exact Hh0 | exact Hrng].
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

  (** in() answered 0: next = Z_NULL, have = 0, ret = rc (the walk's state at the in_fail exit) *)
  Lemma ibmem_null : forall (b : ibst) (I0 : Z) (M : word -> option byte) (rc : Z),
    IBMEM v b I0 M ->
    IBMEM v (bset_w b (set_ret (null_in (b_w b)) rc)) 0
      (wbytes M (zw (bc_sp v - IB_FRAME + 144)) (Z_to_le_bytes 8 0)).
  Proof.
    intros b I0 M rc HM.
    exact (ibmem_nx b I0 0 M (set_ret (null_in (b_w b)) rc) HM eq_refl eq_refl
             ltac:(intros j Hj; cbn in Hj; lia) ltac:(cbn; lia) ltac:(left; reflexivity)).
  Qed.
End Pull1.

(** ** The walk's memory across an arm's state writes: mode / last (S + 8 .. 16), the code tables (S + 120 .. 128)
    and the message (ZP + 48 .. 56) take their new values; every other cell is kept *)
Definition ib_updF (v : ibcv) : franges := [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)].

Section Upd.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_upd : forall (b : ibst) (I0 : Z) (M M' : word -> option byte) (w' : iw),
    IBMEM v b I0 M -> agree_out (ib_updF v) M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    ir_next (w_r w') = ir_next (w_r (b_w b)) -> ir_have (w_r w') = ir_have (w_r (b_w b)) ->
    ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    is_wsize (w_s w') = is_wsize (w_s (b_w b)) -> is_whave (w_s w') = is_whave (w_s (b_w b)) ->
    is_window (w_s w') = is_window (w_s (b_w b)) ->
    cell s6u_segs M' (bc_S v + 8) 4 (is_mode (w_s w')) -> cell s6u_segs M' (bc_S v + 12) 4 (is_last (w_s w')) ->
    cell s6u_segs M' (bc_ZP v + 48) 8 (ib_msg_addr (ic_msg (w_c w'))) ->
    (is_mode (w_s w') = LEN ->
       cell s6u_segs M' (bc_S v + 120) 8 (ib_codeptr v (is_lencode (w_s w')))
       /\ cell s6u_segs M' (bc_S v + 128) 8 (ib_codeptr v (is_distcode (w_s w')))
       /\ cell s6u_segs M' (bc_S v + 136) 4 (is_lenbits (w_s w'))
       /\ cell s6u_segs M' (bc_S v + 140) 4 (is_distbits (w_s w'))
       /\ (forall o, is_lencode (w_s w') = CDyn o ->
                    cells s6u_segs M' (bc_S v + 1384) 4 4 1444 (arr_get (is_codes (w_s w'))))) ->
    (is_lens (w_s w') = is_lens (w_s (b_w b)) /\ is_work (w_s w') = is_work (w_s (b_w b))
     /\ is_codes (w_s w') = is_codes (w_s (b_w b)) /\ is_wnext (w_s w') = is_wnext (w_s (b_w b))
     /\ is_sane (w_s w') = is_sane (w_s (b_w b))) ->
    IBMEM v (bset_w b w') I0 M'.
  Proof.
    intros b I0 M M' w' HM HA HMm Hnx Hhv Hin Hws Hwh Hwin Cm Cl Cz Ct (Ea1 & Ea2 & Ea3 & Ea4 & Ea5).
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    unfold ib_updF in HA.
    (* every disjointness from the three written ranges, each with only the separations it needs *)
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M' x = M x).
    { intros x Hx. apply HA. unfold ROD6_LO, ROD6_HI in Hx. cbn [in_franges]. clear - Hx CS1 CS2 OS CZ1 OZ. lia. }
    assert (DjS : forall a n, (bc_S v + 16 <= a /\ a + n <= bc_S v + 120) \/ (bc_S v + 144 <= a /\ a + n <= bc_S v + 7176) ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DZS. lia. }
    assert (DjF : forall a n, bc_sp v - 256 <= a -> a + n <= bc_sp v ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. unfold IB_FRAME in DfS, DfZ. clear - H1 H2 Hx DfS DfZ. lia. }
    assert (DjC : forall a n, bc_CP v <= a -> a + n <= bc_CP v + 48 ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DSC DZC. lia. }
    assert (DjW : forall a n, bc_W v <= a -> a + n <= bc_W v + bc_WN v ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n H1 H2 x Hx. cbn [in_franges]. clear - H1 H2 Hx DSW DZW. lia. }
    assert (DjI : forall a n, (bc_NIN v <= a /\ a + n <= bc_NIN v + bc_NN v)
                              \/ (bc_INP v <= a /\ a + n <= bc_INP v + bc_INN v) ->
                  disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] a n).
    { intros a n Ha x Hx. cbn [in_franges]. clear - Ha Hx DNS DNZ DIS DIZ. lia. }
    assert (DjZ : disj_franges [(bc_S v + 8, 8); (bc_S v + 120, 24); (bc_ZP v + 48, 8)] (bc_ZP v + 56) 8).
    { intros x Hx. cbn [in_franges]. clear - Hx DZS. lia. }
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    unfold IB_FRAME in *.
    constructor; cbn [b_w bset_w b_i b_o]; rewrite ?Hnx, ?Hhv, ?Hin, ?Hws, ?Hwh, ?Hwin; try unfold IB_FRAME in *.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - exact Cm.
    - exact Cl.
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
    - destruct Mzs as (Zm & Zs). split; [exact Cz|].
      eapply cell_agree_out; [exact HA | exact DjZ | lia | lia | exact Zs].
    - exact Ct.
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
    - apply (ibarrs_same v _ _ _ Ea1 Ea2 Ea3 Ea4 Ea5).
      eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; left; lia | apply DjS; right; lia | exact Marr].
  Qed.

  (* ib_mframe: closed under composition; one store inside the frame, the state, the z_stream, the ctx or the
     window keeps it *)
  Lemma ib_mframe_refl : forall M, ib_mframe v M M.
  Proof. intros M. split; [intros x Hx; exact Hx | intros; reflexivity]. Qed.
  Lemma ib_mframe_trans : forall M1 M2 M3, ib_mframe v M1 M2 -> ib_mframe v M2 M3 -> ib_mframe v M1 M3.
  Proof.
    intros M1 M2 M3 [G1 A1] [G2 A2]. split; [intros x Hx; apply G2, G1, Hx|].
    intros x X1 X2 X3 X4 X5. rewrite (A2 x X1 X2 X3 X4 X5). exact (A1 x X1 X2 X3 X4 X5).
  Qed.
  Lemma ib_mframe_w : forall M (a : Z) bs, 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (bc_sp v - IB_FRAME <= a /\ a + Z.of_nat (length bs) <= bc_sp v)
    \/ (bc_S v <= a /\ a + Z.of_nat (length bs) <= bc_S v + 7176)
    \/ (bc_ZP v <= a /\ a + Z.of_nat (length bs) <= bc_ZP v + 56)
    \/ (bc_CP v + 12 <= a /\ a + Z.of_nat (length bs) <= bc_CP v + 36)
    \/ (bc_CP v + 40 <= a /\ a + Z.of_nat (length bs) <= bc_CP v + 48)
    \/ (bc_W v <= a /\ a + Z.of_nat (length bs) <= bc_W v + bc_WN v) ->
    ib_mframe v M (wbytes M (zw a) bs).
  Proof.
    intros M a bs H0 H1 Hin. split; [intros x Hx; apply wbytes_grows, Hx|].
    intros x X1 X2 X3 X4 X5. apply wbytes_inside; [exact H0 | exact H1|]. unfold IB_FRAME in *. lia.
  Qed.
End Upd.
End FXG.
