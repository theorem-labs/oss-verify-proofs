(*         (ZIB_P,           ): the P twin of           's                  the length code's second-level decode loop
   over        's relation (J6BP r1), cut at the second level's have test ls_H2 (IbA_LenSym2p), entered after a miss:
   DECODE_k (S k) with DECODE2's index (ls_idx2 last) and need (last.bits + here.bits); a hit ends at ls_C2, no input
   at in()'s entry (ra = ls_R2). On P the second level counts bits in s1 and keeps strm spilled at FR + 0, so the
   loop keeps IBFIX's registers but s1 and s8 ([IBFIXS1]) and the spill's cell. Also: IBMEM across the spill
   ([ibframe_sp0] / [ibmem_sp0]: the frame's tracked cells all lie at FR + 8 and above). NEW.
   zlib 1.4 (                 ): the spills are out at FR + 16 and strm at FR + 8, the mask is in s11, last.bits in
   s9; the lemmas are [ibframe_spo] / [ibmem_spo] / [cell_spo_nx] over a slot FR + d, d <= 16 (the tracked cells
   lie at FR + 24 and above). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbRomL6p IbA_LenSym0p IbA_LenSym2p
  IbA_LenTabp IbA_LenSym3p.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Spill.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** the registers the second level keeps: IBFIX's but s1 (the bit counter) and s11 (the mask) *)
  (* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0x9ac .. + 0xa70): the second level uses
     s1 (x9, out at 1.4) as its bit counter and s11 (x27, strm) for the mask, both spilled (out at FR + 16, strm at
     FR + 8); it keeps sp, state (s3 = x19), in (s7 = x23), state->lens (s8 = x24), gp and tp. These six are what
     IbIn6p.ib_in_null_at_s1 asks. *)
  Definition IBFIXS1 (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (bc_sp v - IB_FRAME) /\ getr R 19 = zw (bc_S v) /\ getr R 23 = zw AddrP.f_ib_in
    /\ getr R 24 = zw (bc_S v + 168) /\ getr R 3 = getr (bc_R0 v) 3 /\ getr R 4 = getr (bc_R0 v) 4.

  (** the frame's tracked cells lie at FR + 24 and above (zlib 1.4): a store to a spill slot FR + d, d <= 16, keeps
      them. (1.3.1: ibframe_sp0, the one slot FR + 0.) *)
  Lemma ibframe_spo : forall (M : word -> option byte) (d x : Z), 0 <= d <= 16 ->
    ibframe v M -> ibframe v (wbytes M (zw (bc_sp v - IB_FRAME + d)) (Z_to_le_bytes 8 x)).
  Proof.
    intros M d x Hd Hfr. pose proof C as C'.
    destruct C' as [_ Csp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4).
    assert (Ih : 0 <= AddrP.img_hi) by (apply Z.leb_le; vm_compute; reflexivity). unfold IB_FRAME in Csp1.
    assert (HA : agree_out [(bc_sp v - IB_FRAME + d, 8)] M (wbytes M (zw (bc_sp v - IB_FRAME + d)) (Z_to_le_bytes 8 x))).
    { apply agree_out_wbytes; [apply agree_out_refl | unfold IB_FRAME; lia | rewrite length_Z_to_le_bytes; unfold IB_FRAME; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [in_franges]. lia. }
    destruct Hfr as (Fsv & F120 & F72 & F80 & F96 & F64 & F112 & F56 & F32 & F48 & F8 & F40 & F24 & F16 & F88 & F104).
    unfold ibframe, IB_FRAME in *.
    split.
    { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
      assert (Ho : 136 <= o <= 232).
      { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
      eapply cell_agree_out; [exact HA | intros y Hy Hin; cbn [in_franges] in Hin; cbn [Z.of_nat] in Hy; lia
                             | lia | lia | exact Fq]. }
    repeat match goal with |- _ /\ _ => split end;
      first [ exact I
            | eapply cell_agree_out; [exact HA | intros y Hy Hin; cbn [in_franges] in Hin; cbn [Z.of_nat] in Hy; lia
                                     | lia | lia | eassumption] ].
  Qed.

  (** IBMEM across a spill store (sd s11, 8(sp) / sd s1, 16(sp)) *)
  Lemma ibmem_spo : forall (b : ibst) (I0 : Z) (M : word -> option byte) (d x : Z), 0 <= d <= 16 ->
    IBMEM v b I0 M -> IBMEM v b I0 (wbytes M (zw (bc_sp v - IB_FRAME + d)) (Z_to_le_bytes 8 x)).
  Proof.
    intros b I0 M d x Hd HM.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4).
    assert (Ih : 0 <= AddrP.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    pose proof rod_below_img as RB.
    unfold IB_FRAME in *.
    set (M' := wbytes M (zw (bc_sp v - 240 + d)) (Z_to_le_bytes 8 x)).
    assert (HA : agree_out [(bc_sp v - 240 + d, 8)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | clear - Csp1 Ih Hd; lia
                              | rewrite length_Z_to_le_bytes; clear - Csp2 Hd; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [in_franges]. clear - Hy. lia. }
    assert (HMm : forall y : word, M y <> None -> M' y <> None) by (intros y Hy; apply wbytes_grows, Hy).
    assert (Rod : forall y : word, ROD6P_LO <= bv_unsigned y < ROD6P_HI -> M' y = M y).
    { intros y Hy. apply HA. cbn [in_franges]. clear - Hy RB Csp1 Ih Hd. lia. }
    (* lia meets the context's separation disjunctions in every call: one fact per region, then clear them *)
    assert (DjS : forall a' n', bc_S v <= a' -> a' + n' <= bc_S v + 7176 -> disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. clear - H1 H2 Hy DfS Hd. lia. }
    assert (DjF : forall a' n', bc_sp v - 240 + 24 <= a' -> a' + n' <= bc_sp v ->
                                disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. clear - H1 H2 Hy Hd. lia. }
    assert (DjZ : forall a' n', bc_ZP v <= a' -> a' + n' <= bc_ZP v + 112 -> disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. clear - H1 H2 Hy DfZ Hd. lia. }
    assert (DjC : forall a' n', bc_CP v <= a' -> a' + n' <= bc_CP v + 48 -> disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. clear - H1 H2 Hy DfC Hd. lia. }
    assert (DjW : forall a' n', bc_W v <= a' -> a' + n' <= bc_W v + bc_WN v ->
                                disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. clear - H1 H2 Hy DfW Hd. lia. }
    assert (DjI : forall a' n', (bc_NIN v <= a' /\ a' + n' <= bc_NIN v + bc_NN v)
                                \/ (bc_INP v <= a' /\ a' + n' <= bc_INP v + bc_INN v) ->
                                disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' Ha y Hy. cbn [in_franges]. clear - Ha Hy DNf DIf Hd. lia. }
    pose proof (ibframe_spo M d x Hd) as FrS. unfold IB_FRAME in FrS. fold M' in FrS.
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW Sb.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    constructor; try unfold IB_FRAME in *; fold M'.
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
    - exact (FrS Mfr).
    - intros y Hy. apply HMm, MmF, Hy.
    - intros y Hy. apply HMm, MmZ, Hy.
    - intros y Hy. apply HMm, MmS, Hy.
    - intros y Hy. apply HMm, MmW, Hy.
    - intros y Hy. apply HMm, MmC, Hy.
    - eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact Marr].
  Qed.

  (** a spill's cell across the next pointer's store *)
  Lemma cell_spo_nx : forall (M : word -> option byte) (d z y : Z), 0 <= d <= 16 ->
    cell DPImg.psegs M (bc_sp v - IB_FRAME + d) 8 z ->
    cell DPImg.psegs (wbytes M (zw (bc_sp v - IB_FRAME + 128)) (Z_to_le_bytes 8 y)) (bc_sp v - IB_FRAME + d) 8 z.
  Proof.
    intros M d z y Hd Hc. pose proof C as C'.
    destruct C' as [_ Csp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4).
    assert (Ih : 0 <= AddrP.img_hi) by (apply Z.leb_le; vm_compute; reflexivity). unfold IB_FRAME in *.
    assert (HA : agree_out [(bc_sp v - 240 + 128, 8)] M (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 y))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros w Hw. rewrite length_Z_to_le_bytes in Hw. cbn [in_franges]. lia. }
    eapply cell_agree_out; [exact HA | intros w Hw Hin; cbn [in_franges] in Hin; cbn [Z.of_nat] in Hw; lia
                           | lia | lia | exact Hc].
  Qed.
End Spill.

Section Loop2.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ls_loop2 : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (c : Z),
    IBMEM v b I0 M -> IBFIXS1 v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    ib_cofs (is_lencode (w_s (b_w b))) ->
    getr R 9 = zw (ir_bits (w_r (b_w b))) -> getr R 10 = zw (ib_codeptr v (is_lencode (w_s (b_w b)))) ->
    getr R 25 = zw (code_bits c) -> getr R 8 = zw (code_val c) ->
    getr R 27 = zw (Z.ones (code_bits c + code_op c)) -> cell DPImg.psegs M (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v) ->
    cell DPImg.psegs M (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out ->
    1 <= code_op c -> code_bits c + code_op c <= 15 ->
    (forall h', 0 <= h' -> 0 <= ls_idx2 c h' < cext (is_lencode (w_s (b_w b)))
       /\ code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 c h')) <= 15) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> code_bits c <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    15 < ir_bits (w_r (b_w b)) + 8 * Z.of_nat (S k) ->
    ir_bits (w_r (b_w b)) < code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                                         (ls_idx2 c (ir_hold (w_r (b_w b))))) ->
    match DECODE_k (S k) (is_lencode (w_s (b_w b))) (ls_idx2 c) (fun here => wrap32 (code_bits c + code_bits here))
            (b_w b) with
    | ARun h2 w2 => exists R1 M1,
        msteps DPImg.psegs (mkst R (zw ls_H2) M s6p_rom) (mkst R1 (zw ls_C2) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w2) I0 M1 /\ IBFIXS1 v R1 /\ IBVARS v w2 R1
        /\ getr R1 9 = zw (ir_bits (w_r w2)) /\ getr R1 10 = zw (ib_codeptr v (is_lencode (w_s (b_w b))))
        /\ getr R1 25 = zw (code_bits c) /\ getr R1 8 = zw (code_val c)
        /\ getr R1 27 = zw (Z.ones (code_bits c + code_op c))
        /\ getr R1 13 = zw (ib_codeptr v (is_lencode (w_s (b_w b))) + 4 * ls_idx2 c (ir_hold (w_r w2)))
        /\ getr R1 12 = zw (code_bits h2)
        /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v)
        /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
        /\ w_s w2 = w_s (b_w b) /\ w_c w2 = w_c (b_w b)
        /\ ir_put (w_r w2) = ir_put (w_r (b_w b)) /\ ir_left (w_r w2) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) /\ 0 <= ir_bits (w_r w2) < 64
        /\ h2 = cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 c (ir_hold (w_r w2)))
        /\ code_bits c + code_bits h2 <= ir_bits (w_r w2)
        /\ (forall j, 0 <= j < ir_have (w_r w2) -> 0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2) + j) < 256)
    | ALeave w2 => exists R1 M1,
        msteps DPImg.psegs (mkst R (zw ls_H2) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w2) I0 M1 /\ IBFIXS1 v R1 /\ ir_have (w_r w2) = 0
        /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v)
        /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
        /\ getr R1 20 = zw (ir_left (w_r w2))
        /\ getr R1 10 = zw (bc_CP v) /\ getr R1 11 = zw (bc_sp v - IB_FRAME + 128) /\ getr R1 1 = zw ls_R2
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH];
      intros b I0 R M c HM HF HV Hm Hcofs G9 G10 G24 G8 G25 Csp0 Csp16 Hop Hbo L2 Hh Hb Hin Hk Miss;
      pose proof C as C';
      destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                      NI DNf DNZ DNS DNC DNW Sb];
      destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4); destruct CS as (CS1 & CS2 & CS3);
      destruct CC as (CC1 & CC2 & CC3); destruct CI as (CI1 & CI2 & CI3); destruct NI as (NI1 & NI2 & NI3 & NI4);
      clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CZ CW Sb;
      pose proof HM as HM';
      destruct HM' as [Mrod _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ Mtab Mfr MmF _ _ _ _ Marr];
      destruct Mfr as (_ & F120 & _);
      pose proof HF as (F2 & F26 & F22 & F23 & F3 & F4); pose proof HV as (V18 & V21 & V20 & V27 & V19);
      destruct (ib_tab_cells v C _ M _ Mrod Marr Hcofs) as (TAB & TABr & TA0 & TAn);
      pose proof (ib_tab_frame v _ C Hcofs) as TF;
      unfold IB_FRAME in *;
      pose proof (code_bits_range c) as Rcb; pose proof (code_op_range c) as Rop; pose proof (code_val_range c) as Rva;
      pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 c (ir_hold (w_r (b_w b)))))) as Rb2;
      (destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1];
       [ (* no input: up to in() *)
         rewrite decode_k_leave by (first [cbv beta; rewrite code_at_cat, wrap32_id by lia; exact Miss | exact H0]);
         rewrite H0 in V20;
         destruct (ls_call2 M R (bc_sp v - 240) (bc_CP v) F2 V20 F22 ltac:(lia)
                     ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) F120)
           as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1);
         exists R1, M; split; [exact MS|]; split; [apply ib_mframe_refl|];
         split; [destruct b; exact HM|]; split; [unfold IBFIXS1; rewrite !FR1 by reflexivity; exact HF|];
         split; [exact H0|]; split; [exact Csp0|]; split; [exact Csp16|]; rewrite !FR1 by reflexivity;
         split; [exact V19|]; split; [exact R1_10|]; split; [exact R1_11 | exact R1_1]
       | ]).
    all: rewrite decode_k_pull by (first [cbv beta; rewrite code_at_cat, wrap32_id by lia; exact Miss | exact H1]).
    all: destruct Hv1 as [Hv1|Hv1]; [contradiction|].
    all: assert (Hb40 : code_bits c <= ir_bits (w_r (b_w b)) <= 40)
           by (destruct (L2 (ir_hold (w_r (b_w b))) ltac:(lia)) as (_ & Bs); rewrite ?Nat2Z.inj_succ in Hk;
               cbn [Z.of_nat] in Hk; lia).
    all: assert (Hh31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
    all: assert (Hnx : 1 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 63 - 1) by (clear - Hv1 Hv0 H1 NI1 NI2 NI4 CI1 CI2; lia).
    all: assert (HnF : I0 + ir_next (w_r (b_w b)) + 1 <= bc_sp v - 240 + 128
                       \/ bc_sp v - 240 + 136 <= I0 + ir_next (w_r (b_w b))) by (clear - Hv1 Hv0 H1 DIf DNf; lia).
    all: pose proof (Min 0 ltac:(lia)) as Cby; cbv beta in Cby; rewrite Z.mul_0_r, !Z.add_0_r in Cby.
    all: pose proof (Hin 0 ltac:(lia)) as Hby; rewrite Z.add_0_r in Hby.
    all: pose proof (ibmem_pull1 v C b I0 M HM ltac:(lia)) as HM1; unfold IB_FRAME in HM1.
    all: assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                      = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                                * 2 ^ ir_bits (w_r (b_w b))) by (apply pull1_hold40; lia).
    all: assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
           by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
    all: assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
           by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
    all: assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 (b_w b))) ->
                       0 <= arr_get (ic_input (w_c (pull1 (b_w b)))) (ir_next (w_r (pull1 (b_w b))) + j) < 256)
           by (intros j Hj; rewrite Pv in Hj; unfold pull1; cbn [w_c w_r wset_r ir_next];
               replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (1 + j)) by lia; apply Hin; lia).
    all: assert (Ph2 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ ir_bits (w_r (pull1 (b_w b))))
           by (rewrite Ph, Pb; apply pull1_lt40; lia).
    all: destruct (L2 (ir_hold (w_r (pull1 (b_w b)))) ltac:(lia)) as (Ix' & Bs').
    all: rewrite Ph in Ix', Bs'.
    all: pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 c (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b)))))) as Rb2'.
    all: assert (MFw : ib_mframe v M (wbytes M (zw (bc_sp v - 240 + 128))
                                        (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))))
           by (apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia).
    all: assert (Csp1' : cell DPImg.psegs (wbytes M (zw (bc_sp v - 240 + 128))
                                             (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))
                           (bc_sp v - 240 + 8) 8 (bc_ZP v))
           by (pose proof (cell_spo_nx v C M 8 (bc_ZP v) (I0 + ir_next (w_r (b_w b)) + 1) ltac:(lia)) as X;
               unfold IB_FRAME in X; exact (X Csp0)).
    all: assert (Csp16' : cell DPImg.psegs (wbytes M (zw (bc_sp v - 240 + 128))
                                              (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))
                            (bc_sp v - 240 + 16) 8 AddrP.f_ib_out)
           by (pose proof (cell_spo_nx v C M 16 AddrP.f_ib_out (I0 + ir_next (w_r (b_w b)) + 1) ltac:(lia)) as X;
               unfold IB_FRAME in X; exact (X Csp16)).
    all: assert (HV1 : forall R1, getr R1 18 = zw (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b)))
                                                   (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b))) ->
                       getr R1 22 = zw (ir_bits (w_r (b_w b)) + 8) -> getr R1 21 = zw (ir_have (w_r (b_w b)) - 1) ->
                       getr R1 26 = getr R 26 -> getr R1 20 = getr R 20 -> IBVARS v (pull1 (b_w b)) R1)
           by (intros R1 Q18 Q21 Q20 Q27 Q19; unfold IBVARS; cbv zeta; rewrite Ph, Pb, Pv;
               split; [exact Q18|]; split; [exact Q21|]; split; [exact Q20|]; rewrite Q27, Q19;
               split; [exact V27 | exact V19]).
    all: destruct (Z_le_gt_dec (code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                   (ls_idx2 c (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b)))
                                           (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b))))))
                               (ir_bits (w_r (b_w b)) + 8)) as [Hit|Miss'].
    (* a hit after the byte (one trip left, or more) *)
    (*          (    , proof only): the old `1, 3:` sentence (2.32u at load 226) as two sentences, goal 1 then the old
       goal 3 (now goal 2); the tactic text is the old one *)
    1: destruct (ls_pull2_hit M R (bc_sp v - 240) (ib_codeptr v (is_lencode (w_s (b_w b))))
                      (cext (is_lencode (w_s (b_w b)))) c (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                      (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                      (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                      (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                      F2 G10 G24 G8 G25 V18 G9 V21 V20 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) TA0 TAn
                      Hop Hbo Hh Hb40 ltac:(lia) ltac:(lia) Hnx Hby HnF ltac:(lia) TAB Mnx Cby
                      ltac:(intros x Hx; apply MmF; lia) Hit)
            as (R1 & MS1 & R1_18 & R1_9 & R1_21 & R1_20 & R1_13 & R1_12 & FR1);
          first [rewrite decode_k_zero
                | rewrite decode_k_hit by (cbv beta; rewrite code_at_cat;
                                           change (w_s (pull1 (b_w b))) with (w_s (b_w b)); rewrite Ph, Pb;
                                           rewrite wrap32_id by first [ solve [clear - Rcb Rb2' Bs'; lia] | lia ]; exact Hit)];
          rewrite code_at_cat; change (w_s (pull1 (b_w b))) with (w_s (b_w b));
          exists R1, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)));
          split; [exact MS1|]; split; [exact MFw|]; split; [exact HM1|];
          split; [unfold IBFIXS1; rewrite !FR1 by reflexivity; exact HF|];
          split; [apply HV1; [exact R1_18 | exact R1_21 | exact R1_20 | apply FR1; reflexivity | apply FR1; reflexivity]|];
          split; [rewrite Pb; exact R1_9|];
          split; [rewrite FR1 by reflexivity; exact G10|]; split; [rewrite FR1 by reflexivity; exact G24|];
          split; [rewrite FR1 by reflexivity; exact G8|]; split; [rewrite FR1 by reflexivity; exact G25|];
          split; [rewrite Ph; exact R1_13|]; split; [rewrite Ph; exact R1_12|];
          split; [exact Csp1'|]; split; [exact Csp16'|];
          split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
          split; [exact Ph2|]; split; [rewrite Pb; lia|]; split; [reflexivity|];
          split; [rewrite Ph, Pb; exact Hit | exact Pin].
    2: clear IH.   (*           the hit block does not use the induction hypothesis; its ltac:(lia) calls saw it *)
    2: destruct (ls_pull2_hit M R (bc_sp v - 240) (ib_codeptr v (is_lencode (w_s (b_w b))))
                      (cext (is_lencode (w_s (b_w b)))) c (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                      (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                      (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                      (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                      F2 G10 G24 G8 G25 V18 G9 V21 V20 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) TA0 TAn
                      Hop Hbo Hh Hb40 ltac:(lia) ltac:(lia) Hnx Hby HnF ltac:(lia) TAB Mnx Cby
                      ltac:(intros x Hx; apply MmF; lia) Hit)
            as (R1 & MS1 & R1_18 & R1_9 & R1_21 & R1_20 & R1_13 & R1_12 & FR1);
          first [rewrite decode_k_zero
                | rewrite decode_k_hit by (cbv beta; rewrite code_at_cat;
                                           change (w_s (pull1 (b_w b))) with (w_s (b_w b)); rewrite Ph, Pb;
                                           rewrite wrap32_id by first [ solve [clear - Rcb Rb2' Bs'; lia] | lia ]; exact Hit)];
          rewrite code_at_cat; change (w_s (pull1 (b_w b))) with (w_s (b_w b));
          exists R1, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)));
          split; [exact MS1|]; split; [exact MFw|]; split; [exact HM1|];
          split; [unfold IBFIXS1; rewrite !FR1 by reflexivity; exact HF|];
          split; [apply HV1; [exact R1_18 | exact R1_21 | exact R1_20 | apply FR1; reflexivity | apply FR1; reflexivity]|];
          split; [rewrite Pb; exact R1_9|];
          split; [rewrite FR1 by reflexivity; exact G10|]; split; [rewrite FR1 by reflexivity; exact G24|];
          split; [rewrite FR1 by reflexivity; exact G8|]; split; [rewrite FR1 by reflexivity; exact G25|];
          split; [rewrite Ph; exact R1_13|]; split; [rewrite Ph; exact R1_12|];
          split; [exact Csp1'|]; split; [exact Csp16'|];
          split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
          split; [exact Ph2|]; split; [rewrite Pb; lia|]; split; [reflexivity|];
          split; [rewrite Ph, Pb; exact Hit | exact Pin].
    (* one trip left and still a miss: impossible, last.bits + here.bits <= 15 < bits + 8 *)
    - exfalso. rewrite ?Nat2Z.inj_succ in Hk. cbn [Z.of_nat] in Hk. lia.
    (* more trips and still a miss: the have test again, then the trips left *)
    - apply Z.gt_lt in Miss'.
      destruct (ls_pull2_miss M R (bc_sp v - 240) (ib_codeptr v (is_lencode (w_s (b_w b))))
                  (cext (is_lencode (w_s (b_w b)))) c (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                  (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                  (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                  (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                  F2 G10 G24 G8 G25 V18 G9 V21 V20 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) TA0 TAn
                  Hop Hbo Hh Hb40 ltac:(lia) ltac:(lia) Hnx Hby HnF ltac:(lia) TAB Mnx Cby
                  ltac:(intros x Hx; apply MmF; lia) Miss')
        as (R1 & MS1 & R1_18 & R1_9 & R1_21 & R1_20 & R1_13 & R1_12 & FR1).
      assert (HF1 : IBFIXS1 v R1) by (unfold IBFIXS1; rewrite !FR1 by reflexivity; exact HF).
      assert (HV1' : IBVARS v (pull1 (b_w b)) R1)
        by (apply HV1; [exact R1_18 | exact R1_21 | exact R1_20 | apply FR1; reflexivity | apply FR1; reflexivity]).
      specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ c HM1 HF1 HV1' Hm Hcofs
                    ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_9)
                    ltac:(rewrite FR1 by reflexivity; exact G10) ltac:(rewrite FR1 by reflexivity; exact G24)
                    ltac:(rewrite FR1 by reflexivity; exact G8) ltac:(rewrite FR1 by reflexivity; exact G25)
                    ltac:(unfold IB_FRAME; exact Csp1') ltac:(unfold IB_FRAME; exact Csp16') Hop Hbo L2 Ph2
                    ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Pin
                    ltac:(cbn [b_w bset_w]; rewrite Pb; rewrite !Nat2Z.inj_succ in Hk |- *; lia)
                    ltac:(cbn [b_w bset_w]; change (w_s (pull1 (b_w b))) with (w_s (b_w b)); rewrite Ph, Pb;
                          exact Miss')).
      change (b_w (bset_w b (pull1 (b_w b)))) with (pull1 (b_w b)) in IH.
      change (w_s (pull1 (b_w b))) with (w_s (b_w b)) in IH.
      change (w_c (pull1 (b_w b))) with (w_c (b_w b)) in IH.
      destruct (DECODE_k (S k) (is_lencode (w_s (b_w b))) (ls_idx2 c) (fun here => wrap32 (code_bits c + code_bits here))
                  (pull1 (b_w b))) as [h2 w2 | w2 | rc w2]; [| | exact IH].
      + destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Q9 & Q10 & Q24 & Q8 & Q25 & Q13 & Q12 & Qsp & Qsp16
                        & Es & Ec & Ep & El & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2).
        exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
        split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact Q9|]. split; [exact Q10|].
        split; [exact Q24|]. split; [exact Q8|]. split; [exact Q25|]. split; [exact Q13|]. split; [exact Q12|].
        split; [exact Qsp|]. split; [exact Qsp16|].
        split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
        split; [exact Hb2|]. split; [exact Eh2|]. split; [exact Hcb2 | exact Hin2].
      + destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Qsp & Qsp16 & Q19 & Q10 & Q11 & Q1).
        exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
        split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|]. split; [exact Qsp|]. split; [exact Qsp16|].
        split; [exact Q19|]. split; [exact Q10|]. split; [exact Q11 | exact Q1].
  Qed.
End Loop2.
End FXG.
