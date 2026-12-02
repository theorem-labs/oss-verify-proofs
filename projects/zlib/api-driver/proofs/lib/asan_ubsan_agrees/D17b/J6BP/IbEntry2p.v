(* ZIB_P, P-TOP (g-residue): the first trip's invariant on the plain image, the P twin of              (       ).
   From the call's memory (at the cell level) the prologue (IbEntry1p) and the dispatch (IbDisp6p) reach TYPE's arm
   with IbLoop6p.ib_inv for the model's start state (InfBackStart.ib_start, which InfBack.inflateBack_m loops from).
   On P the prologue hands IBFIX whole, next sits at FR + 128 and the frame is 240 bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InfBackMu InfBackX InfBackStart.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbDisp6p IbEntry1p IbLoop6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* a disjunction kept out of lia's sight until a call names it *)
Definition eh (P : Prop) : Prop := P.

Section Entry.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation SB := (bc_S v).
  Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation sp := (bc_sp v).
  Local Abbreviation W := (bc_W v).

  (** the call's memory, cell by cell, as the walk reads it *)
  Definition ib_callmem (M : word -> option byte) (ist : inflate_state) (win : arr) (bytes : list Z)
             (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst) : Prop :=
    rod6p_clear M
    /\ cell DPImg.psegs M (ZP + 56) 8 SB /\ cell DPImg.psegs M ZP 8 (bc_NIN v)
    /\ (bc_NIN v <> 0 -> cell DPImg.psegs M (ZP + 8) 4 (zlength bytes))
    /\ cell DPImg.psegs M (SB + 72) 4 (is_wsize ist) /\ cell DPImg.psegs M (SB + 88) 8 W
    /\ cell DPImg.psegs M (SB + 80) 4 (is_wnext ist) /\ cell DPImg.psegs M (SB + 7160) 4 (is_sane ist)
    /\ cells DPImg.psegs M (SB + 168) 2 2 320 (arr_get (is_lens ist))
    /\ cells DPImg.psegs M (SB + 808) 2 2 288 (arr_get (is_work ist))
    /\ cells DPImg.psegs M (SB + 1384) 4 4 1444 (arr_get (is_codes ist))
    /\ cells DPImg.psegs M W 1 1 (bc_WN v) (arr_get win)
    /\ cells DPImg.psegs M (bc_NIN v) 1 1 (bc_NN v) (arr_get (arr_of_list bytes))
    /\ cell DPImg.psegs M CP 8 (bc_INP v) /\ cell DPImg.psegs M (CP + 8) 4 (zlength (snd ic))
    /\ cell DPImg.psegs M (CP + 12) 4 (if fst ic then 1 else 0)
    /\ cell DPImg.psegs M (CP + 16) 8 (ZArmsGen.ibo_total oc) /\ cell DPImg.psegs M (CP + 24) 8 (ZArmsGen.ibo_calls oc)
    /\ cell DPImg.psegs M (CP + 32) 4 (ZArmsGen.ibo_stopped oc) /\ cell DPImg.psegs M (CP + 40) 8 (ZArmsGen.ibo_h oc)
    /\ (fst ic = false -> cells DPImg.psegs M (bc_INP v) 1 1 (bc_INN v) (arr_get (arr_of_list (snd ic))))
    /\ mapped M (sp - IB_FRAME) IB_FRAME /\ mapped M (sp - IB_FRAME - 4096) 4096 /\ mapped M ZP 112
    /\ mapped M SB 7176 /\ mapped M W (bc_WN v) /\ mapped M CP 48.

  Lemma ib_entry : forall (M : word -> option byte) (ist : inflate_state) (win : arr) (in_null : bool) (bytes : list Z)
                          (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
    getr (bc_R0 v) 2 = zw sp -> getr (bc_R0 v) 10 = zw ZP -> getr (bc_R0 v) 11 = zw AddrP.f_ib_in ->
    getr (bc_R0 v) 12 = zw CP -> getr (bc_R0 v) 13 = zw AddrP.f_ib_out -> getr (bc_R0 v) 14 = zw CP ->
    (in_null = true <-> bc_NIN v = 0) -> bc_NN v = zlength bytes -> bc_INN v = zlength (snd ic) -> bc_WN v = 32768 ->
    ib_start_ok ist win in_null bytes ic oc -> ib_callmem M ist win bytes ic oc ->
    exists R1 M1, msteps DPImg.psegs (mkst (bc_R0 v) (zw pcb_ib) M s6p_rom) (mkst R1 (zw (pcb_arm TYPE)) M1 s6p_rom)
      /\ ib_inv v (ib_start ist win in_null bytes ic oc) (bc_NIN v) R1 M1
      /\ (forall x : word, ~ (sp - IB_FRAME <= bv_unsigned x < sp) -> ~ (ZP + 48 <= bv_unsigned x < ZP + 56) ->
            ~ (SB + 8 <= bv_unsigned x < SB + 16) -> ~ (SB + 76 <= bv_unsigned x < SB + 80) -> M1 x = M x)
      /\ (forall x : word, M x <> None -> M1 x <> None).
  Proof.
    intros M ist win in_null bytes ic oc H2 H10 H11 H12 H13 H14 HN HNN HINN HWN SO CM.
    pose proof SO as (A1 & A2 & A3 & AR & Ws & Wn & Sn & Wl & Wb & Nb & N1 & Fb & Fi & In & Il & Ot & Oc & Oh & St).
    pose proof (start_finv ist win in_null bytes ic oc SO) as F0.
    pose proof (start_xinv ist win in_null bytes ic oc SO) as X0.
    destruct CM as (Mrod & CZS & CZN & CZA & CWS & CWP & CWN & CSN & CL & CWk & CC & CWin & CIn & CI0 & CI8 & CI12
                    & CT & CCa & CSt & CH & CINP & MF & MCs & MZ & MS & MW & MC).
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS CC' CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ
                    DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC' as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & NI4).
    (* every disjunction (and the two implications) out of lia's sight; a call that needs one unfolds it *)
    repeat match goal with H : ?A \/ ?B |- _ => change (eh (A \/ B)) in H end.
    change (eh (0 < bc_NN v -> 0 < bc_NIN v)) in NI4. change (eh (in_null = true <-> bc_NIN v = 0)) in HN.
    change (eh (in_null = true -> bytes = [])) in Nb. change (eh (in_null = false -> fst ic = true)) in N1.
    set (have := if in_null then 0 else zlength bytes).
    assert (Hav : 0 <= zlength bytes < 2 ^ 31).
    { pose proof (zlength_nonneg bytes). unfold eh in Nb, N1. destruct in_null; [rewrite (Nb eq_refl); change (zlength (@nil Z)) with 0; lia|].
      rewrite (N1 eq_refl) in In. lia. }
    assert (Hhv : 0 <= have < 2 ^ 31) by (unfold have; destruct in_null; lia).
    (* the prologue *)
    destruct (ib_prologue v C M (bc_NIN v) (zlength bytes) (is_wsize ist) H2 H10 H11 H12 H13 H14 ltac:(lia) Hav Ws
                CZS CZN CZA CWS CWP MF MZ MS)
      as (R' & M' & MS1 & HFp & R18 & R21 & R20 & R27 & R19 & R10 & FRM & C128 & C8 & C12 & C64 & C48 & AG & GR).
    assert (Ehave : (if bc_NIN v =? 0 then 0 else zlength bytes) = have).
    { unfold have. unfold eh in HN. destruct in_null.
      - rewrite (proj1 HN eq_refl). reflexivity.
      - destruct (Z.eqb_spec (bc_NIN v) 0) as [E|E]; [| reflexivity].
        apply (proj2 HN) in E. discriminate E. }
    rewrite Ehave in R20.
    (* the dispatch to TYPE's arm *)
    assert (Mrod' : rod6p_clear M').
    { intros x Hx. rewrite AG; [exact (Mrod x Hx) | ..]; unfold ROD6P_LO, ROD6P_HI, IB_FRAME in *;
        clear - Hx Csp1 OZ OS CZ1 CZ2 CS1 CS2; unfold eh in *; lia. }
    pose proof FRM as FRM'. unfold ibframe in FRM'.
    destruct FRM' as (_ & _ & _ & _ & _ & _ & F112 & _ & _ & _ & _ & _ & _ & _ & _ & F104).
    pose proof HFp as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4).
    destruct (ib_disp TYPE R' M' (sp - IB_FRAME) ltac:(left; reflexivity) Mrod' F2 R10 ltac:(unfold IB_FRAME in *; lia)
                F112 F104) as (R1 & MSd & _ & _ & FRd).
    (* the four written ranges, and every other range of the relation apart from them *)
    unfold IB_FRAME in *.
    assert (AGo : agree_out [(sp - 240, 240); (ZP + 48, 8); (SB + 8, 8); (SB + 76, 4)] M M').
    { intros x Hx. cbn [in_franges] in Hx. apply AG; intros Hin; apply Hx; lia. }
    set (F := [(sp - 240, 240); (ZP + 48, 8); (SB + 8, 8); (SB + 76, 4)]) in AGo.
    assert (DjS : forall a n, (SB + 16 <= a /\ a + n <= SB + 76) \/ (SB + 80 <= a /\ a + n <= SB + 7176) ->
                  disj_franges F a n).
    { intros a n Ha x Hx Hin. unfold F in Hin. cbn [in_franges] in Hin. clear - Ha Hx Hin Sb DZS CS1 CZ1.
      unfold eh in *. lia. }
    assert (DjZ : disj_franges F (ZP + 56) 8).
    { intros x Hx Hin. unfold F in Hin. cbn [in_franges] in Hin. clear - Hx Hin DfZ DZS CS1 CZ1. unfold eh in *. lia. }
    assert (DjW : disj_franges F W (bc_WN v)).
    { intros x Hx Hin. unfold F in Hin. cbn [in_franges] in Hin. clear - Hx Hin DfW DZW DSW CS1 CZ1 CW1.
      unfold eh in *. lia. }
    assert (DjN : disj_franges F (bc_NIN v) (bc_NN v)).
    { intros x Hx Hin. unfold F in Hin. cbn [in_franges] in Hin. clear - Hx Hin DNf DNZ DNS CS1 CZ1 NI1.
      unfold eh in *. lia. }
    assert (DjC : disj_franges F CP 48).
    { intros x Hx Hin. unfold F in Hin. cbn [in_franges] in Hin. clear - Hx Hin DfC DZC DSC CS1 CZ1 CC1.
      unfold eh in *. lia. }
    assert (DjI : disj_franges F (bc_INP v) (bc_INN v)).
    { intros x Hx Hin. unfold F in Hin. cbn [in_franges] in Hin. clear - Hx Hin DIf DIZ DIS CS1 CZ1 CI1.
      unfold eh in *. lia. }
    assert (Dsub : forall a n a' n', disj_franges F a n -> a <= a' -> a' + n' <= a + n -> disj_franges F a' n')
      by (intros a n a' n' D Ha1 Ha2 x Hx; apply D; lia).
    assert (GRm : forall a n, mapped M a n -> mapped M' a n) by (intros a n Hm x Hx; apply GR, Hm, Hx).
    exists R1, M'. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MSd)|].
    split.
    2:{ split; [exact AG | exact GR]. }
    unfold ib_inv. split; [| split; [| split; [| split; [exact F0 | split; [exact X0 | exact (GRm _ _ MCs)]]]]].
    - (* IBMEM at the start state *)
      unfold ib_start. cbv zeta.
      constructor; cbn [b_w b_i b_o w_s w_c w_r is_mode is_last is_wsize is_whave is_window is_lens is_work is_codes
                        is_wnext is_sane ir_next ir_have ic_input ic_msg iset_whave iset_last iset_mode iset_window].
      + exact Mrod'.
      + exact C8.
      + exact C12.
      + eapply cell_agree_out; [exact AGo | apply DjS; cbn; lia | lia | cbn; lia | exact CWS].
      + exact C64.
      + eapply cell_agree_out; [exact AGo | apply DjS; cbn; lia | lia | cbn; lia | exact CWP].
      + eapply cells_agree_out; [exact AGo | apply (Dsub _ _ _ _ DjW); lia | cbn; lia | lia | lia | exact CWin].
      + intros j Hj. replace (bc_NIN v + 0 + 1 * j) with (bc_NIN v + 1 * j) by lia. replace (0 + j) with j by lia.
        assert (Hj' : 0 <= j < bc_NN v).
        { unfold eh in HN, Nb. destruct in_null; [cbn in Hj; lia | rewrite HNN; exact Hj]. }
        eapply cell_agree_out; [exact AGo | | lia | cbn; lia | exact (CIn j Hj')].
        apply (Dsub _ _ _ _ DjN); cbn; lia.
      + replace (bc_NIN v + 0) with (bc_NIN v) by lia. exact C128.
      + split; [destruct in_null; cbn; lia|]. unfold eh in HN. destruct in_null; [left; reflexivity|].
        right; left. cbn. rewrite <- HNN. lia.
      + split; [eapply cell_agree_out; [exact AGo | apply (Dsub _ _ _ _ DjC); cbn; lia | lia | cbn; lia | exact CI0]|].
        split; [eapply cell_agree_out; [exact AGo | apply (Dsub _ _ _ _ DjC); cbn; lia | lia | cbn; lia | exact CI8]|].
        split; [eapply cell_agree_out; [exact AGo | apply (Dsub _ _ _ _ DjC); cbn; lia | lia | cbn; lia | exact CI12]|].
        split; [eapply cell_agree_out; [exact AGo | apply (Dsub _ _ _ _ DjC); cbn; lia | lia | cbn; lia | exact CT]|].
        split; [eapply cell_agree_out; [exact AGo | apply (Dsub _ _ _ _ DjC); cbn; lia | lia | cbn; lia | exact CCa]|].
        split; [eapply cell_agree_out; [exact AGo | apply (Dsub _ _ _ _ DjC); cbn; lia | lia | cbn; lia | exact CSt]|].
        eapply cell_agree_out; [exact AGo | apply (Dsub _ _ _ _ DjC); cbn; lia | lia | cbn; lia | exact CH].
      + intros Hf. split; [symmetry; exact HINN|].
        eapply cells_agree_out; [exact AGo | apply (Dsub _ _ _ _ DjI); lia | cbn; lia | lia | lia | exact (CINP Hf)].
      + split; [exact C48|].
        eapply cell_agree_out; [exact AGo | exact DjZ | lia | cbn; lia | exact CZS].
      + intros E. exfalso. unfold TYPE, LEN in E. lia.
      + exact FRM.
      + exact (GRm _ _ MF).
      + exact (GRm _ _ MZ).
      + exact (GRm _ _ MS).
      + exact (GRm _ _ MW).
      + exact (GRm _ _ MC).
      + unfold ibarrs. cbn [w_s is_lens is_work is_codes is_wnext is_sane iset_whave iset_last iset_mode iset_window].
        destruct AR as (AR1 & AR2 & AR3).
        split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
        split; [eapply cells_agree_out; [exact AGo | apply DjS; right; lia | cbn; lia | lia | lia | exact CL]|].
        split; [eapply cells_agree_out; [exact AGo | apply DjS; right; lia | cbn; lia | lia | lia | exact CWk]|].
        split; [eapply cells_agree_out; [exact AGo | apply DjS; right; lia | cbn; lia | lia | lia | exact CC]|].
        split; [exact AR1|]. split; [exact AR2|]. split; [exact AR3|].
        split; [eapply cell_agree_out; [exact AGo | apply DjS; right; cbn; lia | lia | cbn; lia | exact CWN]|].
        eapply cell_agree_out; [exact AGo | apply DjS; right; cbn; lia | lia | cbn; lia | exact CSN].
    - unfold IBFIX. rewrite !FRd by reflexivity.
      split; [exact F2|]. split; [exact F26|]. split; [exact F22|]. split; [exact F9|]. split; [exact F23|].
      split; [exact F24|]. split; [exact F3 | exact F4].
    - unfold IBVARS, ib_start. cbv zeta. cbn [b_w w_r w_s ir_hold ir_bits ir_have ir_put ir_left is_wsize iset_whave
                                               iset_last iset_mode iset_window].
      rewrite !FRd by reflexivity.
      split; [exact R18|]. split; [exact R21|]. split; [exact R20|].
      split; [rewrite R27; f_equal; lia | exact R19].
  Qed.
End Entry.
