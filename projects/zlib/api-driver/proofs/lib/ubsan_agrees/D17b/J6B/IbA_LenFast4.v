(*            (E24b, LEN's fast path, the memory after it): IBMEM for the state back_fast leaves, from IBMEM before
   it, the zones the fast path writes (LEN's stores, inflate_fast's FFall zones, the frame's next), and the cells
   it leaves there.  The unread input only shrinks from its front. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(** the zones LEN's fast path writes: the callees' stack, next in the frame, strm's cursors and msg, the state's mode /
    whave / hold / bits, the window *)
Definition lfw_F (v : ibcv) : franges :=
  [(bc_sp v - IB_FRAME - 4096, 4096); (bc_sp v - IB_FRAME + 144, 8); (bc_ZP v, 56); (bc_S v + 8, 4);
   (bc_S v + 76, 4); (bc_S v + 96, 12); (bc_W v, bc_WN v)].

Section Post.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_lenfast : forall (b : ibst) (I0 : Z) (M M' : word -> option byte) (w' : iw),
    IBMEM v b I0 M ->
    agree_out (lfw_F v) M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    cell s6u_segs M' (bc_S v + 8) 4 (is_mode (w_s w')) -> cell s6u_segs M' (bc_S v + 12) 4 (is_last (w_s w')) ->
    cell s6u_segs M' (bc_S v + 72) 4 (is_wsize (w_s w')) -> cell s6u_segs M' (bc_S v + 76) 4 (is_whave (w_s w')) ->
    cell s6u_segs M' (bc_S v + 88) 8 (bc_W v) ->
    cells s6u_segs M' (bc_W v) 1 1 (bc_WN v) (arr_get (is_window (w_s w'))) ->
    cell s6u_segs M' (bc_sp v - IB_FRAME + 144) 8 (I0 + ir_next (w_r w')) ->
    cell s6u_segs M' (bc_ZP v + 48) 8 (ib_msg_addr (ic_msg (w_c w'))) ->
    (is_mode (w_s w') = LEN ->
       cell s6u_segs M' (bc_S v + 120) 8 (ib_codeptr v (is_lencode (w_s w')))
       /\ cell s6u_segs M' (bc_S v + 128) 8 (ib_codeptr v (is_distcode (w_s w')))
       /\ cell s6u_segs M' (bc_S v + 136) 4 (is_lenbits (w_s w'))
       /\ cell s6u_segs M' (bc_S v + 140) 4 (is_distbits (w_s w'))) ->
    ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    ir_next (w_r (b_w b)) <= ir_next (w_r w') -> 0 <= ir_have (w_r w') ->
    ir_next (w_r w') + ir_have (w_r w') = ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) ->
    is_lens (w_s w') = is_lens (w_s (b_w b)) -> is_work (w_s w') = is_work (w_s (b_w b)) ->
    is_codes (w_s w') = is_codes (w_s (b_w b)) -> is_wnext (w_s w') = is_wnext (w_s (b_w b)) ->
    is_sane (w_s w') = is_sane (w_s (b_w b)) ->
    IBMEM v (bset_w b w') I0 M'.
  Proof.
    intros b I0 M M' w' HM HA HG Cmode Clast Cws Cwh Cwin Cwc Cnx Cmsg Ctab Ein Enx Ehv Esum El Ew Ec Ewn Es.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    unfold IB_FRAME in *.
    (* the disjointness of each kept zone from the written ones, one separation set each *)
    assert (DjS : forall a' n', (bc_S v + 12 <= a' /\ a' + n' <= bc_S v + 76) \/ (bc_S v + 80 <= a' /\ a' + n' <= bc_S v + 96)
                                \/ (bc_S v + 108 <= a' /\ a' + n' <= bc_S v + 7176) -> disj_franges (lfw_F v) a' n').
    { pose proof (bx_d_fS v C) as D1. pose proof (bx_d_ZS v C) as D2. pose proof (bx_d_SW v C) as D3.
      unfold IB_FRAME in D1. intros a' n' Ha x Hx Hin. cbn [in_franges lfw_F] in Hin. unfold IB_FRAME in Hin.
      clear - Ha Hx Hin D1 D2 D3 CS1 CS2 CW3. lia. }
    assert (DjF : forall a' n', bc_sp v - 256 <= a' -> a' + n' <= bc_sp v -> (a' + n' <= bc_sp v - 256 + 144 \/
                                bc_sp v - 256 + 152 <= a') -> disj_franges (lfw_F v) a' n').
    { pose proof (bx_d_fZ v C) as D1. pose proof (bx_d_fS v C) as D2. pose proof (bx_d_fW v C) as D3.
      unfold IB_FRAME in D1, D2, D3. intros a' n' H1 H2 H3 x Hx Hin. cbn [in_franges lfw_F] in Hin. unfold IB_FRAME in Hin.
      clear - H1 H2 H3 Hx Hin D1 D2 D3 CW3. lia. }
    assert (DjZ : forall a' n', bc_ZP v + 56 <= a' -> a' + n' <= bc_ZP v + 112 -> disj_franges (lfw_F v) a' n').
    { pose proof (bx_d_fZ v C) as D1. pose proof (bx_d_ZS v C) as D2. pose proof (bx_d_ZW v C) as D3.
      unfold IB_FRAME in D1. intros a' n' H1 H2 x Hx Hin. cbn [in_franges lfw_F] in Hin. unfold IB_FRAME in Hin.
      clear - H1 H2 Hx Hin D1 D2 D3 CW3. lia. }
    assert (DjC : forall a' n', bc_CP v <= a' -> a' + n' <= bc_CP v + 48 -> disj_franges (lfw_F v) a' n').
    { pose proof (bx_d_fC v C) as D1. pose proof (bx_d_ZC v C) as D2. pose proof (bx_d_SC v C) as D3.
      pose proof (bx_d_CW v C) as D4.
      unfold IB_FRAME in D1. intros a' n' H1 H2 x Hx Hin. cbn [in_franges lfw_F] in Hin. unfold IB_FRAME in Hin.
      clear - H1 H2 Hx Hin D1 D2 D3 D4 CW3. lia. }
    assert (DjI : forall a' n', (bc_NIN v <= a' /\ a' + n' <= bc_NIN v + bc_NN v)
                                \/ (bc_INP v <= a' /\ a' + n' <= bc_INP v + bc_INN v) -> disj_franges (lfw_F v) a' n').
    { pose proof (bx_d_Nf v C) as D1. pose proof (bx_d_NZ v C) as D2. pose proof (bx_d_NS v C) as D3.
      pose proof (bx_d_NW v C) as D4. pose proof (bx_d_If v C) as D5. pose proof (bx_d_IZ v C) as D6.
      pose proof (bx_d_IS v C) as D7. pose proof (bx_d_IW v C) as D8.
      unfold IB_FRAME in D1, D5. intros a' n' Ha x Hx Hin. cbn [in_franges lfw_F] in Hin. unfold IB_FRAME in Hin.
      destruct Ha as [Ha|Ha]; [clear - Ha Hx Hin D1 D2 D3 D4 CW3 | clear - Ha Hx Hin D5 D6 D7 D8 CW3]; lia. }
    assert (Rod : forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> M' x = M x).
    { pose proof (bx_o_Z v C) as O1. pose proof (bx_o_S v C) as O2. pose proof (bx_o_W v C) as O3.
      intros x Hx. apply HA. intros Hin. cbn [in_franges lfw_F] in Hin. unfold IB_FRAME in Hin.
      unfold ROD6_LO, ROD6_HI in Hx. clear - Hx Hin O1 O2 O3 Csp1 CS1 CS2 CW1 CW2 CW3. lia. }
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    constructor; cbn [b_w bset_w b_i b_o]; unfold IB_FRAME in *.
    - intros x Hx. rewrite (Rod x Hx). exact (Mrod x Hx).
    - exact Cmode.
    - exact Clast.
    - exact Cws.
    - exact Cwh.
    - exact Cwin.
    - exact Cwc.
    - (* the unread input: a suffix of what was unread *)
      rewrite Ein. intros j Hj.
      assert (Hj' : 0 <= ir_next (w_r w') - ir_next (w_r (b_w b)) + j < ir_have (w_r (b_w b))) by lia.
      pose proof (Min _ Hj') as Cj. cbv beta in Cj |- *.
      replace (ir_next (w_r (b_w b)) + (ir_next (w_r w') - ir_next (w_r (b_w b)) + j)) with (ir_next (w_r w') + j)
        in Cj by lia.
      replace (I0 + ir_next (w_r (b_w b)) + 1 * (ir_next (w_r w') - ir_next (w_r (b_w b)) + j))
        with (I0 + ir_next (w_r w') + 1 * j) in Cj by lia.
      destruct Mrng1 as [H0|Hr]; [lia|].
      eapply cell_agree_out; [exact HA | apply DjI | lia | lia | exact Cj].
      cbn [Z.of_nat Pos.of_succ_nat]. destruct Hr as [Hr|Hr]; [left | right]; lia.
    - exact Cnx.
    - split; [exact Ehv|].
      destruct (Z.eq_dec (ir_have (w_r w')) 0) as [H0|H1]; [left; exact H0|right].
      destruct Mrng1 as [H0|[Hr|Hr]]; [lia | left | right]; lia.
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
    - destruct Mzs as (Zm & Zs). split; [exact Cmsg|].
      eapply cell_agree_out; [exact HA | apply DjZ; lia | lia | lia | exact Zs].
    - intros Hm. destruct (Ctab Hm) as (T1 & T2 & T3 & T4).
      split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      intros o Ho. rewrite Ec. destruct Marr as (_ & _ & _ & _ & _ & Cc & _).
      eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact Cc].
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
    - intros x Hx. apply HG, MmF, Hx.
    - intros x Hx. apply HG, MmZ, Hx.
    - intros x Hx. apply HG, MmS, Hx.
    - intros x Hx. apply HG, MmW, Hx.
    - intros x Hx. apply HG, MmC, Hx.
    - apply (ibarrs_same v (w_s (b_w b))); [exact El | exact Ew | exact Ec | exact Ewn | exact Es|].
      eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact Marr].
  Qed.
End Post.
End FXG.
