(*            (E24b, LEN's fast path, the memory at the call): inflate_fast's back-mode precondition (IfBkSpec's
   iff_pre_bk at infback.c's fixed tables) after LEN's stores, from IBMEM and the loop invariant's facts.  The
   state's scalars the walk does not track are read from memory (IbA_LenFast1.sfill); the input is just the unread
   bytes (IbFastShift.ib_normc), whose memory IBMEM holds. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require RefMemcpyLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IfwLayout. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IfBkSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IbFastShift. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbRomL6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbA_LenFast1 IbA_LenFast2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(** mapped bytes read as some value *)
Lemma rdn_some : forall segs (mem : word -> option byte) n (a : word),
  (forall k, (k < n)%nat -> mem (a + nat_to_word k)%bv <> None) ->
  exists bs, rdn segs mem a n = Some bs /\ length bs = n.
Proof.
  intros segs mem n. induction n as [|n IH]; intros a H.
  - exists []. split; reflexivity.
  - cbn [rdn]. destruct (mem a) as [b|] eqn:E.
    + destruct (IH (a + 1)%bv) as (bs & Hr & Hl).
      { intros k Hk. assert (E2 : (a + 1 + nat_to_word k)%bv = (a + nat_to_word (S k))%bv)
          by (rewrite word1_nat, nat_to_word_add_merge; reflexivity).
        rewrite E2. apply H. lia. }
      rewrite Hr. exists (b :: bs). split; [reflexivity | cbn [length]; lia].
    + exfalso. apply (H 0%nat ltac:(lia)). rewrite word_add_0. exact E.
Qed.

Lemma cell_of_mapped : forall segs (mem : word -> option byte) (a : Z) (w : nat),
  0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> mapped mem a (Z.of_nat w) -> exists x, cell segs mem a w x.
Proof.
  intros segs mem a w Ha Hw HM.
  destruct (rdn_some segs mem w (zw a)) as (bs & Hr & Hl).
  { intros k Hk. rewrite <- zw_add_nat. apply HM. rewrite u_zw_small by lia. lia. }
  exists (bytes_le_to_Z bs). unfold cell. rewrite Hr. f_equal. rewrite <- Hl. symmetry.
  apply RefMemcpyLib.Z_to_le_bytes_lez.
Qed.

(** lf_s's fields *)
Lemma lf_s_proj : forall w,
  is_mode (lf_s w) = is_mode (w_s w) /\ is_last (lf_s w) = is_last (w_s w) /\ is_wsize (lf_s w) = is_wsize (w_s w)
  /\ is_wnext (lf_s w) = is_wnext (w_s w) /\ is_window (lf_s w) = is_window (w_s w)
  /\ is_lencode (lf_s w) = is_lencode (w_s w) /\ is_distcode (lf_s w) = is_distcode (w_s w)
  /\ is_lenbits (lf_s w) = is_lenbits (w_s w) /\ is_distbits (lf_s w) = is_distbits (w_s w)
  /\ is_codes (lf_s w) = is_codes (w_s w) /\ is_lens (lf_s w) = is_lens (w_s w) /\ is_work (lf_s w) = is_work (w_s w)
  /\ is_sane (lf_s w) = is_sane (w_s w) /\ is_hold (lf_s w) = ir_hold (w_r w) /\ is_bits (lf_s w) = ir_bits (w_r w).
(*                    lf_s has no whave test at 1.4 (the lead's IbA_LenFast1 of p7) *)
Proof. intros w. unfold lf_s. repeat split; reflexivity. Qed.

Lemma lf_s_whave : forall w, 0 <= is_whave (lf_s w) < 2 ^ 31 \/ True.
Proof. intros w. right. exact I. Qed.

Lemma ret_ok_lf_A : ret_ok (zw lf_A).
Proof. unfold ret_ok, lf_A. vm_compute. reflexivity. Qed.

Lemma ib_codeptr_addr : forall v p, ib_codeptr v p = codeptr_addr IB_LENFIX IB_DISTFIX (bc_S v) p.
Proof. intros v [ofs| |]; reflexivity. Qed.

(** the stores LEN makes before the call *)
Definition lf_F (v : ibcv) : franges := [(bc_ZP v, 36); (bc_S v + 76, 4); (bc_S v + 96, 12)].

Local Ltac dj := let x := fresh "x" in let Hx := fresh "Hx" in let Hin := fresh "Hin" in
  intros x Hx Hin; cbn [in_franges lf_F] in Hin; lia.

Section Pre.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Notation FR := (bc_sp v - IB_FRAME).

  Lemma lf_pre_bk : forall (b : ibst) (I0 : Z) (M M1 : word -> option byte),
    IBMEM v b I0 M ->
    is_mode (w_s (b_w b)) = LEN -> 6 <= ir_have (w_r (b_w b)) < 2 ^ 31 -> 258 <= ir_left (w_r (b_w b)) ->
    arr_len (ic_input (w_c (b_w b))) = ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) -> 0 <= ir_next (w_r (b_w b)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    arr_len (is_window (w_s (b_w b))) = bc_WN v ->
    (forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256) ->
    0 <= ir_put (w_r (b_w b)) -> ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b)) ->
    is_wsize (w_s (b_w b)) <= bc_WN v ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    0 <= is_whave (w_s (b_w b)) < 2 ^ 31 -> 0 <= is_wnext (w_s (b_w b)) < 2 ^ 31 ->
    0 <= is_lenbits (w_s (b_w b)) <= 15 -> 0 <= is_distbits (w_s (b_w b)) <= 15 ->
    0 <= is_sane (w_s (b_w b)) < 2 ^ 31 ->
    (match is_lencode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end) ->
    (match is_distcode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end) ->
    mapped M (FR - 4096) 4096 ->
    agree_out (lf_F v) M M1 -> (forall x : word, M x <> None -> M1 x <> None) ->
    cell s6u_segs M1 (bc_ZP v) 8 (I0 + ir_next (w_r (b_w b))) -> cell s6u_segs M1 (bc_ZP v + 8) 4 (ir_have (w_r (b_w b))) ->
    cell s6u_segs M1 (bc_ZP v + 24) 8 (bc_W v + ir_put (w_r (b_w b))) ->
    cell s6u_segs M1 (bc_ZP v + 32) 4 (ir_left (w_r (b_w b))) ->
    cell s6u_segs M1 (bc_S v + 96) 8 (ir_hold (w_r (b_w b))) -> cell s6u_segs M1 (bc_S v + 104) 4 (ir_bits (w_r (b_w b))) ->
    cell s6u_segs M1 (bc_S v + 76) 4 (is_whave (lf_s (b_w b))) ->
    0 <= is_whave (lf_s (b_w b)) < 2 ^ 31 ->
    exists u, iff_pre_bk s6u_segs IB_LENFIX IB_DISTFIX ROD6_LO ROD6_HI IMG6_TOP M1 (FR - 160) (zw lf_A)
                (sfill (lf_s (b_w b)) u) (ib_normc (lf_c (b_w b))) (lf_r (b_w b)) (bc_ZP v) (bc_S v)
                (I0 + ir_next (w_r (b_w b))) (bc_W v).
  Proof.
    intros b I0 M M1 HM Hmd Hhv Hlf Hil Hnx Hib Hwl Hwb Hput Hpl Hws Hh Hb Hwh Hwn Hlb Hdb Hsn Hlc Hdc Hmf HA HG
      C0 C8 C24 C32 C80 C88 C64 Hwh1.
    pose proof (lf_s_proj (b_w b)) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15).
    (* the plain ranges here; each separation is taken where it is used *)
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_d_ZS v C) as DZS.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct (Mtab Hmd) as (T1 & T2 & T3 & T4 & T5). clear Mtab.
    destruct Marr as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    destruct Mzs as (Zm & Zs). destruct Mrng as (Mrng0 & Mrng1).
    unfold IB_FRAME in *.
    assert (MS1 : mapped M1 (bc_S v) 7176) by (intros x Hx; apply HG, MmS, Hx).
    (* the untracked scalars, strm and next: memory's *)
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 0) 8 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [js Ujs].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 16) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u1 U1].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 24) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u2 U2].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 28) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u3 U3].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 32) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u4 U4].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 40) 8 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u5 U5].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 48) 8 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u6 U6].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 56) 8 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u7 U7].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 68) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u8 U8].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 108) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u9 U9].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 112) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u10 U10].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 116) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u11 U11].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 144) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u12 U12].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 148) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u13 U13].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 152) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u14 U14].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 156) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u15 U15].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 160) 8 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [jn Ujn].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 7164) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u16 U16].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 7168) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u17 U17].
    (* zlib 1.4 (                 ; the     's isu of p11): reqwrap @20 and reqbits @64 are memory's bytes too
       (inflateBackInit_ never writes them) *)
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 20) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u18 U18].
    destruct (cell_of_mapped s6u_segs M1 (bc_S v + 64) 4 ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS1; lia)) as [u19 U19].
    exists (ISU u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19).
    (* the window and the unread input, in M1 *)
    assert (Hin_r : bc_NIN v <= I0 + ir_next (w_r (b_w b))
                    /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= bc_NIN v + bc_NN v
                    \/ bc_INP v <= I0 + ir_next (w_r (b_w b))
                    /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= bc_INP v + bc_INN v)
      by (destruct Mrng1 as [H0|[Hr|Hr]]; [lia | left; exact Hr | right; exact Hr]).
    clear Mrng1.
    assert (Win1 : cells s6u_segs M1 (bc_W v) 1 1 (bc_WN v) (arr_get (is_window (w_s (b_w b))))).
    { pose proof (bx_d_ZW v C) as DZW. pose proof (bx_d_SW v C) as DSW.
      eapply cells_agree_out; [exact HA | dj | lia | lia | lia | exact Mwc]. }
    assert (In1 : cells s6u_segs M1 (I0 + ir_next (w_r (b_w b))) 1 1 (ir_have (w_r (b_w b)))
                    (fun j => arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j))).
    { pose proof (bx_d_NZ v C) as DNZ. pose proof (bx_d_IZ v C) as DIZ.
      pose proof (bx_d_NS v C) as DNS. pose proof (bx_d_IS v C) as DIS.
      eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Min].
      intros x Hx Hin. cbn [in_franges lf_F] in Hin. clear - Hx Hin Hin_r DNZ DIZ DNS DIS CS1. lia. }
    assert (Hlen_n : arr_len (ic_input (ib_normc (lf_c (b_w b)))) = ir_have (w_r (b_w b))).
    { unfold ib_normc, lf_c. cbn [ic_input ic_next_in icset_next_in icset_input icset_avail_out icset_next_out
                                   icset_outbuf icset_avail_in]. rewrite arr_len_init. lia. }
    assert (Hget_n : forall j, arr_get (ic_input (ib_normc (lf_c (b_w b)))) j
                               = arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j)).
    { intros j. unfold ib_normc, lf_c. cbn [ic_input ic_next_in icset_next_in icset_input icset_avail_out icset_next_out
                                           icset_outbuf icset_avail_in].
      rewrite arr_get_init_any. f_equal. lia. }
    constructor.
    - exact ret_ok_lf_A.
    - cbn [ib_normc lf_c ic_next_in icset_next_in]. rewrite !Z.add_0_r. exact C0.
    - exact C8.
    - exact C24.
    - exact C32.
    - eapply cell_agree_out; [exact HA | dj | lia | lia | exact Zs].
    - (* the scalars *)
      exists js, jn. cbv [isl_vals_w isl_vals list_upd fields isl_layout]. cbn [sfill u_wrap u_havedict u_flags u_dmax
        u_check u_total u_head u_wbits u_length u_offset u_extra u_ncode u_nlen u_ndist u_have u_back u_was
        u_reqwrap u_reqbits is_reqwrap is_reqbits
        is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave
        is_wnext is_window is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits
        is_distbits is_ncode is_nlen is_ndist is_have is_next is_sane is_back is_was q_strm q_window].
      rewrite P1, P2, P3, P4, P6, P7, P8, P9, P13, P14, P15.
      repeat split.
      all: first [ assumption
                 | rewrite Z.add_0_r in Ujs; exact Ujs
                 | eapply cell_agree_out; [exact HA | dj | lia | lia | first [ exact Mmode | exact Mlast | exact Mws
                     | exact Cn | exact Mwin | exact T3 | exact T4 | exact Cs
                     | rewrite <- ib_codeptr_addr; exact T1 | rewrite <- ib_codeptr_addr; exact T2 ] ]
                 (*                    at 1.4 lf_s keeps whave, so its cell is the state's own (Mwh), kept by HA *)
                 | unfold lf_s; cbn [is_whave iset_bits iset_hold];
                   eapply cell_agree_out; [exact HA | dj | lia | lia | exact Mwh]
                 | match goal with |- ?G => idtac "LF3-LEFT" G end; fail ].
    - cbn [sfill is_codes]. rewrite P10.
      eapply cells_agree_out; [exact HA | dj | lia | lia | lia | exact Cc].
    - cbn [sfill is_codes]. rewrite P10. exact B3.
    - rewrite Hlen_n. intros i Hi. rewrite Hget_n. exact (In1 i Hi).
    - rewrite Hlen_n. intros i Hi. rewrite Hget_n. exact (Hib i Hi).
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. exact Win1.
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. exact Hwb.
    - intros x Hx. rewrite (HA x); [exact (Mrod x Hx)|]. intros Hin. cbn [in_franges lf_F] in Hin.
      pose proof (bx_o_Z v C) as OZ. pose proof (bx_o_S v C) as OS.
      unfold ROD6_LO, ROD6_HI in Hx. clear - Hx Hin OZ OS CS1 CS2. lia.
    - pose proof ib_fixed_ranges as R. unfold ROD6_LO, ROD6_HI, IMG6_TOP in *. lia.
    - unfold IMG6_TOP. lia.
    - lia.
    - lia.
    - rewrite Hlen_n. lia.
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. lia.
    - pose proof (bx_o_Z v C) as OZ. unfold ROD6_LO, IMG6_TOP. lia.
    - pose proof (bx_o_S v C) as OS. unfold ROD6_LO, IMG6_TOP. lia.
    - pose proof (bx_o_W v C) as OW.
      cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. unfold ROD6_LO, IMG6_TOP. lia.
    - pose proof (bx_d_fZ v C) as DfZ. unfold IB_FRAME in DfZ. unfold sep. lia.
    - pose proof (bx_d_fS v C) as DfS. unfold IB_FRAME in DfS. unfold sep. lia.
    - pose proof (bx_d_Nf v C) as DNf. pose proof (bx_d_If v C) as DIf. unfold IB_FRAME in DNf, DIf.
      unfold sep. rewrite Hlen_n. clear - Hin_r DNf DIf Hhv. lia.
    - pose proof (bx_d_fW v C) as DfW. unfold IB_FRAME in DfW.
      unfold sep. cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
                       icset_avail_in]. rewrite P5, Hwl. lia.
    - pose proof (bx_d_ZW v C) as DZW.
      unfold sep. cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
                       icset_avail_in]. rewrite P5, Hwl. lia.
    - pose proof (bx_d_SW v C) as DSW.
      unfold sep. cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
                       icset_avail_in]. rewrite P5, Hwl. lia.
    - pose proof (bx_d_NW v C) as DNW. pose proof (bx_d_IW v C) as DIW.
      unfold sep. cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
                       icset_avail_in]. rewrite P5, Hwl, Hlen_n. clear - Hin_r DNW DIW Hhv. lia.
    - unfold sep. lia.
    - pose proof (bx_d_NZ v C) as DNZ. pose proof (bx_d_IZ v C) as DIZ.
      unfold sep. rewrite Hlen_n. clear - Hin_r DNZ DIZ Hhv. lia.
    - pose proof (bx_d_NS v C) as DNS. pose proof (bx_d_IS v C) as DIS.
      unfold sep. rewrite Hlen_n. clear - Hin_r DNS DIS Hhv. lia.
    - intros x Hx. apply HG, Hmf. lia.
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. intros x Hx. apply HG, MmW, Hx.
    - intros x Hx. apply HG, MmZ, Hx.
    - exact MS1.
    - split; [exact CZ3 | clear - CS3; Z.to_euclidean_division_equations; lia].
    - clear - Hin_r NI1 NI4 CI1 Hhv. lia.
    - cbn [ib_normc lf_c ic_next_in ic_avail_in icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf
           icset_avail_in]. rewrite Hlen_n. lia.
    - cbn [ib_normc lf_c ic_outbuf ic_next_out ic_avail_out icset_next_in icset_input icset_avail_out icset_next_out
           icset_outbuf icset_avail_in]. rewrite P5, Hwl. lia.
    - cbn [ib_normc lf_c lf_r ir_out irset_out ic_next_out ic_avail_out icset_next_in icset_input icset_avail_out
           icset_next_out icset_outbuf icset_avail_in]. rewrite P3. lia.
    - cbn [ib_normc lf_c ic_outbuf icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in].
      rewrite P5, Hwl. lia.
    - cbn [sfill is_hold is_bits]. rewrite P14, P15. exact Hh.
    - cbn [sfill is_bits]. rewrite P15. exact Hb.
    - cbn [sfill is_wsize is_whave is_wnext]. rewrite P3, P4. lia.
    - cbn [sfill is_lenbits is_distbits]. rewrite P8, P9. lia.
    - cbn [sfill is_sane]. rewrite P13. exact Hsn.
    - cbn [sfill is_lencode]. rewrite P6. exact Hlc.
    - cbn [sfill is_distcode]. rewrite P7. exact Hdc.
    - intros m Hm. exact (ib_lenfix_cells m Hm).
    - intros m Hm. exact (ib_distfix_cells m Hm).
    - pose proof ib_fixed_ranges as R. lia.
  Qed.
End Pre.
End FXG.
