(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* inflate() on ASan, G0 kit part 2 (       ,           , on g-residue's        word): LMEMA across the stores an arm
   makes, the twin of             's ibmem_gen* / ibmem_sstore / ibmem_pull1 for InflCtx6a's memory relation.
   - The core, lmemA_vgen: a change that misses every range LMEMA reads but the state block, the output and the frame's
     four VAR cells (ret 296, out 376, put 448, next 496), with those restated for the new walk state.
   - (a) the state block: lmemA_sgen (the state block restated, all else carried), lmemA_sstore (only the state block
     changed), lmemA_sw (one store into it), lmemA_sfield (one scalar field, isl_scalars restated by ISLayout's
     isl_upd_<field>) and lmemA_upd_<field> for every scalar field ISLayout can store.
   - (b) the input: lmemA_inbyte (the byte at I0 + next + j, its shadow byte, both in the footprint: the facts
     J6A/InflA_LenS2a's pull steps take), lmemA_rset (new C locals with next kept), lmemA_rgen (the output and the VAR
     cells restated, the state block carried) and lmemA_next (PULLBYTE's store of next into frame 496).
   - (c) the z_stream (r2): lmemA_zagree (the z_stream restated, all else carried, for another icall with the same
     arrays) and lmemA_msg (strm->msg's store, for the icall with the new msg: every arm's BAD end). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma nshz8S : forall P n, 0 <= P -> P mod 8 = 0 -> 0 < n -> n mod 8 = 0 -> Z.of_nat (nshz P n) = n / 8.
Proof.
  intros P n H0 H8 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.to_euclidean_division_equations; lia). Z.to_euclidean_division_equations; lia.
Qed.

Lemma no_shadow_inS : forall a0 n0 P L x, amem_rng a0 n0 -> amem_rng P L -> 0 < L -> a0 <= x < a0 + n0 ->
  ~ (shadow_of P <= x < shadow_of P + Z.of_nat (nshz P L)).
Proof.
  intros a0 n0 P L x Ha HP HL Hx Hs. apply (ShadowSym.shadow_rng_apart a0 n0 P L Ha HP HL x Hs). left. exact Hx.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the CONST slots, apart from the four VAR cells (296, 376, 448, 496) and the temporaries *)
Lemma ia_fslots_rngV : forall v o c, In (o, c) (ia_fslots v) ->
  (* zlib 1.4 (                 , STATEMENT EDIT): the 1.4 CONST slots (InflMem6a's note); the VAR cells are 288, 424,
     432, 496. Six parts as at 1.3.1, part k inside ia_frd_v's part k. *)
  (8 <= o <= 104) \/ (120 <= o <= 280) \/ (296 <= o <= 360) \/ (368 <= o <= 416) \/ (440 <= o <= 480) \/ o = 528.
Proof.
  intros v o c H. unfold ia_fslots in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as <- _; lia|]). contradiction.
Qed.

Section MemS.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** the frame ranges LMEMA reads, without the four VAR cells *)
  Definition ia_frd_v (a n : Z) : Prop :=
    (FA + 8 <= a /\ a + n <= FA + 112) \/ (FA + 120 <= a /\ a + n <= FA + 288) \/ (FA + 296 <= a /\ a + n <= FA + 368)
    \/ (FA + 368 <= a /\ a + n <= FA + 424) \/ (FA + 440 <= a /\ a + n <= FA + 488)
    \/ (FA + 528 <= a /\ a + n <= FA + 536) \/ (sp - 104 <= a /\ a + n <= sp).
  (** ia_rd without the state block, the output and the VAR cells (the core's change set may meet all of those) *)
  Definition ia_rd_v (a n : Z) : Prop :=
    (0 <= a /\ a + n <= AddrA.img_hi) \/ ia_frd_v a n \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ False \/ (I0 <= a /\ a + n <= I0 + NI) \/ False
    \/ (WB <= a /\ a + n <= WB + WN)
    \/ (exists P len, In (P, len) (ia_shz_rngs v) /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of NF /\ n = 8).
  (** ia_rd without the state block (lmemA_sgen) *)
  Definition ia_rd_s (a n : Z) : Prop :=
    (0 <= a /\ a + n <= AddrA.img_hi) \/ ia_frd v a n \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ False \/ (I0 <= a /\ a + n <= I0 + NI) \/ (P0 <= a /\ a + n <= P0 + NO)
    \/ (WB <= a /\ a + n <= WB + WN)
    \/ (exists P len, In (P, len) (ia_shz_rngs v) /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of NF /\ n = 8).
  (** ia_rd without the output and the VAR cells (lmemA_rgen) *)
  Definition ia_rd_r (a n : Z) : Prop :=
    (0 <= a /\ a + n <= AddrA.img_hi) \/ ia_frd_v a n \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ (I0 <= a /\ a + n <= I0 + NI) \/ False
    \/ (WB <= a /\ a + n <= WB + WN)
    \/ (exists P len, In (P, len) (ia_shz_rngs v) /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of NF /\ n = 8).

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  (* membership in ia_shz_rngs by walking the list (cbn; tauto takes time exponential in the position) *)
  Local Ltac inshz := unfold ia_shz_rngs; cbn [In]; repeat (first [left; reflexivity | right]).

  (* every object whose shadow LMEMA states is client memory *)
  Lemma ia_shz_am : ictxA v -> forall P len, In (P, len) (ia_shz_rngs v) -> 0 < len -> amem_rng P len.
  Proof.
    intros C P len HinP HL.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & Am_lf & Am_df & Am_or & _).
    unfold ia_shz_rngs in HinP. cbn in HinP.
    repeat (destruct HinP as [HinP|HinP];
              [injection HinP as <- <-; first [assumption | apply Am_P; exact HL | apply Am_W; exact HL]|]).
    contradiction.
  Qed.

  Lemma ia_nfr8 : ictxA v -> Z.of_nat (nshz NF IA_NFR) = 8.
  Proof.
    intros C. pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    unfold IA_NFR. rewrite nshz8S by (Z.to_euclidean_division_equations; lia). reflexivity.
  Qed.

  (** the core: a change that misses every range LMEMA reads but the state block, the output and the VAR cells, for a
      new walk state w' (the same input; the z_stream facts carried), with those restated *)
  Lemma lmemA_vgen : forall (w w' : iw) (M M' : word -> option byte) (F : franges),
    ictxA v -> LMEMA v w M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ia_rd_v a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' CSP IA_CSTK ->
    ic_input (w_c w') = ic_input (w_c w) -> (forall M0, izsA v M0 (w_c w) -> izsA v M0 (w_c w')) ->
    (WN <> 0 -> is_window (w_s w') = is_window (w_s w)) ->
    isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M' S (ISP ZP WB) (iset_head (w_s w') (ca_hd v)) ->
    cells s6a_segs M' (S + 168) 2 2 320 (arr_get (is_lens (w_s w'))) ->
    cells s6a_segs M' (S + 808) 2 2 288 (arr_get (is_work (w_s w'))) ->
    cells s6a_segs M' (S + 1384) 4 4 1444 (arr_get (is_codes (w_s w'))) ->
    cells s6a_segs M' P0 1 1 (ir_put (w_r w')) (arr_get (ic_outbuf (w_c w'))) ->
    cell s6a_segs M' (FA + 424) 8 (P0 + ir_put (w_r w')) -> cell s6a_segs M' (FA + 496) 8 (I0 + ir_next (w_r w')) ->
    cell s6a_segs M' (FA + 432) 8 (ir_out (w_r w')) -> cell s6a_segs M' (FA + 288) 8 (ir_ret (w_r w')) ->
    LMEMA v w' M'.
  Proof.
    intros w w' M M' F C HM HA HG Hinv DJ Hstk Hci Hzs Hwin Csc Cl Cw Ct Co Cpu Cnx Cou Cre.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    destruct HM as [Mrod Msc Mlens Mwork Mcodes Mwin Min Mout Mzs Mfr Mputc Mnextc Moutc Mretc Msh Mrt Minv Mawin
                    MmF MmN MmZ MmS MmP MmW Mmcs].
    assert (T : forall a (w0 : nat) v0, ia_rd_v a (Z.of_nat w0) -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 Hr Ha Haw Hc. exact (cell_agree_out s6a_segs F M M' a w0 v0 HA (DJ _ _ Hr) Ha Haw Hc). }
    constructor.
    - intros x Hx. rewrite (HA x); [exact (Mrod x Hx)|].
      apply (DJ 0 AddrA.img_hi); [left; lia | unfold RODA_LO, RODA_HI in Hx; lia].
    - exact Csc.
    - exact Cl.
    - exact Cw.
    - exact Ct.
    - intros HW. rewrite (Hwin HW).
      eapply cells_agree_out; [exact HA | apply DJ; do 6 right; left; lia | lia | lia | lia | exact (Mwin HW)].
    - rewrite Hci. eapply cells_agree_out; [exact HA | apply DJ; do 4 right; left; lia | lia | lia | lia | exact Min].
    - exact Co.
    - apply Hzs. destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & (ma & Zm & Zok) & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      unfold izsA.
      split; [apply T; [right; right; left; zl | lia | zl | exact Z0]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z8]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z16]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z24]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z32]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z40]|].
      split; [exists ma; split; [apply T; [right; right; left; zl | lia | zl | exact Zm] | exact Zok]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z56]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z64]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z72]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z80]|].
      split; [apply T; [right; right; left; zl | lia | zl | exact Z96]|].
      apply T; [right; right; left; zl | lia | zl | exact Z88].
    - destruct Mfr as (Fsv & Fsl). split.
      + intros r o Hin. specialize (Fsv r o Hin). pose proof (ia_saved_rng r o Hin) as Ho. unfold IA_SAVE in *.
        apply T; [right; left; unfold ia_frd_v; do 6 right; zl | lia | zl | exact Fsv].
      + intros o c Hin. specialize (Fsl o c Hin). pose proof (ia_fslots_rngV v o c Hin) as Ho.
        apply T; [right; left; unfold ia_frd_v | lia | zl | exact Fsl].
        destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]];
          [left | right; left | do 2 right; left | do 3 right; left | do 4 right; left | do 5 right; left]; zl.
    - exact Cpu.
    - exact Cnx.
    - exact Cou.
    - exact Cre.
    - destruct Msh as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & _).
      assert (DS : forall P len, In (P, len) (ia_shz_rngs v) -> 0 < len ->
                   disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len Hin Hl. apply DJ. do 7 right; left. exists P, len. tauto. }
      unfold iashA.
      split; [exact (shz0_agree s6a_segs F M M' S 7176 HA (DS S 7176 ltac:(inshz) ltac:(lia)) Ss)|].
      split; [exact (shz0_agree s6a_segs F M M' ZP 112 HA (DS ZP 112 ltac:(inshz) ltac:(lia)) Sz)|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' I0 NI ltac:(lia) Hn HA (DS I0 NI ltac:(inshz) Hn) (Si Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' P0 NO ltac:(lia) Hn HA (DS P0 NO ltac:(inshz) Hn) (Sp Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' WB WN ltac:(lia) Hn HA (DS WB WN ltac:(inshz) Hn) (Sw Hn))|].
      split; [exact (shz0_agree s6a_segs F M M' IA_LENFIX 2048 HA (DS IA_LENFIX 2048 ltac:(inshz) ltac:(lia)) Slf)|].
      split; [exact (shz0_agree s6a_segs F M M' IA_DISTFIX 128 HA (DS IA_DISTFIX 128 ltac:(inshz) ltac:(lia)) Sdf)|].
      split; [exact (shz_agree s6a_segs F M M' IA_ORDER 38 ltac:(unfold IA_ORDER; lia) ltac:(lia) HA
                       (DS IA_ORDER 38 ltac:(inshz) ltac:(lia)) Sor)|].
      split; [|exact Hstk].
      apply (u8ro_agree s6a_segs F M M' (shadow_of NF) ia_hbuf_sh HA); [| exact Shb].
      apply DJ. do 8 right. split; [reflexivity | reflexivity].
    - exact (rt_cellsA_agree F M M' HA ltac:(intros x Hx; apply (DJ 0 AddrA.img_hi); [left; lia | lia]) Mrt).
    - exact Hinv.
    - destruct Mawin as (A1 & A2 & A3).
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A1 H))|].
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A2 H)) | intros H; exact (asan_win_grow M M' _ _ HG (A3 H))].
    - intros x Hx. exact (HG x (MmF x Hx)).
    - intros x Hx. exact (HG x (MmN x Hx)).
    - intros x Hx. exact (HG x (MmZ x Hx)).
    - intros x Hx. exact (HG x (MmS x Hx)).
    - intros x Hx. exact (HG x (MmP x Hx)).
    - intros HW x Hx. exact (HG x (MmW HW x Hx)).
    - intros x Hx. exact (HG x (Mmcs x Hx)).
  Qed.

  (** ** (a) the state block *)

  (** a change that misses every range LMEMA reads but the state block, for a new model state s' with the state block
      restated (the window kept) *)
  Lemma lmemA_sgen : forall (w : iw) (s' : inflate_state) (M M' : word -> option byte) (F : franges),
    ictxA v -> LMEMA v w M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ia_rd_s a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' CSP IA_CSTK ->
    isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M' S (ISP ZP WB) (iset_head s' (ca_hd v)) ->
    cells s6a_segs M' (S + 168) 2 2 320 (arr_get (is_lens s')) ->
    cells s6a_segs M' (S + 808) 2 2 288 (arr_get (is_work s')) ->
    cells s6a_segs M' (S + 1384) 4 4 1444 (arr_get (is_codes s')) ->
    (WN <> 0 -> is_window s' = is_window (w_s w)) -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w s') M'.
  Proof.
    intros w s' M M' F C HM HA HG Hinv DJ Hstk Csc Cl Cw Ct Hwin Hput.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (T : forall a (w0 : nat) v0, ia_rd_s a (Z.of_nat w0) -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 Hr Ha Haw Hc. exact (cell_agree_out s6a_segs F M M' a w0 v0 HA (DJ _ _ Hr) Ha Haw Hc). }
    apply (lmemA_vgen w (wset_s w s') M M' F C HM HA HG Hinv).
    - intros a n H. apply DJ. unfold ia_rd_v, ia_rd_s in *.
      destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]];
        [left; exact H | right; left; unfold ia_frd_v, ia_frd in *; lia | right; right; left; exact H | destruct H
        | do 4 right; left; exact H | destruct H | do 6 right; left; exact H | do 7 right; left; exact H
        | do 8 right; exact H].
    - exact Hstk.
    - reflexivity.
    - intros M0 H. exact H.
    - exact Hwin.
    - exact Csc.
    - exact Cl.
    - exact Cw.
    - exact Ct.
    - cbn [wset_s w_c w_r].
      eapply cells_agree_out; [exact HA | apply DJ; do 5 right; left; lia | lia | lia | lia | exact (la_out _ _ _ HM)].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact (la_putc _ _ _ HM)].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact (la_nextc _ _ _ HM)].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact (la_outc _ _ _ HM)].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact (la_retc _ _ _ HM)].
  Qed.

  (** every range LMEMA reads outside the state block is apart from it *)
  Lemma ia_rd_s_S : ictxA v -> forall a n, ia_rd_s a n -> disj_franges [(S, 7176)] a n.
  Proof.
    intros C. pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_o_S v C) as OS.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_s in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - unfold ia_frd in H. exact (proj1 (proj2 (ia_d_sS v C x Hin)) ltac:(lia)).
    - pose proof (ia_d_ZS v C) as D. unfold sep in D. lia.
    - destruct H.
    - pose proof (ia_d_SI v C ltac:(lia)) as D. unfold sep in D. lia.
    - destruct (Z.eq_dec NO 0) as [E|E]; [lia|].
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_d_SP v C ltac:(lia)) as D. unfold sep in D. lia.
    - pose proof (ia_d_SW v C) as D. unfold sep in D. lia.
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS S 7176 P len x Am_S (ia_shz_am C P len HinP HL) HL Hin Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS S 7176 NF IA_NFR x Am_S Am_N ltac:(unfold IA_NFR; lia) Hin
               ltac:(rewrite (ia_nfr8 C); exact Hx)).
  Qed.

  (** only the state block changed *)
  Lemma lmemA_sstore : forall (w : iw) (s' : inflate_state) (M M' : word -> option byte),
    ictxA v -> LMEMA v w M -> (forall x : word, M x <> None -> M' x <> None) ->
    (forall x : word, ~ (S <= bv_unsigned x < S + 7176) -> M' x = M x) ->
    isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M' S (ISP ZP WB) (iset_head s' (ca_hd v)) ->
    cells s6a_segs M' (S + 168) 2 2 320 (arr_get (is_lens s')) ->
    cells s6a_segs M' (S + 808) 2 2 288 (arr_get (is_work s')) ->
    cells s6a_segs M' (S + 1384) 4 4 1444 (arr_get (is_codes s')) ->
    (WN <> 0 -> is_window s' = is_window (w_s w)) -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w s') M'.
  Proof.
    intros w s' M M' C HM HG HO Csc Cl Cw Ct Hwin Hput.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_am v C) as (Am_C & _ & _ & _ & Am_S & _).
    assert (HA : agree_out [(S, 7176)] M M').
    { intros x Hx. apply HO. intros Hin. apply Hx. cbn [in_franges]. lia. }
    apply (lmemA_sgen w s' M M' _ C HM HA HG); [| exact (ia_rd_s_S C) | | exact Csc | exact Cl | exact Cw | exact Ct
                                              | exact Hwin | exact Hput].
    - apply (mem_inv_agree _ M M' HA); [| exact (la_inv _ _ _ HM)].
      intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]]. apply (la_map_S _ _ _ HM). lia.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS S 7176 CS IA_CSTK y Am_S Am_C ltac:(unfold IA_CSTK; lia) Hin Hy).
  Qed.

  (** one store into the state block *)
  Lemma lmemA_sw : forall (w : iw) (s' : inflate_state) (M : word -> option byte) (a : Z) (bs : list byte),
    ictxA v -> LMEMA v w M -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    isl_scalars s6a_segs IA_LENFIX IA_DISTFIX (wbytes M (zw a) bs) S (ISP ZP WB) (iset_head s' (ca_hd v)) ->
    cells s6a_segs (wbytes M (zw a) bs) (S + 168) 2 2 320 (arr_get (is_lens s')) ->
    cells s6a_segs (wbytes M (zw a) bs) (S + 808) 2 2 288 (arr_get (is_work s')) ->
    cells s6a_segs (wbytes M (zw a) bs) (S + 1384) 4 4 1444 (arr_get (is_codes s')) ->
    (WN <> 0 -> is_window s' = is_window (w_s w)) -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w s') (wbytes M (zw a) bs).
  Proof.
    intros w s' M a bs C HM H1 H2 Csc Cl Cw Ct Hwin Hput.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    apply (lmemA_sstore w s' M _ C HM); [intros x Hx; apply wbytes_grows, Hx | | exact Csc | exact Cl | exact Cw
                                       | exact Ct | exact Hwin | exact Hput].
    intros x X. apply wbytes_inside; [lia | lia | intros Hx; apply X; lia].
  Qed.

  (** one store into a scalar field (state + [0, 152) or + [7144, 7176)): lens, work, codes and the window kept; the
      isl_scalars premise is ISLayout's isl_upd_<field> on la_sc *)
  Lemma lmemA_sfield : forall (w : iw) (s' : inflate_state) (M : word -> option byte) (o : Z) (bs : list byte),
    ictxA v -> LMEMA v w M ->
    (0 <= o /\ o + Z.of_nat (length bs) <= 168 \/ 7160 <= o /\ o + Z.of_nat (length bs) <= 7176) ->
    isl_scalars s6a_segs IA_LENFIX IA_DISTFIX (wbytes M (zw (S + o)) bs) S (ISP ZP WB) (iset_head s' (ca_hd v)) ->
    is_lens s' = is_lens (w_s w) -> is_work s' = is_work (w_s w) -> is_codes s' = is_codes (w_s w) ->
    is_window s' = is_window (w_s w) -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w s') (wbytes M (zw (S + o)) bs).
  Proof.
    intros w s' M o bs C HM Ho Csc El Ew Ec Ewin Hput.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (la_lens _ _ _ HM) as Ml. pose proof (la_work _ _ _ HM) as Mw. pose proof (la_codes _ _ _ HM) as Mc.
    apply (lmemA_sw w s' M (S + o) bs C HM ltac:(lia) ltac:(lia) Csc).
    - rewrite El. apply cells_write_other; [exact Ml | zg | lia | lia | lia | lia | lia].
    - rewrite Ew. apply cells_write_other; [exact Mw | zg | lia | lia | lia | lia | lia].
    - rewrite Ec. apply cells_write_other; [exact Mc | zg | lia | lia | lia | lia | lia].
    - intros _. exact Ewin.
    - exact Hput.
  Qed.

  Local Ltac sfield U :=
    intros w M x C HM Hput; pose proof (ia_S v C) as (CS1 & CS2 & CS3);
    apply (lmemA_sfield w _ M _ _ C HM);
    [ rewrite length_Z_to_le_bytes'; zg
    | exact (U s6a_segs IA_LENFIX IA_DISTFIX M S (ISP ZP WB) (iset_head (w_s w) (ca_hd v)) x (la_sc _ _ _ HM) ltac:(lia)
               ltac:(unfold isl_SIZE; lia))
    | reflexivity | reflexivity | reflexivity | reflexivity | exact Hput ].

  Lemma lmemA_upd_mode : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_mode (w_s w) x)) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_mode. Qed.
  Lemma lmemA_upd_last : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_last (w_s w) x)) (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_last. Qed.
  Lemma lmemA_upd_wrap : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_wrap (w_s w) x)) (wbytes M (zw (S + 16)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_wrap. Qed.
  Lemma lmemA_upd_havedict : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_havedict (w_s w) x)) (wbytes M (zw (S + 24)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_havedict. Qed.
  Lemma lmemA_upd_flags : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_flags (w_s w) x)) (wbytes M (zw (S + 28)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_flags. Qed.
  Lemma lmemA_upd_dmax : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_dmax (w_s w) x)) (wbytes M (zw (S + 32)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_dmax. Qed.
  Lemma lmemA_upd_check : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_check (w_s w) x)) (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 x)).
  Proof. sfield isl_upd_check. Qed.
  Lemma lmemA_upd_total : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_total (w_s w) x)) (wbytes M (zw (S + 48)) (Z_to_le_bytes 8 x)).
  Proof. sfield isl_upd_total. Qed.
  Lemma lmemA_upd_wsize : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_wsize (w_s w) x)) (wbytes M (zw (S + 72)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_wsize. Qed.
  Lemma lmemA_upd_whave : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_whave (w_s w) x)) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_whave. Qed.
  Lemma lmemA_upd_wnext : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_wnext (w_s w) x)) (wbytes M (zw (S + 80)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_wnext. Qed.
  Lemma lmemA_upd_hold : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_hold (w_s w) x)) (wbytes M (zw (S + 96)) (Z_to_le_bytes 8 x)).
  Proof. sfield isl_upd_hold. Qed.
  Lemma lmemA_upd_bits : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_bits (w_s w) x)) (wbytes M (zw (S + 104)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_bits. Qed.
  Lemma lmemA_upd_length : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_length (w_s w) x)) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_length. Qed.
  Lemma lmemA_upd_offset : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_offset (w_s w) x)) (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_offset. Qed.
  Lemma lmemA_upd_extra : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_extra (w_s w) x)) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_extra. Qed.
  Lemma lmemA_upd_lencode : forall (w : iw) (M : word -> option byte) (x : codeptr), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_lencode (w_s w) x))
      (wbytes M (zw (S + 120)) (Z_to_le_bytes 8 (codeptr_addr IA_LENFIX IA_DISTFIX S x))).
  Proof. sfield isl_upd_lencode. Qed.
  Lemma lmemA_upd_distcode : forall (w : iw) (M : word -> option byte) (x : codeptr), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_distcode (w_s w) x))
      (wbytes M (zw (S + 128)) (Z_to_le_bytes 8 (codeptr_addr IA_LENFIX IA_DISTFIX S x))).
  Proof. sfield isl_upd_distcode. Qed.
  Lemma lmemA_upd_lenbits : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_lenbits (w_s w) x)) (wbytes M (zw (S + 136)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_lenbits. Qed.
  Lemma lmemA_upd_distbits : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_distbits (w_s w) x)) (wbytes M (zw (S + 140)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_distbits. Qed.
  Lemma lmemA_upd_ncode : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_ncode (w_s w) x)) (wbytes M (zw (S + 144)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_ncode. Qed.
  Lemma lmemA_upd_nlen : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_nlen (w_s w) x)) (wbytes M (zw (S + 148)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_nlen. Qed.
  Lemma lmemA_upd_ndist : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_ndist (w_s w) x)) (wbytes M (zw (S + 152)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_ndist. Qed.
  Lemma lmemA_upd_have : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_have (w_s w) x)) (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_have. Qed.
  Lemma lmemA_upd_next : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_next (w_s w) x)) (wbytes M (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384 + 4 * x))).
  Proof. sfield isl_upd_next. Qed.
  Lemma lmemA_upd_sane : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_sane (w_s w) x)) (wbytes M (zw (S + 7160)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_sane. Qed.
  Lemma lmemA_upd_back : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_back (w_s w) x)) (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_back. Qed.
  Lemma lmemA_upd_was : forall (w : iw) (M : word -> option byte) (x : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_was (w_s w) x)) (wbytes M (zw (S + 7168)) (Z_to_le_bytes 4 x)).
  Proof. sfield isl_upd_was. Qed.

  (** ** (b) the input and the C locals *)

  (** the input byte j past next (j < have), its shadow byte, both in the footprint *)
  Lemma lmemA_inbyte : forall (w : iw) (M : word -> option byte) (RNG : footprint) (j : Z),
    ictxA v -> IAFP v RNG -> LMEMA v w M ->
    0 <= ir_next (w_r w) -> ir_next (w_r w) + ir_have (w_r w) <= NI -> 0 <= j < ir_have (w_r w) ->
    cell s6a_segs M (I0 + ir_next (w_r w) + j) 1 (arr_get (ic_input (w_c w)) (ir_next (w_r w) + j))
    /\ (exists k, cell s6a_segs M (shadow_of (I0 + ir_next (w_r w) + j)) 1 k
                  /\ (k = 0 \/ (1 <= k <= 7 /\ Z.land (I0 + ir_next (w_r w) + j) 7 < k)))
    /\ rng RNG (I0 + ir_next (w_r w) + j) 1 /\ rng RNG (shadow_of (I0 + ir_next (w_r w) + j)) 1
    /\ 0 < I0 + ir_next (w_r w) + j < 2 ^ 47.
  Proof.
    intros w M RNG j C FP HM Hn Hnh Hj.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI : I0 + NI <= 2 ^ 47) by (unfold amem_rng, SHB in Am_I; lia).
    pose proof (la_in _ _ _ HM (ir_next (w_r w) + j) ltac:(lia)) as Cb.
    pose proof (la_sh _ _ _ HM) as (_ & _ & Si & _).
    set (p := I0 + ir_next (w_r w) + j) in *.
    assert (Hp : I0 <= p < I0 + NI) by (subst p; lia).
    split; [| split; [| split; [| split]]].
    - replace (I0 + 1 * (ir_next (w_r w) + j)) with p in Cb by (subst p; lia). exact Cb.
    - destruct (shz_cell s6a_segs M I0 NI p ltac:(lia) ltac:(lia) ltac:(lia) (Si ltac:(lia)) Hp) as (k & Ck & Hk & _).
      exists k. split; [exact Ck|].
      assert (EL : Z.land p 7 = p mod 8).
      { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. }
      rewrite EL. exact Hk.
    - apply (rng_sub RNG I0 NI); [exact (fa_in _ _ FP ltac:(lia)) | lia | lia].
    - assert (HNI : 0 < NI) by lia.
      pose proof (fa_sh _ _ FP I0 NI (or_intror (or_introl (conj eq_refl HNI)))) as Rsh.
      apply (rng_sub RNG _ _ _ _ Rsh).
      + unfold shadow_of. pose proof (shr3_mono I0 p ltac:(lia) ltac:(lia)). lia.
      + unfold shadow_of, nshz. pose proof (shr3_mono p (I0 + NI - 1) ltac:(lia) ltac:(lia)).
        pose proof (shr3_mono I0 p ltac:(lia) ltac:(lia)).
        rewrite Z2Nat.id by lia. lia.
    - subst p. lia.
  Qed.

  (** new C locals with next kept (have, hold, bits, left: registers only) *)
  Lemma lmemA_rset : forall (w : iw) (r' : iregs) (M : word -> option byte),
    LMEMA v w M -> ir_next r' = ir_next (w_r w) -> ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) ->
    ir_ret r' = ir_ret (w_r w) -> LMEMA v (wset_r w r') M.
  Proof.
    intros w r' M HM En Ep Eo Er. destruct HM.
    constructor; cbn [wset_r w_s w_c w_r];
      first [assumption | rewrite En; assumption | rewrite Ep; assumption | rewrite Eo; assumption
            | rewrite Er; assumption].
  Qed.

  (** a change that misses every range LMEMA reads but the output and the VAR cells, for a new walk state w' (the same
      model state and input; the z_stream facts carried), with those restated *)
  Lemma lmemA_rgen : forall (w w' : iw) (M M' : word -> option byte) (F : franges),
    ictxA v -> LMEMA v w M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ia_rd_r a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' CSP IA_CSTK ->
    w_s w' = w_s w -> ic_input (w_c w') = ic_input (w_c w) -> (forall M0, izsA v M0 (w_c w) -> izsA v M0 (w_c w')) ->
    cells s6a_segs M' P0 1 1 (ir_put (w_r w')) (arr_get (ic_outbuf (w_c w'))) ->
    cell s6a_segs M' (FA + 424) 8 (P0 + ir_put (w_r w')) -> cell s6a_segs M' (FA + 496) 8 (I0 + ir_next (w_r w')) ->
    cell s6a_segs M' (FA + 432) 8 (ir_out (w_r w')) -> cell s6a_segs M' (FA + 288) 8 (ir_ret (w_r w')) ->
    LMEMA v w' M'.
  Proof.
    intros w w' M M' F C HM HA HG Hinv DJ Hstk Es Hci Hzs Co Cpu Cnx Cou Cre.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    assert (DS : disj_franges F S 7176) by (apply DJ; do 3 right; left; lia).
    apply (lmemA_vgen w w' M M' F C HM HA HG Hinv); rewrite ?Es;
      [| exact Hstk | exact Hci | exact Hzs | intros _; reflexivity | | | | | exact Co | exact Cpu | exact Cnx
       | exact Cou | exact Cre].
    - intros a n H. apply DJ. unfold ia_rd_v, ia_rd_r in *.
      destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]];
        [left; exact H | right; left; exact H | right; right; left; exact H | destruct H
        | do 4 right; left; exact H | destruct H | do 6 right; left; exact H | do 7 right; left; exact H
        | do 8 right; exact H].
    - apply (isl_scalars_agree s6a_segs IA_LENFIX IA_DISTFIX F M M' S _ _ (la_sc _ _ _ HM) HA);
        [unfold isl_SIZE; exact DS | lia | unfold isl_SIZE; lia].
    - eapply cells_agree_out; [exact HA | intros x Hx; apply DS; lia | lia | lia | lia | exact (la_lens _ _ _ HM)].
    - eapply cells_agree_out; [exact HA | intros x Hx; apply DS; lia | lia | lia | lia | exact (la_work _ _ _ HM)].
    - eapply cells_agree_out; [exact HA | intros x Hx; apply DS; lia | lia | lia | lia | exact (la_codes _ _ _ HM)].
  Qed.

  (** every range LMEMA reads but the output and the VAR cells is apart from next's slot *)
  Lemma ia_rd_r_f496 : ictxA v -> forall a n, ia_rd_r a n -> disj_franges [(FA + 496, 8)] a n.
  Proof.
    intros C. pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_r, ia_frd_v in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - lia.
    - exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sI v C x ltac:(lia))) ltac:(lia)).
    - destruct H.
    - exact (proj1 (proj2 (ia_d_sW v C x ltac:(lia))) ltac:(lia)).
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS FA (sp - FA) P len x Am_F' (ia_shz_am C P len HinP HL) HL ltac:(lia) Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS FA (sp - FA) NF IA_NFR x Am_F' Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 C); exact Hx)).
  Qed.

  (** PULLBYTE's store: next (any new C locals; put, out, ret kept) written to frame 496 *)
  Lemma lmemA_next : forall (w : iw) (r' : iregs) (M : word -> option byte),
    ictxA v -> LMEMA v w M -> ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) ->
    ir_ret r' = ir_ret (w_r w) -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_r w r') (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r'))).
  Proof.
    intros w r' M C HM Ep Eo Er Hput.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (Am_C & Am_F & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (HA : agree_out [(FA + 496, 8)] M (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r')))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes' in Hx. lia. }
    apply (lmemA_rgen w (wset_r w r') M _ _ C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx));
      cbn [wset_r w_s w_c w_r].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. apply (la_map_f _ _ _ HM).
      cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
    - exact (ia_rd_r_f496 C).
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS FA (sp - FA) CS IA_CSTK y Am_F' Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
    - reflexivity.
    - reflexivity.
    - intros M0 H. exact H.
    - rewrite Ep. eapply cells_agree_out; [exact HA | | lia | lia | lia | exact (la_out _ _ _ HM)].
      intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (proj1 (proj2 (ia_d_sP v C x ltac:(lia))) ltac:(lia)).
    - rewrite Ep. apply cell_write_other; [exact (la_putc _ _ _ HM) | lia | zg | lia
                                          | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
    - apply cell_write_same; [lia | zg].
    - rewrite Eo. apply cell_write_other; [exact (la_outc _ _ _ HM) | lia | zg | lia
                                          | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
    - rewrite Er. apply cell_write_other; [exact (la_retc _ _ _ HM) | lia | zg | lia
                                          | rewrite length_Z_to_le_bytes'; zg | rewrite length_Z_to_le_bytes'; zg].
  Qed.

  (** ** (c) the z_stream (r2, g-residue's        ask: lmemA_msg) *)

  (** ia_rd without the z_stream *)
  Definition ia_rd_z (a n : Z) : Prop :=
    (0 <= a /\ a + n <= AddrA.img_hi) \/ ia_frd v a n \/ False
    \/ (S <= a /\ a + n <= S + 7176) \/ (I0 <= a /\ a + n <= I0 + NI) \/ (P0 <= a /\ a + n <= P0 + NO)
    \/ (WB <= a /\ a + n <= WB + WN)
    \/ (exists P len, In (P, len) (ia_shz_rngs v) /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of NF /\ n = 8).

  (** a change that misses every range LMEMA reads but the z_stream, for another icall with the same arrays, with
      the z_stream restated *)
  Lemma lmemA_zagree : forall (w : iw) (c' : icall) (M M' : word -> option byte) (F : franges),
    ictxA v -> LMEMA v w M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ia_rd_z a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' CSP IA_CSTK -> 0 <= ir_put (w_r w) <= NO ->
    ic_input c' = ic_input (w_c w) -> ic_outbuf c' = ic_outbuf (w_c w) -> izsA v M' c' ->
    LMEMA v (wset_c w c') M'.
  Proof.
    intros w c' M M' F C HM HA HG Hinv DJ Hstk Hput Ei Eo Hzs.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    destruct HM as [Mrod Msc Mlens Mwork Mcodes Mwin Min Mout Mzs Mfr Mputc Mnextc Moutc Mretc Msh Mrt Minv Mawin
                    MmF MmN MmZ MmS MmP MmW Mmcs].
    assert (T : forall a (w0 : nat) v0, ia_rd_z a (Z.of_nat w0) -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 Hr Ha Haw Hc. exact (cell_agree_out s6a_segs F M M' a w0 v0 HA (DJ _ _ Hr) Ha Haw Hc). }
    constructor; cbn [wset_c w_s w_c w_r].
    - intros x Hx. rewrite (HA x); [exact (Mrod x Hx)|].
      apply (DJ 0 AddrA.img_hi); [left; lia | unfold RODA_LO, RODA_HI in Hx; lia].
    - apply (isl_scalars_agree s6a_segs IA_LENFIX IA_DISTFIX F M M' S _ _ Msc HA); [| lia | unfold isl_SIZE; lia].
      apply DJ. do 3 right; left. unfold isl_SIZE. lia.
    - eapply cells_agree_out; [exact HA | apply DJ; do 3 right; left; lia | lia | lia | lia | exact Mlens].
    - eapply cells_agree_out; [exact HA | apply DJ; do 3 right; left; lia | lia | lia | lia | exact Mwork].
    - eapply cells_agree_out; [exact HA | apply DJ; do 3 right; left; lia | lia | lia | lia | exact Mcodes].
    - intros HW. eapply cells_agree_out; [exact HA | apply DJ; do 6 right; left; lia | lia | lia | lia | exact (Mwin HW)].
    - rewrite Ei. eapply cells_agree_out; [exact HA | apply DJ; do 4 right; left; lia | lia | lia | lia | exact Min].
    - rewrite Eo. eapply cells_agree_out; [exact HA | apply DJ; do 5 right; left; lia | lia | lia | lia | exact Mout].
    - exact Hzs.
    - destruct Mfr as (Fsv & Fsl). split.
      + intros r o Hin. specialize (Fsv r o Hin). pose proof (ia_saved_rng r o Hin) as Ho.
        unfold IA_SAVE in *. apply T; [right; left; unfold ia_frd; right; right; right; zl | lia | | exact Fsv]; zl.
      + intros o c Hin. specialize (Fsl o c Hin). pose proof (ia_fslots_rng v o c Hin) as Ho.
        apply T; [right; left; unfold ia_frd | lia | | exact Fsl]; [destruct Ho as [Ho|[Ho|Ho]]; [left | right; left
                                                                                                 | right; right; left]
                                                                     | ]; zl.
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact Mputc].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact Mnextc].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact Moutc].
    - apply T; [right; left; unfold ia_frd; right; left; zl | lia | zl | exact Mretc].
    - destruct Msh as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & _).
      assert (DS : forall P len, In (P, len) (ia_shz_rngs v) -> 0 < len ->
                   disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len Hin Hl. apply DJ. do 7 right; left. exists P, len. tauto. }
      unfold iashA.
      split; [exact (shz0_agree s6a_segs F M M' S 7176 HA (DS S 7176 ltac:(inshz) ltac:(lia)) Ss)|].
      split; [exact (shz0_agree s6a_segs F M M' ZP 112 HA (DS ZP 112 ltac:(inshz) ltac:(lia)) Sz)|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' I0 NI ltac:(lia) Hn HA (DS I0 NI ltac:(inshz) Hn) (Si Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' P0 NO ltac:(lia) Hn HA (DS P0 NO ltac:(inshz) Hn) (Sp Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' WB WN ltac:(lia) Hn HA (DS WB WN ltac:(inshz) Hn) (Sw Hn))|].
      split; [exact (shz0_agree s6a_segs F M M' IA_LENFIX 2048 HA (DS IA_LENFIX 2048 ltac:(inshz) ltac:(lia)) Slf)|].
      split; [exact (shz0_agree s6a_segs F M M' IA_DISTFIX 128 HA (DS IA_DISTFIX 128 ltac:(inshz) ltac:(lia)) Sdf)|].
      split; [exact (shz_agree s6a_segs F M M' IA_ORDER 38 ltac:(unfold IA_ORDER; lia) ltac:(lia) HA
                       (DS IA_ORDER 38 ltac:(inshz) ltac:(lia)) Sor)|].
      split; [|exact Hstk].
      apply (u8ro_agree s6a_segs F M M' (shadow_of NF) ia_hbuf_sh HA); [| exact Shb].
      apply DJ. do 8 right. split; [reflexivity | reflexivity].
    - exact (rt_cellsA_agree F M M' HA ltac:(intros x Hx; apply (DJ 0 AddrA.img_hi); [left; lia | lia]) Mrt).
    - exact Hinv.
    - destruct Mawin as (A1 & A2 & A3).
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A1 H))|].
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A2 H)) | intros H; exact (asan_win_grow M M' _ _ HG (A3 H))].
    - intros x Hx. exact (HG x (MmF x Hx)).
    - intros x Hx. exact (HG x (MmN x Hx)).
    - intros x Hx. exact (HG x (MmZ x Hx)).
    - intros x Hx. exact (HG x (MmS x Hx)).
    - intros x Hx. exact (HG x (MmP x Hx)).
    - intros HW x Hx. exact (HG x (MmW HW x Hx)).
    - intros x Hx. exact (HG x (Mmcs x Hx)).
  Qed.

  (** every range LMEMA reads but the z_stream is apart from strm->msg *)
  Lemma ia_rd_z_msg : ictxA v -> forall a n, ia_rd_z a n -> disj_franges [(ZP + 48, 8)] a n.
  Proof.
    intros C.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_o_Z v C) as OZ.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_z in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - unfold ia_frd in H. exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
    - destruct H.
    - pose proof (ia_d_ZS v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZI v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZO v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZW v C) as D. unfold sep in D. lia.
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS ZP 112 P len x Am_Z (ia_shz_am C P len HinP HL) HL ltac:(lia) Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS ZP 112 NF IA_NFR x Am_Z Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 C); exact Hx)).
  Qed.

  (** strm->msg's store (r8: a string of the new message, MsgA.msgA_ok): LMEMA for the icall with the new msg *)
  Lemma lmemA_msg : forall (w : iw) (M : word -> option byte) (m p : Z), ictxA v -> LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO -> MsgA.msgA_ok m p ->
    LMEMA v (wset_c w (icset_msg (w_c w) m)) (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 p)).
  Proof.
    intros w M m p C HM Hput OK.
    pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & _).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (HA : agree_out [(ZP + 48, 8)] M (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 p))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes' in Hx. lia. }
    apply (lmemA_zagree w _ M _ _ C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)); [| exact (ia_rd_z_msg C) | | exact Hput
                                                                                  | reflexivity | reflexivity |].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes'; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. apply (la_map_Z _ _ _ HM).
      cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS ZP 112 CS IA_CSTK y Am_Z Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
    - pose proof (la_zs _ _ _ HM) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & _ & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      unfold izsA. cbn [icset_msg ic_next_in ic_avail_in ic_total_in ic_next_out ic_avail_out ic_total_out ic_adler
                        ic_data_type].
      assert (Wo : forall o (n : nat) y, 0 <= o -> o + Z.of_nat n <= 48 \/ 56 <= o -> o + Z.of_nat n <= 112 ->
                     cell s6a_segs M (ZP + o) n y -> cell s6a_segs (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 p)) (ZP + o) n y).
      { intros o n y Ho1 Ho2 Ho3 Cy. apply cell_write_other; [exact Cy | lia | lia | lia | rewrite length_Z_to_le_bytes'; lia
                                                               | rewrite length_Z_to_le_bytes'; lia]. }
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z0]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z8]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z16]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z24]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z32]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z40]|].
      split; [exists p; split; [apply cell_write_same; lia | exact OK]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z56]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z64]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z72]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z80]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | exact Z96]|].
      apply Wo; [lia | cbn; lia | cbn; lia | exact Z88].
  Qed.
End MemS.
End FXG.
