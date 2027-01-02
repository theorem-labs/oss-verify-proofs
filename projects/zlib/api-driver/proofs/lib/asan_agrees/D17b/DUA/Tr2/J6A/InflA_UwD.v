(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* inflate() on ASan, G6 (g-residue,           ): LMEMA across a change that also rewrites the window (updatewindow's
   copy): lmemA_wgen is InflMemS6a.lmemA_vgen with the window's cells restated for the new state instead of kept
   (ia_rd_w = ia_rd_v without the window). The window's shadow, asan_win and mapping are carried as before. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section MemW.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** ia_rd_v without the window *)
  Definition ia_rd_w (a n : Z) : Prop :=
    (0 <= a /\ a + n <= AddrA.img_hi) \/ ia_frd_v v a n \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ False \/ (I0 <= a /\ a + n <= I0 + NI) \/ False
    \/ False
    \/ (exists P len, In (P, len) (ia_shz_rngs v) /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of NF /\ n = 8).

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
  Local Ltac inshz := unfold ia_shz_rngs; cbn [In]; repeat (first [left; reflexivity | right]).

  Lemma lmemA_wgen : forall (w w' : iw) (M M' : word -> option byte) (F : franges),
    ictxA v -> LMEMA v w M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ia_rd_w a n -> disj_franges F a n) ->
    StackA.stk_shz0 s6a_segs M' CSP IA_CSTK ->
    ic_input (w_c w') = ic_input (w_c w) -> (forall M0, izsA v M0 (w_c w) -> izsA v M0 (w_c w')) ->
    (WN <> 0 -> cells s6a_segs M' WB 1 1 WN (arr_get (is_window (w_s w')))) ->
    isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M' S (ISP ZP WB) (iset_head (w_s w') (ca_hd v)) ->
    cells s6a_segs M' (S + 168) 2 2 320 (arr_get (is_lens (w_s w'))) ->
    cells s6a_segs M' (S + 808) 2 2 288 (arr_get (is_work (w_s w'))) ->
    cells s6a_segs M' (S + 1384) 4 4 1444 (arr_get (is_codes (w_s w'))) ->
    cells s6a_segs M' P0 1 1 (ir_put (w_r w')) (arr_get (ic_outbuf (w_c w'))) ->
    cell s6a_segs M' (FA + 424) 8 (P0 + ir_put (w_r w')) -> cell s6a_segs M' (FA + 496) 8 (I0 + ir_next (w_r w')) ->
    cell s6a_segs M' (FA + 432) 8 (ir_out (w_r w')) -> cell s6a_segs M' (FA + 288) 8 (ir_ret (w_r w')) ->
    LMEMA v w' M'.
  Proof.
    intros w w' M M' F C HM HA HG Hinv DJ Hstk Hci Hzs Cwin Csc Cl Cw Ct Co Cpu Cnx Cou Cre.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    destruct HM as [Mrod Msc Mlens Mwork Mcodes Mwin Min Mout Mzs Mfr Mputc Mnextc Moutc Mretc Msh Mrt Minv Mawin
                    MmF MmN MmZ MmS MmP MmW Mmcs].
    assert (T : forall a (w0 : nat) v0, ia_rd_w a (Z.of_nat w0) -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 Hr Ha Haw Hc. exact (cell_agree_out s6a_segs F M M' a w0 v0 HA (DJ _ _ Hr) Ha Haw Hc). }
    constructor.
    - intros x Hx. rewrite (HA x); [exact (Mrod x Hx)|].
      apply (DJ 0 AddrA.img_hi); [left; lia | unfold RODA_LO, RODA_HI in Hx; lia].
    - exact Csc.
    - exact Cl.
    - exact Cw.
    - exact Ct.
    - exact Cwin.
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
End MemW.
End FXG.
