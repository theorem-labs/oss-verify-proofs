(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                 (ASan text md5         , first 8), a hand twin. BARE heads (the ASan text's spelling). Changed against the ASan text: the Require lines (Both/); lmemA_wgen takes the both frame's FIVE VAR cells (put FA + 464, next FA + 536, out FA + 424, ret FA + 264, and left FA + 496, the new premise, last), as InflMemS6a.lmemA_vgen does; its proof follows the both ia_frd_v (nine frame parts) and LMEMA's new field la_leftc. ia_rd_w is the ASan text's, word for word. Other comments are the ASan text's and may name ASan numbers. *)
(* inflate() on ASan, G6 (g-residue,           ): LMEMA across a change that also rewrites the window (updatewindow's
   copy): lmemA_wgen is InflMemS6a.lmemA_vgen with the window's cells restated for the new state instead of kept
   (ia_rd_w = ia_rd_v without the window). The window's shadow, asan_win and mapping are carried as before. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section MemW.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  (** ia_rd_v without the window *)
  Definition ia_rd_w (a n : Z) : Prop :=
    (0 <= a /\ a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMemS6a.ia_frd_v v a n \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ False \/ (I0 <= a /\ a + n <= I0 + NI) \/ False
    \/ False
    \/ (exists P len, In (P, len) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_shz_rngs v) /\ 0 < len /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P /\ n = Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len))
    \/ (a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF /\ n = 8).

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
  Local Ltac inshz := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_shz_rngs; cbn [In]; repeat (first [left; reflexivity | right]).

  Lemma lmemA_wgen : forall (w w' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M M' : word -> option byte) (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' ->
    (forall a n, ia_rd_w a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges F a n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w) -> (forall M0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.izsA v M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.izsA v M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w')) ->
    (WN <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' WB 1 1 WN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w')))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_DISTFIX M' S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.ISP ZP WB) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 168) 2 2 320 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w'))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 808) 2 2 288 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w'))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 1384) 4 4 1444 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w'))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' P0 1 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w'))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 464) 8 (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 536) 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 424) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 264) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 496) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w' M'.
  Proof.
    intros w w' M M' F C HM HA HG Hinv DJ Hstk Hci Hzs Cwin Csc Cl Cw Ct Co Cpu Cnx Cou Cre Cle.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    destruct HM as [Mrod Msc Mlens Mwork Mcodes Mwin Min Mout Mzs Mfr Mputc Mnextc Moutc Mretc Mleftc Msh Mrt Minv Mawin
                    MmF MmN MmZ MmS MmP MmW Mmcs].
    assert (T : forall a (w0 : nat) v0, ia_rd_w a (Z.of_nat w0) -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 Hr Ha Haw Hc. exact (cell_agree_out s6a_segs F M M' a w0 v0 HA (DJ _ _ Hr) Ha Haw Hc). }
    constructor.
    - intros x Hx. rewrite (HA x); [exact (Mrod x Hx)|].
      apply (DJ 0 AddrAU.img_hi); [left; lia | unfold RODA_LO, RODA_HI in Hx; lia].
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
        apply T; [right; left; unfold ia_frd_v; do 9 right; zl | lia | zl | exact Fsv].
      + intros o c Hin. specialize (Fsl o c Hin). pose proof (ia_fslots_rngV v o c Hin) as Ho.
        apply T; [right; left; unfold ia_frd_v | lia | zl | exact Fsl].
        destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]]]];
          [left | right; left | do 2 right; left | do 3 right; left | do 4 right; left | do 5 right; left
           | do 6 right; left | do 7 right; left | do 8 right; left]; zl.
    - exact Cpu.
    - exact Cnx.
    - exact Cou.
    - exact Cre.
    - exact Cle.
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
    - exact (rt_cellsA_agree F M M' HA ltac:(intros x Hx; apply (DJ 0 AddrAU.img_hi); [left; lia | lia]) Mrt).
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
