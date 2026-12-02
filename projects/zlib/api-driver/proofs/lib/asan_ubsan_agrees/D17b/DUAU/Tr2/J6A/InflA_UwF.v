(*                           (           's speed job,            MINE           /          ):          's draft          plus
   PROOF-ONLY      edits in uw_allA: three big-context lias first try a cleared lia over the facts they use (l.497 the 7.2 s
   sentence; the shadow bound after grows_of_munch; the unsigned_lit side goals), the old lia as fallback. Statements unchanged:
   kernel compare of every closed name both ways against the draft (the text has no Definition). decscan r17: 0 hits. *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 6 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                 (ASan text md5         , first 8), a hand twin. EDITION 2 (          ,             's ORDER 2 A):       's edition 2 of                          (        ) gives auwA_from_win one premise more, `(0 < copy -> 0 < e - copy)` (the both updatewindow's three UBSan checks that `end - n` is not NULL); where the Section Hypothesis UWF is applied (uw_allA) the premise is discharged with e = P0 + ir_put r from                   's ia_P0 (0 < P0) and uw_allA's own premise copy <= ir_put r; NO statement of this text changes. EDITION 3 ROUTE (          , ORDER 4): built over       's edition 3 of A_updwinStmt (        ), whose munch list for auwA_from_win starts `(sp - 112 - AM_STK, sp - 104)` (updatewindow spills &wnext with `sd a0,0(sp)`): the one use of that munch as an `outside` fact (O2 in uw_allA) names the same interval; uw_allA's own change set FU already covers the callee's whole stack, so again NO statement changes. BARE heads (the ASan text's spelling), but the five uses of the doubled name cell (          and           declare it) carry          's whole path (the dupnames gate). Changed against the ASan text: the Require lines (Both/); the register file handed to A_updwinStmt.auwA_from_win: its y24 is the caller's x24 (the both updatewindow keeps shadow_of (S + 88) in s7 = x23 and leaves s8 = x24 alone; the ASan code's spare register there is x23); LMEMA's VAR cells after the call are the both frame's five (put FA + 464, next FA + 536, out FA + 424, ret FA + 264, left FA + 496), the fifth new, as                               takes them. uw_allA's statement is the ASan text's, word for word (lv5_RU is                    's, + 0x5968). The numbers 112, 4096, 4208, 16384 and their eighths are updatewindow's frame, __asan_memcpy's stack window and IA_CSTK: the same on both images (                                  ,                         ,                           ). Other comments are the ASan text's and may name ASan numbers. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_UwF.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 case R (g-residue,           ): uw_allA, updatewindow with the window already set, over the
   relation: from updatewindow's entry (ra = lv5_RU, a0 = strm, a1 = put's address, a2 = copy) through pc-inflate's
   A_updwinStmt.auwA_enterW and auwA_from_win (with mmap-port's __asan_memcpy contract) to the return, with LMEMA for the
   model's window update J6U/UpdWin6.uwc. What __asan_memcpy asks of the window and of the copied bytes comes as
   premises (the 64-aligned shadow windows: the whole call has them from inflate_stmtA's slice_okIA), and so do the
   copied bytes' place against the callees' stack and their footprint, which ictxA / IAFP state only for a non-empty
   output (the memcpy contract asks them at copy = 0 too). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Frame Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require UpdWin6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbA_LenTaba.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_UwA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_UwB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_UwC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_UwD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_UwE.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** two ranges apart point by point are apart *)
Lemma apart_of_pt : forall a n b m, 0 < n -> 0 < m -> (forall x, a <= x < a + n -> ~ (b <= x < b + m)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.sep a n b m.
Proof.
  intros a n b m Hn Hm H. unfold sep.
  destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (b + m) a) as [L2|L2]; [right; exact L2|].
  exfalso. apply (H (Z.max a b)); lia.
Qed.

(** a change confined to ranges above the image that keeps writability keeps every mapped byte mapped *)
Lemma grows_of_munch : forall W (M m' : word -> option byte), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W M m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M m' ->
  (forall x, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= x) -> forall x : word, M x <> None -> m' x <> None.
Proof.
  intros W M m' Hm Hw Hi x Hx. destruct (outside_decA W (bv_unsigned x)) as [Ho|Hn]; [rewrite (Hm x Ho); exact Hx|].
  pose proof (Hi _ Hn) as Hh. pose proof (Hw x) as Hw'. rewrite !ref_wview_overlay in Hw' by lia. exact (Hw' Hx).
Qed.

(** uwc keeps the first step's wsize *)
Lemma uwc_wsize : forall s src e copy, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc s src e copy) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_s1 s).
Proof.
  intros s src e copy. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with context [if _ then _ else _] => fail | _ => destruct b end end; cbv beta iota).
  all: reflexivity.
Qed.

(** updatewindow's new whave / wnext are small *)
Lemma uw_out_bounds : forall wbits wsize whave wnext copy bs dcb a b l, 0 <= wbits ->
  (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize -> 0 <= copy ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_out wbits wsize whave wnext copy bs dcb = (a, b, l) ->
  0 <= a <= 2 * 2 ^ wbits /\ 0 <= b <= 2 ^ wbits.
Proof.
  intros wbits wsize whave wnext copy bs dcb a b l H0 Hws Hwh Hwn Hc.
  assert (Hp : 0 < 2 ^ wbits) by (apply Z.pow_pos_nonneg; lia).
  unfold A_updwinStmt.uw_out. cbv zeta.
  destruct (Z.eqb_spec wsize 0) as [Z0|Z0]; cbv beta iota;
    repeat (match goal with |- context [if ?c then _ else _] =>
              lazymatch c with context [if _ then _ else _] => fail | _ => destruct c eqn:? end end; cbv beta iota);
    intros E; injection E as Ea Eb El; subst a b;
    rewrite ?Z.leb_le, ?Z.leb_gt, ?Z.ltb_lt, ?Z.ltb_ge, ?Z.eqb_eq, ?Z.eqb_neq in *; lia.
Qed.

Lemma iset_head_win : forall s ws wh wn win h,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wsize s ws) wh) wn) win) h
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s h) ws) wh) wn) win.
Proof. intros s ws wh wn win h. destruct s; reflexivity. Qed.

Lemma isl_layout_in : forall o w, In (o, w) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_layout -> 0 <= o /\ o + Z.of_nat w <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_SIZE.
Proof.
  intros o w H. unfold isl_layout in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as <- <-; unfold isl_SIZE; lia|]). contradiction.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Uw.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v).
  Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v).
  Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation FU := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ++ [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v + 68, 28); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v)]).

  Lemma ia_rd_w_rd : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwD.ia_rd_w v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n.
  Proof.
    intros a n H. unfold ia_rd_w, ia_rd in *.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - left; exact H.
    - right; left. unfold ia_frd_v, ia_frd in *. lia.
    - do 2 right; left; exact H.
    - destruct H.
    - do 4 right; left; exact H.
    - destruct H.
    - destruct H.
    - do 7 right; left; exact H.
    - do 8 right; exact H.
  Qed.

  Lemma ia_rd_w_s : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwD.ia_rd_w v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMemS6a.ia_rd_s v a n.
  Proof.
    intros a n H. unfold ia_rd_w, ia_rd_s in *.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - left; exact H.
    - right; left. unfold ia_frd_v, ia_frd in *. lia.
    - do 2 right; left; exact H.
    - destruct H.
    - do 4 right; left; exact H.
    - destruct H.
    - destruct H.
    - do 7 right; left; exact H.
    - do 8 right; exact H.
  Qed.

  (* the facts every disjointness below uses (the amem_rng / sep facts stay folded: lia splits every disjunction) *)
  Local Ltac ctx C :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_CSP v C) as (CC1 & CC2 & CC3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_ZP v C) as (CZ1 & CZ2 & CZ3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_S v C) as (CS1 & CS2 & CS3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_I0 v C) as (CI1 & CI2 & CI3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_P0 v C) as (CP1 & CP2 & CP3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_WB v C) as (CW1 & CW2 & CW3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & _);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.fa_ofA_bounds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)) as (Fa1 & Fa2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK in *.

  (** the window apart from every range LMEMA reads but the window *)
  Lemma ia_rd_w_W : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> 0 < WN -> forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwD.ia_rd_w v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(WB, WN)] a n.
  Proof.
    intros C HW. ctx C. pose proof (ia_o_W v C HW) as OW.
    intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_w in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - unfold ia_frd_v in H. exact (proj1 (proj2 (ia_d_sW v C x Hin)) ltac:(lia)).
    - pose proof (ia_d_ZW v C) as D. unfold sep in D. lia.
    - destruct H.
    - pose proof (ia_d_IW v C ltac:(lia)) as D. unfold sep in D. lia.
    - destruct H.
    - destruct H.
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS WB WN P len x (Am_W HW) (ia_shz_am v C P len HinP HL) HL Hin Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS WB WN NF IA_NFR x (Am_W HW) Am_N ltac:(unfold IA_NFR; lia) Hin
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

  (** updatewindow's change set FU misses every range LMEMA reads but the window *)
  Lemma uw_dj : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> 0 < WN -> forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_UwD.ia_rd_w v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges FU a n.
  Proof.
    intros C HW a n H x Hx Hin. unfold StackA.stk_out in Hin. cbn [app in_franges] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
    - apply (ia_rd_CS v C a n (ia_rd_w_rd a n H) x Hx). unfold StackA.stk_out. cbn [in_franges]. left; exact Hin.
    - apply (ia_rd_CS v C a n (ia_rd_w_rd a n H) x Hx). unfold StackA.stk_out. cbn [in_franges]. right; left; exact Hin.
    - apply (ia_rd_s_S v C a n (ia_rd_w_s a n H) x Hx). cbn [in_franges]. left; lia.
    - apply (ia_rd_w_W C HW a n H x Hx). cbn [in_franges]. left; exact Hin.
  Qed.

  (** the state block outside the window block, the frame, the output: apart from FU *)
  Lemma dj_S : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> forall a n, S <= a -> a + n <= S + 7176 -> (a + n <= S + 68 \/ S + 96 <= a) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges FU a n.
  Proof.
    intros C a n H1 H2 H3 x Hx Hin. ctx C. unfold StackA.stk_out in Hin. cbn [app in_franges] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
    - exact (proj1 (ia_d_sS v C x ltac:(lia)) ltac:(unfold IA_CSTK; lia)).
    - exact (no_shadow_inS S 7176 (CSP - 16384) 16384 x Am_S Am_C ltac:(lia) ltac:(lia) Hin).
    - lia.
    - pose proof (ia_d_SW v C) as D. unfold sep in D. lia.
  Qed.

  Lemma dj_F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> forall a n, FA <= a -> a + n <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges FU a n.
  Proof.
    intros C a n H1 H2 x Hx Hin. ctx C. unfold StackA.stk_out in Hin. cbn [app in_franges] in Hin.
    pose proof (ia_d_fC v C) as DFC. unfold IA_CSTK in DFC.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
    - lia.
    - exact (no_shadow_inS FA (sp - FA) (CSP - 16384) 16384 x Am_F Am_C ltac:(lia) ltac:(lia) Hin).
    - exact (proj1 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(lia)).
    - exact (proj1 (proj2 (ia_d_sW v C x ltac:(lia))) ltac:(lia)).
  Qed.

  Lemma dj_P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> 0 < NO -> forall a n, P0 <= a -> a + n <= P0 + NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges FU a n.
  Proof.
    intros C HN a n H1 H2 x Hx Hin. ctx C. unfold StackA.stk_out in Hin. cbn [app in_franges] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
    - exact (proj1 (ia_d_sP v C x ltac:(lia)) ltac:(unfold IA_CSTK; lia)).
    - exact (no_shadow_inS P0 NO (CSP - 16384) 16384 x (Am_P HN) Am_C ltac:(lia) ltac:(lia) Hin).
    - pose proof (ia_d_SP v C HN) as D. unfold sep in D. lia.
    - pose proof (ia_d_PW v C HN) as D. unfold sep in D. lia.
  Qed.

  (** the callees' stack shadow after updatewindow: its frame's and its lower part's kept (they miss the fine change
      set), __asan_memcpy's window given back *)
  Lemma uw_stk : forall (M m' : word -> option byte), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(CSP - 4208, 4208); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (CSP - 4208), 512); (S + 68, 28); (WB, WN)] M m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (CSP - 4208) 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK.
  Proof.
    intros M m' C HS HA H2. ctx C. unfold StackA.stk_shz0 in *. unfold IA_CSTK in *.
    assert (C8 : (CSP - 16384) mod 8 = 0) by (clear - CC3; Z.div_mod_to_equations; lia).
    assert (C8b : (CSP - 16384 + 8 * 1522) mod 8 = 0).
    { replace (CSP - 16384 + 8 * 1522) with (CSP - 16384 + 1522 * 8) by lia. rewrite Z.mod_add by lia. exact C8. }
    assert (C8c : (CSP - 16384 + 8 * 2034) mod 8 = 0).
    { replace (CSP - 16384 + 8 * 2034) with (CSP - 16384 + 2034 * 8) by lia. rewrite Z.mod_add by lia. exact C8. }
    pose proof (shz0_split M (CSP - 16384) 1522 526 C8 ltac:(lia) ltac:(lia) ltac:(lia)) as E1.
    pose proof (shz0_split M (CSP - 16384 + 8 * 1522) 512 14 C8b ltac:(lia) ltac:(lia) ltac:(lia)) as E2.
    pose proof (shz0_split m' (CSP - 16384) 1522 526 C8 ltac:(lia) ltac:(lia) ltac:(lia)) as E1'.
    pose proof (shz0_split m' (CSP - 16384 + 8 * 1522) 512 14 C8b ltac:(lia) ltac:(lia) ltac:(lia)) as E2'.
    replace (8 * (1522 + 526)) with 16384 in E1 by lia. replace (8 * (1522 + 526)) with 16384 in E1' by lia.
    replace (8 * (512 + 14)) with (8 * 526) in E2 by lia. replace (8 * (512 + 14)) with (8 * 526) in E2' by lia.
    apply E1 in HS as (P1 & P23). apply E2 in P23 as (P2 & P3).
    pose proof (nshz_al (CSP - 16384) 2048 C8 ltac:(lia) ltac:(lia)) as N16. replace (8 * 2048) with 16384 in N16 by lia.
    (* a shadow byte of the callees' stack misses every range of the fine change set but memcpy's shadow window *)
    assert (SH : forall x, shadow_of (CSP - 16384) <= x < shadow_of (CSP - 16384) + 2048 ->
                 ~ (shadow_of (CSP - 4208) <= x < shadow_of (CSP - 4208) + 512) ->
                 ~ in_franges [(CSP - 4208, 4208); (shadow_of (CSP - 4208), 512); (S + 68, 28); (WB, WN)] x).
    { intros x Hx Hw Hin. cbn [in_franges] in Hin.
      assert (Hx' : shadow_of (CSP - 16384) <= x < shadow_of (CSP - 16384) + Z.of_nat (nshz (CSP - 16384) 16384))
        by (rewrite N16; change (Z.of_nat (Z.to_nat 2048)) with 2048; lia).
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
      - exact (no_shadow_inS (CSP - 16384) 16384 (CSP - 16384) 16384 x Am_C Am_C ltac:(lia) ltac:(lia) Hx').
      - exact (Hw Hin).
      - exact (no_shadow_inS S 7176 (CSP - 16384) 16384 x Am_S Am_C ltac:(lia) ltac:(lia) Hx').
      - destruct CW3 as [[? ?]|(CW4 & CW5 & CW6)]; [lia|].
        exact (no_shadow_inS WB WN (CSP - 16384) 16384 x (Am_W ltac:(lia)) Am_C ltac:(lia) ltac:(lia) Hx'). }
    pose proof (shadow_of_al (CSP - 16384) 1522 C8 ltac:(lia) ltac:(lia)) as SA1.
    pose proof (shadow_of_al (CSP - 16384) 2034 C8 ltac:(lia) ltac:(lia)) as SA2.
    replace (CSP - 16384 + 8 * 1522) with (CSP - 4208) in SA1 by lia.
    replace (CSP - 16384 + 8 * 1522) with (CSP - 4208) in E2' by lia.
    replace (CSP - 16384 + 8 * 1522 + 8 * 512) with (CSP - 16384 + 8 * 2034) in P3 by lia.
    apply E1'. split.
    - eapply shz0_agree; [exact HA | | exact P1].
      rewrite (nshz_al (CSP - 16384) 1522 C8 ltac:(lia) ltac:(lia)). change (Z.of_nat (Z.to_nat 1522)) with 1522.
      intros x Hx. apply SH; lia.
    - replace (CSP - 16384 + 8 * 1522) with (CSP - 4208) by lia.
      apply E2'. split; [replace (8 * 512) with 4096 by lia; exact H2|].
      replace (CSP - 4208 + 8 * 512) with (CSP - 16384 + 8 * 2034) by lia.
      eapply shz0_agree; [exact HA | | exact P3].
      rewrite (nshz_al (CSP - 16384 + 8 * 2034) 14 C8c ltac:(lia) ltac:(lia)). change (Z.of_nat (Z.to_nat 14)) with 14.
      rewrite SA2. intros x Hx. apply SH; lia.
  Qed.

  Hypothesis MC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.
  Hypothesis UWW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.auwA_enterW.
  Hypothesis UWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.auwA_from_win.

  Lemma uw_allA :
    forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (M : word -> option byte)
           (F : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (copy : Z)
           (x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M ->
      0 < WN -> WN = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) = WN ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s = WN) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s ->
      0 <= copy < 2 ^ 31 -> copy <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG WB WN -> (0 < copy -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r - copy) copy) ->
      (P0 + NO <= CSP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK \/ CSP <= P0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r - copy) copy ->
      (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) copy) c r) m' ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out FU M m' -> (forall x, M x <> None -> m' x <> None) ->
         Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv5a.lv5_RU) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP) x3 x4 t0 t1 t2 x8 x9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv5a.lv5_RU)) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv5a.lv5_RU) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP) x3 x4 x5 x6 x7 x8 x9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw copy) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_updatewindow) fc None M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros RNG s c r M F fc Q copy x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 C FP HM HW HWb Hwb Hwl Hws Hwh Hwn Hc Hcp Hput WSR CSR HPC HPR K.
    ctx C.
    pose proof (ia_CShi v C) as CHi. pose proof (ia_o_S v C) as OS. pose proof (ia_o_Z v C) as OZ.
    pose proof (ia_o_W v C HW) as OW. pose proof (ia_W8 v C) as W8.
    destruct CW3 as [[? ?]|(CW4 & CW5 & CW6)]; [lia|].
    unfold HIGHMEM_LO, IA_CSTK in CHi.
    assert (HPCs : sep P0 NO (CSP - 16384) 16384) by (unfold sep; lia). clear HPC.
    pose proof (la_sh _ _ _ HM) as (Shs & Shz & _ & Shp & Shw & _ & _ & _ & _ & Shk).
    pose proof (la_sc _ _ _ HM) as Hsc. pose proof (la_zs _ _ _ HM) as Hzs.
    assert (CP8 : CSP mod 8 = 0) by (clear - CC3; Z.div_mod_to_equations; lia).
    assert (S8 : S mod 8 = 0) by (clear - CS3; Z.div_mod_to_equations; lia).
    assert (Hp2 : 2 <= 2 ^ is_wbits s) by (replace 2 with (2 ^ 1) at 1 by reflexivity; apply Z.pow_le_mono_r; lia).
    assert (Hp15 : 2 ^ is_wbits s <= 32768)
      by (replace 32768 with (2 ^ 15) by reflexivity; apply Z.pow_le_mono_r; lia).
    (* the separations, as sep facts (folded) *)
    assert (DZ : sep ZP 112 (CSP - 16384) 16384)
      by exact (apart_of_pt ZP 112 (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                  (fun x Hx Hin => proj1 (ia_d_sZ v C x Hx) ltac:(unfold IA_CSTK; lia))).
    assert (DS : sep S 7176 (CSP - 16384) 16384)
      by exact (apart_of_pt S 7176 (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                  (fun x Hx Hin => proj1 (ia_d_sS v C x Hx) ltac:(unfold IA_CSTK; lia))).
    assert (DW : sep WB WN (CSP - 16384) 16384)
      by exact (apart_of_pt WB WN (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                  (fun x Hx Hin => proj1 (ia_d_sW v C x Hx) ltac:(unfold IA_CSTK; lia))).
    pose proof (ia_d_ZS v C) as DZS. pose proof (ia_d_SW v C) as DSW.
    (* the geometry and the footprint the contracts ask *)
    assert (G : A_updwinStmt.uwA_geo CSP (CSP - IA_CSTK) ZP S).
    { unfold A_updwinStmt.uwA_geo, Callee6a.AM_STK, HIGHMEM_LO, IA_CSTK.
      split; [lia|]. split; [exact CC3|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [exact CZ3|]. split; [exact Am_Z|]. split; [unfold sep in DZ; lia|].
      split; [lia|]. split; [exact S8|]. split; [clear - Am_S; unfold amem_rng in *; lia|].
      split; [unfold sep in DS; lia|]. split; [unfold sep in DZS; lia|]. split; [exact OS | lia]. }
    assert (OBJ : forall P L, In (P, L) (ia_objs v) -> rng RNG P L) by exact (fa_obj v RNG FP).
    assert (FPu : A_updwinStmt.uwA_fp RNG CSP ZP S).
    { unfold A_updwinStmt.uwA_fp, Callee6a.AM_STK.
      pose proof (fa_sh v RNG FP ZP 112 ltac:(left; unfold ia_objs; cbn [In]; right; right; left; reflexivity)) as SZr.
      pose proof (fa_sh v RNG FP S 7176 ltac:(left; unfold ia_objs; cbn [In]; right; right; right; left; reflexivity))
        as SSr.
      rewrite nshz8S in SZr by first [lia | exact CZ3 | reflexivity].
      rewrite nshz8S in SSr by first [lia | exact S8 | reflexivity].
      replace (112 / 8) with 14 in SZr by reflexivity. replace (7176 / 8) with 897 in SSr by reflexivity.
      split; [exact (fa_img v RNG FP)|].
      split; [apply (rng_sub RNG (CSP - IA_CSTK) IA_CSTK);
              [apply OBJ; unfold ia_objs; cbn [In]; do 4 right; left; reflexivity | unfold IA_CSTK; lia
              | unfold IA_CSTK; lia]|].
      split; [apply (rng_sub RNG ZP 112); [apply OBJ; unfold ia_objs; cbn [In]; do 2 right; left; reflexivity | lia | lia]|].
      split; [replace (ZP + 56) with (ZP + 8 * 7) by lia; rewrite shadow_of_al by lia;
              apply (rng_sub RNG (shadow_of ZP) 14); [exact SZr | lia | lia]|].
      split; [apply (rng_sub RNG S 7176); [apply OBJ; unfold ia_objs; cbn [In]; do 3 right; left; reflexivity | lia | lia]|].
      (* zlib 1.4 (                 ): the block S + 68 .. S + 96 has its shadow at shadow_of S + 8 .. + 12 *)
      assert (E68 : shadow_of (S + 68) = shadow_of S + 8).
      { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. clear - S8. Z.div_mod_to_equations. lia. }
      rewrite E68. apply (rng_sub RNG (shadow_of S) 897); [exact SSr | lia | lia]. }
    (* the memory facts at the entry *)
    assert (Stk0 : stk psegs M (CSP - IA_CSTK) CSP).
    { apply stk_of_mapped; [unfold IA_CSTK; lia | lia | unfold IA_CSTK; lia|].
      replace (CSP - (CSP - IA_CSTK)) with IA_CSTK by lia. exact (la_map_cs _ _ _ HM). }
    destruct Hzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Zm & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
    assert (RZ : rw_cells psegs M (ZP + 56) [C8 (Z_to_bv 64 S)]).
    { assert (Wz : wr_at psegs M (ZP + 56) 8).
      { apply wr_of_mapped; [lia | lia | lia|].
        exact (mapped_sub M ZP 112 (ZP + 56) 8 (la_map_Z _ _ _ HM) ltac:(lia) ltac:(lia)). }
      split; [exact (CellBridge.cell_ro_cells_C8 s6a_segs M _ _ Z56 ltac:(lia) ltac:(lia)) | exact Wz]. }
    (* zlib 1.4 (                 ): A_updwinStmt.uw_blk, the counters at S + 68 and the pointer at S + 88 *)
    assert (RS : A_updwinStmt.uw_blk M S (is_wbits s) (is_wsize s) (is_whave s) (is_wnext s) WB).
    { unfold A_updwinStmt.uw_blk, A_updwinStmt.uw_cells.
      apply uw_cells_of;
        [exact (isl_wbits _ _ _ _ _ _ _ Hsc) | exact (isl_wsize _ _ _ _ _ _ _ Hsc) | exact (isl_whave _ _ _ _ _ _ _ Hsc)
        | exact (isl_wnext _ _ _ _ _ _ _ Hsc) | exact (isl_window _ _ _ _ _ _ _ Hsc) | | | lia | lia].
      - apply wr_of_mapped; [lia | lia | lia|].
        exact (mapped_sub M S 7176 (S + 68) 16 (la_map_S _ _ _ HM) ltac:(lia) ltac:(lia)).
      - apply wr_of_mapped; [lia | lia | lia|].
        exact (mapped_sub M S 7176 (S + 88) 8 (la_map_S _ _ _ HM) ltac:(lia) ltac:(lia)). }
    assert (SZ : shz0 psegs M (ZP + 56) 32)
      by exact (IbA_LenTaba.shz0_sub M ZP 112 (ZP + 56) 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Shz).
    assert (SS : shz0 psegs M (S + 68) 28)
      by exact (IbA_LenTaba.shz0_sub M S 7176 (S + 68) 28 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Shs).
    unfold A_updwinStmt.auwA_enterW in UWW.
    refine (UWW RNG F fc CSP (CSP - IA_CSTK) ZP S Q M (P0 + ir_put r) copy (is_wbits s) (is_wsize s) (is_whave s)
              (is_wnext s) WB (zw lv5_RU) x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              x28 x29 x30 x31 G FPu Stk0 (la_inv _ _ _ HM) (la_rt _ _ _ HM) RZ RS SZ SS ltac:(lia) ltac:(lia)
              ltac:(lia) _).
    intros m1 junk a0 a2 a3 Mu1 Wm1 Inv1 Rt1 Stk1 Fr1 RZ1 RS1 SZ1 SS1.
    (* the frame's write [CSP - 112, CSP) as an agreement *)
    assert (A1 : agree_out [(CSP - 112, 112)] M m1).
    { apply (agree_of_munch _ _ _ _ Mu1). intros x Hn. cbn [outside] in Hn. cbn [in_franges]. lia. }
    assert (G1 : forall x : word, M x <> None -> m1 x <> None).
    { apply (grows_of_munch _ _ _ Mu1 Wm1). intros x Hn. cbn [outside] in Hn. lia. }
    (* what __asan_memcpy's call asks *)
    assert (Am112 : amem_rng (CSP - 112) 112) by (clear - Am_C; unfold amem_rng in *; lia).
    assert (Am4k : amem_rng (CSP - 4208) 4096) by (clear - Am_C; unfold amem_rng in *; lia).
    assert (Stks1 : StackA.stk_shz0 psegs m1 (CSP - 112) 4096).
    { unfold StackA.stk_shz0. replace (CSP - 112 - 4096) with (CSP - 4208) by lia.
      eapply shz0_agree; [exact A1 | |
        exact (IbA_LenTaba.shz0_sub M (CSP - IA_CSTK) IA_CSTK (CSP - 4208) 4096 ltac:(unfold IA_CSTK; lia) ltac:(lia)
                 ltac:(unfold IA_CSTK; lia) ltac:(unfold IA_CSTK; lia) Shk)].
      intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS (CSP - 112) 112 (CSP - 4208) 4096 x Am112 Am4k ltac:(lia) Hin Hx). }
    assert (Cw0 : cells s6a_segs M WB 1 1 WN (arr_get (is_window s))) by exact (la_win _ _ _ HM ltac:(lia)).
    assert (Cw1 : cells s6a_segs m1 WB 1 1 WN (arr_get (is_window s))).
    { eapply cells_agree_out; [exact A1 | | lia | lia | lia | exact Cw0].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold sep in DW. lia. }
    assert (RW1 : rw_cells psegs m1 WB [CB (Z.to_nat (2 ^ is_wbits s)) (fbytes (arr_get (is_window s)) (2 ^ is_wbits s))]).
    { rewrite <- (fbytes_length (arr_get (is_window s)) (2 ^ is_wbits s)). apply rw_CB_of.
      - rewrite <- HWb. apply cells1_bytes_at; [lia | lia | lia | exact Cw1].
      - rewrite fbytes_length, Z2Nat.id by lia. rewrite <- HWb. apply wr_of_mapped; [lia | lia | lia|].
        intros x Hx. apply G1. exact (la_map_W _ _ _ HM ltac:(lia) x Hx). }
    assert (Co0 : cells s6a_segs M P0 1 1 (ir_put r) (arr_get (ic_outbuf c))) by exact (la_out _ _ _ HM).
    assert (Bd1 : bytes_at psegs m1 (P0 + ir_put r - copy) (fbytes (fun i => arr_get (ic_outbuf c) (ir_put r - copy + i)) copy)).
    { apply cells1_bytes_at; [lia | lia | lia|].
      intros i Hi. rewrite Z.mul_1_l.
      replace (P0 + ir_put r - copy + i) with (P0 + 1 * (ir_put r - copy + i)) by lia.
      eapply cell_agree_out; [exact A1 | | lia | lia | exact (Co0 (ir_put r - copy + i) ltac:(lia))].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold sep in HPCs. lia. }
    assert (Ld : Z.of_nat (length (fbytes (fun i => arr_get (ic_outbuf c) (ir_put r - copy + i)) copy)) = copy)
      by (rewrite fbytes_length; lia).
    assert (Sw1 : shz0 psegs m1 WB (2 ^ is_wbits s)).
    { rewrite <- HWb. eapply shz0_agree; [exact A1 | | exact (shz_shz0 M WB WN ltac:(lia) HW W8 (Shw HW))].
      intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS (CSP - 112) 112 WB WN x Am112 (Am_W HW) HW Hin Hx). }
    assert (Aw1 : Callee6a.asan_win m1 WB (2 ^ is_wbits s)).
    { rewrite <- HWb. exact (asan_win_grow M m1 _ _ G1 (proj1 (la_awin _ _ _ HM) HW)). }
    assert (Rw : rng RNG WB (2 ^ is_wbits s)) by (rewrite <- HWb; exact (fa_win v RNG FP HW)).
    assert (Wsr : CalleeF6a.win_shad_rng RNG WB (2 ^ is_wbits s)) by (rewrite <- HWb; exact WSR).
    assert (Cpy : 0 < copy ->
       amem_rng (P0 + ir_put r - copy) copy
       /\ (P0 + ir_put r <= CSP - 112 - 4096 \/ CSP <= P0 + ir_put r - copy)
       /\ (P0 + ir_put r <= S + 68 \/ S + 96 <= P0 + ir_put r - copy)
       /\ shz psegs m1 (P0 + ir_put r - copy) copy /\ Callee6a.asan_win m1 (P0 + ir_put r - copy) copy
       /\ rng RNG (P0 + ir_put r - copy) copy /\ CalleeF6a.win_shad_rng RNG (P0 + ir_put r - copy) copy).
    { intros Hc0. assert (HN : 0 < NO) by lia.
      pose proof (Am_P HN) as AmP. pose proof (ia_d_SP v C HN) as DSP.
      assert (AmC : amem_rng (P0 + ir_put r - copy) copy) by (clear - AmP Hc0 Hcp Hput; unfold amem_rng in *; lia).
      split; [exact AmC|].
      split; [unfold sep in HPCs; lia|]. split; [unfold sep in DSP; lia|].
      split.
      { eapply shz_agree; [lia | lia | exact A1 | |
          exact (shz_sub M P0 NO (P0 + ir_put r - copy) copy ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                   ltac:(clear - AmP; unfold amem_rng, SHB in *; lia) (Shp HN))].
        intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        exact (no_shadow_inS (CSP - 112) 112 (P0 + ir_put r - copy) copy x Am112 AmC Hc0 Hin Hx). }
      split; [apply (asan_win_grow M m1 _ _ G1);
              exact (asan_win_sub M P0 NO (P0 + ir_put r - copy) copy ltac:(lia) ltac:(lia) ltac:(lia)
                       (proj2 (proj2 (la_awin _ _ _ HM)) HN))|].
      split; [exact HPR | exact (CSR Hc0)]. }
    assert (Dpc : copy = 0 \/ WB + 2 ^ is_wbits s <= P0 + ir_put r - copy \/ P0 + ir_put r <= WB).
    { destruct (Z.eq_dec copy 0) as [E|E]; [left; exact E|]. right.
      pose proof (ia_d_PW v C ltac:(lia)) as D. unfold sep in D. rewrite <- HWb. lia. }
    unfold A_updwinStmt.auwA_from_win in UWF.
    refine (UWF MC RNG F fc CSP (CSP - IA_CSTK) ZP S Q m1 (P0 + ir_put r) copy (is_wbits s) (is_wsize s) (is_whave s)
              (is_wnext s) WB (fbytes (arr_get (is_window s)) (2 ^ is_wbits s))
              (fbytes (fun i => arr_get (ic_outbuf c) (ir_put r - copy + i)) copy) junk
              (zw lv5_RU) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              (zw lv5_RU) x3 x4 x5 x6 x7 x8 a0 (Z_to_bv 64 WB) a2 a3 x14 x15 x16 x17 x20 x24 x25 x26 x27 x28 x29 x30 x31
              G FPu Stk1 Inv1 Rt1 Stks1 Fr1 RS1 SS1 RW1 Bd1 Ld ltac:(lia) ltac:(rewrite <- HWb; exact Hws) Hwh Hwn
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros _; lia)
              CW5 OW ltac:(rewrite <- HWb; exact (Am_W HW))
              ltac:(rewrite <- HWb; unfold Callee6a.AM_STK; unfold sep in DW; lia)
              ltac:(rewrite <- HWb; unfold sep in DSW; lia)
              Dpc Sw1 Aw1 Rw Wsr ltac:(unfold Callee6a.AM_STK; unfold sep in HPCs; lia) HPR Cpy _).
    intros m' t0 t1 t2 a1 a2' a3' a4 a5 a6 a7 t3 t4 t5 t6 wh0 wn0 bs0 Hout Mu2 Wm2 Inv2 Rt2 Stk2 Stks2 RS2 RW2.
    unfold Callee6a.AM_STK in Mu2, Stks2. rewrite <- HWb in Mu2.
    (* the model's side: uw_out is uwc *)
    remember (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uwc s (ic_outbuf c) (ir_put r) copy) as X eqn:EXd.
    pose proof (uw_out_uwc s (ic_outbuf c) (ir_put r) copy Hwb ltac:(lia) ltac:(lia)
                  ltac:(intros _; lia) ltac:(lia)) as Huw.
    rewrite <- EXd in Huw.
    pose proof (uwc_wsize s (ic_outbuf c) (ir_put r) copy) as Xws0. rewrite <- EXd in Xws0.
    destruct (uwc_shape s (ic_outbuf c) (ir_put r) copy) as (ws' & wh' & wn' & win' & EX). rewrite <- EXd in EX.
    rewrite Huw in Hout. injection Hout as Ewh Ewn Ebs.
    pose proof (uw_out_bounds (is_wbits s) (is_wsize s) (is_whave s) (is_wnext s) copy
                  (fbytes (arr_get (is_window s)) (2 ^ is_wbits s))
                  (fbytes (fun i => arr_get (ic_outbuf c) (ir_put r - copy + i)) copy)
                  (is_whave X) (is_wnext X) (fbytes (arr_get (is_window X)) (2 ^ is_wbits s))
                  ltac:(lia) ltac:(lia) Hwh Hwn ltac:(lia) Huw) as (Xwh & Xwn).
    assert (Xws : is_wsize X = 2 ^ is_wbits s).
    { rewrite Xws0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_s1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_ws.
      destruct (Z.eqb_spec (is_wsize s) 0) as [Zz|Zz]; cbn [is_wsize iset_whave iset_wnext iset_wsize]; lia. }
    assert (Ews : is_wsize X = ws') by (rewrite EX; reflexivity).
    assert (Ewh' : is_whave X = wh') by (rewrite EX; reflexivity).
    assert (Ewn' : is_wnext X = wn') by (rewrite EX; reflexivity).
    assert (EL : is_lens X = is_lens s /\ is_work X = is_work s /\ is_codes X = is_codes s)
      by (rewrite EX; repeat split; reflexivity).
    destruct EL as (ELl & ELw & ELc).
    (* the fine change set: the frame with memcpy's stack window, memcpy's shadow window, the window block, the
       window *)
    assert (ESH : shadow_of (CSP - 112) = shadow_of (CSP - 4208) + 512).
    { assert (C8b : (CSP - 4208) mod 8 = 0).
      { replace (CSP - 4208) with (CSP + (-526) * 8) by lia. rewrite Z.mod_add by lia. exact CP8. }
      pose proof (shadow_of_al (CSP - 4208) 512 C8b ltac:(lia) ltac:(lia)) as E.
      replace (CSP - 4208 + 8 * 512) with (CSP - 112) in E by lia. exact E. }
    assert (A2 : agree_out [(CSP - 4208, 4208); (shadow_of (CSP - 4208), 512); (S + 68, 28); (WB, WN)] M m').
    { intros x Hx. cbn [in_franges] in Hx.
      assert (O1 : outside [(CSP - 112, CSP)] (bv_unsigned x)) by (cbn [outside]; split; [lia | exact I]).
      (* EDITION 3: the munch's first interval ends at CSP - 104 (updatewindow's spill `sd a0,0(sp)`) *)
      assert (O2 : outside [(CSP - 112 - 4096, CSP - 104); (shadow_of (CSP - 112 - 4096), shadow_of (CSP - 112));
                            (S + 68, S + 96); (WB, WB + WN)] (bv_unsigned x)).
      { replace (CSP - 112 - 4096) with (CSP - 4208) by lia. rewrite ESH. cbn [outside].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia | exact I]. }
      rewrite (Mu2 x O2). exact (Mu1 x O1). }
    assert (HA : agree_out FU M m').
    { apply (agree_out_weaken _ _ _ _ A2). intros x Hx. unfold StackA.stk_out. cbn [app in_franges] in Hx |- *.
      unfold IA_CSTK.
      assert (C80 : (CSP - 16384) mod 8 = 0).
      { replace (CSP - 16384) with (CSP + (-2048) * 8) by lia. rewrite Z.mod_add by lia. exact CP8. }
      pose proof (shadow_of_al (CSP - 16384) 1522 C80 ltac:(lia) ltac:(lia)) as SA.
      replace (CSP - 16384 + 8 * 1522) with (CSP - 4208) in SA by lia.
      pose proof (nshz_al (CSP - 16384) 2048 C80 ltac:(lia) ltac:(lia)) as N16.
      replace (8 * 2048) with 16384 in N16 by lia. rewrite N16. change (Z.of_nat (Z.to_nat 2048)) with 2048.
      first [clear - Hx SA N16; lia | lia].   (*      speed (              ): a cleared lia first, the old one as fallback *) }
    assert (HG : forall x : word, M x <> None -> m' x <> None).
    { intros x Hx. apply (grows_of_munch _ _ _ Mu2 Wm2); [| exact (G1 x Hx)].
      intros y Hn. cbn [outside] in Hn.
      pose proof (proj2 (Z.shiftr_nonneg (CSP - 112 - 4096) 3) ltac:(lia)) as K1.
      unfold shadow_of, SHB in Hn.
      first [clear - Hn K1 CHi OS OW CC1 CC2 CC3 CS1 CS2 CS3 CW1 CW2 CW4 CW5 CW6; lia | lia].   (*      speed (              ) *) }
    (* LMEMA for the new state *)
    assert (Hstk : StackA.stk_shz0 s6a_segs m' CSP IA_CSTK).
    { apply (uw_stk M m' C Shk A2). unfold StackA.stk_shz0 in Stks2. replace (CSP - 4208) with (CSP - 112 - 4096) by lia.
      exact Stks2. }
    unfold A_updwinStmt.uw_blk, A_updwinStmt.uw_cells in RS2. destruct RS2 as (RS2 & RS2w).
    destruct (uw_cells_to _ _ _ _ _ _ _ RS2 RS2w) as (C56 & C60 & C64 & C68 & C72).
    (*      speed (              ): each side goal 0 <= _ < 2 ^ 64 by a cleared lia first, the old lia as fallback *)
    rewrite !MState.unsigned_lit in C56, C60, C64, C68, C72
      by (first [clear - Hwb; lia | clear - Hp2 Hp15; lia | clear - Ewh Xwh Hp2 Hp15; lia
                | clear - Ewn Xwn Hp2 Hp15; lia | clear - CW1 CW2 CW4 CW5 CW6; lia | lia]).
    assert (Csc : isl_scalars s6a_segs IA_LENFIX IA_DISTFIX m' S (ISP ZP WB) (iset_head X (ca_hd v))).
    { rewrite EX, iset_head_win.
      apply (isl_win_upd M m' FU S (ISP ZP WB) (iset_head s (ca_hd v)) ws' wh' wn' win' Hsc HA); [| lia | unfold isl_SIZE; lia
              | exact C56 | rewrite <- Ews, Xws; exact C60 | rewrite <- Ewh', Ewh; exact C64
              | rewrite <- Ewn', Ewn; exact C68 | exact C72].
      intros o w Hin Ho. pose proof (isl_layout_in o w Hin) as (Ho1 & Ho2). unfold isl_SIZE in Ho2.
      apply (dj_S C); lia. }
    assert (Cwin : WN <> 0 -> cells s6a_segs m' WB 1 1 WN (arr_get (is_window X))).
    { intros _. rewrite HWb. apply bytes_at_cells1; [lia|]. rewrite Ebs. exact (CB_bytes_at _ _ _ _ RW2). }
    assert (Cl : cells s6a_segs m' (S + 168) 2 2 320 (arr_get (is_lens X))).
    { rewrite ELl. eapply cells_agree_out; [exact HA | | lia | lia | lia | exact (la_lens _ _ _ HM)].
      apply (dj_S C); lia. }
    assert (Cw : cells s6a_segs m' (S + 808) 2 2 288 (arr_get (is_work X))).
    { rewrite ELw. eapply cells_agree_out; [exact HA | | lia | lia | lia | exact (la_work _ _ _ HM)].
      apply (dj_S C); lia. }
    assert (Ct : cells s6a_segs m' (S + 1384) 4 4 1444 (arr_get (is_codes X))).
    { rewrite ELc. eapply cells_agree_out; [exact HA | | lia | lia | lia | exact (la_codes _ _ _ HM)].
      apply (dj_S C); lia. }
    assert (Co : cells s6a_segs m' P0 1 1 (ir_put r) (arr_get (ic_outbuf c))).
    { destruct (Z.eq_dec NO 0) as [E0|E0].
      - intros i Hi. lia.
      - eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Co0]. apply (dj_P C); lia. }
    assert (Cpu : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m' (FA +464) 8 (P0 + ir_put r)).
    { eapply cell_agree_out; [exact HA | | lia | lia | exact (la_putc _ _ _ HM)]. apply (dj_F C); lia. }
    assert (Cnx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m' (FA +536) 8 (I0 + ir_next r)).
    { eapply cell_agree_out; [exact HA | | lia | lia | exact (la_nextc _ _ _ HM)]. apply (dj_F C); lia. }
    assert (Cou : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m' (FA +424) 8 (ir_out r)).
    { eapply cell_agree_out; [exact HA | | lia | lia | exact (la_outc _ _ _ HM)]. apply (dj_F C); lia. }
    assert (Cre : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m' (FA +264) 8 (ir_ret r)).
    { eapply cell_agree_out; [exact HA | | lia | lia | exact (la_retc _ _ _ HM)]. apply (dj_F C); lia. }
    (* b2, both image: left's cell, the fifth VAR cell *)
    assert (Cle : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m' (FA +496) 8 (ir_left r)).
    { eapply cell_agree_out; [exact HA | | lia | lia | exact (la_leftc _ _ _ HM)]. apply (dj_F C); lia. }
    pose proof (lmemA_wgen v (mkW s c r) (mkW X c r) M m' FU C HM HA HG Inv2 (uw_dj C HW) Hstk eq_refl
                  (fun M0 H => H) Cwin Csc Cl Cw Ct Co Cpu Cnx Cou Cre Cle) as HL.
    exact (K m' t0 t1 t2 a1 a2' a3' a4 a5 a6 a7 t3 t4 t5 t6 HL HA HG).
  Qed.
End Uw.
End FXG.
