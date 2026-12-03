(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_uwFromWinF.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts, judged literals, return addresses by the function map
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none.
   BOTH image (b5,           ): the composition proves auwA_from_win as stated in EDITION 3 of the laid
   Both/DUA/Zi/A_updwinStmt (one premise more, `(0 < copy -> 0 < e - copy)`; the write set's first interval ends at
   sp - 104) from the four both walks of Both/DUA/Zi/A_uwbodyFW (cited there: the split by name). Against the ASan
   composition: y24 is the unknown word at the start (the both prologue keeps shadow_of (S + 88) in s7 = x23); a2 is
   not written before A_UW_94 (y12 goes through); each copying piece takes its `end - n` premise from the new one;
   uwA_full94's write set (it does not write the frame) is widened to the statement's by SUBF.
   The comments below are the ASan template's. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        A_uwFromWinF.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* pc-inflate (ASan (B),                      item 2): auwA_from_win_ok, updatewindow from +0xf0 (the window set) to
   its return on the set-16 dsl ASan image: A_uwbodyF's uwA_win94 (wsize = 1 << wbits), then by copy against wsize and
   wsize - wnext one of uwA_full94 / uwA_done94 / uwA_more94, each on uw_out's matching branch
   (U: H_uwrunU.uw_from_win). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_uwbodyFW.   (* b5: the four walks are in the W text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.

(** the shadow of a range of application memory lies apart from any block of application memory *)
Lemma sh_apart_amem : forall P len A n, 0 < len -> amem_rng P len -> amem_rng A n ->
  shadow_of P + Z.of_nat (nshz P len) <= A \/ A + n <= shadow_of P.
Proof.
  intros P len A n L HP HA. unfold amem_rng, HIGHMEM_LO, SHB in HP, HA.
  destruct (sh_band P len L HP) as [B1 B2]. lia.
Qed.

(** ... in particular from the three words win94 writes (zlib 1.4: S + 72 .. S + 84; the munch range is S + 72 .. S + 88) *)
Lemma sh_apart_S : forall P len S, 0 < len -> amem_rng P len -> amem_rng S 96 ->
  shadow_of P + Z.of_nat (nshz P len) <= S + 72 \/ S + 88 <= shadow_of P.
Proof. intros P len S L HP HS. destruct (sh_apart_amem P len S 96 L HP HS); lia. Qed.

(** an all-zero shadow block across a run that changes one range apart from it *)
Lemma shz0_munch1 : forall (m m' : mem) a b P len, shz0 psegs m P len -> munch [(a, b)] m m' ->
  shadow_of P + Z.of_nat (nshz P len) <= a \/ b <= shadow_of P -> shz0 psegs m' P len.
Proof.
  intros m m' a b P len H MU D. unfold shz0, u8ro in *. eapply bytes_at_transport; [exact H| exact MU|].
  rewrite repeat_length. cbn [disjoint_from]. split; [lia| exact I].
Qed.

(** no bytes: nothing to read *)
Lemma bytes_at_nil : forall (m m' : mem) A, bytes_at psegs m A [] -> bytes_at psegs m' A [].
Proof. intros m m' A (Ha & Hl & _). split; [exact Ha|]. split; [exact Hl|]. intros i Hi. cbn in Hi. lia. Qed.

Section FromWin.
Context {rc : runConstT}.

Lemma auwA_from_win_ok : auwA_from_win.
Proof.
  unfold auwA_from_win.
  intros MC RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext W bs dcb junk
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 FR WC SZS WB DB DL WBR WSZ WHR WNR CR EC ETOP PZ W0 WI WM0 WST WS WE WSZ0 WAW RW RWW
    SST0 RSR SRC K.
  pose proof GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in LO, SPL. unfold HIGHMEM_LO in SPL.
  assert (P2 : 1 <= 2 ^ wbits <= 32768).
  { clear - WBR. split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia
                | change 32768 with (2 ^ 15); apply Z.pow_le_mono_r; lia]. }
  assert (WHR' : 0 <= whave < 2 ^ 32) by (clear - WSZ WHR P2; destruct WSZ; lia).
  assert (WNR' : 0 <= wnext < 2 ^ 32) by (clear - WSZ WNR P2; destruct WSZ; lia).
  (* +0xf0 .. +0x168: wsize = 0 becomes 1 << wbits with whave = wnext = 0 *)
  apply (uwA_win94 RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext W
           y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y24 y25 y26 y27 y28 y29 y30 y31
           GEO FP MI WC SZS WBR WSZ WHR' WNR').
  intros m1 a0 a1 MU1 WM1 MI1 WC1 SZS1.
  assert (WHN : 0 <= (if wsize =? 0 then 0 else whave) <= 2 ^ wbits
                /\ 0 <= (if wsize =? 0 then 0 else wnext) <= 2 ^ wbits).
  { clear - WSZ WHR WNR P2. destruct WSZ as [WZ|WZ]; subst wsize; [rewrite Z.eqb_refl; cbv iota; lia|].
    replace (2 ^ wbits =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota. lia. }
  destruct WHN as [WH0 WN0].
  remember (if wsize =? 0 then 0 else whave) as wh0 eqn:EWH.
  remember (if wsize =? 0 then 0 else wnext) as wn0 eqn:EWN.
  (* the facts at m carried to m1 (win94 wrote S + 72 .. S + 84 only; zlib 1.4) *)
  assert (ST1 : stk psegs m1 lo (sp - 112)) by (eapply stk_wmonoA; [exact ST| exact LI| exact WM1]).
  assert (RT1 : rt_cellsA m1) by (eapply rt_cellsA_munch; [exact RT| exact MU1| clear - SI; lia]).
  assert (SZ01 : stk_shz0 psegs m1 (sp - 112) AM_STK).
  { unfold stk_shz0 in *. eapply shz0_munch1; [exact SZ0| exact MU1|].
    apply sh_apart_S; [| | exact SM]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; [lia|].
    unfold amem_rng, HIGHMEM_LO. right. clear - SPL SPH. lia. }
  assert (FR1 : uwA_frame sp m1 junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
  { unfold uwA_frame in *. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
    cbn [disjoint_from cells_size csize Nat.add]. split; [| exact I]. clear - SA LO. lia. }
  assert (WB1 : rw_cells psegs m1 W [CB (Z.to_nat (2 ^ wbits)) bs]).
  { eapply rw_cells_transport; [exact WB| exact MU1| exact WM1|].
    cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - P2; lia).
    split; [| exact I]. clear - WS. lia. }
  assert (WSZ01 : shz0 psegs m1 W (2 ^ wbits))
    by (eapply shz0_munch1; [exact WSZ0| exact MU1| apply sh_apart_S; [clear - P2; lia| exact WM0| exact SM]]).
  assert (WAW1 : asan_win m1 W (2 ^ wbits)) by exact (asan_win_wmono _ _ _ _ WAW WM1).
  assert (DB1 : bytes_at psegs m1 (e - copy) dcb).
  { destruct (Z.eq_dec copy 0) as [C0|C0].
    - destruct dcb as [|b dcb']; [exact (bytes_at_nil m m1 _ DB)| cbn [length] in DL; clear - DL C0; lia].
    - destruct (SRC ltac:(clear - C0 CR; lia)) as (_ & _ & SSE & _).
      eapply bytes_at_transport; [exact DB| exact MU1|]. rewrite DL. cbn [disjoint_from]. split; [| exact I].
      clear - SSE. lia. }
  assert (SRC1 : 0 < copy ->
     amem_rng (e - copy) copy /\ (e <= sp - 112 - AM_STK \/ sp <= e - copy) /\ (e <= S + 68 \/ S + 96 <= e - copy)
     /\ shz psegs m1 (e - copy) copy /\ asan_win m1 (e - copy) copy
     /\ rng RNG (e - copy) copy /\ win_shad_rng RNG (e - copy) copy).
  { intros CP. destruct (SRC CP) as (SAM & SST & SSE & SSZ & SAW & RSR' & RSW).
    split; [exact SAM|]. split; [exact SST|]. split; [exact SSE|]. split.
    - apply (shz_munch [(S + 72, S + 88)] m m1); [clear - EC; lia| exact CP| exact SSZ| exact MU1|].
      cbn [disjoint_from]. split; [| exact I]. exact (sh_apart_S _ _ _ CP SAM SM).
    - split; [exact (asan_win_wmono _ _ _ _ SAW WM1)|]. split; [exact RSR'| exact RSW]. }
  (* the three pieces' munch lists cover win94's *)
  assert (SUB : sub_fp [(S + 72, S + 88)]
                  [(sp - 112 - AM_STK, sp - 104); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112));
                   (S + 68, S + 96); (W, W + 2 ^ wbits)]).
  { unfold sub_fp. intros xx Hxx. cbn [outside] in *. destruct Hxx as (_ & _ & H3 & _).
    split; [clear - H3; lia| exact I]. }
  (* BOTH: the full copy's write set (no spill) lies in the statement's *)
  assert (SUBF : sub_fp [(sp - 112 - AM_STK, sp - 112); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112));
                         (S + 68, S + 96); (W, W + 2 ^ wbits)]
                   [(sp - 112 - AM_STK, sp - 104); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112));
                    (S + 68, S + 96); (W, W + 2 ^ wbits)]).
  { unfold sub_fp. intros xx Hxx. cbn [outside] in *. destruct Hxx as (H1 & H2 & H3 & H4 & _).
    split; [clear - H1; lia|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4| exact I]. }
  destruct (Z_lt_le_dec copy (2 ^ wbits)) as [CF|CF].
  - destruct (Z_lt_le_dec (2 ^ wbits - wn0) copy) as [CD|CD].
    + (* wsize - wnext < copy < wsize: two copies, the second at 0 *)
      destruct (SRC1 ltac:(clear - CD WN0; lia)) as (SAM & SST & SSE & SSZ & SAW & RSR' & RSW).
      assert (UO : uw_out wbits wsize whave wnext copy bs dcb =
                   (2 ^ wbits, copy - (2 ^ wbits - wn0),
                    lblit (lblit bs (Z.to_nat wn0) (firstn (Z.to_nat (2 ^ wbits - wn0)) dcb)) 0
                          (skipn (Z.to_nat (2 ^ wbits - wn0)) dcb))).
      { unfold uw_out. cbv zeta. rewrite <- EWH, <- EWN.
        replace (2 ^ wbits <=? copy) with false by (symmetry; apply Z.leb_gt; exact CF).
        replace (copy <=? 2 ^ wbits - wn0) with false by (symmetry; apply Z.leb_gt; exact CD). reflexivity. }
      apply (uwA_more94 MC RNG F fc sp lo pv S Q m1 e copy wbits wh0 wn0 W bs dcb junk
               x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
               y1 y3 y4 y5 y6 y7 a0 a1 y12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31
               GEO FP ST1 MI1 RT1 SZ01 FR1 WC1 SZS1 WB1 DB1 DL WBR WH0 WN0 (conj CD CF) EC
               (PZ ltac:(clear - CD WN0; lia))
               W0 WI WM0 WST WS ltac:(clear - WE CD WN0; destruct WE as [?|?]; [lia| assumption])
               WSZ01 WAW1 RW RWW SAM SST SSE SSZ SAW RSR' RSW).
      intros m' t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 MU' WM' MI' RT' ST' SZ' WC' WB'.
      exact (K m' t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 _ _ _ UO
               (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUB MU1) MU') (wmono_trans psegs _ _ _ WM1 WM')
               MI' RT' ST' SZ' WC' WB').
    + (* copy <= wsize - wnext: one copy at wnext *)
      assert (UO : uw_out wbits wsize whave wnext copy bs dcb =
                   ((if wh0 <? 2 ^ wbits then wh0 + copy else wh0), (if wn0 + copy =? 2 ^ wbits then 0 else wn0 + copy),
                    lblit bs (Z.to_nat wn0) dcb)).
      { unfold uw_out. cbv zeta. rewrite <- EWH, <- EWN.
        replace (2 ^ wbits <=? copy) with false by (symmetry; apply Z.leb_gt; exact CF).
        replace (copy <=? 2 ^ wbits - wn0) with true by (symmetry; apply Z.leb_le; exact CD). reflexivity. }
      apply (uwA_done94 MC RNG F fc sp lo pv S Q m1 e copy wbits wh0 wn0 W bs dcb junk
               x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
               y1 y3 y4 y5 y6 y7 a0 a1 y12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31
               GEO FP ST1 MI1 RT1 SZ01 FR1 WC1 SZS1 WB1 DB1 DL WBR WH0 WN0 ltac:(clear - CD CR; lia) CF EC ETOP PZ
               W0 WI WM0 WST WS WE WSZ01 WAW1 RW RWW SST0 RSR SRC1).
      intros m' t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 MU' WM' MI' RT' ST' SZ' WC' WB'.
      exact (K m' t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 _ _ _ UO
               (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUB MU1) MU') (wmono_trans psegs _ _ _ WM1 WM')
               MI' RT' ST' SZ' WC' WB').
  - (* wsize <= copy: the window = the last wsize bytes *)
    destruct (SRC1 ltac:(clear - CF P2; lia)) as (SAM & SST & SSE & SSZ & SAW & RSR' & RSW).
    assert (UO : uw_out wbits wsize whave wnext copy bs dcb = (2 ^ wbits, 0, skipn (Z.to_nat (copy - 2 ^ wbits)) dcb)).
    { unfold uw_out. cbv zeta.
      replace (2 ^ wbits <=? copy) with true by (symmetry; apply Z.leb_le; exact CF). reflexivity. }
    apply (uwA_full94 MC RNG F fc sp lo pv S Q m1 e copy wbits wh0 wn0 W bs dcb junk
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             y1 y3 y4 y5 y6 y7 a0 a1 y12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31
             GEO FP ST1 MI1 RT1 SZ01 FR1 WC1 SZS1 WB1 DB1 DL WBR
             ltac:(clear - WH0 P2; lia) ltac:(clear - WN0 P2; lia) ltac:(clear - CF CR; lia) EC
             (PZ ltac:(clear - CF P2; lia)) W0 WI WM0 WST WS
             ltac:(clear - WE CF P2; destruct WE as [?|?]; [lia| assumption])
             WSZ01 WAW1 RW RWW SAM SST SSE SSZ SAW RSR' RSW).
    intros m' t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 MU' WM' MI' RT' ST' SZ' WC' WB'.
    exact (K m' t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 _ _ _ UO
             (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUB MU1) (munch_weaken _ _ _ _ SUBF MU'))
             (wmono_trans psegs _ _ _ WM1 WM')
             MI' RT' ST' SZ' WC' WB').
Qed.

End FromWin.
