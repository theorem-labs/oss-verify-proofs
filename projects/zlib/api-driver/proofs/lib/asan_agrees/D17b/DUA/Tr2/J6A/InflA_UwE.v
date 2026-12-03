(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_UwE.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): the state's scalars after updatewindow. uwc changes only wsize,
   whave, wnext and the window array (uwc_shape), and the window array is not a scalar; so isl_scalars holds after a
   change that misses every scalar but the window block (zlib 1.4: S + 68 .. S + 96), with that block's five cells restated
   (isl_win_upd). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require UpdWin6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.

Lemma uwc_shape : forall s src e copy, exists ws' wh' wn' win',
  UpdWin6.uwc s src e copy = iset_window (iset_wnext (iset_whave (iset_wsize s ws') wh') wn') win'.
Proof.
  intros s src e copy.
  set (X := UpdWin6.uwc s src e copy).
  exists (is_wsize X), (is_whave X), (is_wnext X), (is_window X).
  subst X. unfold UpdWin6.uwc, UpdWin6.uw_s1, UpdWin6.uw_dist, UpdWin6.uw_ws. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; destruct s; reflexivity.
Qed.

Lemma isl_win_upd : forall (M M' : word -> option byte) (F : franges) S p s ws' wh' wn' win',
  isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M S p s -> agree_out F M M' ->
  (forall o (w : nat), In (o, w) isl_layout -> (o + Z.of_nat w <= 68 \/ 96 <= o) ->
     disj_franges F (S + o) (Z.of_nat w)) ->
  0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  cell s6a_segs M' (S + 68) 4 (is_wbits s) -> cell s6a_segs M' (S + 72) 4 ws' -> cell s6a_segs M' (S + 76) 4 wh' ->
  cell s6a_segs M' (S + 80) 4 wn' -> cell s6a_segs M' (S + 88) 8 (q_window p) ->
  isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M' S p
    (iset_window (iset_wnext (iset_whave (iset_wsize s ws') wh') wn') win').
Proof.
  intros M M' F S p s ws' wh' wn' win' H HA DJ H0 H1 C56 C60 C64 C68 C72.
  unfold isl_scalars, isl_SIZE in *. destruct s. unfold isl_vals in *.
  cbn [fields isl_layout iset_window iset_wnext iset_whave iset_wsize] in H |- *.
  repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end.
  repeat split;
    first [ eassumption
          | eapply (cell_agree_out _ _ _ _ _ _ _ HA);
              [ apply DJ; [unfold isl_layout; cbn [In]; repeat (first [left; reflexivity | right]) | cbn; lia]
              | lia | cbn; lia | eassumption ] ].
Qed.
