(** * MgU.GzI.IInitPMU — inflateInit2 at the FULL relation on gzio's plain image (       , gzio H1d D2p)
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)

    [init_srep]: after inflateInit2(strm, 31), memory holds GzI/IInstRS's [zriSU] for the model's state
    [fst (init31 j)] (GzI/IRealS, any oracle bytes [j]) and stream [snd (init31 j)]:
    - the twin ([twin31]) is the model state with malloc's junk fields replaced by what memory holds (GzI/IInitM's
      [twin_of]): the scalar junk words from the reset's cells, the three arrays from the block's middle 6992 bytes
      (          's IRepSBr.cells_of_bytes_at);
    - SEQ with the model state by IInitM.seq_init; UI / WCL / the ranges by GzI/IInitS;
    - the cells, from GzI/GiInit2J's post: the reset's 168 bytes of scalars, the middle bytes, the tail, and the
      stream's private part (whose data_type / pad and reserved words are any bytes, core change 3).
    The placement facts (alignment, the 2^47 tops, apart from the image) are the lemma's hypotheses; the call contract
    supplies them from the env laws and R0's iinit2_spec.
    Restated for zlib 1.4 by unit-d, 2026-11-07 (gzio item A2): the 7176-byte block, ISLayout's 1.4 fields (reqwrap 6
    at 20 and reqbits 15 at 64 among them), and IInstRSi's 1.4 [zriUI] (the state's wbits is 15). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image Exec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiKitMU GiReset2MU GiInit2MU GiEndMU GiCallsMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require IInstanceMU GiInit2JMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateIeq InflateInv InflateInvCall InflateInvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IRepSK IInstRU IResetM IInitM IInitS IInitSm IRealS IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import IResetPMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require ICellB IRepSBr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition arrj (jm : list byte) (o st : Z) (w : nat) (n : Z) : arr :=
  arr_init n (fun i => bytes_le_to_Z (firstn w (skipn (Z.to_nat (o + st * i)) jm))).

Definition twin31 (j : list Z) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas : word) (jm : list byte)
  : inflate_state :=
  twin_of (init31_pre j) (bv_unsigned v32) (bv_unsigned v92 mod 2^32) (bv_unsigned v96 mod 2^32)
    (bv_unsigned v100 mod 2^32) (bv_unsigned v120 mod 2^32) (bv_unsigned v124 mod 2^32) (bv_unsigned v128 mod 2^32)
    (bv_unsigned v132 mod 2^32) (bv_unsigned v136 mod 2^32) (bv_unsigned v140 mod 2^32) (bv_unsigned vwas mod 2^32)
    (arrj jm 0 2 2 320) (arrj jm 640 2 2 288) (arrj jm 1216 4 4 1444).

Lemma cells_ext : forall segs (m : mem) P st w n f g, MemRel.cells segs m P st w n f ->
  (forall i, 0 <= i < n -> g i = f i) -> MemRel.cells segs m P st w n g.
Proof. intros segs m P st w n f g H E i Hi. rewrite (E i Hi). exact (H i Hi). Qed.

Lemma arrj_range : forall jm o st (w : nat) n i, 0 <= i < n ->
  0 <= arr_get (arrj jm o st w n) i < 2 ^ (8 * Z.of_nat w).
Proof.
  intros jm o st w n i _. unfold arrj. rewrite arr_get_init.
  split; [apply PropExec.bytes_le_to_Z_nonneg|].
  eapply Z.lt_le_trans; [apply PropExec.bytes_le_to_Z_bound|]. apply Z.pow_le_mono_r; [lia|].
  rewrite length_firstn. lia.
Qed.

(** SEQ with the model state, stated at [twin31] itself (an elaboration that has to unfold a [set] variable against
    [twin_of] with evars does not end) *)
Lemma seq_twin31 : forall j v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas jm,
  InflateIeq.SEQ (rk_upd (rw_upd (init31_pre j))) (rk_upd (rw_upd (twin31 j v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas jm))).
Proof.
  intros j v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas jm.
  pose proof (init31_facts j) as (_ & WB & WL & B15 & L1 & L2 & L3).
  assert (E1 : arr_len (arrj jm 0 2 2 320) = 320) by reflexivity.
  assert (E2 : arr_len (arrj jm 640 2 2 288) = 288) by reflexivity.
  assert (E3 : arr_len (arrj jm 1216 4 4 1444) = 1444) by reflexivity.
  unfold twin31.
  exact (seq_init (init31_pre j) (bv_unsigned v32) (bv_unsigned v92 mod 2^32) (bv_unsigned v96 mod 2^32)
           (bv_unsigned v100 mod 2^32) (bv_unsigned v120 mod 2^32) (bv_unsigned v124 mod 2^32)
           (bv_unsigned v128 mod 2^32) (bv_unsigned v132 mod 2^32) (bv_unsigned v136 mod 2^32)
           (bv_unsigned v140 mod 2^32) (bv_unsigned vwas mod 2^32)
           (arrj jm 0 2 2 320) (arrj jm 640 2 2 288) (arrj jm 1216 4 4 1444) WB WL ltac:(rewrite B15; lia)
           (eq_trans E1 (eq_sym L1)) (eq_trans E2 (eq_sym L2)) (eq_trans E3 (eq_sym L3))).
Qed.

Section InitRep.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma arrj_cells : forall (m : mem) A jm o st w n, rw_cells usegs m A [CB 6992 jm] ->
  (forall i, 0 <= i < n -> 0 <= o + st * i /\ o + st * i + Z.of_nat w <= 6992) ->
  MemRel.cells usegs m (A + o) st w n (arr_get (arrj jm o st w n)).
Proof.
  intros m A jm o st w n [[Wf B] _] Hr. cbn [cells_wf cell_wf] in Wf. destruct Wf as [Wl _].
  cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  eapply cells_ext; [apply (IRepSBr.cells_of_bytes_at usegs m A jm o st w n B)|].
  - intros i Hi. rewrite Wl. exact (Hr i Hi).
  - intros i Hi. unfold arrj. rewrite arr_get_init. reflexivity.
Qed.

Lemma init_srep : forall (m : mem) S As (j : list Z) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas : word)
    (padT jm jdt jrs : list byte),
  rw_cells usegs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  rw_cells usegs m (As + 168) [CB 6992 jm] ->
  rw_cells usegs m (As + 7160) [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT] ->
  rw_cells usegs m (S + 48) (gi_privG MgU.P.Z_drep.Z_ZCALLOC MgU.P.Z_drep.Z_ZCFREE As jdt jrs) ->
  As mod 8 = 0 -> placedU As 7176 -> As + 7176 <= 2^47 ->
  placedU S 112 -> S mod 8 = 0 -> S + 112 <= 2^47 -> (S + 112 <= As \/ As + 7176 <= S) ->
  zriSU m S (snd (init31 j)) (fst (init31 j)) As 0.
Proof.
  intros m S As j v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas padT jm jdt jrs GA GM GT ZQ
         A8 APl AHi SPl S8 SHi SA.
  pose proof (init31_facts j) as (W6 & WB & WL & B15 & L1 & L2 & L3).
  set (X := twin31 j v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas jm).
  (* the twin's whole block is writable *)
  assert (WS : wr_at usegs m As 7176).
  { pose proof GA as GA0. pose proof GM as GM0.
    assert (H : rw_cells usegs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140
                                     ++ [CB 6992 jm] ++ [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT])).
    { apply (proj2 (rwc_app usegs m As _ _)). split; [exact GA0|].
      replace (As + Z.of_nat (cells_size (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)))
        with (As + 168) by (cbn; lia).
      apply (proj2 (rwc_app usegs m (As + 168) _ _)). split; [exact GM0|].
      replace (As + 168 + Z.of_nat (cells_size [CB 6992 jm])) with (As + 7160) by (cbn; lia). exact GT. }
    destruct H as [_ W]. exact W. }
  pose proof WS as (WS0 & WS1 & _).
  rewrite init31_eq. cbn [fst snd].
  unfold zriSU, srepS.
  split; [split; [exact (ui_init31 j)| split; [exact (wcl_init31 j)| exact (lxs_rr (init31_pre j) W6 B15)]]|].
  exists (rk_upd (rw_upd X)).
  split; [exact (seq_twin31 j v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas jm)|].
  (* the stream's private part *)
  assert (EA : zs_adler (zrk (init31_pre j) iz0) = 0) by (unfold zrk; rewrite W6; reflexivity).
  assert (EM : zs_msg (zrk (init31_pre j) iz0) = MSG_NULL)
    by (unfold zrk; destruct (negb (is_wrap (init31_pre j) =? 0)); reflexivity).
  assert (ET : zs_total_in (zrk (init31_pre j) iz0) = 0 /\ zs_total_out (zrk (init31_pre j) iz0) = 0)
    by (unfold zrk; destruct (negb (is_wrap (init31_pre j) =? 0)); split; reflexivity).
  unfold srepS_at, zsprivS, isk_wrS, ISLayout.isl_scalars.
  split.
  { split; [| unfold zrngS; rewrite EA; destruct ET as [-> ->]; lia].
    exists 0, jdt, jrs. split; [rewrite EM; left; split; reflexivity|].
    rewrite EA. exact ZQ. }
  (* facts of the twin's reset, each against one chain (never [exact W6]: is_wrap of two different chains) *)
  assert (EW0 : is_wrap (rk_upd (rw_upd X)) = 6) by reflexivity.
  assert (EMd : is_mode (rk_upd (rw_upd X)) = HEAD) by reflexivity.
  split; [reflexivity|]. split; [exact EW0|]. split; [rewrite EMd; unfold HEAD, SYNC; lia|].
  (* the scalars *)
  split.
  { unfold ireset_post31 in GA.
    (* the 1.4 cells: strm 0, mode / last 8, wrap 16, reqwrap 20, havedict / flags 24, dmax 32, pad 36, check 40,
       total 48, head 56, reqbits 64, wbits 68, wsize / whave 72, wnext 80, pad 84, window 88, hold 96, bits 104,
       length 108, offset 112, extra 116, lencode 120, distcode 128, lenbits .. have 136 .. 156, next 160 *)
    destruct (rwc_uncons _ _ _ _ _ (As + 8) GA ltac:(cbn; lia)) as (Q0 & G8).
    destruct (rwc_uncons _ _ _ _ _ (As + 16) G8 ltac:(cbn; lia)) as (Q8 & G16).
    destruct (rwc_uncons _ _ _ _ _ (As + 20) G16 ltac:(cbn; lia)) as (Q16 & G20).
    destruct (rwc_uncons _ _ _ _ _ (As + 24) G20 ltac:(cbn; lia)) as (Q20 & G24).
    destruct (rwc_uncons _ _ _ _ _ (As + 32) G24 ltac:(cbn; lia)) as (Q24 & G32).
    destruct (rwc_uncons _ _ _ _ _ (As + 36) G32 ltac:(cbn; lia)) as (Q32 & G36).
    destruct (rwc_uncons _ _ _ _ _ (As + 40) G36 ltac:(cbn; lia)) as (_ & G40).
    destruct (rwc_uncons _ _ _ _ _ (As + 48) G40 ltac:(cbn; lia)) as (Q40 & G48).
    destruct (rwc_uncons _ _ _ _ _ (As + 56) G48 ltac:(cbn; lia)) as (Q48 & G56).
    destruct (rwc_uncons _ _ _ _ _ (As + 64) G56 ltac:(cbn; lia)) as (Q56 & G64).
    destruct (rwc_uncons _ _ _ _ _ (As + 68) G64 ltac:(cbn; lia)) as (Q64 & G68).
    destruct (rwc_uncons _ _ _ _ _ (As + 72) G68 ltac:(cbn; lia)) as (Q68 & G72).
    destruct (rwc_uncons _ _ _ _ _ (As + 80) G72 ltac:(cbn; lia)) as (Q72 & G80).
    destruct (rwc_uncons _ _ _ _ _ (As + 84) G80 ltac:(cbn; lia)) as (Q80 & G84).
    destruct (rwc_uncons _ _ _ _ _ (As + 88) G84 ltac:(cbn; lia)) as (_ & G88).
    destruct (rwc_uncons _ _ _ _ _ (As + 96) G88 ltac:(cbn; lia)) as (Q88 & G96).
    destruct (rwc_uncons _ _ _ _ _ (As + 104) G96 ltac:(cbn; lia)) as (Q96 & G104).
    destruct (rwc_uncons _ _ _ _ _ (As + 108) G104 ltac:(cbn; lia)) as (Q104 & G108).
    destruct (rwc_uncons _ _ _ _ _ (As + 112) G108 ltac:(cbn; lia)) as (Q108 & G112).
    destruct (rwc_uncons _ _ _ _ _ (As + 116) G112 ltac:(cbn; lia)) as (Q112 & G116).
    destruct (rwc_uncons _ _ _ _ _ (As + 120) G116 ltac:(cbn; lia)) as (Q116 & G120).
    destruct (rwc_uncons _ _ _ _ _ (As + 128) G120 ltac:(cbn; lia)) as (Q120 & G128).
    destruct (rwc_uncons _ _ _ _ _ (As + 136) G128 ltac:(cbn; lia)) as (Q128 & G136).
    destruct (rwc_uncons _ _ _ _ _ (As + 140) G136 ltac:(cbn; lia)) as (Q136 & G140).
    destruct (rwc_uncons _ _ _ _ _ (As + 144) G140 ltac:(cbn; lia)) as (Q140 & G144).
    destruct (rwc_uncons _ _ _ _ _ (As + 148) G144 ltac:(cbn; lia)) as (Q144 & G148).
    destruct (rwc_uncons _ _ _ _ _ (As + 152) G148 ltac:(cbn; lia)) as (Q148 & G152).
    destruct (rwc_uncons _ _ _ _ _ (As + 156) G152 ltac:(cbn; lia)) as (Q152 & G156).
    destruct (rwc_uncons _ _ _ _ _ (As + 160) G156 ltac:(cbn; lia)) as (Q156 & Q160).
    destruct (rwc_uncons _ _ _ _ _ (As + 12) (rwc_split8 _ _ _ _ Q8) ltac:(cbn; lia)) as (Q8a & Q12).
    destruct (rwc_uncons _ _ _ _ _ (As + 28) (rwc_split8 _ _ _ _ Q24) ltac:(cbn; lia)) as (Q24a & Q28).
    destruct (rwc_uncons _ _ _ _ _ (As + 76) (rwc_split8 _ _ _ _ Q72) ltac:(cbn; lia)) as (Q72a & Q76).
    destruct (rwc_uncons _ _ _ _ _ (As + 7168) GT ltac:(cbn; lia)) as (GT8c & GTr).
    destruct (rwc_uncons _ _ _ _ _ (As + 7164) (rwc_split8 _ _ _ _ GT8c) ltac:(cbn; lia)) as (QT & GT4).
    destruct (rwc_uncons _ _ _ _ _ (As + 7172) GTr ltac:(cbn; lia)) as (QW & _).
    assert (M4 : forall a (v : word), rw_cells usegs m a [C4 v] ->
                   MemRel.cell usegs m a 4%nat (bv_unsigned v mod 2^32)).
    { intros a v H. apply (ICellB.cell_bytes_eq usegs m a 4%nat (bv_unsigned v));
        [exact (ICellB.rw_cells_C4_cell usegs m a v H)|].
      apply le4_eq_mod. rewrite Zmod_mod. reflexivity. }
    assert (P8 : forall a, rw_cells usegs m a [C8 (wz (As + 1384))] -> MemRel.cell usegs m a 8%nat (As + 1384 + 4 * 0)).
    { intros a H. apply (ICellB.cell_bytes_eq usegs m a 8%nat (As + 1384)); [exact (ICellB.cell_C8w usegs m a _ H)|].
      f_equal. lia. }
    cbn [MemRel.fields ISLayout.isl_layout ISLayout.isl_vals].
    split; [rewrite Z.add_0_r; exact (ICellB.cell_C8w usegs m As S Q0)|].
    split; [exact (ICellB.cell_C4w usegs m _ 16180 Q8a)|].
    split; [exact (ICellB.cell_bytes_eq usegs m _ _ _ 0 (ICellB.cell_C4w usegs m _ _ Q12) eq_refl)|].
    split; [exact (ICellB.cell_C4w usegs m _ 6 Q16)|].
    split; [exact (ICellB.cell_bytes_eq usegs m _ _ _ 0 (ICellB.cell_C4w usegs m _ _ Q24a)
                     (le4_eq_mod 18446744069414584320 0 eq_refl))|].
    split; [exact (ICellB.cell_bytes_eq usegs m _ _ _ (-1) (ICellB.cell_C4w usegs m _ _ Q28)
                     (le4_eq_mod (18446744069414584320 / 2^32) (-1) eq_refl))|].
    split; [exact (ICellB.cell_C4w usegs m _ 32768 Q32)|].
    split; [exact (ICellB.rw_cells_C8_cell usegs m _ v32 Q40)|].
    split; [exact (ICellB.cell_C8w usegs m _ 0 Q48)|].
    split; [exact (ICellB.cell_C8w usegs m _ 0 Q56)|].
    split; [exact (ICellB.cell_C4w usegs m _ 15 Q68)|].
    split; [exact (ICellB.cell_C4w usegs m _ 0 Q72a)|].
    split; [exact (ICellB.cell_bytes_eq usegs m _ _ _ 0 (ICellB.cell_C4w usegs m _ _ Q76) eq_refl)|].
    split; [exact (ICellB.cell_C4w usegs m _ 0 Q80)|].
    split; [exact (ICellB.cell_C8w usegs m _ 0 Q88)|].
    split; [exact (ICellB.cell_C8w usegs m _ 0 Q96)|].
    split; [exact (ICellB.cell_C4w usegs m _ 0 Q104)|].
    split; [exact (M4 _ v92 Q108)|]. split; [exact (M4 _ v96 Q112)|]. split; [exact (M4 _ v100 Q116)|].
    split; [exact (P8 _ Q120)|]. split; [exact (P8 _ Q128)|].
    split; [exact (M4 _ v120 Q136)|]. split; [exact (M4 _ v124 Q140)|]. split; [exact (M4 _ v128 Q144)|].
    split; [exact (M4 _ v132 Q148)|]. split; [exact (M4 _ v136 Q152)|]. split; [exact (M4 _ v140 Q156)|].
    split; [exact (P8 _ Q160)|].
    split; [exact (ICellB.cell_bytes_eq usegs m _ _ _ 1 (ICellB.cell_C4w usegs m _ _ QT)
                     (le4_eq_mod 18446744069414584321 1 eq_refl))|].
    split; [exact (ICellB.cell_bytes_eq usegs m _ _ _ (-1) (ICellB.cell_C4w usegs m _ _ GT4)
                     (le4_eq_mod (18446744069414584321 / 2^32) (-1) eq_refl))|].
    split; [exact (M4 _ vwas QW)|].
    (* 1.4: reqwrap and reqbits, the layout's constants *)
    split; [exact (ICellB.cell_C4w usegs m _ 6 Q20)|].
    split; [exact (ICellB.cell_C4w usegs m _ 15 Q64)| exact I]. }
  (* the arrays, from the block's middle bytes *)
  split; [pose proof (arrj_cells m (As + 168) jm 0 2 2%nat 320 GM ltac:(intros i Hi; lia)) as CL0;
          rewrite Z.add_0_r in CL0; exact CL0|].
  split; [replace (As + 808) with (As + 168 + 640) by lia;
          exact (arrj_cells m (As + 168) jm 640 2 2%nat 288 GM ltac:(intros i Hi; lia))|].
  split; [replace (As + 1384) with (As + 168 + 1216) by lia;
          exact (arrj_cells m (As + 168) jm 1216 4 4%nat 1444 GM ltac:(intros i Hi; lia))|].
  split; [intros NZ; exfalso; apply NZ; reflexivity|].
  (* ranges, writability, placement *)
  split.
  { assert (EW : is_wrap X = 6) by reflexivity. assert (EB : is_wbits X = 15) by reflexivity.
    apply rng_reset.
    - rewrite EW; lia.
    - rewrite EB; lia.
    - exact (bv_unsigned_in_range 64 v32).
    - exact (Z.mod_pos_bound (bv_unsigned v92) (2^32) eq_refl).
    - exact (Z.mod_pos_bound (bv_unsigned v96) (2^32) eq_refl).
    - exact (Z.mod_pos_bound (bv_unsigned v100) (2^32) eq_refl).
    - exact (Z.mod_pos_bound (bv_unsigned v120) (2^32) eq_refl).
    - exact (Z.mod_pos_bound (bv_unsigned v124) (2^32) eq_refl).
    - exact (Z.mod_pos_bound (bv_unsigned v128) (2^32) eq_refl).
    - exact (Z.mod_pos_bound (bv_unsigned v132) (2^32) eq_refl).
    - exact (Z.mod_pos_bound (bv_unsigned v136) (2^32) eq_refl).
    - exact (Z.mod_pos_bound (bv_unsigned v140) (2^32) eq_refl).
    - exact (Z.mod_pos_bound (bv_unsigned vwas) (2^32) eq_refl).
    - intros i Hi. exact (arrj_range jm 0 2 2%nat 320 i Hi).
    - intros i Hi. exact (arrj_range jm 640 2 2%nat 288 i Hi).
    - intros i Hi. exact (arrj_range jm 1216 4 4%nat 1444 i Hi).
    - intros i Hi. change (arr_len (is_window X)) with 0 in Hi. lia. }
  split.
  { split; [exact WS|]. split; [intros NZ; exfalso; apply NZ; reflexivity|].
    destruct ZQ as [_ ZW]. exact ZW. }
  split.
  { split; [change IS_SIZE_S with 7176; lia| intros NZ; exfalso; apply NZ; reflexivity]. }
  unfold isk_invS. change IS_SIZE_S with 7176.
  split; [exact A8|]. split; [exact APl|]. split; [exact AHi|]. split; [exact SPl|]. split; [exact S8|].
  split; [exact SHi|]. split; [split; intros _; reflexivity|].
  split; [intros NZ; exfalso; apply NZ; reflexivity|].
  split; [left; reflexivity|].
  split; intros H; exfalso; apply H; reflexivity.
Qed.

End InitRep.

(** ** The call contract (D2p): R0's [MgU.GzR.GzReadCallsG.iinit2_specS] at the instance (iinit2_spec plus [S mod 8 = 0],
                   18:57Z), under the heap's 2^47 top [MgU.GzR.GzReadCallsG.law_heap_top] (proved at genv / genvW in
    GzInst/GzLawsW: g_heap_top / gW_heap_top) *)
Section InitCall.
Context {St DS Cl ptr : Type}.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Variable gops : gz_ops (@M St) ptr DS (istate ptr).
Hypothesis GI_INIT2 : gi_init2 gops = gi_init2_of (gmalloc gops) (gfresh gops).
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable init2_stack : Z.
Hypothesis MALLOC : malloc_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis FRESH : gfresh_spec usegs gops addr.
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_push : law_push usegs addr env.
Hypothesis L_pop : law_pop usegs env.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_lo : law_lo_img env (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_sp : law_sp_bound env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
(* MU: UBSan's 1.4 inflateInit2_ has a 48-byte frame (MgU/GzI/GiInit2JMU) *)
Hypothesis STK_INIT : 128 <= init2_stack /\ 48 + cstack_of CMalloc <= init2_stack.
Hypothesis L_align : law_owned_align addr env.
Hypothesis L_top : MgU.GzR.GzReadCallsG.law_heap_top addr env.

Local Notation gi2_callJ := (GiInit2JMU.gi2_callJ gops cstack_of addr env frame init2_stack MALLOC L_mi L_stk L_sep L_perm
                               L_own L_push L_pop L_trans L_mono L_above L_heap L_img L_lo L_sp L_relro STK_INIT L_align).

Theorem iinit2_P : forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (p1 p2 : list byte)
    (jmsg jstate : word) (jrest : list byte) (Kx : list (Z * Z)),
  disj_all [(S, S + ZSTREAM_SIZE)] Kx -> owned_in addr O [(S, S + ZSTREAM_SIZE)] -> 0 < S -> S mod 8 = 0 ->
  call_contract usegs env frame GZC_INFLATEINIT2_ init2_stack O (gi_init2 gops) [] Kx
    (fun r => match r with inl i => O ++ iblocks i | inr _ => O end)
    (fun _ _ m sp a0 a1 a2 a3 _ _ _ _ =>
       rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2
                          ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest])
       /\ a0 = wz S /\ a1 = wz 31 /\ a2 = wz GZC_ZVERSION /\ a3 = wz ZSTREAM_SIZE /\ kx_off addr O sp Kx)
    (fun r _ m' a0' =>
       match r with
       | inl i =>
           a0' = gzw Z_OK /\ i_tin i = 0 /\ i_tout i = 0
           /\ (exists p1' p2', rw_cells usegs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
           /\ zriUI addr m' S i
           /\ ivs_disjoint (fp_of addr (iblocks i))
           /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (iblocks i))
           /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr O))
                     (fp_of addr (iblocks i))
       | inr rc =>
           a0' = gzw rc /\ rc = Z_MEM_ERROR
           /\ rw_cells usegs m' S (zs_head ni ai ti no ao to p1 p2)
           /\ (exists j, rw_cells usegs m' (S + ZSTREAM_PUB) [CB 64 j])
       end).
Proof.
  intros O S ni ai ti no ao to p1 p2 jmsg jstate jrest Kx DJ OWS S0 S8.
  pose proof (gi2_callJ O S ni ai ti no ao to p1 p2 jmsg jstate jrest Kx DJ OWS S0 S8) as HC. (* MU: S8 *)
  unfold call_contract in *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV PRE LOSP SP16 FRM.
  rewrite GI_INIT2. unfold gi_init2_of.
  eapply implM_bind; [exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                                t6 F fc m c s lo ENV PRE LOSP SP16 FRM)|].
  intros r s' ms' HP. unfold gz_post in HP.
  destruct HP as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & m' &
                  Ems & FC & ENV' & FR & KP & R).
  destruct r as [p|rc].
  - (* a block: the oracle from memory, then the model state *)
    cbv beta iota in ENV', R.
    destruct R as (E0 & ZH & ZL & (jm & GM) & P0 & P63 & DSJ).
    unfold IInstanceMU.zri, IInstanceMU.zriG, gi_repG, gi_stateG in ZL.
    destruct ZL as ((v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & GA & GT) &
                    (jdt & jrs & ZQ)).
    unfold IInstanceMU.GI_STATE_SIZE in *.
    assert (BLK : rw_cells usegs m' (addr p)
                    (ireset_post31 S (addr p) v32 v92 v96 v100 v120 v124 v128 v132 v136 v140
                     ++ [CB 6992 jm] ++ [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT])).
    { apply (proj2 (rwc_app usegs m' (addr p) _ _)). split; [exact GA|].
      replace (addr p + Z.of_nat (cells_size (ireset_post31 S (addr p) v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)))
        with (addr p + 168) by (cbn; lia).
      apply (proj2 (rwc_app usegs m' (addr p + 168) _ _)). split; [exact GM|].
      replace (addr p + 168 + Z.of_nat (cells_size [CB 6992 jm])) with (addr p + 7160) by (cbn; lia). exact GT. }
    pose proof BLK as ((BW & BB) & _).
    set (bs := map bv_unsigned (cells_bytes (ireset_post31 S (addr p) v32 v92 v96 v100 v120 v124 v128 v132 v136 v140
                                             ++ [CB 6992 jm] ++ [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT]))).
    eapply implM_bind.
    { apply (FRESH p SIZEOF_inflate_state s' (fun j s0' ms0 => j = bs /\ s0' = s' /\ ms0 = ms') ms' bs).
      - rewrite Ems. cbn [ms_mem]. unfold bs. rewrite GzCall.gz_bytes_unsigned. exact BB.
      - unfold bs, zlen. rewrite length_map, (cells_bytes_length _ BW). reflexivity.
      - apply GzCall.unsigned_bytes_range.
      - split; [reflexivity| split; reflexivity]. }
    intros j s'' ms'' (-> & -> & ->).
    (* the placement facts *)
    pose proof (L_align _ _ _ _ _ _ _ ENV') as AL. pose proof (L_img _ _ _ _ _ _ _ ENV') as IM'.
    pose proof (L_top _ _ _ _ _ _ _ ENV') as TP'.
    pose proof (L_img _ _ _ _ _ _ _ ENV) as IM. pose proof (L_top _ _ _ _ _ _ _ ENV) as TP.
    unfold fp_of in AL, IM', TP'. rewrite map_app in AL, IM', TP'. cbn [map fst snd] in AL, IM', TP'.
    apply Forall_app in AL as [_ AL]. apply Forall_app in IM' as [_ IM']. apply Forall_app in TP' as [_ TP'].
    apply Forall_cons_iff in AL as [ALp _]. apply Forall_cons_iff in IM' as [IMp _].
    apply Forall_cons_iff in TP' as [TPp _]. cbn [fst snd] in ALp, IMp, TPp.
    unfold owned_in, ZSTREAM_SIZE in OWS. apply Forall_cons_iff in OWS as [(lo' & hi' & Hin & L1 & H1) _].
    cbn [fst snd] in L1, H1.
    rewrite Forall_forall in IM, TP, DSJ. pose proof (IM _ Hin) as IMs. pose proof (TP _ Hin) as TPs.
    pose proof (DSJ _ Hin) as DSs. cbn [fst snd] in IMs, TPs, DSs.
    assert (ZS : zriSU m' S (snd (init31 bs)) (fst (init31 bs)) (addr p) 0).
    { apply (init_srep m' S (addr p) bs v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas padT jm jdt jrs GA GM GT ZQ).
      - apply Z.mod_divide; [lia|]. apply Z.mod_divide in ALp; [|lia].
        destruct ALp as [k Hk]. exists (2 * k). lia.
      - unfold placedU, IMG_LO_U, IMG_HI_U. split; [lia| exact IMp].
      - exact TPp.
      - unfold placedU, IMG_LO_U, IMG_HI_U. split; [lia| lia].
      - exact S8.
      - lia.
      - lia. }
    assert (ZT : snd (init31 bs) = zrk (init31_pre bs) iz0) by (rewrite init31_eq; reflexivity).
    (* 1.4: zriUI's wbits clause *)
    assert (WBi : is_wbits (fst (init31 bs)) = 15) by (rewrite init31_eq; reflexivity).
    destruct (init31 bs) as [st0 zt0] eqn:EI. try rewrite EI in WBi. cbn [fst snd] in ZS, ZT, WBi. cbv beta iota.
    apply implM_ret. apply evt_done.
    unfold gz_post. exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, m'.
    split; [exact Ems|]. split; [exact FC|]. split; [exact ENV'|]. split; [exact FR|]. split; [exact KP|].
    cbv beta iota.
    split; [exact E0|].
    split; [unfold i_tin; cbn [ii_z]; rewrite ZT; unfold zrk; destruct (negb (is_wrap (init31_pre bs) =? 0)); reflexivity|].
    split; [unfold i_tout; cbn [ii_z]; rewrite ZT; unfold zrk; destruct (negb (is_wrap (init31_pre bs) =? 0)); reflexivity|].
    split; [exact ZH|].
    split; [split; [exact ZS| split; [intros w Hw; discriminate Hw| exact WBi]]|].
    split; [cbn; split; [constructor| exact I]|].
    split; [cbn [iblocks fp_of map fst snd ii_s ii_w]; constructor; [cbn [fst snd]; unfold SIZEOF_inflate_state; lia| constructor]|].
    cbn [iblocks fp_of map fst snd ii_s ii_w]. constructor; [| constructor].
    cbn [fst snd]. unfold SIZEOF_inflate_state. rewrite Forall_forall. exact DSJ.
  - (* NULL: the light post as it is *)
    cbv beta iota in ENV', R. cbv beta iota.
    apply implM_ret. apply evt_done.
    unfold gz_post. exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, m'.
    split; [exact Ems|]. split; [exact FC|]. split; [exact ENV'|]. split; [exact FR|]. split; [exact KP|].
    cbv beta iota. exact R.
Qed.

(** D2p as R0's form *)
Theorem iinit2_specS_P :
  MgU.GzR.GzReadCallsG.iinit2_specS usegs gops init2_stack addr (zriUI addr) i_tin i_tout iblocks env frame.
Proof. exact iinit2_P. Qed.

End InitCall.
