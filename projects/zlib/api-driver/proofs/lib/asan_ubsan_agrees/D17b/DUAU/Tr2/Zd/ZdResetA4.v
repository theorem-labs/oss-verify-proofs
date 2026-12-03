(*                      (                  helper line;                          ): D17b/DUAU/Tr2/Zd/ZdResetA4.v, the AU port by the 11-15 Both route: the Both text D17b/Both/DUA/Zd/ZdResetA4.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: none. Speed edits (proof only): its two do 60 as do 5 sentences; each marked inline by a `               ` comment. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                3 border Require(s) re-pointed at the twin's D17b/ texts, 14 line(s) changed; nothing else differs *)
(*              (ASan deflate, deflateResetKeep's whole call, part 4): the kit of the walk. The state's facts across the
   reset's five stores (status, pending_out, pending, wrap, last_flush: U's SCY in ZdResetU), moved to the model's
   rk_mid; the tree arrays, the pending buffer and tree_lens moved to rk_mid by computation on a destructed state (never
   by conversion against an opaque one); total_out / msg read back from __asan_memset's 16 zero bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdResetRawU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdUpdU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SL := AddrAU.d_static_l_desc.
#[local] Abbreviation SD := AddrAU.d_static_d_desc.
#[local] Abbreviation SB := AddrAU.d_static_bl_desc.

(** ** what rk_mid keeps, by computation on a destructed state *)

Lemma rk_mid_gz : forall X z gh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid (set_gzhead X gh) z = set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid X z) gh.
Proof. intros X z gh. destruct X. reflexivity. Qed.

Lemma arrays_rkA : forall (mm : mem) S X z gh, DS6a.ds6a_arrays mm S X ->
  DS6a.ds6a_arrays mm S (set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid X z) gh).
Proof. intros mm S X z gh H. destruct X. exact H. Qed.

Lemma tree_lens_rkA : forall X z gh, tree_lens X -> tree_lens (set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid X z) gh).
Proof. intros X z gh H. destruct X. exact H. Qed.

Lemma pendA_rkA : forall (mm : mem) p X z gh, DS6a.ds6a_pendA mm p X ->
  DS6a.ds6a_pendA mm p (set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid X z) gh).
Proof. intros mm p X z gh H. destruct X. exact H. Qed.

Lemma pblen_rkA : forall X z gh,
  arr_len (ds_pending_buf (set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid X z) gh)) = arr_len (ds_pending_buf X).
Proof. intros X z gh. destruct X. reflexivity. Qed.

(** ** 16 zero bytes as two 8-byte zero cells *)

Lemma fs_repeat_nA : forall (b : byte) n j N, (j + n <= N)%nat -> firstn n (skipn j (repeat b N)) = repeat b n.
Proof.
  intros b n j. revert n. induction j as [|j IH]; intros n N H.
  - simpl. revert N H. induction n as [|n IHn]; intros N H; [reflexivity|].
    destruct N as [|N]; [lia|]. simpl. f_equal. apply IHn. lia.
  - destruct N as [|N]; [lia|]. simpl. apply IH. lia.
Qed.

Lemma cb_zero_cell8A : forall (m : mem) a k, (k + 8 <= 16)%nat ->
  rw_cells psegs m a [CB 16 (repeat (Z_to_bv 8 0) 16)] -> MemRel.cell Segs6a.s6a_segs m (a + Z.of_nat k) 8 0.
Proof.
  intros m a k K ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  unfold MemRel.cell.
  pose proof (bytes_at_rdn psegs m a _ k 8 B ltac:(rewrite repeat_length; lia)) as R.
  rewrite fs_repeat_nA in R by lia.
  replace (repeat (Z_to_bv 8 0) 8) with (Z_to_le_bytes 8 0) in R
    by (cbn; repeat first [reflexivity | (apply bv_eq; reflexivity) | f_equal]).
  exact R.
Qed.

(** ** the scalars across the reset's six stores (U's SCY). zlib 1.4 (                 ): the 1.4 code also clears
    gzhead (S + 56) before _tr_init, so the state at _tr_init's entry is set_gzhead (rk_mid Y z) 0; the struct is 5968
    bytes (1.3.1: five stores, 5952 bytes, the lemma dsl_rkA) *)

Lemma rk_mid_gz0 : forall X z gh,
  set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid (set_gzhead X gh) z) 0 = set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid X z) 0.
Proof. intros X z gh. destruct X. reflexivity. Qed.

Lemma dsl_rk14A : forall (m m' : mem) S p Y z W,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p Y -> munch W m m' ->
  disjoint_from W S 8 -> disjoint_from W (S + 12) 20 -> disjoint_from W (S + 64) 12 ->
  disjoint_from W (S + 80) 5888 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 8) 4 (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetRawU.rk_wrap (ds_wrap Y) =? 2 then 57 else 42) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 32) 8 (p_pending_buf p) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 40) 8 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 48) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetRawU.rk_wrap (ds_wrap Y)) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 56) 8 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 76) 4 (-2) ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid Y z) 0).
Proof.
  intros m m' S p Y z W H MU D1 D2 D3 D4 S0 SH C8 C32 C40 C48 C56 C76.
  eapply ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  (*                (proof only): the 11-15 `do 60` as 12 sentences of 5 *)
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C8 | exact C32 | exact C40 | exact C48 | exact C56 | exact C76
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C8); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C32); rewrite ?Z.add_0_r; reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C40); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C48); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C56); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C76); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 8 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 12) 20 _ _ D2); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 64) 12 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D4); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** ** zlib 1.4: the scalars across the six stores after _tr_init (matches, block_start, match_length,
    match_available, lookahead, prev_length): the state becomes U's ZdResetU.rk_post (U's SCZ in ZdResetU) *)

Lemma dsl_postA : forall (m m' : mem) S p D2 W mt ss,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p D2 -> munch W m m' -> ds_strstart D2 = ss ->
  disjoint_from W S 152 -> disjoint_from W (S + 164) 4 -> disjoint_from W (S + 172) 8 ->
  disjoint_from W (S + 188) 5740 -> disjoint_from W (S + 5932) 36 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 5928) 4 mt ->
  MemRel.cell Segs6a.s6a_segs m' (S + 152) 8 (ss mod 2 ^ 32) ->
  MemRel.cell Segs6a.s6a_segs m' (S + 160) 4 2 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 168) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 180) 4 0 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 184) 4 2 ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_post D2 mt).
Proof.
  intros m m' S p D2 W mt ss H MU ES D1 D2' D3 D4 D5 S0 SH CM CB C160 C168 C180 C184.
  rewrite <- ES in CB.
  eapply ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  (*                (proof only): the 11-15 `do 60` as 12 sentences of 5 *)
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 5 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CM | exact CB | exact C160 | exact C168 | exact C180 | exact C184
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CM); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ CB); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C160); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C168); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C180); reflexivity)
                 | (apply (ZdLiftKitA.cell_eqmodA _ _ _ _ _ C184); reflexivity)
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 152 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 164) 4 _ _ D2'); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 172) 8 _ _ D3); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 188) 5740 _ _ D4); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 5932) 36 _ _ D5); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** rk_post keeps what the DS6a array facts and tree_lens read (U's arrays_post / pendA_post / tree_lens_post) *)
Lemma arrays_postA : forall (mm : mem) S X mt, DS6a.ds6a_arrays mm S X -> DS6a.ds6a_arrays mm S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_post X mt).
Proof. intros mm S X mt H. exact H. Qed.
Lemma pendA_postA : forall (mm : mem) p X mt, DS6a.ds6a_pendA mm p X -> DS6a.ds6a_pendA mm p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_post X mt).
Proof. intros mm p X mt H. exact H. Qed.
Lemma tree_lens_postA : forall X mt, tree_lens X -> tree_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_post X mt).
Proof. intros X mt H. exact H. Qed.
