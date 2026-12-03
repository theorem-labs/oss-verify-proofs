(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdParamsKitA.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdParamsKitA.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   deflateParams, deflate and slide_hash are EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build.
   port_r4: no WARN / NAME / GONE line. retarget_r5: no image literal (output = port). Hand edits after the port: none. Symbol
   plus offset only.
              LOCAL RESTATES (                     , option A): [kitp_cell_eqmodA] =             's AU
   D17b/DUAU/Tr2/Zd/ZdSetDictA1.v cell_eqmodA, and [kitp_srep_twin16A] = its AU D17b/DUAU/Tr2/Zd/ZdSetDictA10.v
   srep_twin16A: statements word for word, distinct names (a later text may load both homes), proofs the source's (one
   cited name re-pointed: ZdSetDictA1.cell_eqmodA -> kitp_cell_eqmodA). So ZdParamsA14 no longer waits on the
   ZdSetDictA* chain. New Requires (qualified, all placed in      ): BvBase, E1 MemRel / FillWinMem, D6A Segs6a / DS6a,
   Zd ZdRepA,       ZdParamsModelU. A later edition may re-point to one home once ZdSetDictA10 is placed.
              LOCAL RESTATE (                   (a)): [kitp_bsroomA] = the ASan D17b/DUA/Tr2/Zd/ZdSetDictA15.v bsroom_sdA
   (the AU ZdSetDictA15 row is             's): statement word for word, distinct name, the proof over the placed
   D17b/DU/Zd/ZdRdiBsU.bsroom_rdi and ZdRepA.srep_defA; no Require of any ZdSetDict* text. It closes ZdParamsA14's BS_ROOM_PA. *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (zlib 1.4 port,           ): the two model-level items of U's DU/Zd/ZdParamsU that the ASan deflateParams
   lift's representation steps (ZdParamsA8, A10, A11, A12) read, in a text without walk or image, so those steps do not
   wait for U's own deflateParams walk (DU/Zd/ZdParamsRawU / ZdReset2U, red at 1.4):
   - [dp_rowA]: ZdParamsU.dp_row word for word, over DUA/Zd/A_drStmt's cfgA_good / lazy / nice / chain (the bodies of
     ZdReset2RawU's cfg_good / lazy / nice / chain), so `ZdParamsU.dp_row X nl` and `dp_rowA X nl` are convertible;
   - [slide_loop_getA]: ZdParamsU.slide_loop_get, with ZdParamsRawU.slid's body written out.
   NEW. No statement of another text changes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.   (*     restates: word / byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInvHash.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_drStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdEnvA.   (* the lift cone's load-time Ltac environment *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel FillWinMem.   (*     restates *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsModelU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiBsU.   (*     restate kitp_bsroomA *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the level's configuration_table row in the state (deflateParams' `s->level = level` and the four table fields) *)
Definition dp_rowA (X : deflate_state) (nl : Z) : deflate_state :=
  set_max_chain_length
    (set_nice_match (set_good_match (set_max_lazy_match (set_level X nl) (A_drStmt.cfgA_lazy nl)) (A_drStmt.cfgA_good nl))
                    (A_drStmt.cfgA_nice nl)) (A_drStmt.cfgA_chain nl).

(** an entry of slide_hash's loop over an array of u16 values *)
Lemma slide_loop_getA : forall a n ws i, n = arr_len a -> 0 <= ws ->
  (forall j, 0 <= j < arr_len a -> 0 <= arr_get a j < 65536) -> 0 <= i < n ->
  arr_get (slide_hash_loop (Z.to_nat n) a n ws) i = (if ws <=? arr_get a i then arr_get a i - ws else 0).
Proof.
  intros a n ws i En Hws R Hi. rewrite (DeflateInvHash.slide_hash_loop_get (Z.to_nat n) a n ws i) by first [lia | exact R].
  replace ((0 <=? i) && (i <? n)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.

#[local] Abbreviation mem := (word -> option byte).

(**     restate of             's ZdSetDictA1.cell_eqmodA (statement word for word): a cell holds any value equal to its
    own modulo the cell's width *)
Lemma kitp_cell_eqmodA : forall (m : mem) a (w : nat) v v',
  MemRel.cell Segs6a.s6a_segs m a w v -> v mod 2 ^ (8 * Z.of_nat w) = v' mod 2 ^ (8 * Z.of_nat w) ->
  MemRel.cell Segs6a.s6a_segs m a w v'.
Proof.
  intros m a w v v' C E. unfold MemRel.cell in *. rewrite (FillWinMem.Z_to_le_bytes_eqm w v' v) by (symmetry; exact E). exact C.
Qed.

(**     restate of             's ZdSetDictA10.srep_twin16A (statement word for word): the same memory represents the
    twin with prev[] mod 2^16 (its cells are 2 bytes wide) *)
Lemma kitp_srep_twin16A : forall za zf hdr (m : mem) L HA pv z X S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16 X) S p gh.
Proof.
  intros za zf hdr m L HA pv z X S p gh SA.
  destruct SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  refine (conj ZS (conj PS (conj S0 (conj S8 (conj S13 (conj GZ (conj SC (conj AR (conj TL (conj RG (conj DZ
           (conj BY (conj WA (conj _ (conj HD (conj PB (conj BL (conj WR (conj AP (conj DI SH)))))))))))))))))))).
  unfold DS6a.ds6a_prevA, MemRel.cells in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.twin16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.norm16. cbn [ds_prev set_prev].
  rewrite arr_len_init. intros i Hi. rewrite arr_get_init.
  apply (kitp_cell_eqmodA m _ 2 (arr_get (ds_prev X) i)); [exact (PA i Hi)|].
  change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite Z.mod_mod by lia. reflexivity.
Qed.

(**     restate of the ASan ZdSetDictA15.bsroom_sdA (statement word for word): a represented state's strstart -
    block_start fits (DI's coverage, or DIG's normalized twin) *)
Lemma kitp_bsroomA : forall (m : word -> option byte) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Proof.
  intros m L HA pv z ds (ds2 & _ & _ & _ & _ & _ & RD).
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiBsU.bsroom_rdi ds z RD).
Qed.
