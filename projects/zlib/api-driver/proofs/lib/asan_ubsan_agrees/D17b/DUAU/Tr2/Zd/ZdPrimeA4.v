(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdPrimeA4.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DUA/Zd/ZdPrimeA4.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   every function this text walks is EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build (same size
   and instruction count; the differing instructions are PC-relative pairs forming the same objects). port_r4: no WARN / NAME /
   GONE line; retarget_r5: no image literal (output = port). Hand edits after the port: none. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zd/ZdPrimeA4.v (b5 (                ), seat of             ,           ), handed in in
                            NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value by the converter: deflatePrime+0x1f8, deflatePrime+0x258, deflatePrime+0x2b4: SET BY
   HAND, each read on the both listing: the room check + 0x22c (l.98942 `9690c: lui a2,0x1`), the epilogue + 0x294
   (l.98968 `     : ld ra,120(sp)`), the bit loop's head + 0x300 (l.98995 `969e0: lb a0,0(s5)`): the pcs of
   Both/DUA/Zd/ZdPrimeA1W's apr_roomA, apr_epiA, apr_iterA.
   BOTH image (b5,           ): NO STATEMENT of this text differs from the template's. The PROOF of apr_twinA
   differs: the frame is 128 (ASan 112; PRIME_STACK_A = 128 + 16); bits is in s11 and s1 is the caller's until the
   loop; the room check's set-up stores two constants into the frame's spare slots, so the bit loop starts at a new
   memory with new spare bytes: the inner facts FINK and LOOPK take the spare bytes as a variable, and the sets
   between the head and the epilogue hold the whole frame (spz - 128 - 16 .. spz). The walk lemmas are cited in the
   W text (the split by name). The comments below are the ASan template's. *)
(*              (ASan deflate, deflatePrime's whole call, part 4,           ): PRIME, ZdStmt2A.deflatePrime_stmtA for
   srep_defA from the _tr_flush_bits contract. apr_twinA: the call on the twin at its witnesses; the lift over the
   DEQ / RS / RDI rows.
                    , REWRITTEN for zlib 1.4 (the row Api14.deflatePrime14_m; the walk pieces of ZdPrimeA1 read from
   the 1.4 image, deflatePrime at        ):
   - a rejected bits is Z_BUF_ERROR with only the frame written (ZdPrimeA1W.apr_headA);
   - 1.4 then moves the pending bytes to the buffer's start (Api14.pend_to_start). The statement's guard gives
     pending = 0, so the move loop does not run (ZdPrimeA1W.apr_ptrsA: pending_out = pending_buf already, or
     pending = 0 and ZdPrimeA1W.apr_poA stores pending_out := pending_buf); the model state is then [pts0 X]
     (pending_out := 0, the buffer rewritten by itself: arr_upd with the empty slice), carried by srep_poA;
   - 1.4's room check pending_buf_size - pending < (bi_valid + bits) >> 3 (ZdPrimeA1W.apr_roomA): Z_BUF_ERROR with the
     state after the move, or the bit loop: at most two trips (ZdPrimeA3.apr_tripA) since bits <= 16 and a first
     trip that leaves bits filled bi_buf, which _tr_flush_bits emptied; then the epilogue (ZdPrimeA1W.apr_epiA).
   The model-level items are DUA/Zd/ZdPrimeKit2A's (no U walk text is imported). The three rows of the 1.4 model the
   last step needs are Section hypotheses in the forms of s2's walk-free DU/Zd/ZdRows14U (board       ):
   DEQ_P14 (deq_prime14_core), RS_P14 (RS_prime14, over ZdRepA's ranges4 / legal / sym, U's word for word) and
   RDI_P14 (the RDI row of the 1.4 prime). The contract TrSmallApiF6a.tr_flush_bits_run6aF is a premise here
   (ZdPrimeA5 closes it with TrSmallF6a). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrSmallApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmt2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPrimeA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPrimeA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPrimeA1W.   (* b5: the walk lemmas are in the W text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit3A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdPrimeKit2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdModelU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.   (* W4c: dsk_rdi (definition only) *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation SL := AddrAU.d_static_l_desc.
#[local] Abbreviation SD := AddrAU.d_static_d_desc.
#[local] Abbreviation SB := AddrAU.d_static_bl_desc.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** ** zlib 1.4: the pending move on an empty pending run *)

(** pending_out := 0 and the buffer rewritten by itself (arr_upd with the empty slice) *)
Definition pts0 (X : deflate_state) : deflate_state := set_pending_out (set_pending_buf X (ds_pending_buf X)) 0.

Lemma pts_p0 : forall X, ds_pending X = 0 ->
  Api14.pend_to_start X = (if negb (ds_pending_out X =? 0) then pts0 X else X).
Proof. intros X H. unfold Api14.pend_to_start, pts0. rewrite H. reflexivity. Qed.

(** one trip adds at most the two bytes of a full bit buffer to the pending run *)
Lemma dp_step_pendA : forall Y bits value, 0 <= ds_bi_valid Y <= 16 -> 0 <= ds_bi_buf Y < 2 ^ 16 -> 0 <= bits ->
  ds_pending (ZdPrimeKit2A.dp_step Y bits value) <= ds_pending Y + 2.
Proof.
  intros Y bits value BV BBf BR.
  destruct (ZdPrimeKit2A.dp_put_range Y bits BV BR) as (PR1 & PR2). unfold Buf_size in PR1.
  assert (BVM : 0 <= ds_bi_valid (ZdPrimeKit2A.dp_mid Y bits value) <= 16)
    by (cbn [ds_bi_valid ZdPrimeKit2A.dp_mid set_bi_valid]; lia).
  assert (BBM : 0 <= ds_bi_buf (ZdPrimeKit2A.dp_mid Y bits value) < 2^16).
  { cbn [ds_bi_buf ZdPrimeKit2A.dp_mid set_bi_valid set_bi_buf]. apply ZdPrimeKit2A.lor16; [lia|].
    unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  pose proof (ZdPrimeKit2A.flush_inv (ZdPrimeKit2A.dp_mid Y bits value) BVM BBM) as FI. cbv zeta in FI.
  destruct FI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & FPN & _).
  cbn [ds_pending ZdPrimeKit2A.dp_mid set_bi_valid set_bi_buf] in FPN.
  unfold ZdPrimeKit2A.dp_step. lia.
Qed.

(** the E1 scalars after `s->pending_out = s->pending_buf` (the cell S + 32) *)
Lemma dsl_poA : forall (m m' : mem) S p X gh W,
  dsl_scalars Segs6a.s6a_segs SL SD SB m S p (set_gzhead X gh) -> munch W m m' ->
  disjoint_from W S 32 -> disjoint_from W (S + 40) 5928 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  MemRel.cell Segs6a.s6a_segs m' (S + 32) 8 (p_pending_buf p + 0) ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m' S p (set_gzhead (pts0 X) gh).
Proof.
  intros m m' S p X gh W H MU D1 D2 S0 SH C32.
  unfold dsl_scalars, pts0 in *.
  eapply ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  (*                   (proof only): the 60 field cases as three sentences of 20 (3.1 s u as one) *)
  do 20 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C32
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 32 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 40) 5928 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 20 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C32
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 32 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 40) 5928 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 20 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C32
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 32 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 40) 5928 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** srep_defA_at across that store (ZdParamsA8.srep_m0A's shape) *)
Lemma srep_poA : forall za zf hdr (m m' : mem) L HA pv z X S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> munch [(S + 32, S + 40)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + 32) [C8 (wz (p_pending_buf p))] ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (pts0 X) S p gh.
Proof.
  intros za zf hdr m m' L HA pv z X S p gh SA MU WM CPO.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0. change ZdRepA.DS_SIZE_A with 5968 in AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & _).
  apply Forall_cons_iff in AV as [AVS _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  cbn [fst snd] in AVS, ASW, ASP, ASH, ASB.
  apply ZdDeflRepA.rw8_cellA in CPO.
  assert (CPO' : MemRel.cell Segs6a.s6a_segs m' (S + 32) 8 (p_pending_buf p + 0))
    by (rewrite Z.add_0_r; exact CPO).
  assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S + 32, S + 40)] x).
  { intros x Hx. cbn [outside]. clear - Hx SAM. unfold amem_rng, SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
  apply (ZdLiftKitA.srep_updA za zf hdr m m' L HA pv z z X (pts0 X) S p gh _ SA MU WM
           ltac:(cbn [disjoint_from]; split; [clear - ASW; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear - ASP; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear - ASB; lia | exact I])
           ltac:(cbn [disjoint_from]; split; [clear; lia | exact I])
           (ZdLiftKitA.dsk_shA_munchA m m' _ X _ S p SH MU BAND DI DZ eq_refl eq_refl eq_refl eq_refl)
           (ZdLiftKitA.zsrep_munchA _ za zf _ m m' pv S z ZS MU WM
              ltac:(cbn [disjoint_from]; split; [clear - AVS; lia | exact I]))).
  - exact (dsl_poA m m' S p X gh _ SC MU ltac:(cbn [disjoint_from]; split; [clear; lia | exact I])
             ltac:(cbn [disjoint_from]; split; [clear; lia | exact I]) ltac:(clear - S0; lia) ltac:(clear - S47; lia)
             CPO').
  - change (DS6a.ds6a_headA m' p X). unfold DS6a.ds6a_headA in *.
    eapply ZdLiftKitA.cells_munchA; [exact HD | exact MU | cbn [disjoint_from]; split; [clear - ASH; lia | exact I]
                                     | clear; lia | clear - HIH; lia | clear - H47; lia].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros mm H. exact H.
  - exact TL.
  - exact RG.
  - exact DZ.
  - exact BY.
  - (* dsk_invA: pending_out is 0 now *)
    unfold ZdRepA.dsk_invA in *. unfold pts0.
    destruct DI as (D1 & D2 & D3 & D4 & D5 & D6 & D7).
    refine (conj D1 (conj D2 (conj D3 (conj D4 (conj _ (conj _ D7)))))).
    + cbn [ds_pending_out set_pending_out]. clear; lia.
    + cbn [ds_pending_out ds_pending ds_pending_buf_size set_pending_out set_pending_buf]. clear - D5 D6. lia.
Qed.

(** the cells deflatePrime's 1.4 walk reads between the head and the bit loop, from the representation *)
Lemma prime_cellsA : forall za zf hdr (m : mem) L HA pv z X S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh ->
  rw_cells psegs m (pv + 56) [C8 (wz S)]
  /\ rw_cells psegs m (S + 16) [C8 (wz (p_pending_buf p))]
  /\ rw_cells psegs m (S + 24) [C8 (wz (ds_pending_buf_size X))]
  /\ rw_cells psegs m (S + 32) [C8 (wz (p_pending_buf p + ds_pending_out X))]
  /\ rw_cells psegs m (S + 40) [C8 (wz (ds_pending X))]
  /\ rw_cells psegs m (S + 5940) [C4 (wz (ds_bi_valid X))]
  /\ shz0 psegs m S 5968.
Proof.
  intros za zf hdr m L HA pv z X S p gh SA.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof ZS as (CST & _).
  pose proof WR as (WRS & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
  pose proof SH as (_ & SHS & _). change ZdRepA.DS_SIZE_A with 5968 in SHS.
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  assert (MSm : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  pose proof (DS6a.ds6a_pending_buf _ _ _ _ SC) as C16.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 3 24 8%nat _ SC eq_refl eq_refl) as C24.
  pose proof (DS6a.ds6a_pending_out _ _ _ _ SC) as C32. pose proof (DS6a.ds6a_pending _ _ _ _ SC) as C40.
  pose proof (DSLayout.dsl_bi_valid Segs6a.s6a_segs SL SD SB _ _ _ _ SC) as C5940.
  cbn [ds_pending_buf_size ds_pending_out ds_pending ds_bi_valid set_gzhead] in C24, C32, C40, C5940.
  split; [exact CST|].
  split; [apply A_ckitF.rw_of_cell8; [exact C16 | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
  split; [apply A_ckitF.rw_of_cell8; [exact C24 | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
  split; [apply A_ckitF.rw_of_cell8; [exact C32 | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
  split; [apply A_ckitF.rw_of_cell8; [exact C40 | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
  split; [apply A_ckitF.rw_of_cell4; [exact C5940 | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                                     | clear - S0; lia | clear - SB0; lia]|].
  exact SHS.
Qed.

(** ** the three rows of the 1.4 model the lift's last step reads (statements only; s2's walk-free
    DU/Zd/ZdRows14U proves the first two as deq_prime14_core / RS_prime14) *)
Definition prime_deq14 : Prop :=
  forall ds1 ds2 bits value, (deflateStateCheck ds1 = false -> ds_pending ds1 = 0) -> DEQs ds1 ds2 ->
    40 <= arr_len (ds_pending_buf ds1) ->
    snd (Api14.deflatePrime14_m ds1 bits value) = snd (Api14.deflatePrime14_m ds2 bits value)
    /\ DEQs (fst (Api14.deflatePrime14_m ds1 bits value)) (fst (Api14.deflatePrime14_m ds2 bits value)).

Definition prime_rs14 : Prop :=
  forall ds bits value,
    ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds ->
    ZdRepA.dsk_ranges4A (fst (Api14.deflatePrime14_m ds bits value))
    /\ ZdRepA.dsk_legalA (fst (Api14.deflatePrime14_m ds bits value))
    /\ ZdRepA.dsk_symA (fst (Api14.deflatePrime14_m ds bits value)).

Definition prime_rdi14 : Prop :=
  forall (ds : deflate_state) (z : zstrm) (bits value : Z),
    ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds -> ZdRdiDefU.dsk_rdi ds z ->
    -2 ^ 31 <= bits < 2 ^ 31 -> -2 ^ 31 <= value < 2 ^ 31 -> (deflateStateCheck ds = false -> ds_pending ds = 0) ->
    (deflateStateCheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
    ZdRdiDefU.dsk_rdi (fst (Api14.deflatePrime14_m ds bits value)) z.

Section PR.
Context {rc : runConstT}.

(** deflatePrime on the twin [X] at its witnesses *)
Theorem apr_twinA : forall (TFB : forall fx, @TrSmallApiF6a.tr_flush_bits_run6aF fx)
    (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv bits value : Z) (z : zstrm) (X : deflate_state) za zf hdr S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  ZdStmtA.zd_preA m lo sp ra fc ZdStmt2A.PRIME_STACK_A -> ZdStmtA.stk_apartA L pv X lo sp ->
  ZdStmtA.zd_fpA RNG m L pv X sp ZdStmt2A.PRIME_STACK_A ->
  -2 ^ 31 <= bits < 2 ^ 31 -> -2 ^ 31 <= value < 2 ^ 31 -> deflateStateCheck X = false -> ds_pending X = 0 ->
  evtF psegs RNG
    (fun ms' => let '(ds', rcv) := Api14.deflatePrime14_m X bits value in
       ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
         (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA X)) ZdStmt2A.PRIME_STACK_A m rcv
         (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z ds' S p gh) ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmt2A.A_DEFLATEPRIME) fc None m (seg_rom psegs)).
Proof.
  intros TFB RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv bits value z X za zf hdr S p gh SA H0 ZA ZF (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM)
    SAP (RI & RIS & RF & RV & RBK) BR VR CHK PEN0.
  unfold ZdStmtA.stk_apartA in SAP.
  unfold ZdStmt2A.PRIME_STACK_A in SPL, SSH, RF. unfold stk_shz0 in SSH.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdModelU.deflateStateCheck_false X) CHK) as SOK.
  (* the representation's parts *)
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & S16 & SIH & S47 & SAM & W16 & WIH & W47 & WAM
                    & P16 & PIH & P47 & PAM & H16 & HIH & H47 & HAM & B16 & BIH & B47 & BAM & STI & STA & HWR & INS).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof ZS as ZS0.
  destruct ZS0 as (CST & CZA & CZF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  change ZdRepA.DS_SIZE_A with 5968 in GS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IS GS) as KS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IB GB) as KB.
  assert (KV : pv >= spz \/ pv + 112 <= lo).
  { unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ S 5968 H0 IS GS) as (lS & hS & IBS & LS1 & LS2 & _).
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ _ _ H0 IB GB) as (lB & hB & IBB & LB1 & LB2 & _).
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0. change ZdRepA.DS_SIZE_A with 5968 in AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & _).
  apply Forall_cons_iff in AV as [AVS AV]. apply Forall_cons_iff in AV as [AVW AV].
  apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
  apply Forall_cons_iff in AV as [AVB _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  cbn [fst snd] in AVS, AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB.
  pose proof SAM as SAMu. pose proof STA as STAu. pose proof BAM as BAMu.
  unfold amem_rng in SAMu, STAu, BAMu.
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAMu; unfold SHB, HIGHMEM_LO in SAMu; lia).
  assert (BB0 : 0 <= p_pending_buf p /\ p_pending_buf p + arr_len (ds_pending_buf X) <= 2 ^ 47)
    by (clear - BAMu; unfold SHB, HIGHMEM_LO in BAMu; lia).
  assert (PVB : 0 <= pv /\ pv + 112 <= 2 ^ 47) by (clear - STAu; unfold SHB, HIGHMEM_LO in STAu; lia).
  assert (LBp : 2 ^ 7 <= ds_lit_bufsize X) by (rewrite ELB; apply Z.pow_le_mono_r; clear - HBR; lia).
  assert (PBS9 : 512 <= ds_pending_buf_size X) by (clear - EPBS LBp; lia).
  (* the footprint's slices *)
  pose proof (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ S _ H0 GS IS RBK) as SLS.
  destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  pose proof (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ _ _ H0 GB IB RBK) as SLB.
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ SLB ltac:(rewrite EBL; clear - LBp; lia)) as (_ & _ & RgB & WsB).
  destruct (ZdLiftKit2A.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  assert (RSV : rng RNG (shadow_of pv) 14)
    by exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl).
  assert (RSS : rng RNG (shadow_of S) 746)
    by exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl).
  assert (B8 : p_pending_buf p mod 8 = 0) by (clear - B16; Z.div_mod_to_equations; lia).
  assert (L8 : arr_len (ds_pending_buf X) mod 8 = 0).
  { assert (E : 2 ^ (ds_hash_bits X - 1) = 2 ^ (ds_hash_bits X - 4) * 8).
    { change 8 with (2 ^ 3). rewrite <- Z.pow_add_r by (clear - HBR; lia). f_equal. clear - HBR; lia. }
    rewrite EBL, ELB, E, Z.mul_assoc. apply Z.mod_mul. clear; lia. }
  assert (RBS : rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) (arr_len (ds_pending_buf X))))).
  { rewrite (A_dkitF.nshz_al _ _ B8 ltac:(clear - BB0; lia) L8 ltac:(rewrite EBL; clear - LBp; lia)).
    rewrite Z2Nat.id by (apply Z.div_pos; [rewrite EBL; clear - LBp; lia | clear; lia]).
    exact (ZdLiftKitA.wsr_shadowA RNG _ _ WsB ltac:(clear - BB0; lia) B8 ltac:(rewrite EBL; clear - LBp; lia) L8). }
  (* the cells the head reads *)
  pose proof WR as (WRS & _ & _ & _ & _ & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
  assert (MSm : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (ZSc : rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
  { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
    apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
    eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
  cbn [ds_status set_gzhead] in C8s.
  rewrite PS in C0.
  assert (SCc : rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]).
  { apply A_ckitF.rw_cons.
    - rewrite <- (Z.add_0_r S) at 1.
      apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                                | clear - S0; lia | clear - SB0; lia].
    - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
        [exact C8s | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
        clear; lia. }
  pose proof SH as (SHV & SHS & _). rewrite PS in SHV. change ZdRepA.DS_SIZE_A with 5968 in SHS.
  assert (GEO : ZdPrimeA1.aprA_geo spz lo pv S).
  { unfold ZdPrimeA1.aprA_geo.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - SPL LHM; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STA|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [clear - KS; lia|].
    split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact STI | exact LIH]. }
  assert (FP : ZdPrimeA1.aprA_fp RNG spz pv S).
  { unfold ZdPrimeA1.aprA_fp.
    split; [exact RI|]. split; [eapply rng_sub; [exact RF | clear; lia | clear; lia]|].
    split; [exact RgV|]. split; [exact RSV|]. split; [exact RgS | exact RSS]. }
  (* the frame alone: the representation kept *)
  assert (BANDF : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 128, spz)] x).
  { intros x Hx. cbn [outside]. clear - Hx LHM SPL. repeat split; try exact I; lia. }
  assert (KEEPF : forall m' : mem, munch [(spz - 128, spz)] m m' -> wmono psegs m m' ->
            ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z X S p gh).
  { intros m' MU WM.
    apply (ZdLiftKitA.srep_keepA za zf hdr m m' L HA pv z X S p gh _ SA MU WM);
      [..| exact (ZdLiftKitA.dsk_shA_munchA m m' _ X X S p SH MU BANDF DI DZ eq_refl eq_refl eq_refl eq_refl)];
      cbn [disjoint_from];
      first [ (clear - KV SPL; repeat split; lia) | (clear - KS SPL; repeat split; lia)
            | (clear - KW SPL; repeat split; lia) | (clear - KP SPL; repeat split; lia)
            | (clear - KH SPL; repeat split; lia) | (clear - KB SPL; repeat split; lia) ]. }
  (* the walk *)
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
  apply (ZdPrimeA1W.apr_headA RNG F fc spz lo pv S QQ m za zf (ds_status X) bits value
           ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           GEO FP ST MI RTC ZSc SCc SHV SHS ZA ZF SOK BR VR).
  - (* a rejected bits: Z_BUF_ERROR, only the frame written *)
    intros m' y11 y12 y13 y14 y15 y16 MU WM MI' RT' ST' BAD.
    unfold QQ. rewrite <- ESP.
    rewrite (ZdPrimeKit2A.dpm14_bits X bits value CHK BAD). cbv beta iota.
    unfold ZdStmtA.zd_retA.
    exists t0, t1, t2, y11, y12, y13, y14, y15, y16, a7, t3, t4, t5, t6, fc, m'.
    change (bv_unsigned sp) with spz.
    split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_BUF_ERROR; clear; lia|].
    split.
    { eapply munch_weaken; [| exact MU]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [_ Hx2].
      cbn [outside] in Hx2 |- *. destruct Hx2 as (Hl & _). clear - Hl SPL. split; [lia | exact I]. }
    split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
    split.
    { unfold stk_shz0, ZdStmt2A.PRIME_STACK_A.
      exact (A_u32.shz0_munch psegs [(spz - 128, spz)] m m' (spz - (128 + 16)) (128 + 16)
               ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia)
               BANDF SSH MU). }
    exact (KEEPF m' MU WM).
  - (* 0 <= bits <= 16: the pending move, the room check, the loop *)
    intros m0 j a3' a4' a5' MU0 WM0 MI0 RT0 ST0 FR0 BB.
    pose proof (KEEPF m0 MU0 WM0) as SA1.
    destruct (prime_cellsA za zf hdr m0 L HA pv z X S p gh SA1) as (CST0 & CPB0 & CPS0 & CPO0 & CPN0 & CBV0 & SZS0).
    (* BOTH: a trip's write set (its 16-byte callee frame under the frame) inside the set that holds the whole frame *)
    assert (WIDE : forall ma mb : mem,
      munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X)); (spz - 128 - 16, spz - 128)] ma mb ->
      munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X)); (spz - 128 - 16, spz)] ma mb).
    { intros ma mb MUab. eapply munch_weaken; [| exact MUab]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx.
      destruct Hx as (H1 & H2 & H3 & _). repeat split; try exact I; lia. }
    (* the return: zd_retA at a final state Xf, from the memory mf before the epilogue *)
    assert (RETK : forall (mf m' : mem) (Xf : deflate_state) (rcv : Z)
                     (c5 c6 c7 c11 c12 c13 c14 c15 c16 c17 c28 c29 c30 c31 : word),
      munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X)); (spz - 128 - 16, spz)] m0 mf ->
      wmono psegs m0 mf -> rt_cellsA mf ->
      munch [(spz - 128, spz)] mf m' -> wmono psegs mf m' -> mem_inv psegs m' -> stk psegs m' lo spz ->
      ds_window Xf = ds_window X -> ds_prev Xf = ds_prev X -> ds_head Xf = ds_head X ->
      arr_len (ds_pending_buf Xf) = arr_len (ds_pending_buf X) ->
      ZdRepA.srep_defA_at_hz za zf hdr mf L HA pv z Xf S p gh -> -2 ^ 31 <= rcv < 2 ^ 31 ->
      ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
        (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA X)) ZdStmt2A.PRIME_STACK_A m rcv
        (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z Xf S p gh)
        (MS (mkR ra sp gp tp c5 c6 c7 s0 s1 (Z_to_bv 64 rcv) c11 c12 c13 c14 c15 c16 c17
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c28 c29 c30 c31) F (ret_pc ra) fc None m' (seg_rom psegs))).
    { intros mf m' Xf rcv c5 c6 c7 c11 c12 c13 c14 c15 c16 c17 c28 c29 c30 c31
        MUf WMf RTf MU' WM' MI' ST' EWf EPf EHf ELf SAf RCR.
      pose proof SAf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZf & _ & _ & _ & _ & _ & _ & _ & _ & DIf & SHf).
      assert (MALL : munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X));
                            (spz - 144, spz)] m m').
      { apply (munch_trans _ m mf m'); [apply (munch_trans _ m m0 mf)|].
        - eapply munch_weaken; [| exact MU0]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx.
          destruct Hx as (_ & _ & Hl & _). repeat split; try exact I; lia.
        - eapply munch_weaken; [| exact MUf]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx.
          destruct Hx as (Hs & Hb & Hl & _). repeat split; try exact I; lia.
        - eapply munch_weaken; [| exact MU']. intros x Hx. cbn [outside] in Hx |- *. clear - Hx.
          destruct Hx as (_ & _ & Hl & _). repeat split; try exact I; lia. }
      pose proof (wmono_trans psegs m mf m' (wmono_trans psegs m m0 mf WM0 WMf) WM') as WMA.
      unfold ZdStmtA.zd_retA.
      exists c5, c6, c7, c11, c12, c13, c14, c15, c16, c17, c28, c29, c30, c31, fc, m'.
      change (bv_unsigned sp) with spz.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact RCR|].
      split.
      { eapply munch_weaken; [| exact MALL]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [Hx1 Hx2].
        pose proof (ZdLiftKitA.outside_inA _ _ _ _ Hx1 IBS) as NS.
        pose proof (ZdLiftKitA.outside_inA _ _ _ _ Hx1 IBB) as NB.
        cbn [outside] in Hx2 |- *. destruct Hx2 as (Hl & _). clear - Hl NS NB LS1 LS2 LB1 LB2 SPL.
        repeat split; try exact I; lia. }
      split; [exact WMA|]. split; [exact MI'|].
      split; [eapply A_dkitF.rt_cellsA_hi; [exact RTf | exact MU' | exact WM' | clear - SPL LHM; unfold HIGHMEM_LO in LHM; lia]|].
      split; [exact ST'|].
      split.
      { unfold stk_shz0, ZdStmt2A.PRIME_STACK_A.
        assert (BALL : forall x, SHB <= x < HIGHMEM_LO ->
                  outside [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X));
                           (spz - 144, spz)] x).
        { intros x Hx. cbn [outside]. clear - Hx LHM SPL SAMu BAMu. unfold SHB, HIGHMEM_LO in *.
          repeat split; try exact I; lia. }
        exact (A_u32.shz0_munch psegs _ m m' (spz - (128 + 16)) (128 + 16)
                 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia)
                 BALL SSH MALL). }
      assert (BF' : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 128, spz)] x).
      { intros x Hx. cbn [outside]. clear - Hx LHM SPL. repeat split; try exact I; lia. }
      apply (ZdLiftKitA.srep_keepA za zf hdr mf m' L HA pv z Xf S p gh _ SAf MU' WM');
        [..| exact (ZdLiftKitA.dsk_shA_munchA mf m' _ Xf Xf S p SHf MU' BF' DIf DZf eq_refl eq_refl eq_refl eq_refl)];
        rewrite ?EWf, ?EPf, ?EHf, ?ELf; cbn [disjoint_from];
        first [ (clear - KV SPL; repeat split; lia) | (clear - KS SPL; repeat split; lia)
              | (clear - KW SPL; repeat split; lia) | (clear - KP SPL; repeat split; lia)
              | (clear - KH SPL; repeat split; lia) | (clear - KB SPL; repeat split; lia) ]. }
    (* BOTH: the end with Z_OK, from the epilogue + 0x294 at a final state Xf whose arrays have X's lengths; the
       frame's spare bytes jf are whatever the room check's set-up left *)
    assert (FINK : forall (mf : mem) (jf : list byte) (Xf : deflate_state)
                    (c1 c5 c6 c7 c8 c9 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30
                       c31 : word),
      mem_inv psegs mf -> rt_cellsA mf -> stk psegs mf lo (spz - 128) ->
      munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X)); (spz - 128 - 16, spz)] m0 mf ->
      wmono psegs m0 mf ->
      ZdPrimeA1.aprA_frame spz mf jf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
      ds_window Xf = ds_window X -> ds_prev Xf = ds_prev X -> ds_head Xf = ds_head X ->
      arr_len (ds_pending_buf Xf) = arr_len (ds_pending_buf X) ->
      ZdRepA.srep_defA_at_hz za zf hdr mf L HA pv z Xf S p gh ->
      evtF psegs RNG
        (fun ms' => ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
                      (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA X)) ZdStmt2A.PRIME_STACK_A m Z_OK
                      (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z Xf S p gh) ms')
        (MS (mkR c1 (Z_to_bv 64 (spz - 128)) gp tp c5 c6 c7 c8 c9 (Z_to_bv 64 0) c11 c12 c13 c14 c15 c16 c17
                 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31)
            F (Z_to_bv 64 (AddrAU.f_deflatePrime + 0x294)) fc None mf (seg_rom psegs))).
    { intros mf jf Xf c1 c5 c6 c7 c8 c9 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31
        MIf RTf STf MUf WMf FRf EWf EPf EHf ELf SAf.
      eapply (ZdPrimeA1W.apr_epiA RNG F fc spz lo _ mf jf ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                c1 gp tp c5 c6 c7 c8 c9 (Z_to_bv 64 0) c11 c12 c13 c14 c15 c16 c17
                c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31
                ltac:(clear - SPL; lia) SP16 SP47 ltac:(clear - SPL LHM; lia) RI
                ltac:(eapply rng_sub; [exact RF | clear; lia | clear; lia]) STf MIf FRf).
      intros m' MU' WM' MI' ST'. cbv beta. rewrite <- ESP.
      exact (RETK mf m' Xf Z_OK c5 c6 c7 c11 c12 c13 c14 c15 c16 c17 c28 c29 c30 c31
               MUf WMf RTf MU' WM' MI' ST' EWf EPf EHf ELf SAf ltac:(unfold Z_OK; clear; lia)). }
    (* BOTH: the bit loop from its head + 0x300, at a state Y with nothing pending and pending_out = 0, at a memory
       that differs from m0 in pending_out's cell and in the frame (the set-up's two slots), with spare bytes jm *)
    assert (LOOPK : forall (mm : mem) (jm : list byte) (Y : deflate_state)
                      (c1 c5 c6 c7 c9 c10 c11 c12 c13 c14 c15 c16 c17 c28 c29 c30 c31 : word),
      mem_inv psegs mm -> rt_cellsA mm -> stk psegs mm lo (spz - 128) ->
      ZdPrimeA1.aprA_frame spz mm jm ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
      munch [(S + 32, S + 40); (spz - 128, spz)] m0 mm -> wmono psegs m0 mm ->
      ZdRepA.srep_defA_at_hz za zf hdr mm L HA pv z Y S p gh ->
      ds_pending Y = 0 -> ds_pending_out Y = 0 ->
      ds_window Y = ds_window X -> ds_prev Y = ds_prev X -> ds_head Y = ds_head X ->
      ds_pending_buf Y = ds_pending_buf X ->
      evtF psegs RNG
        (fun ms' => ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
                      (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA X)) ZdStmt2A.PRIME_STACK_A m Z_OK
                      (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z (deflatePrime_loop 20 Y bits value) S p gh)
                      ms')
        (MS (mkR c1 (Z_to_bv 64 (spz - 128)) gp tp c5 c6 c7 (Z_to_bv 64 value) c9 c10 c11 c12 c13 c14 c15
                 c16 c17
                 (Z_to_bv 64 S) (Z_to_bv 64 (S + 5940)) (Z_to_bv 64 (S + 5936)) (Z_to_bv 64 (shadow_of (S + 5936)))
                 (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31) (Z_to_bv 64 (shadow_of (S + 5936)))
                 (Z_to_bv 64 bits) c28 c29 c30 c31)
            F (Z_to_bv 64 (AddrAU.f_deflatePrime + 0x300)) fc None mm (seg_rom psegs))).
    { intros mm jm Y c1 c5 c6 c7 c9 c10 c11 c12 c13 c14 c15 c16 c17 c28 c29 c30 c31
        MIm RTm STm FRm MUm WMm SAm PENY POY EWY EPY EHY EBY.
      pose proof SAm as (_ & _ & _ & _ & _ & _ & _ & _ & TLY & RGY & DZY & BYY & _ & _ & _ & _ & _ & _ & _ & DIY & SHY).
      pose proof DIY as (_ & _ & BVRY & BBRY & _).
      pose proof DZY as (_ & HBRY & _ & _ & _ & _ & _ & ELBY & _ & _ & _ & _ & EBLY & EPBSY).
      assert (LBpY : 2 ^ 7 <= ds_lit_bufsize Y) by (rewrite ELBY; apply Z.pow_le_mono_r; clear - HBRY; lia).
      assert (PBSY : 512 <= ds_pending_buf_size Y) by (clear - EPBSY LBpY; lia).
      assert (ELY : arr_len (ds_pending_buf Y) = arr_len (ds_pending_buf X)) by (rewrite EBY; reflexivity).
      destruct (ZdPrimeKit2A.dp_put_range Y bits ltac:(clear - BVRY; lia) ltac:(clear - BB; lia)) as (PR1 & PR2).
      unfold Buf_size in PR1.
      pose proof (dp_step_pendA Y bits value BVRY BBRY ltac:(clear - BB; lia)) as PN1.
      assert (ROOM1 : ds_pending_out Y + ds_pending (ZdPrimeKit2A.dp_step Y bits value) <= ds_pending_buf_size Y)
        by (clear - PN1 PENY POY PBSY; lia).
      (* the first trip *)
      eapply (ZdPrimeA3.apr_tripA TFB RNG _ za zf hdr mm L HA pv z Y S p gh F fc lo (spz - 128) bits value);
        [ exact SAm | exact MIm | exact RTm | exact BB | exact VR | exact ROOM1 | exact STm | exact LIH
        | clear - SPL; lia | clear - SPL LHM; lia | clear - SP47; lia
        | clear - KV SPL; lia | clear - KS SPL; lia | rewrite EWY; clear - KW SPL; lia | rewrite EPY; clear - KP SPL; lia
        | rewrite EHY; clear - KH SPL; lia | rewrite ELY; clear - KB SPL; lia | exact RI
        | eapply rng_sub; [exact RF | clear; lia | clear; lia] | exact RgS | exact RSS
        | rewrite ELY; exact RgB | rewrite ELY; exact RBS | ].
      intros m1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 MU1 WM1 MI1 RT1 ST1 SA2.
      rewrite ELY in MU1.
      assert (FR1 : ZdPrimeA1.aprA_frame spz m1 jm ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { unfold ZdPrimeA1.aprA_frame in FRm |- *. eapply rw_cells_transport; [exact FRm | exact MU1 | exact WM1 |].
        cbn [disjoint_from cells_size csize Nat.add]. clear - KS KB SPL. repeat split; try exact I; lia. }
      assert (MUc1 : munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X));
                            (spz - 128 - 16, spz)] m0 m1).
      { apply (munch_trans _ m0 mm m1); [| exact (WIDE mm m1 MU1)].
        eapply munch_weaken; [| exact MUm]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx.
        destruct Hx as (H1 & _ & H3 & _). repeat split; try exact I; lia. }
      pose proof (wmono_trans psegs m0 mm m1 WMm WM1) as WMc1.
      destruct (ZdPrimeA3.dp_step_invA Y S p bits value RGY DZY BYY DIY BB ROOM1)
        as (RG1 & DZ1 & BY1 & DI1 & EG1 & EW1 & EP1 & EH1 & EL1 & _ & _ & _ & _ & _ & PEN1 & EPO1 & EPS1 & ELB1 & _ & BV1).
      destruct (Z.eq_dec (bits - ZdPrimeKit2A.dp_put Y bits) 0) as [D1|D1].
      + (* one trip *)
        rewrite (ZdPrimeKit2A.dp_loop_S 19 Y bits value), (proj2 (Z.eqb_eq _ _) D1). cbv beta iota.
        eapply ZdPrimeA1W.apr_back_doneA; [exact RI | clear - PR1 PR2; lia | clear - BB; lia | exact VR | exact D1 |].
        exact (FINK m1 jm (ZdPrimeKit2A.dp_step Y bits value) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 MI1 RT1 ST1 MUc1 WMc1 FR1 (eq_trans EW1 EWY) (eq_trans EP1 EPY) (eq_trans EH1 EHY) (eq_trans EL1 ELY)
                 SA2).
      + (* two trips: the first filled bi_buf, the flush emptied it, the second takes the rest *)
        rewrite (ZdPrimeKit2A.dp_loop_S 19 Y bits value), (proj2 (Z.eqb_neq _ _) D1). cbv beta iota.
        destruct (ZdPrimeKit2A.dp_second Y bits value ltac:(clear - BVRY; lia) ltac:(clear - BB; lia) D1) as (FULL & SEC).
        destruct (SEC (BV1 FULL)) as (B1R & D2).
        rewrite (ZdPrimeKit2A.dp_loop_S 18 (ZdPrimeKit2A.dp_step Y bits value) (bits - ZdPrimeKit2A.dp_put Y bits)
                   (Z.shiftr value (ZdPrimeKit2A.dp_put Y bits))), (proj2 (Z.eqb_eq _ _) D2). cbv beta iota.
        eapply ZdPrimeA1W.apr_back_moreA; [exact RI | clear - PR1 PR2; lia | clear - BB; lia | exact VR | exact D1 |].
        pose proof DI1 as (_ & _ & BVR1 & BBR1 & _).
        assert (B1R' : 0 <= bits - ZdPrimeKit2A.dp_put Y bits <= 16) by (clear - B1R; lia).
        assert (VR1 : -2 ^ 31 <= Z.shiftr value (ZdPrimeKit2A.dp_put Y bits) < 2 ^ 31)
          by (apply ZdPrimeKit2A.shiftr_int; [exact VR | clear - PR1; lia]).
        pose proof (dp_step_pendA (ZdPrimeKit2A.dp_step Y bits value) (bits - ZdPrimeKit2A.dp_put Y bits)
                      (Z.shiftr value (ZdPrimeKit2A.dp_put Y bits)) BVR1 BBR1 ltac:(clear - B1R'; lia)) as PN2.
        assert (ROOM2 : ds_pending_out (ZdPrimeKit2A.dp_step Y bits value)
                        + ds_pending (ZdPrimeKit2A.dp_step (ZdPrimeKit2A.dp_step Y bits value)
                                        (bits - ZdPrimeKit2A.dp_put Y bits) (Z.shiftr value (ZdPrimeKit2A.dp_put Y bits)))
                        <= ds_pending_buf_size (ZdPrimeKit2A.dp_step Y bits value))
          by (rewrite EPO1, EPS1; clear - PN2 PEN1 PENY POY PBSY; lia).
        eapply (ZdPrimeA3.apr_tripA TFB RNG _ za zf hdr m1 L HA pv z (ZdPrimeKit2A.dp_step Y bits value) S p gh F fc lo
                  (spz - 128) (bits - ZdPrimeKit2A.dp_put Y bits) (Z.shiftr value (ZdPrimeKit2A.dp_put Y bits)));
          [ exact SA2 | exact MI1 | exact RT1 | exact B1R' | exact VR1 | exact ROOM2 | exact ST1 | exact LIH
          | clear - SPL; lia | clear - SPL LHM; lia | clear - SP47; lia
          | clear - KV SPL; lia | clear - KS SPL; lia | rewrite EW1, EWY; clear - KW SPL; lia
          | rewrite EP1, EPY; clear - KP SPL; lia | rewrite EH1, EHY; clear - KH SPL; lia
          | rewrite EL1, ELY; clear - KB SPL; lia | exact RI
          | eapply rng_sub; [exact RF | clear; lia | clear; lia] | exact RgS | exact RSS
          | rewrite EL1, ELY; exact RgB | rewrite EL1, ELY; exact RBS | ].
        intros m2 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 MU2 WM2 MI2 RT2 ST2 SA3.
        rewrite EL1, ELY in MU2.
        assert (FR2 : ZdPrimeA1.aprA_frame spz m2 jm ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
        { unfold ZdPrimeA1.aprA_frame in FR1 |- *. eapply rw_cells_transport; [exact FR1 | exact MU2 | exact WM2 |].
          cbn [disjoint_from cells_size csize Nat.add]. clear - KS KB SPL. repeat split; try exact I; lia. }
        destruct (ZdPrimeA3.dp_step_invA (ZdPrimeKit2A.dp_step Y bits value) S p (bits - ZdPrimeKit2A.dp_put Y bits)
                    (Z.shiftr value (ZdPrimeKit2A.dp_put Y bits)) RG1 DZ1 BY1 DI1 B1R' ROOM2)
          as (_ & _ & _ & _ & _ & EW2 & EP2 & EH2 & EL2 & _).
        destruct (ZdPrimeKit2A.dp_put_range (ZdPrimeKit2A.dp_step Y bits value) (bits - ZdPrimeKit2A.dp_put Y bits)
                    ltac:(rewrite (BV1 FULL); clear; lia) ltac:(clear - B1R'; lia)) as (PQ1 & PQ2).
        eapply ZdPrimeA1W.apr_back_doneA; [exact RI | clear - PQ1 PQ2 B1R'; lia | clear - B1R'; lia | exact VR1 | exact D2 |].
        exact (FINK m2 jm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MI2 RT2 ST2
                 (munch_trans _ m0 m1 m2 MUc1 (WIDE m1 m2 MU2)) (wmono_trans psegs m0 m1 m2 WMc1 WM2) FR2
                 (eq_trans EW2 (eq_trans EW1 EWY)) (eq_trans EP2 (eq_trans EP1 EPY)) (eq_trans EH2 (eq_trans EH1 EHY))
                 (eq_trans EL2 (eq_trans EL1 ELY)) SA3). }
    (* BOTH: the room check at + 0x22c, at the state Y after the pending move: bits is in s11, s1 is the caller's *)
    assert (ROOMK : forall (mm : mem) (Y : deflate_state) (c5 c6 c7 c12 c13 c14 c15 c17 c28 c29 c30 c31 : word),
      mem_inv psegs mm -> rt_cellsA mm -> stk psegs mm lo (spz - 128) ->
      ZdPrimeA1.aprA_frame spz mm j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
      munch [(S + 32, S + 40)] m0 mm -> wmono psegs m0 mm ->
      ZdRepA.srep_defA_at_hz za zf hdr mm L HA pv z Y S p gh ->
      Api14.pend_to_start X = Y -> ds_pending_out Y = 0 ->
      ds_window Y = ds_window X -> ds_prev Y = ds_prev X -> ds_head Y = ds_head X ->
      ds_pending_buf Y = ds_pending_buf X ->
      evtF psegs RNG QQ
        (MS (mkR ra (Z_to_bv 64 (spz - 128)) gp tp c5 c6 c7 (Z_to_bv 64 value) s1 (Z_to_bv 64 (-5))
                 (Z_to_bv 64 (S + 40)) c12 c13 c14 c15 (Z_to_bv 64 2147450880) c17
                 (Z_to_bv 64 S) s3 s4 s5 s6 s7 s8 s9 s10 (Z_to_bv 64 bits) c28 c29 c30 c31)
            F (Z_to_bv 64 (AddrAU.f_deflatePrime + 0x22c)) fc None mm (seg_rom psegs))).
    { intros mm Y c5 c6 c7 c12 c13 c14 c15 c17 c28 c29 c30 c31 MIm RTm STm FRm MUm WMm SAm EY POY EWY EPY EHY EBY.
      destruct (ZdPrimeKit2A.pts_keep X) as (KST & KPN & KPS & KBV & KBB & KLN).
      rewrite EY in KST, KPN, KPS, KBV, KBB, KLN.
      assert (PENY : ds_pending Y = 0) by (rewrite KPN; exact PEN0).
      assert (ELY : arr_len (ds_pending_buf Y) = arr_len (ds_pending_buf X)) by (rewrite EBY; reflexivity).
      destruct (prime_cellsA za zf hdr mm L HA pv z Y S p gh SAm) as (_ & _ & CPSm & _ & CPNm & CBVm & SZSm).
      assert (MUw : munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X));
                           (spz - 128 - 16, spz)] m0 mm).
      { eapply munch_weaken; [| exact MUm]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx.
        destruct Hx as (H1 & _). split; [lia | exact I]. }
      apply (ZdPrimeA1W.apr_roomA RNG F fc spz lo S QQ mm j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               ra gp tp c5 c6 c7 s1 c12 c13 c14 c15 c17 s3 s4 s5 s6 s7 s8 s9 s10 c28 c29 c30 c31
               bits value (ds_pending_buf_size Y) (ds_pending Y) (ds_bi_valid Y)
               ltac:(clear - SPL; lia) SP16 SP47 ltac:(clear - SPL LHM; lia) RI
               ltac:(eapply rng_sub; [exact RF | clear; lia | clear; lia]) RgS RSS STm MIm FRm
               ltac:(clear - S0; lia) S8 SAM ltac:(clear - KS; lia) CPSm CPNm CBVm SZSm BB
               ltac:(rewrite KBV; exact BVR) ltac:(rewrite PENY, KPS; clear - PBS9; lia)
               ltac:(rewrite KPS; clear - EPBS EBL BB0; lia)).
      - (* no room: Z_BUF_ERROR, the state after the pending move *)
        intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU' WM' MI' ST' BAD.
        rewrite KPS, KPN, KBV in BAD.
        unfold QQ. rewrite <- ESP.
        rewrite (ZdPrimeKit2A.dpm14_room X bits value CHK BB BAD), EY. cbv beta iota.
        exact (RETK mm m' Y Z_BUF_ERROR y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
                 MUw WMm RTm MU' WM' MI' ST' EWY EPY EHY ELY SAm ltac:(unfold Z_BUF_ERROR; clear; lia)).
      - (* room: the bit loop. BOTH: the set-up wrote two slots of the frame, so the loop starts at a new memory m2
           with new spare bytes j2; the representation and the runtime cells are carried across the frame's write *)
        intros m2 j2 a0' a1' a2' a3'' a4'' MU2 WM2 MI2 ST2 FR2 RO.
        rewrite KPS, KPN, KBV in RO.
        unfold QQ. rewrite (ZdPrimeKit2A.dpm14_ok X bits value CHK BB RO), EY. cbv beta iota.
        pose proof SAm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZm & _ & _ & _ & _ & _ & _ & _ & _ & DIm & SHm).
        assert (SA2 : ZdRepA.srep_defA_at_hz za zf hdr m2 L HA pv z Y S p gh).
        { apply (ZdLiftKitA.srep_keepA za zf hdr mm m2 L HA pv z Y S p gh _ SAm MU2 WM2);
            [..| exact (ZdLiftKitA.dsk_shA_munchA mm m2 _ Y Y S p SHm MU2 BANDF DIm DZm eq_refl eq_refl eq_refl eq_refl)];
            rewrite ?EWY, ?EPY, ?EHY, ?ELY; cbn [disjoint_from];
            first [ (clear - KV SPL; repeat split; lia) | (clear - KS SPL; repeat split; lia)
                  | (clear - KW SPL; repeat split; lia) | (clear - KP SPL; repeat split; lia)
                  | (clear - KH SPL; repeat split; lia) | (clear - KB SPL; repeat split; lia) ]. }
        assert (RT2 : rt_cellsA m2)
          by (eapply A_dkitF.rt_cellsA_hi; [exact RTm | exact MU2 | exact WM2
                                           | clear - SPL LHM; unfold HIGHMEM_LO in LHM; lia]).
        assert (MUm2 : munch [(S + 32, S + 40); (spz - 128, spz)] m0 m2).
        { apply (munch_trans _ m0 mm m2).
          - eapply munch_weaken; [| exact MUm]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx.
            destruct Hx as (H1 & _). split; [lia | exact I].
          - eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx.
            destruct Hx as (_ & H2 & _). split; [lia | exact I]. }
        exact (LOOPK m2 j2 Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MI2 RT2 ST2 FR2 MUm2 (wmono_trans psegs m0 mm m2 WMm WM2)
                 SA2 PENY POY EWY EPY EHY EBY). }
    (* BOTH: + 0x120: pending_out against pending_buf (bits is in s11; s1 is the caller's) *)
    apply (ZdPrimeA1W.apr_ptrsA RNG QQ m0 F fc ra (Z_to_bv 64 (spz - 128)) gp tp t0 t1 t2 (Z_to_bv 64 value) s1
             (Z_to_bv 64 (-5)) (Z_to_bv 64 16) a3' a4' a5' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 (Z_to_bv 64 bits) t3 t4 t5 t6
             pv S (p_pending_buf p) (p_pending_buf p + ds_pending_out X) (ds_pending X)
             RI RgV RgS RSS MI0 ltac:(clear - PV0; lia) ltac:(clear - PVB; lia)
             ltac:(clear - S0; lia) S8 ltac:(clear - SB0; lia) CST0 CPB0 CPO0 CPN0 SZS0
             ltac:(clear - BB0 EBL LBp; lia) ltac:(clear - BB0 POR POP PEN0 EPBS EBL LBp; lia)
             ltac:(clear - PEN0; lia)).
    + (* pending_out = pending_buf already: no store *)
      intros EQ.
      assert (PO0 : ds_pending_out X = 0) by (clear - EQ; lia).
      eapply (ROOMK m0 X);
        [ exact MI0 | exact RT0 | exact ST0 | exact FR0 | exact (munch_refl _ m0) | exact (wmono_refl psegs m0)
        | exact SA1 | rewrite (pts_p0 X PEN0), PO0; reflexivity | exact PO0
        | reflexivity | reflexivity | reflexivity | reflexivity ].
    + (* nothing pending: pending_out := pending_buf *)
      intros NE PZ a4''.
      assert (PON : ds_pending_out X <> 0) by (clear - NE; lia).
      apply (ZdPrimeA1W.apr_poA RNG QQ m0 F fc ra (Z_to_bv 64 (spz - 128)) gp tp
               (Z_to_bv 64 (p_pending_buf p + ds_pending_out X)) (Z_to_bv 64 (p_pending_buf p))
               (Z_to_bv 64 value) s1 (Z_to_bv 64 (-5)) (Z_to_bv 64 (S + 40)) a4'' a5'
               (Z_to_bv 64 S) s3 s4 s5 s6 s7 s8 s9 s10 (Z_to_bv 64 bits) (Z_to_bv 64 (ds_pending X)) t4 t5 t6
               S (p_pending_buf p) (p_pending_buf p + ds_pending_out X)
               RI RgS RSS MI0 ltac:(clear - S0; lia) S8 SAM CPB0 CPO0 SZS0 ltac:(clear - BB0 EBL LBp; lia)).
      intros m1 a4''' MI1 MU1 WM1 CPO1.
      pose proof (srep_poA za zf hdr m0 m1 L HA pv z X S p gh SA1 MU1 WM1 CPO1) as SAY.
      assert (RT1 : rt_cellsA m1).
      { apply (ZdLiftKit3A.rt_cellsA_eq_on m0 _ RT0). intros xx Hxx. apply MU1. cbn [outside].
        clear - Hxx SIH S0. repeat split; try exact I; lia. }
      pose proof (A_dkitF.stk_wmonoA m0 m1 lo (spz - 128) ST0 LIH WM1) as ST1.
      assert (FR1 : ZdPrimeA1.aprA_frame spz m1 j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { unfold ZdPrimeA1.aprA_frame in FR0 |- *. eapply rw_cells_transport; [exact FR0 | exact MU1 | exact WM1 |].
        cbn [disjoint_from cells_size csize Nat.add]. clear - KS SPL. repeat split; try exact I; lia. }
      eapply (ROOMK m1 (pts0 X));
        [ exact MI1 | exact RT1 | exact ST1 | exact FR1 | exact MU1 | exact WM1 | exact SAY
        | rewrite (pts_p0 X PEN0), (proj2 (Z.eqb_neq _ _) PON); reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity | reflexivity ].
    + (* a pending run to move: excluded by the guard (pending = 0) *)
      intros NE PN. exfalso. apply PN. exact PEN0.
Qed.

(** zlib 1.4: the three model-level rows of Api14.deflatePrime14_m the last step takes as hypotheses (see the head of
    this text; their statements are prime_deq14 / prime_rs14 / prime_rdi14 below the section's head): the forms of
    s2's DU/Zd/ZdRows14U.deq_prime14_core and RS_prime14, and the RDI row (W4c) *)
Hypothesis DEQ_P14 : prime_deq14.
Hypothesis RS_P14 : prime_rs14.
Hypothesis RDI_P14 : prime_rdi14.

(** the statement for srep_defA, given the _tr_flush_bits contract *)
Theorem deflatePrime_stmtA_of_TFB : (forall fx, @TrSmallApiF6a.tr_flush_bits_run6aF fx) -> ZdStmt2A.deflatePrime_stmtA.
Proof.
  intros TFB. unfold ZdStmt2A.deflatePrime_stmtA.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv bits value z ds SR ZP SAP FPA BR VR GP GS.
  destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4a & R4b & R4c & RDX).   (* W4c: and dsk_rdi *)
  pose proof (conj R4a (conj R4b R4c)) as R4.
  pose proof R4 as (_ & (CHK & _) & _).
  (* DEQ_P14's room: ds's pending buffer has the twin's length, 4 * 2^(hash_bits - 1) *)
  assert (Room : 40 <= arr_len (ds_pending_buf ds)).
  { pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZ2 & _).
    pose proof DZ2 as (_ & HBR & _ & _ & _ & _ & _ & ELB & _ & _ & _ & _ & EBL & _).
    pose proof (proj1 DQ) as DR.
    destruct DR as (_ & _ & _ & (_ & _ & _ & Lb & _) & _).
    assert (P7 : 2 ^ 7 <= 2 ^ (ds_hash_bits ds2 - 1)) by (apply Z.pow_le_mono_r; clear - HBR; lia).
    rewrite <- Lb, EBL, ELB. clear - P7; lia. }
  destruct (DEQ_P14 ds ds2 bits value GP DQ Room) as (ERC & DQF).
  assert (EST : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ.
  assert (EPN : ds_pending ds2 = ds_pending ds) by ZdTwinU.deq_eq DQ.
  assert (EDB : LibRepA.def_blksA ds2 = LibRepA.def_blksA ds) by exact (ZdLiftKitA.def_blksA_deq _ _ DQ).
  assert (EIV : ZdStmtA.strm_ivlsA L pv ds2 = ZdStmtA.strm_ivlsA L pv ds)
    by (unfold ZdStmtA.strm_ivlsA; rewrite EDB; reflexivity).
  assert (SAPX : ZdStmtA.stk_apartA L pv ds2 lo sp) by (unfold ZdStmtA.stk_apartA in *; rewrite EIV; exact SAP).
  assert (FPX : ZdStmtA.zd_fpA RNG m L pv ds2 sp ZdStmt2A.PRIME_STACK_A)
    by (unfold ZdStmtA.zd_fpA in *; rewrite EDB; exact FPA).
  assert (CHKX : deflateStateCheck ds2 = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
  assert (PENX : ds_pending ds2 = 0) by (rewrite EPN; exact (GP CHK)).
  assert (H0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbn; unfold A_hookStmt.HOOK_HDR_A; lia).
  assert (ZA : 0 < ZRepA.hka_za ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZALLOC; lia).
  assert (ZF : 0 < ZRepA.hka_zf ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZFREE; lia).
  eapply evtF_mono.
  { exact (apr_twinA TFB RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 lo pv bits value z ds2 _ _ _ S p gh SAt H0 ZA ZF ZP SAPX FPX BR VR CHKX PENX). }
  intros ms' H. cbv beta in H.
  rewrite (surjective_pairing (Api14.deflatePrime14_m ds2 bits value)) in H.
  rewrite (surjective_pairing (Api14.deflatePrime14_m ds bits value)).
  cbv beta iota in H |- *.
  rewrite EDB in H. rewrite ERC.
  pose proof (RS_P14 ds bits value R4) as R4'.
  pose proof (RDI_P14 ds z bits value R4 RDX BR VR GP GS) as RD'.   (* W4c *)
  eapply ZdLiftKitA.zd_retA_mono; [exact H |]. intros m' SAm.
  exists (fst (Api14.deflatePrime14_m ds2 bits value)).
  split; [exact DQF|]. split; [exists S, p, gh; exact SAm|].
  destruct R4' as (Q1 & Q2 & Q3). exact (conj Q1 (conj Q2 (conj Q3 RD'))).
Qed.

End PR.
