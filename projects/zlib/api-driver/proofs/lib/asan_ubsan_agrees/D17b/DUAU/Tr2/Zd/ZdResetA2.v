(*                      (                  helper line;                          ): D17b/DUAU/Tr2/Zd/ZdResetA2.v, the AU port by the 11-15 Both route: the Both text D17b/Both/DUA/Zd/ZdResetA2.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: RETARGET      rng RNG 65536         -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). *)
(*           RETARGET     (                             ), by                1 place(s) where the 11-15 image range [<11-15 addr>, <11-15 addr>) stood in decimal (rng RNG 65536        ) -> the AU image by name: rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zd/ZdResetA2.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts, judged literals (rules r6), return addresses by the function map
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 7d192927306b6accda57e2e36f42573f *)
(*              (ASan deflate, deflateResetKeep's whole call, part 2): _tr_init(s) as an evtF call site over the state's
   DS6a facts (U's ZdBrU.tr_init_evt on the ASan image): unit-d's TrInit6a.tr_init_run6aF_ok at the caller's sp [spc],
   its frame list [ti_F] = the struct, the pending buffer, and init_block's frame with __asan_memset's window below it
   (_tr_init tail-calls init_block). The state's facts go in as BRi6a (U's br_of_du / bri_of_br) and come back from
   BR6a (U's du_of_br); the memory changes only inside ti_F (agree_out), and only grows. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymEx2Tac SymEx2Expr BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrInit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit4A.   (*         rwin's two lemmas *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation IBF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrInitApi6a.IB_FRAME6a.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.

(** _tr_init's write set: the struct, the pending buffer, init_block's frame and __asan_memset's window *)
Definition ti_F (S PB PBL spc : Z) : MemRel.franges := [(S, dsl_SIZE); (PB, PBL); (spc - IBF, IBF)].

Lemma list_upd_sameA : forall {A} (l : list A) k d, MemRel.list_upd l k (nth k l d) = l.
Proof.
  intros A l. induction l as [|x l IH]; intros k d; [destruct k; reflexivity|].
  destruct k as [|k]; cbn [MemRel.list_upd nth]; [reflexivity|]. rewrite IH. reflexivity.
Qed.

(** mem_inv across a change of bytes that were there (                   D6A/TrStored6aB.mem_inv_agreeA word for word,
    so this text does not wait behind _tr_stored_block's walk) *)
Lemma mem_inv_agreeA : forall (Fc : MemRel.franges) (m m' : word -> option byte),
  Mem.mem_inv Segs6a.s6a_segs m -> MemRel.agree_out Fc m m' ->
  (forall x : word, MemRel.in_franges Fc (bv_unsigned x) -> m x <> None) ->
  Mem.mem_inv Segs6a.s6a_segs m'.
Proof.
  intros Fc m m' Hinv Hag Hm a b Ha.
  destruct (m a) eqn:E.
  - exact (Hinv a b0 E).
  - exfalso. assert (Hn : ~ MemRel.in_franges Fc (bv_unsigned a)) by (intro H; exact (Hm a H E)).
    rewrite (Hag a Hn), E in Ha. discriminate.
Qed.

Section TI.
Context {rc : runConstT}.

Lemma tr_init_siteA : forall RNG (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (ra : word)
    (spc S : Z) (p : ds_ptrs) (ds : deflate_state)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  DS6a.ds6a_scalars m S p ds -> DS6a.ds6a_arrays m S ds -> tree_lens ds -> DS6a.ds6a_pendA m p ds ->
  MemRel.mapped m S 5968 -> MemRel.mapped m (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 -> 0 < p_pending_buf p ->
  p_pending_buf p + arr_len (ds_pending_buf ds) <= 2 ^ 47 ->
  (S + 5968 <= p_pending_buf p \/ p_pending_buf p + arr_len (ds_pending_buf ds) <= S) ->
  0 < p_window p -> 0 < p_strm p -> p_strm p mod 8 = 0 ->
  shz0 psegs m S 5968 -> amem_rng S 5968 -> Callee6a.asan_win m S 5968 -> AddrAU.img_hi <= S ->
  MemRel.mapped m (spc - IBF) IBF ->
  (S + 5968 <= spc - IBF \/ spc <= S) ->
  (p_pending_buf p + arr_len (ds_pending_buf ds) <= spc - IBF \/ spc <= p_pending_buf p) ->
  HIGHMEM_LO + IBF <= spc -> spc <= 2 ^ 47 ->
  rt_cellsA m -> mem_inv psegs m -> stk_shz0 psegs m (spc - 16) Callee6a.AM_STK -> bv_unsigned ra mod 2 = 0 ->
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (spc - IBF) IBF -> rng RNG S 5968 ->
  rng RNG (shadow_of S) (Z.of_nat (nshz S 5968)) -> CalleeF6a.win_shad_rng RNG S 5968 ->
  (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf ds)); (spc - IBF, spc)] m m' ->
     (forall x, m x <> None -> m' x <> None) -> mem_inv psegs m' ->
     DS6a.ds6a_scalars m' S p (tr_init ds) -> DS6a.ds6a_arrays m' S (tr_init ds) -> tree_lens (tr_init ds) ->
     DS6a.ds6a_pendA m' p (tr_init ds) -> arr_len (ds_pending_buf (tr_init ds)) = arr_len (ds_pending_buf ds) ->
     stk_shz0 psegs m' (spc - 16) Callee6a.AM_STK ->
     evtF psegs RNG Q (MS (mkR ra (Z_to_bv 64 spc) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                          F ra fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR ra (Z_to_bv 64 spc) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAU.f__tr_init) fc None m (seg_rom psegs)).
Proof.
  intros RNG Q m F fc ra spc S p ds x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
         x27 x28 x29 x30 x31 SC AR TL PBA MSm MPm S0 S8 S47 PB0 PB47 SPB W0 PS0 PS8 SZ AM AW IH MF SFR PFR SPL SPH
         RTC MI STK RA2 RIMG RSTK RS RSS RWS K.
  set (PB := p_pending_buf p) in *. set (PBL := arr_len (ds_pending_buf ds)) in *.
  set (Fc := ti_F S PB PBL spc).
  assert (HL : BitsLib.BRH Fc S p PBL).
  { unfold BitsLib.BRH, Fc, ti_F, dsl_SIZE. unfold IBF, TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK in *.
    split; [lia|]. split; [lia|]. split; [lia|].
    split; [apply MemRel.sub_franges_here; lia|]. split; [apply MemRel.sub_franges_here; lia|].
    split; [apply MemRel.sub_franges_here; lia|].
    apply MemRel.sub_franges_later. apply MemRel.sub_franges_here; lia. }
  assert (HFS : MemRel.sub_franges Fc S dsl_SIZE) by (unfold Fc, ti_F; apply MemRel.sub_franges_here; lia).
  assert (BR0 : TreesApi6a.BR6a Fc m S p PBL m ds).
  { apply BitsLib.BR_init; [exact SC | exact AR | exact TL | exact PBA | reflexivity
                           | unfold dsl_SIZE; exact MSm | exact MPm]. }
  assert (BRI : TrInitApi6a.BRi6a Fc m S p PBL m ds).
  { destruct BR0 as (A & B & C & D & E & G & H & I & J).
    split; [|exact (conj B (conj C (conj D (conj E (conj G (conj H (conj I J)))))))].
    exists (nth 37 (dsl_vals AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc ds p S) 0,
            nth 39 (dsl_vals AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc ds p S) 0,
            nth 40 (dsl_vals AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc ds p S) 0,
            nth 42 (dsl_vals AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc ds p S) 0,
            nth 43 (dsl_vals AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc ds p S) 0,
            nth 45 (dsl_vals AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc ds p S) 0).
    unfold TrInitApi6a.dvals6a. cbv beta iota zeta. rewrite !list_upd_sameA. exact A. }
  assert (UB : TrApi6a.UBT S p) by (constructor; lia).
  assert (CF : TreesApi6a.call_frame Fc m S PB PBL spc IBF).
  { unfold TreesApi6a.call_frame, Fc, ti_F, dsl_SIZE. unfold IBF, TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK in *.
    split; [clear - SPL SPH; unfold HIGHMEM_LO in SPL; lia|]. split; [do 2 apply MemRel.sub_franges_later; apply MemRel.sub_franges_here; lia|].
    split; [exact MF|]. split; [unfold dsl_SIZE; lia | lia]. }
  assert (IMG : forall x, S <= x < S + dsl_SIZE -> ~ (DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI)).
  { intros x Hx. clear - Hx IH. unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI, dsl_SIZE in *. lia. }
  set (regs := mkR ra (Z_to_bv 64 spc) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  pose proof (@TrInit6a.tr_init_run6aF_ok (OP.mkFP F fc)) as TI. unfold TreesApiF6a.tr_init_run6aF in TI.
  assert (RW : DeflKitA6a.rwin m S dsl_SIZE)
    by (unfold dsl_SIZE; exact (ZdLiftKit4A.rwin_of_winA m S 5968 5968 AW ltac:(clear; lia) ltac:(clear; lia))).
  destruct (TI RNG Fc m m S p PBL ds ra regs spc AsanCalleeFk6a.asan_memset_run6aFk_ok HL HFS
              ltac:(apply Hoare.ret_ok_even; exact RA2) BRI UB (proj1 RTC) ltac:(unfold dsl_SIZE; exact SZ)
              ltac:(unfold dsl_SIZE; exact AM) RW
              IMG CF SPL SPH RTC MI STK eq_refl eq_refl eq_refl RIMG RSTK ltac:(unfold dsl_SIZE; exact RS)
              ltac:(unfold dsl_SIZE; exact RSS) ltac:(unfold dsl_SIZE; exact RWS))
    as (R' & m' & RUN & BR' & STK' & KEEP0).
  eapply (A_ckitF.evtF_of_mstepsF_mkR psegs RNG Q regs F (Z_to_bv 64 AddrAU.f__tr_init) ra fc m m' (seg_rom psegs) R');
    [apply RF.rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29
         y30 y31 ER.
  subst R'.
  assert (KEEP : forall r : reg, SymEx2Tac.reg_in r TreesApiF6a.IB_CLOB6a = false ->
                   OP.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26
                              y27 y28 y29 y30 y31) r = OP.getr regs r) by exact KEEP0.
  pose proof (KEEP 1%bv eq_refl) as K1. pose proof (KEEP 2%bv eq_refl) as K2. pose proof (KEEP 3%bv eq_refl) as K3.
  pose proof (KEEP 4%bv eq_refl) as K4. pose proof (KEEP 8%bv eq_refl) as K8. pose proof (KEEP 9%bv eq_refl) as K9.
  pose proof (KEEP 18%bv eq_refl) as K18. pose proof (KEEP 19%bv eq_refl) as K19. pose proof (KEEP 20%bv eq_refl) as K20.
  pose proof (KEEP 21%bv eq_refl) as K21. pose proof (KEEP 22%bv eq_refl) as K22. pose proof (KEEP 23%bv eq_refl) as K23.
  pose proof (KEEP 24%bv eq_refl) as K24. pose proof (KEEP 25%bv eq_refl) as K25. pose proof (KEEP 26%bv eq_refl) as K26.
  pose proof (KEEP 27%bv eq_refl) as K27.
  change (y1 = ra) in K1. change (y2 = Z_to_bv 64 spc) in K2. change (y3 = x3) in K3. change (y4 = x4) in K4.
  change (y8 = x8) in K8. change (y9 = x9) in K9.
  change (y18 = x18) in K18. change (y19 = x19) in K19. change (y20 = x20) in K20. change (y21 = x21) in K21.
  change (y22 = x22) in K22. change (y23 = x23) in K23. change (y24 = x24) in K24. change (y25 = x25) in K25.
  change (y26 = x26) in K26. change (y27 = x27) in K27.
  subst y1 y2 y3 y4 y8 y9 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
  destruct BR' as (SC' & AR' & TL' & PB' & EL & AG & MS' & MP' & GR).
  apply (K m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31).
  - intros x Hx. apply AG. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
    unfold Fc, ti_F, dsl_SIZE. cbn [MemRel.in_franges]. intros [Hy|[Hy|[Hy|[]]]]; [apply H1 | apply H2 | apply H3];
    clear - Hy; lia.
  - exact GR.
  - apply (mem_inv_agreeA Fc m m' MI AG). intros x Hx. unfold Fc, ti_F in Hx. cbn [MemRel.in_franges] in Hx.
    unfold dsl_SIZE in Hx. destruct Hx as [Hx|[Hx|[Hx|[]]]]; [apply MSm | apply MPm | apply MF]; clear - Hx; lia.
  - exact SC'.
  - exact AR'.
  - exact TL'.
  - unfold DS6a.ds6a_pendA. rewrite EL. exact PB'.
  - exact EL.
  - exact STK'.
Qed.

End TI.
