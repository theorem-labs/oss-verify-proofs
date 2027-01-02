(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdPrimeA2.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows: l.72 the 11-15 image range literal (decimal; declines_a1) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo), the relabel_a1 IMGLEN form; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* reloc14 fd6845f233c3ca50478cd666a1002246 *)
(*              (ASan deflate, deflatePrime's whole call, part 2,           ): _tr_flush_bits(s) as an evtF call site
   over the state's DS6a facts (U's ZdPrimeU.tr_flush_bits_evt on the ASan image, ZdResetA2.tr_init_siteA's shape): the
   footprint contract TrSmallApiF6a.tr_flush_bits_run6aF (a premise here; TrSmallF6a proves it) at the caller's sp
   [spc], its frame list [fb_F] = the struct, the pending buffer and the callee's 16-byte frame below spc. The state's
   facts go in as BR6a (BitsLib.BR_init) and come back from BR6a; the memory changes only inside fb_F (agree_out), and
   only grows. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel SymEx2Tac SymEx2Expr BitsLib RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a RtCellsA TrApi6a TreesApi6a TrSmallApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_ckitF.
(*         this text's cut imports (the setdict lift texts) loaded spec/zmodel/HuffGen2, whose
   `Zify.zify_post_hook ::= Z.div_mod_to_equations` the texts that load this one were written under *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require HuffGen2.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP.RegsFull.

(** _tr_flush_bits' write set: the struct, the pending buffer, its own frame *)
Definition fb_F (S PB PBL spc : Z) : MemRel.franges := [(S, dsl_SIZE); (PB, PBL); (spc - 16, 16)].

(** mem_inv across a change of bytes that were there (J6BA/IbRt6a.mem_inv_agree's text) *)
Lemma mem_inv_agreeP : forall (F : MemRel.franges) (m m' : mem),
  MemRel.agree_out F m m' -> (forall x : word, MemRel.in_franges F (bv_unsigned x) -> m x <> None) ->
  Mem.mem_inv Segs6a.s6a_segs m -> Mem.mem_inv Segs6a.s6a_segs m'.
Proof.
  intros F m m' HA Hm Hinv x b Hx.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.in_franges_dec F (bv_unsigned x)) as [Hin|Hout].
  - destruct (m x) as [b0|] eqn:E; [exact (Hinv x b0 E) | exfalso; exact (Hm x Hin E)].
  - rewrite (HA x Hout) in Hx. exact (Hinv x b Hx).
Qed.

Section FB.
Context {rc : runConstT}.

Lemma tr_flush_bits_siteA : forall (TFB : forall fx, @TrSmallApiF6a.tr_flush_bits_run6aF fx)
    RNG (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (ra : word)
    (spc S : Z) (p : ds_ptrs) (ds : deflate_state)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  DS6a.ds6a_scalars m S p ds -> DS6a.ds6a_arrays m S ds -> tree_lens ds -> DS6a.ds6a_pendA m p ds ->
  MemRel.mapped m S 5968 -> MemRel.mapped m (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 -> 0 < p_pending_buf p ->
  p_pending_buf p + arr_len (ds_pending_buf ds) <= 2 ^ 47 -> 0 < arr_len (ds_pending_buf ds) ->
  (S + 5968 <= p_pending_buf p \/ p_pending_buf p + arr_len (ds_pending_buf ds) <= S) ->
  0 < p_window p -> 0 < p_strm p -> p_strm p mod 8 = 0 ->
  0 <= ds_bi_valid ds <= 16 -> 0 <= ds_bi_buf ds < 2 ^ 16 -> 0 <= ds_pending ds <= arr_len (ds_pending_buf ds) ->
  ds_pending (tr_flush_bits ds) <= arr_len (ds_pending_buf ds) ->
  shz0 psegs m S 5968 -> shz0 psegs m (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  amem_rng S 5968 -> amem_rng (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  MemRel.mapped m (spc - 16) 16 ->
  (S + 5968 <= spc - 16 \/ spc <= S) ->
  (p_pending_buf p + arr_len (ds_pending_buf ds) <= spc - 16 \/ spc <= p_pending_buf p) ->
  HIGHMEM_LO + 16 <= spc -> spc <= 2 ^ 47 ->
  rt_cellsA m -> mem_inv psegs m -> bv_unsigned ra mod 2 = 0 ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (spc - 16) 16 -> rng RNG S 5968 ->
  rng RNG (shadow_of S) (Z.of_nat (nshz S 5968)) -> rng RNG (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) (arr_len (ds_pending_buf ds)))) ->
  (forall (m' : mem) (y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 : word),
     munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf ds)); (spc - 16, spc)] m m' ->
     (forall x, m x <> None -> m' x <> None) -> mem_inv psegs m' ->
     DS6a.ds6a_scalars m' S p (tr_flush_bits ds) -> DS6a.ds6a_arrays m' S (tr_flush_bits ds) ->
     tree_lens (tr_flush_bits ds) -> DS6a.ds6a_pendA m' p (tr_flush_bits ds) ->
     arr_len (ds_pending_buf (tr_flush_bits ds)) = arr_len (ds_pending_buf ds) ->
     evtF psegs RNG Q (MS (mkR ra (Z_to_bv 64 spc) x3 x4 y5 y6 x7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                          F ra fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR ra (Z_to_bv 64 spc) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrA.f__tr_flush_bits) fc None m (seg_rom psegs)).
Proof.
  intros TFB RNG Q m F fc ra spc S p ds x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
         x25 x26 x27 x28 x29 x30 x31 SC AR TL PBA MSm MPm S0 S8 S47 PB0 PB47 PBP SPB W0 PS0 PS8 BVR BBR PEN PROOM
         SZ SZB AM AMB MF SFR PFR SPL SPH RTC MI RA2 RIMG RSTK RS RSS RB RBS K.
  set (PB := p_pending_buf p) in *. set (PBL := arr_len (ds_pending_buf ds)) in *.
  set (Fc := fb_F S PB PBL spc).
  assert (HL : BitsLib.BRH Fc S p PBL).
  { unfold BitsLib.BRH, Fc, fb_F, dsl_SIZE.
    split; [lia|]. split; [lia|]. split; [lia|].
    split; [apply MemRel.sub_franges_here; lia|]. split; [apply MemRel.sub_franges_here; lia|].
    split; [apply MemRel.sub_franges_here; lia|].
    apply MemRel.sub_franges_later. apply MemRel.sub_franges_here; lia. }
  assert (BR0 : TreesApi6a.BR6a Fc m S p PBL m ds).
  { apply BitsLib.BR_init; [exact SC | exact AR | exact TL | exact PBA | reflexivity
                           | unfold dsl_SIZE; exact MSm | exact MPm]. }
  assert (UB : TrApi6a.UBT S p) by (constructor; lia).
  assert (BI : SendModel.BINV PBL ds) by (unfold SendModel.BINV; lia).
  assert (CF : TreesApi6a.call_frame Fc m S PB PBL spc TrApi6a.FB_FRAME6a).
  { unfold TreesApi6a.call_frame, Fc, fb_F, dsl_SIZE, TrApi6a.FB_FRAME6a.
    split; [clear - SPL SPH; unfold HIGHMEM_LO in SPL; lia|].
    split; [do 2 apply MemRel.sub_franges_later; apply MemRel.sub_franges_here; lia|].
    split; [exact MF|]. split; [unfold dsl_SIZE; lia | lia]. }
  set (regs := mkR ra (Z_to_bv 64 spc) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  pose proof (TFB (OP.mkFP F fc)) as TI. unfold TrSmallApiF6a.tr_flush_bits_run6aF in TI.
  destruct (TI RNG Fc m m S p PBL ds ra regs spc HL ltac:(apply Hoare.ret_ok_even; exact RA2) BR0 BI PROOM UB
              (proj1 RTC) ltac:(unfold dsl_SIZE; exact SZ) SZB ltac:(unfold dsl_SIZE; exact AM) AMB PBP CF
              ltac:(unfold TrApi6a.FB_FRAME6a; exact SPL) SPH eq_refl eq_refl eq_refl RIMG
              ltac:(unfold TrApi6a.FB_FRAME6a; exact RSTK) ltac:(unfold dsl_SIZE; exact RS)
              ltac:(unfold dsl_SIZE; exact RSS) RB RBS)
    as (R' & m' & RUN & BR' & KEEP0).
  eapply (A_ckitF.evtF_of_mstepsF_mkR psegs RNG Q regs F (Z_to_bv 64 AddrA.f__tr_flush_bits) ra fc m m' (seg_rom psegs) R');
    [apply RF.rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29
         y30 y31 ER.
  subst R'.
  assert (KEEP : forall r : reg, SymEx2Tac.reg_in r TrApi6a.FB_CLOB6a = false ->
                   OP.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25
                              y26 y27 y28 y29 y30 y31) r = OP.getr regs r) by exact KEEP0.
  pose proof (KEEP 1%bv eq_refl) as K1. pose proof (KEEP 2%bv eq_refl) as K2. pose proof (KEEP 3%bv eq_refl) as K3.
  pose proof (KEEP 4%bv eq_refl) as K4. pose proof (KEEP 7%bv eq_refl) as K7. pose proof (KEEP 8%bv eq_refl) as K8.
  pose proof (KEEP 9%bv eq_refl) as K9.
  pose proof (KEEP 18%bv eq_refl) as K18. pose proof (KEEP 19%bv eq_refl) as K19. pose proof (KEEP 20%bv eq_refl) as K20.
  pose proof (KEEP 21%bv eq_refl) as K21. pose proof (KEEP 22%bv eq_refl) as K22. pose proof (KEEP 23%bv eq_refl) as K23.
  pose proof (KEEP 24%bv eq_refl) as K24. pose proof (KEEP 25%bv eq_refl) as K25. pose proof (KEEP 26%bv eq_refl) as K26.
  pose proof (KEEP 27%bv eq_refl) as K27. pose proof (KEEP 28%bv eq_refl) as K28. pose proof (KEEP 29%bv eq_refl) as K29.
  pose proof (KEEP 30%bv eq_refl) as K30. pose proof (KEEP 31%bv eq_refl) as K31.
  change (y1 = ra) in K1. change (y2 = Z_to_bv 64 spc) in K2. change (y3 = x3) in K3. change (y4 = x4) in K4.
  change (y7 = x7) in K7. change (y8 = x8) in K8. change (y9 = x9) in K9.
  change (y18 = x18) in K18. change (y19 = x19) in K19. change (y20 = x20) in K20. change (y21 = x21) in K21.
  change (y22 = x22) in K22. change (y23 = x23) in K23. change (y24 = x24) in K24. change (y25 = x25) in K25.
  change (y26 = x26) in K26. change (y27 = x27) in K27. change (y28 = x28) in K28. change (y29 = x29) in K29.
  change (y30 = x30) in K30. change (y31 = x31) in K31.
  subst y1 y2 y3 y4 y7 y8 y9 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31.
  destruct BR' as (SC' & AR' & TL' & PB' & EL & AG & MS' & MP' & GR).
  apply (K m' y5 y6 y10 y11 y12 y13 y14 y15 y16 y17).
  - intros x Hx. apply AG. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
    unfold Fc, fb_F, dsl_SIZE. cbn [MemRel.in_franges]. intros [Hy|[Hy|[Hy|[]]]]; [apply H1 | apply H2 | apply H3];
    clear - Hy; lia.
  - exact GR.
  - apply (mem_inv_agreeP Fc m m' AG); [| exact MI]. intros x Hx. unfold Fc, fb_F in Hx. cbn [MemRel.in_franges] in Hx.
    unfold dsl_SIZE in Hx. destruct Hx as [Hx|[Hx|[Hx|[]]]]; [apply MSm | apply MPm | apply MF]; clear - Hx; lia.
  - exact SC'.
  - exact AR'.
  - exact TL'.
  - unfold DS6a.ds6a_pendA. rewrite EL. exact PB'.
  - exact EL.
Qed.

End FB.
