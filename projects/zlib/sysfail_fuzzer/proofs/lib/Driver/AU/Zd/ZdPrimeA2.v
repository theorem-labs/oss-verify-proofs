(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require SendModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2Tac SymEx2Expr BitsLib RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TrSmallApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_ckitF.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HuffGen2.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.RegsFull.

 
Definition fb_F (S PB PBL spc : Z) : MemRel.franges := [(S, dsl_SIZE); (PB, PBL); (spc - 16, 16)].

 
Lemma mem_inv_agreeP : forall (F : MemRel.franges) (m m' : mem),
  MemRel.agree_out F m m' -> (forall x : word, MemRel.in_franges F (bv_unsigned x) -> m x <> None) ->
  Mem.mem_inv Segs6a.s6a_segs m -> Mem.mem_inv Segs6a.s6a_segs m'.
Proof.
  intros F m m' HA Hm Hinv x b Hx.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.RomRead.in_franges_dec F (bv_unsigned x)) as [Hin|Hout].
  - destruct (m x) as [b0|] eqn:E; [exact (Hinv x b0 E) | exfalso; exact (Hm x Hin E)].
  - rewrite (HA x Hout) in Hx. exact (Hinv x b Hx).
Qed.

Section FB.
Context {rc : runConstT}.



Lemma tr_flush_bits_siteA : forall (TFB : forall fx, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TrSmallApiF6a.tr_flush_bits_run6aF fx)
    RNG (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (ra : word)
    (spc S : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_scalars m S p ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_arrays m S ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tree_lens ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_pendA m p ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds)) ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds) <= 2 ^ 47 -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds) ->
  (S + 5968 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds) <= S) ->
  0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p mod 8 = 0 ->
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_bi_valid ds <= 16 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_bi_buf ds < 2 ^ 16 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending ds <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_flush_bits ds) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (spc - 16) 16 ->
  (S + 5968 <= spc - 16 \/ spc <= S) ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds) <= spc - 16 \/ spc <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO + 16 <= spc -> spc <= 2 ^ 47 ->
  rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> bv_unsigned ra mod 2 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (spc - 16) 16 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz S 5968)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p)) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds)))) ->
  (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(S, S + 5968); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds)); (spc - 16, spc)] m m' ->
     (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_scalars m' S p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_flush_bits ds) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_arrays m' S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_flush_bits ds) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tree_lens (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_flush_bits ds) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DS6a.ds6a_pendA m' p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_flush_bits ds) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_flush_bits ds)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf ds) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (Z_to_bv 64 spc) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 x31)
                          F ra fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (Z_to_bv 64 spc) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_bits) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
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
  eapply (A_ckitF.evtF_of_mstepsF_mkR psegsAUS RNG Q regs F (Z_to_bv 64 AddrAUS.f__tr_flush_bits) ra fc m m' (seg_rom psegsAUS) R');
    [apply RF.rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29
         y30 y31 ER.
  subst R'.
  assert (KEEP : forall r : reg, SymEx2Tac.reg_in r TrApi6a.FB_CLOB6a = false ->
                   OP.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25
                              y26 y27 y28 y29 y30 y31) r = OP.getr regs r) by exact KEEP0.
  pose proof (KEEP 1%bv eq_refl) as K1. pose proof (KEEP 2%bv eq_refl) as K2. pose proof (KEEP 3%bv eq_refl) as K3.
  pose proof (KEEP 4%bv eq_refl) as K4. pose proof (KEEP 8%bv eq_refl) as K8.
  pose proof (KEEP 9%bv eq_refl) as K9.
  pose proof (KEEP 18%bv eq_refl) as K18. pose proof (KEEP 19%bv eq_refl) as K19. pose proof (KEEP 20%bv eq_refl) as K20.
  pose proof (KEEP 21%bv eq_refl) as K21. pose proof (KEEP 22%bv eq_refl) as K22. pose proof (KEEP 23%bv eq_refl) as K23.
  pose proof (KEEP 24%bv eq_refl) as K24. pose proof (KEEP 25%bv eq_refl) as K25. pose proof (KEEP 26%bv eq_refl) as K26.
  pose proof (KEEP 27%bv eq_refl) as K27. pose proof (KEEP 31%bv eq_refl) as K31.
  change (y1 = ra) in K1. change (y2 = Z_to_bv 64 spc) in K2. change (y3 = x3) in K3. change (y4 = x4) in K4.
  change (y8 = x8) in K8. change (y9 = x9) in K9.
  change (y18 = x18) in K18. change (y19 = x19) in K19. change (y20 = x20) in K20. change (y21 = x21) in K21.
  change (y22 = x22) in K22. change (y23 = x23) in K23. change (y24 = x24) in K24. change (y25 = x25) in K25.
  change (y26 = x26) in K26. change (y27 = x27) in K27. change (y31 = x31) in K31.
  subst y1 y2 y3 y4 y8 y9 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y31.
  pose proof (Tree.Result.read (Tree.Result.frame_of BR')) as AG.
  destruct BR' as (SC' & AR' & TL' & PB' & EL & _ & MS' & MP' & GR).
  apply (K m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30).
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
