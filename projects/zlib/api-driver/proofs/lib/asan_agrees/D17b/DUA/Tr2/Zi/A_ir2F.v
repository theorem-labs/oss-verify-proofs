(*               SPEED EDITION            (                         ;                  ;          's written           in
                      ,           stays the text's owner) of          's D17b/DUA/Tr2/Zi/A_ir2F.v           PROOF ONLY,
   every statement the same (         's                    against its tool output: 14 of 14 unchanged, 1 ADDED: the
   helper Lemma air2A_enter_tail). The entry lemma's Qed (ENGINE-QED, 5.5 s user) is split:
   (1) the nothing-to-free path proved ONCE (PNX) instead of six times; (2) everything after the decode's accepted leaves
   meet proved ONCE (MRG) instead of three times; (3) the walk after inflateStateCheck cut into the Section lemma
   air2A_enter_tail (its statement generated from the walk's context at that point by                ; the spent
   shadow-read facts and the GOT / SHB cells left out), so it is a Qed of its own; (4) across PNX's stores the frame
   fact is hidden too and the continuations it does not use (KB / KW) are cleared; (5)      margin (          
         ): the shadow facts SZ0 / SZP are hidden across PNX's four stores and re-carried once after them (its first
   store was 1.99 s user; supersedes         ). Symbol plus offset only. *)
(*           EDITS (            ):      speed, proof only: the 9 saves one per sentence with the far cell facts hidden and re-carried once (retr1); nshz_al side goals given directly (no lia over the whole context); the nothing-to-free path one guarded step per sentence, its stores and re-carries one sentence per goal, its untouched cell facts hidden across its four stores (                    ) *)
(* pc-inflate (ASan inflate API ring,           item 2): the walks of DUA/Zi/A_ir2Stmt, inflateReset2 on the set-16
   dsl ASan image in the footprint form (A_irkF's state check; the windowBits decode; the window free cut at the zfree
   hook; the tail call into inflateReset). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitF A_rkKitA A_irkStmt A_irStmt A_ir2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.

(*                speed, proof only (            ): zstep re-proves, on EVERY store, the disjointness of every visible
   rw_cells fact from the store (Lib/Tac transport_chunks), with lia over a context holding three placement disjunctions.
   A run of stores therefore hides the cell facts it does not touch (hide = an id wrapper zstep does not match) and
   carries each across the whole run once afterwards with [retr1], over a munch / wmono pair that zstep kept up to date
   through the run (Lib/Frame rw_cells_transport). *)
Local Ltac retr1 H MU WM :=
  unfold id in H;
  lazymatch type of MU with munch ?W ?m0 ?m1 =>
  lazymatch type of H with
  | rw_cells ?segs m0 ?A ?cs =>
      let H' := fresh "H" in
      pose proof (rw_cells_transport segs W m0 m1 A cs H MU WM
                    ltac:(cbn [disjoint_from cells_size csize Nat.add length]; repeat split; try exact I; lia)) as H';
      clear H; rename H' into H
  end end.

(** srlw s4,a1,4 on a nonnegative int *)
Lemma srlw4 : forall w, 0 <= w < 2 ^ 31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 w) 4) = Z.shiftr w 4.
Proof.
  intros w H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  rewrite (Z.mod_small w) by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
  ZBridge.mlia.
Qed.
(** and x,x,-8 clears the low three bits; and x,x,15 keeps the low four *)
Lemma land_m8 : forall x, Z.land x (-8) = x / 8 * 8.
Proof.
  intros x. change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land. rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma land_15 : forall x, Z.land x 15 = x mod 16.
Proof. intros x. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_m8u : forall x, 0 <= x < 2 ^ 64 -> Z.land x 18446744073709551608 = x / 8 * 8.
Proof.
  intros x H. change 18446744073709551608 with (Z.land (-8) (Z.ones 64)). rewrite Z.land_assoc, land_m8.
  rewrite Z.land_ones by lia. apply Z.mod_small. Z.div_mod_to_equations. lia.
Qed.
(** negw a1,a1 on a small negative int *)
Lemma negw_small : forall w, - 2 ^ 31 < w < 0 -> bv_swrap 32 (0 - w mod 18446744073709551616) = - w.
Proof.
  intros w H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  Z.div_mod_to_equations. lia.
Qed.
(** the windowBits leaves: refused / accepted, with the stored values *)
Lemma ir2_neg_ok : forall w, -15 <= w < 0 -> 8 <= - w -> ir2_ok w /\ ir2_wrap w = 0 /\ ir2_bits w = - w.
Proof.
  intros w H H8. unfold ir2_ok, ir2_wrap, ir2_bits. rewrite (proj2 (Z.ltb_lt w 0)) by lia.
  refine (conj (conj _ _) (conj eq_refl eq_refl)); lia.
Qed.
Lemma ir2_neg_bad : forall w, w < 0 -> (w < -15 \/ - w < 8) -> ~ ir2_ok w.
Proof. intros w H H8 [OK1 OK2]. unfold ir2_bits in OK2. rewrite (proj2 (Z.ltb_lt w 0)) in OK2 by lia. lia. Qed.
Lemma ir2_big_bad : forall w, 48 <= w -> ~ ir2_ok w.
Proof.
  intros w H [OK1 OK2]. unfold ir2_bits in OK2.
  rewrite (proj2 (Z.ltb_ge w 0)), (proj2 (Z.ltb_ge w 48)) in OK2 by lia. lia.
Qed.
Lemma ir2_pos_ok : forall w, 0 <= w < 48 -> (w mod 16 = 0 \/ 8 <= w mod 16) ->
  ir2_ok w /\ ir2_wrap w = Z.shiftr w 4 + 5 /\ ir2_bits w = Z.land w 15.
Proof.
  intros w H H8. unfold ir2_ok, ir2_wrap, ir2_bits. rewrite (proj2 (Z.ltb_ge w 0)), (proj2 (Z.ltb_lt w 48)) by lia.
  pose proof (Z.mod_pos_bound w 16 ltac:(lia)). rewrite land_15.
  refine (conj (conj _ _) (conj eq_refl eq_refl)); lia.
Qed.
Lemma ir2_pos_bad : forall w, 0 <= w < 48 -> 0 < w mod 16 < 8 -> ~ ir2_ok w.
Proof.
  intros w H H8 [OK1 OK2]. unfold ir2_bits in OK2.
  rewrite (proj2 (Z.ltb_ge w 0)), (proj2 (Z.ltb_lt w 48)), land_15 in OK2 by lia. lia.
Qed.

(** lw of a small nonnegative word *)
Lemma sx32_small : forall x, 0 <= x < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 x)) = x.
Proof.
  intros x H. unfold sx32. rewrite (unsigned_lit x) by lia. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.

(** the error return from [a1115]: li a0,-2 ; the 9 restores ; add sp,sp,80 ; ret; then Kbad *)
Local Ltac ir2_bad FR ST KB NOK MU WM MI RT m0 sp :=
  zstep; do 10 zstep; release_frame FR ST sp; zstep; apply evtF_done;
  replace (sp + -80 + 80) with sp by lia;
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    eapply KB; [ exact NOK | exact MU | exact WM | exact MI
               | apply (rt_cellsA_eq_on m0 mf RT); intros xx Hxx; apply MU; cbn [outside]; repeat split; try exact I; lia
               | exact ST ]
  end.

Section Walk.
Context {rc : runConstT}.

(**               speed edition (                  ,     ENGINE-QED; proof only): the entry walk after
    inflateStateCheck (the windowBits decode, the window check, the free and the nothing-to-free paths), cut out of
    air2A_enter_ok at that point (generated from the walk's context there:                ) so that its kernel
    check is a Qed of its own; the spent shadow-read facts and the GOT / SHB cells (read only in the check) are
    left out *)
Lemma air2A_enter_tail : forall (RNG : footprint)
    (F : bvmap 5 word)
    (fc : bv 32)
    (sp lo pv S w : Z)
    (Q : machine_state -> Prop)
    (m : word -> option byte)
    (tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back rqw rqb wb wsz whv wnx W : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (LO : lo + 144 + 4096 <= sp)
    (SP16 : sp mod 16 = 0)
    (SPH : sp <= 2 ^ 47)
    (SPL : 17594333495296 <= sp - 144 - 4096)
    (PV0 : 0 < pv)
    (PV8 : pv mod 8 = 0)
    (PVM : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
    (PVA : id (pv + 112 <= lo \/ sp <= pv))
    (PI : AddrA.img_hi <= pv)
    (S0 : 0 < S)
    (S8 : S mod 8 = 0)
    (SM : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
    (SST : id (S + 7176 <= lo \/ sp <= S))
    (SI : AddrA.img_hi <= S)
    (SPV : id (pv + 112 <= S \/ S + 7176 <= pv))
    (LI : AddrA.img_hi <= lo)
    (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
    (RSTK : rng RNG (sp - 144 - 4096) (144 + 4096))
    (RPV : rng RNG pv 112)
    (SVP : Z)
    (RPVS : rng RNG SVP 14)
    (RS : rng RNG S 7176)
    (SVS : Z)
    (RSS : rng RNG SVS 897)
    (m0 : word -> option byte)
    (MI : mem_inv psegs m0)
    (RT : RtCellsA.rt_cellsA m)
    (SSTK : Z)
    (SZ0 : u8ro psegs m0 SSTK (repeat (Z_to_bv 8 0) 512))
    (SZP : u8ro psegs m0 SVP (repeat (Z_to_bv 8 0) 14))
    (AW : id (Callee6a.asan_win m (pv + 40) 16))
    (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897))
    (ZA : 0 < zah < 2 ^ 64)
    (ZF : 0 < zfh < 2 ^ 64)
    (ZFE : zfh mod 2 = 0)
    (MR : 16180 <= mode <= 16211)
    (WR : - 2 ^ 31 <= w < 2 ^ 31)
    (WBR : 0 <= wb < 2 ^ 32)
    (WBW : W <> 0 -> wb < 2 ^ 31)
    (WWR : 0 <= W < 2 ^ 64)
    (KB : ~ ir2_ok w -> forall (m' : word -> option byte) (a1 a2 a3 a4 a5 a6 a7 : word), munch [(sp + -80, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo sp -> Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs)))
    (KG : ir2_ok w -> W = 0 \/ wb = ir2_bits w -> forall (m' : word -> option byte) (a1 a2 a3 a4 a5 a6 a7 : word), munch [(sp + -80, sp); (S + 16, S + 24); (S + 64, S + 72)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo sp -> air2A_cells m' sp pv S tin tout msg zah zfh opq dt adl mode last (ir2_wrap w) hd fl dm tot head hold bits lc dc nx sane back (ir2_wrap w) (ir2_bits w) (ir2_bits w) wsz whv wnx W -> evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 A_IR) fc None m' (seg_rom psegs)))
    (KW : ir2_ok w -> W <> 0 -> wb <> ir2_bits w -> forall (m' : word -> option byte) (jk : list byte) (a2 a3 a4 a5 a6 a7 : word), munch [(sp + -80, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo (sp + -80) -> air2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 -> air2A_cells m' sp pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back rqw rqb wb wsz whv wnx W -> evtF psegs RNG Q (MS (mkR (Z_to_bv 64 A_IR2_RA_ZF) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 68)) (Z_to_bv 64 (S + 88)) (Z_to_bv 64 opq) (Z_to_bv 64 W) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 SHB) (Z_to_bv 64 S) (Z_to_bv 64 (ir2_wrap w)) (Z_to_bv 64 (shadow_of (S + 88))) (Z_to_bv 64 (ir2_bits w)) (Z_to_bv 64 pv) x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 zfh) fc None m' (seg_rom psegs)))
    (LO0 : 0 <= lo)
    (SPR : 0 <= sp <= 2 ^ 47)
    (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47)
    (SR : 0 < S /\ S + 7176 <= 2 ^ 47)
    (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    (SVSB : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296)
    (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14)
    (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897)
    (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512)
    (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880))
    (ESVS : id (SVS = Z.shiftr S 3 + 2147450880))
    (MU1 : munch [(sp + -80, sp)] m m0)
    (MU2 : munch [(sp + -80, sp); (S + 16, S + 24); (S + 64, S + 72)] m m0)
    (WM : wmono psegs m m0)
    (NSTK : Z.of_nat (nshz (sp - 144 - 4096) 4096) = 512)
    (SKB1 : 2147450880 <= SSTK)
    (SKB2 : SSTK + 512 <= 17594333495296)
    (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat)
    (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096)))
    (ST : stk psegs m0 lo (sp + -80))
    (junk : list byte)
    (FR : rw_cells psegs m0 (sp + -80) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 (firstn 64 (firstn 72 junk))))))))); C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
    (TI : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 tin)])
    (TOZS : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 tout); C8 (Z_to_bv 64 msg); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq); C4 (Z_to_bv 64 dt)])
    (AD : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 adl)])
    (RQW : rw_cells psegs m0 (S + 20) [C4 (Z_to_bv 64 rqw)])
    (RQB : rw_cells psegs m0 (S + 64) [C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 wb); C4 (Z_to_bv 64 wsz); C4 (Z_to_bv 64 whv); C4 (Z_to_bv 64 wnx)])
    (WIN : rw_cells psegs m0 (S + 88) [C8 (Z_to_bv 64 W)])
    (SB1 : rw_cells psegs m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 last); C4 (Z_to_bv 64 wrap)])
    (SB2 : rw_cells psegs m0 (S + 24) [C4 (Z_to_bv 64 hd); C4 (Z_to_bv 64 fl); C4 (Z_to_bv 64 dm)])
    (SB3 : rw_cells psegs m0 (S + 48) [C8 (Z_to_bv 64 tot); C8 (Z_to_bv 64 head)])
    (SB4 : rw_cells psegs m0 (S + 96) [C8 (Z_to_bv 64 hold); C4 (Z_to_bv 64 bits)])
    (SB5 : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)])
    (SB6 : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)])
    (SB7 : rw_cells psegs m0 (S + 7160) [C4 (Z_to_bv 64 sane); C4 (Z_to_bv 64 back)]),
  evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (Z_to_bv 64 (SVP + 9))) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 w)) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 31)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some x21) TEmpty) (Some (Z_to_bv 64 (pv + 56))) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVP + 7))) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some x20) TEmpty) (Some (Z_to_bv 64 (pv + 72))) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (sp + -80))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x30) TEmpty))))) F (if bv_lts (Z_to_bv 64 w) (Z_to_bv 64 0) then Z_to_bv 64 (AddrA.f_inflateReset2 + 0xfc) else Z_to_bv 64 (AddrA.f_inflateReset2 + 0xe0)) fc None m0 (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S w Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back rqw rqb wb wsz whv wnx W x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI SPV LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 MI RT SSTK SZ0 SZP AW SZS ZA ZF ZFE MR WR WBR WBW WWR KB KG KW LO0 SPR PVR SR SVPB SVSB HN14 HN897 HN512 ESVP ESVS MU1 MU2 WM NSTK SKB1 SKB2 N512 ESSTK ST junk FR TI TOZS AD RQW RQB WIN SB1 SB2 SB3 SB4 SB5 SB6 SB7.
  let p0 := eval vm_compute in (AddrA.f_inflateReset2 + 0xfc) in change (AddrA.f_inflateReset2 + 0xfc) with p0.
  let p1 := eval vm_compute in (AddrA.f_inflateReset2 + 0xe0) in change (AddrA.f_inflateReset2 + 0xe0) with p1.
  (*               speed edition (                  ,     ENGINE-QED; proof only): the nothing-to-free path below is
     proved ONCE here, as PNX, at its pc [a1115] (memory, registers and cells as the six goals that reach it have them;
     the decode and the window check store nothing). Its six goals ([PN, PN, OTHER] x3 below) differ only in a4 and in
     which window fact they hold (W = 0 or wb = ir2_bits w); each is closed by PNX, so the walk of that path is in the
     proof term once instead of six times (the entry Qed was 5.5 s user). The steps are          's per-goal steps. *)
  let pn := eval vm_compute in (AddrA.f_inflateReset2 + 0x198) in
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
  assert (PNX : forall r14 : word, ir2_ok w -> 0 <= ir2_bits w <= 15 -> W = 0 \/ wb = ir2_bits w ->
     evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (Z_to_bv 64 (SVP + 9))) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 (ir2_bits w))) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 31)) TEmpty) (Some (Z_to_bv 64 (S + 88))) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVS + 11))) TEmpty) (Some (Z_to_bv 64 W)) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVP + 7))) TEmpty) (Some (Z_to_bv 64 (S + 68))) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (Z_to_bv 64 (ir2_wrap w))) TEmpty) (Some (Z_to_bv 64 (pv + 72))) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (sp + -80))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some r14) (TNode TEmpty (Some x30) TEmpty)))))
       F (Z_to_bv 64 pn) fc None mc (seg_rom psegs)))
  end.
  { intros r14 OKW BR KWD.
    clear MU1. clear KB KW.   (*                this path ends in KG only; the other continuations are big terms every
                                  store walks (memory zstep-store-cost-continuations) *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (munch_refl [(S + 16, S + 24); (S + 64, S + 72)] mc) as MUP; pose proof (wmono_refl psegs mc) as WMP end.
    hide TI. hide TOZS. hide AD. hide WIN. hide SB2. hide SB3. hide SB4. hide SB5. hide SB6. hide SB7.
    hide FR.   (*                the frame too (its nested firstn junk), re-carried with the others below *)
    (* add a2,s3,16 ; srl ; add ; lb shadow(S + 16) ; bnez ; sw s4 -> wrap *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2.
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    unhide SM. unhide SST. unhide SPV.
    (*               (     margin): the stack's and the z_stream's shadow bytes are untouched by the four stores; hidden
       across them and re-carried once after them (the first store was 1.99 s user, 92% of it the cell transports) *)
    hide SZ0. hide SZP.
    zstep.
    (* add a2,s3,20 ; srl ; add ; lb shadow(S + 20) ; bnez ; sw s4 -> reqwrap *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 20) 2. sh_rd SZS 2.
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    zstep.
    (* srl a2,s0,3 ; add ; lb shadow(S + 68) ; bnez ; sw a1 -> wbits *)
    zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8.
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    zstep.
    (* add a2,s3,64 ; srl ; add ; lb shadow(S + 64) ; bnez ; sw a1 -> reqbits *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 64) 8. sh_rd SZS 8.
    zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    zstep.
    retr1 TI MUP WMP. retr1 TOZS MUP WMP. retr1 AD MUP WMP. retr1 WIN MUP WMP. retr1 SB2 MUP WMP. retr1 SB3 MUP WMP.
    retr1 SB4 MUP WMP. retr1 SB5 MUP WMP. retr1 SB6 MUP WMP. retr1 SB7 MUP WMP. retr1 FR MUP WMP.
    unhide SZ0. unfold u8ro in SZ0. eapply bytes_at_transport in SZ0;
      [| exact MUP | rewrite ?repeat_length; cbn [disjoint_from length]; repeat split; try exact I; lia].
    unhide SZP. unfold u8ro in SZP. eapply bytes_at_transport in SZP;
      [| exact MUP | rewrite ?repeat_length; cbn [disjoint_from length]; repeat split; try exact I; lia].
    clear MUP WMP. hide SM. hide SST. hide SPV.
    (* the 9 restores ; add sp,sp,80 ; j inflateReset: Kgo *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST sp. zstep.
    replace (sp + -80 + 80) with sp by lia.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
      eapply KG; [ exact OKW | exact KWD | exact MU2 | exact WM | exact MI
                 | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU2; cbn [outside]; unhide PVM; unhide SM;
                   repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia
                 | exact ST | ] end.
    (* the cells handed on: A_irStmt.airA's, re-folded *)
    lazymatch type of MI with mem_inv _ ?mf =>
      unfold air2A_cells, airA_cells;
      refine (conj _ (conj TI (conj TOZS (conj AD (conj _ (conj _ (conj _ (conj RQW (conj RQB (conj WIN _))))))))));
      [ unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; rewrite N512; unfold id in ESSTK; rewrite <- ESSTK; exact SZ0
      | unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
        unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP
      | unhide AW; exact (A_uwbodyF.asan_win_wmono m mf (pv + 40) 16 AW WM)
      | unfold airk_state0; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); assumption
      | unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS ]
    end. }
  let pc := eval vm_compute in (AddrA.f_inflateReset2 + 0x118) in
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
  (*               speed edition: everything after the decode's three accepted leaves meet at [a1115] (they differ only
     in a3 / a4), proved ONCE as MRG: the window check, the free path to the zfree hook (KW), and the nothing-to-free
     path (by PNX) *)
  assert (MRG : forall r13 r14 : word, ir2_ok w -> 0 <= ir2_bits w <= 15 ->
     evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (Z_to_bv 64 (SVP + 9))) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 (ir2_bits w))) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 31)) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some x21) TEmpty) (Some r13) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVP + 7))) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (Z_to_bv 64 (ir2_wrap w))) TEmpty) (Some (Z_to_bv 64 (pv + 72))) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (sp + -80))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some r14) (TNode TEmpty (Some x30) TEmpty)))))
       F (Z_to_bv 64 pc) fc None mc (seg_rom psegs)))
  end.
  { intros r13 r14 OKW BR.
    (* ALL THREE at [a1115]. add s1,s3,88 ; srl s5 ; add s5 ; lbu shadow(S + 88) ; bnez ; ld a3 = window ; add s0,s3,68 ;
       beqz a3 *)
    all: (zstep; zstep; zstep; sh_atx ESVS SVS S (S + 88) 11; sh_rd SZS 11; zstep; zstep; if_false; zstep; zstep; zstep;
          lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KWZ; zify_cond KWZ end).
    (* window <> NULL ([a1115]): srl a4,s0,3 ; add ; lb shadow(S + 68) ; bnez ; lw a4 = wbits ; beq a4,a1 *)
    all: let pw := eval vm_compute in (AddrA.f_inflateReset2 + 0x138) in
         lazymatch goal with
         | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pw) _ _ _ _) =>
             zstep; zstep; sh_atx ESVS SVS S (S + 68) 8; sh_rd SZS 8; zstep; rewrite ?(sxb_small 0) by lia;
             zstep; if_false; zstep; zstep;
             lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KWB; zify_cond KWB end
         | _ => idtac
         end.
    all: try (rewrite (sx32_small wb) in KWB by (pose proof (WBW KWZ); lia)).
    (* wbits differ ([a1115]): lbu shadow(pv + 72) via a5 ; bnez ; mv s6,a1 ; add a1,a0,80 ; srl ; add ; lbu shadow(pv + 80) ;
       bnez ; mv s7,a0 ; ld a2 = zfree ; ld a0 = opaque ; mv a1,a3 ; jalr a2: KW *)
    all: let pd := eval vm_compute in (AddrA.f_inflateReset2 + 0x150) in
         lazymatch goal with
         | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pd) _ _ _ _) =>
             sh_rd SZP 9; zstep; zstep; if_false; zstep; zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10;
             zstep; zstep; if_false; zstep; zstep; zstep; zstep; zstep;
             replace (ret_pc (Z_to_bv 64 zfh)) with (Z_to_bv 64 zfh) by (symmetry; apply ret_pc_even; [lia| exact ZFE]);
             replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880)
               by (pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]);
             lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
               eapply KW; [ exact OKW | exact KWZ | lia | exact MU1 | exact WM | exact MI
                          | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU1; cbn [outside]; repeat split;
                            try exact I; lia
                          | exact ST | unfold air2A_frame; exact FR | ] end
         | _ => idtac
         end.
    (* nothing to free ([a1115]): add a2,s3,16 ; srl ; add ; lb shadow(S + 16) ; bnez ; sw s4 -> wrap ; zlib 1.4:
       add a2,s3,20 ; srl ; add ; lb shadow(S + 20) ; bnez ; sw s4 -> reqwrap ; srl a2,s0,3 ; add ; lb shadow(S + 68) ;
       bnez ; sw a1 -> wbits ; zlib 1.4: add a2,s3,64 ; srl ; add ; lb shadow(S + 64) ; bnez ; sw a1 -> reqbits ; the 9
       restores ; add sp,sp,80 ; j inflateReset: Kgo *)
    (*                speed (                    , l.287-315 of the base): the block below, one step per sentence on the
       evtF goals; first a check that every evtF goal is at the block's pc, so the guard picks exactly its goals *)
    all: let pn := eval vm_compute in (AddrA.f_inflateReset2 + 0x198) in lazymatch goal with | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pn) _ _ _ _) => idtac | |- evtF _ _ _ _ => fail "guard_split: an evtF goal off the block pc" | _ => idtac end.
    (*               speed edition: the six nothing-to-free goals, each by PNX (proved once above, before the decode);
       the guard above checked that every evtF goal is at its pc *)
    all: lazymatch goal with
         | |- evtF _ _ _ _ =>
             first [ eapply PNX; [exact OKW | exact BR | left; exact KWZ]
                   | eapply PNX; [exact OKW | exact BR | right; exact KWB] ]
         | _ => idtac
         end.
    (* the cells handed on: A_irStmt.airA's, re-folded *)
    all: lazymatch type of MI with mem_inv _ ?mf =>
           unfold air2A_cells, airA_cells;
           refine (conj _ (conj TI (conj TOZS (conj AD (conj _ (conj _ (conj _ (conj RQW (conj RQB (conj WIN _))))))))));
           [ unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; rewrite N512; unfold id in ESSTK; rewrite <- ESSTK; exact SZ0
           | unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
             unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP
           | unhide AW; exact (A_uwbodyF.asan_win_wmono m mf (pv + 40) 16 AW WM)
           | unfold airk_state0; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); assumption
           | unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
             unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS ]
         end.
  }
  (* THE windowBits DECODE: three accepted leaves end at [a1115] with s4 = ir2_wrap w and a1 = ir2_bits w; the four
     refused leaves take the error return *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KN; zify_cond KN end.
  (* w < 0: li a3,-15 ; bltu a1,a3 *)
  1: (assert (WN : w < 0) by (clear - KN WR; Z.div_mod_to_equations; lia); clear KN; zstep; zstep;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K15; zify_cond K15 end).
  (* w < -15: refused *)
  1: (assert (NOK : ~ ir2_ok w) by (apply ir2_neg_bad; [exact WN| left; clear - K15 WN WR; Z.div_mod_to_equations; lia]);
      ir2_bad FR ST KB NOK MU1 WM MI RT m sp).
  (* -15 <= w < 0: li s4,0 ; negw a1,a1 ; and a3,a1,-8 ; li a4,8 ; bne a3,a4 *)
  1: (assert (W15 : -15 <= w) by (clear - K15 WN WR; Z.div_mod_to_equations; lia); clear K15;
      assert (EB : ir2_bits w = - w) by (unfold ir2_bits; rewrite (proj2 (Z.ltb_lt w 0)) by lia; reflexivity);
      zstep;
      replace (Z_to_bv 64 0) with (Z_to_bv 64 (ir2_wrap w))
        by (unfold ir2_wrap; rewrite (proj2 (Z.ltb_lt w 0)) by lia; reflexivity);
      zstep; rewrite (negw_small w) by lia; rewrite <- EB;
      zstep; zstep; zstep;
      rewrite ?(Z.mod_small (ir2_bits w)) by lia; rewrite (land_m8u (ir2_bits w)) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KB8; zify_cond KB8 end).
  (* -w < 8: refused *)
  1: (assert (NOK : ~ ir2_ok w) by (apply ir2_neg_bad; [exact WN| right; clear - KB8 WN W15 EB; Z.div_mod_to_equations; lia]);
      ir2_bad FR ST KB NOK MU1 WM MI RT m sp).
  (* 8 <= -w: accepted *)
  1: (assert (OKW : ir2_ok w) by (split; [lia| right; clear - KB8 WN W15 EB; Z.div_mod_to_equations; lia]);
      assert (BR : 0 <= ir2_bits w <= 15) by lia; clear KB8 EB W15 WN).
  (* w >= 0: li a3,48 ; srlw s4,a1,4 ; bgeu a1,a3 *)
  2: (assert (WP : 0 <= w) by (clear - KN WR; Z.div_mod_to_equations; lia); clear KN;
      zstep; zstep; zstep; rewrite (srlw4 w) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K48; zify_cond K48 end).
  (* w >= 48: add s4,5 ; bnez a1 ; and a3,a1,-8 ; li a4,8 ; bne a3,a4 (taken): refused *)
  2: (pose proof (ir2_big_bad w K48) as NOK;
      zstep; zstep; brF_t KZ; clear KZ; zstep; zstep; zstep;
      brF_t_by KB8 ltac:(rewrite ?(Z.mod_small w) in KB8 by lia; rewrite ?(land_m8u w) in KB8 by lia;
                         clear - KB8 K48 WR; Z.div_mod_to_equations; lia);
      clear KB8; ir2_bad FR ST KB NOK MU1 WM MI RT m sp).
  (* w < 48: and a1,a1,15 ; add s4,5 ; bnez a1 *)
  2: (assert (EB : ir2_bits w = Z.land w 15)
        by (unfold ir2_bits; rewrite (proj2 (Z.ltb_ge w 0)), (proj2 (Z.ltb_lt w 48)) by lia; reflexivity);
      assert (EW : ir2_wrap w = Z.shiftr w 4 + 5) by (unfold ir2_wrap; rewrite (proj2 (Z.ltb_ge w 0)) by lia; reflexivity);
      assert (BR : 0 <= ir2_bits w <= 15) by (rewrite EB, land_15; pose proof (Z.mod_pos_bound w 16 ltac:(lia)); lia);
      zstep; rewrite <- EB; zstep; rewrite <- EW; zstep;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KZ; zify_cond KZ end).
  (* bits <> 0: and a3,a1,-8 ; li a4,8 ; bne a3,a4 *)
  2: (zstep; zstep; zstep; rewrite ?(Z.mod_small (ir2_bits w)) by lia; rewrite (land_m8u (ir2_bits w)) by lia;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KB8; zify_cond KB8 end).
  (* bits in 1 .. 7: refused *)
  2: (assert (NOK : ~ ir2_ok w)
        by (intros [_ [OK2|OK2]]; clear - OK2 KZ KB8 BR; Z.div_mod_to_equations; lia);
      ir2_bad FR ST KB NOK MU1 WM MI RT m sp).
  (* bits in 8 .. 15: accepted (falls through to [a1115]) *)
  2: (assert (OKW : ir2_ok w) by (split; [lia| right; clear - KZ KB8 BR; Z.div_mod_to_equations; lia]);
      clear KZ KB8 EB EW K48 WP).
  (* bits = 0: j [a1115]; accepted *)
  3: (assert (OKW : ir2_ok w) by (split; [lia| left; clear - KZ BR; Z.div_mod_to_equations; lia]);
      clear KZ EB EW K48 WP; zstep).
  (*               speed edition: the three accepted leaves meet at [a1115] (registers equal but a3 / a4); each is closed
     by MRG, proved once above (the window check, the free path, the nothing-to-free path by PNX) *)
  all: eapply MRG; [exact OKW | exact BR].
Qed.

Lemma air2A_enter_ok : air2A_enter.
Proof.
  unfold air2A_enter.
  intros RNG F fc sp lo pv S w Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane
    back rqw rqb wb wsz whv wnx W
    x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT CELLS ZA ZF ZFE MR WR WBR WBW WWR KB KG KW.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (SZ0 & TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IR2 in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 80, sp)] m) as MU1.
  pose proof (munch_refl [(sp - 80, sp); (S + 16, S + 24); (S + 64, S + 72)] m) as MU2.
  pose proof (wmono_refl psegs m) as WM.
  hide AW.
  (* the stack-window shadow inflateReset reads (A_irStmt: below its 144-byte frame), as an atom SSTK with its 512
     bytes *)
  destruct (shStkF 144 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  set (SSTK := shadow_of (sp - 144 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))) by reflexivity. clearbody SSTK. clear ESTK.
  (* PROLOGUE: the frame, the 9 saves (apart from the strm and the state), beqz a0 *)
  zstep. carve_frame 80%nat ST.
  hide TI. hide TOZS. hide AD. hide RQW. hide RQB. hide WIN. hide SB1. hide SB2. hide SB3. hide SB4. hide SB5. hide SB6. hide SB7.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  retr1 TI MU1 WM. retr1 TOZS MU1 WM. retr1 AD MU1 WM. retr1 RQW MU1 WM. retr1 RQB MU1 WM. retr1 WIN MU1 WM.
  retr1 SB1 MU1 WM. retr1 SB2 MU1 WM. retr1 SB3 MU1 WM. retr1 SB4 MU1 WM. retr1 SB5 MU1 WM. retr1 SB6 MU1 WM. retr1 SB7 MU1 WM.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. brF_f K0. clear K0.
  (* inflateStateCheck. auipc ; ld GOT ; ld s2 = SHB ; add a2,a0,64 ; srl a3 ; add a3 ; lbu shadow(pv + 64) ; bnez ;
     ld zalloc ; beqz *)
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* add a2,a0,72 ; srl a5 ; add ; lbu shadow(pv + 72) ; bnez ; ld zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* add a3,a0,56 ; srl a6 ; add ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* srl a7,a4,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; bne a7,a0 *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  (* add a4,a4,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw mode ; lui ; addi ; addw ; li 31 ; bltu *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.
  (* lbu a4,0(a6) (shadow(pv + 56) again) ; bnez ; ld s3 = state ; bltz a1 *)
  zstep. zstep. if_false. zstep. zstep.
  exact (air2A_enter_tail RNG F fc sp lo pv S w Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back rqw rqb wb wsz whv wnx W x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI SPV LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 MI RT SSTK SZ0 SZP AW SZS ZA ZF ZFE MR WR WBR WBW WWR KB KG KW LO0 SPR PVR SR SVPB SVSB HN14 HN897 HN512 ESVP ESVS MU1 MU2 WM NSTK SKB1 SKB2 N512 ESSTK ST junk FR TI TOZS AD RQW RQB WIN SB1 SB2 SB3 SB4 SB5 SB6 SB7).
Qed.

Lemma air2A_zf_ok : air2A_zf.
Proof.
  unfold air2A_zf.
  intros RNG F fc sp lo pv S w Q m jk tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx
    sane back rqw rqb wb wsz whv wnx W x1 x8 x9 x18 x19 x20 x21 x22 x23
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT FR CELLS OKW WR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (SZ0 & TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  unfold air2A_frame in FR.
  unfold A_IR2_RA_ZF in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 80, sp); (S + 16, S + 24); (S + 64, S + 72); (S + 88, S + 96)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  hide AW.
  destruct (shStkF 144 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  set (SSTK := shadow_of (sp - 144 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))) by reflexivity. clearbody SSTK. clear ESTK.
  (* lbu shadow(S + 88) via s5 ; bnez ; sd zero -> window ; mv a0,s7 ; mv a1,s6 *)
  sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11. zstep. zstep. if_false.
  unhide SM. unhide SST. unhide SPV. zstep. zstep. zstep.
  (* add a2,s3,16 ; srl ; add ; lb shadow(S + 16) ; bnez ; sw s4 -> wrap *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  (* zlib 1.4: add a2,s3,20 ; srl ; add ; lb shadow(S + 20) ; bnez ; sw s4 -> reqwrap *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 20) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  (* srl a2,s0,3 ; add ; lb shadow(S + 68) ; bnez ; sw a1 -> wbits *)
  zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  (* zlib 1.4: add a2,s3,64 ; srl ; add ; lb shadow(S + 64) ; bnez ; sw a1 -> reqbits *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 64) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  hide SM. hide SST. hide SPV.
  (* the 9 restores ; add sp,sp,80 ; j inflateReset *)
  do 10 zstep. release_frame FR ST sp. zstep.
  replace (sp - 80 + 80) with sp by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    eapply K; [ exact MU | exact WM | exact MI
              | apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU; cbn [outside];
                unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SI S0; lia
              | exact ST | ] end.
  unfold air2A_cells, airA_cells.
  refine (conj _ (conj TI (conj TOZS (conj AD (conj _ (conj _ (conj _ (conj RQW (conj RQB (conj WIN _)))))))))).
  - unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; rewrite N512; unfold id in ESSTK;
    rewrite <- ESSTK; exact SZ0.
  - unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
    unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP.
  - unhide AW. lazymatch goal with |- _ ?mf _ _ => exact (A_uwbodyF.asan_win_wmono m mf (pv + 40) 16 AW WM) end.
  - unfold airk_state0; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); assumption.
  - unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
    unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS.
Qed.
End Walk.
