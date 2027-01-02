(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    r2 ((a)): W5BR/AI/ZAr_rtzallocV, NEW: the V-class rt_zalloc contract at B's harness calls,
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
   trivial trace.                        from my W5BR/AI/ZAr_rtzalloc_ch          (the 3-way merge of B's
   W5BR/A/ZAr_rtzalloc b0901ff0 with A's W5AR/AI/ZAr_rtzalloc_ch), taking OURS (B) on both code blocks: at B the
   window allocation reaches rt_zalloc with s0 = 1, so A's chain premise cannot hold there. *)
(* W5BR twin (       ,           ;           s1 (a)):                       MERGE3 from ZAr_rtzalloc.v md5                                 , A_D ZAr_rtzalloc.v md5                                 , A_R ZAr_rtzalloc_ch.v md5                                  *)
(* W5BR B carry, first pass (mmap-port           ,                     ): W5AR/A/ZAr_rtzalloc.v md5                                  *)
(** * W5AR.A.ZAr_rtzalloc — the round trip's rt_zalloc (       ) as a malloc-shaped CPS contract on the ASan image
      (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), step 3)

    Every allocation zlib makes on a round-trip stream is [strm->zalloc(opaque, items, size)] = rt_zalloc, which
    computes n = items * size (1 when 0), calls malloc (       ) from         (return        ) inside a 16-byte frame,
    and returns the pointer (its NULL arm aborts; the credit model's malloc never takes it).  [rtzalloc_proof] composes
              's ZL2W/UA_rt_alloc segments (rta_zalloc_s1_proof, rta_zalloc_s2_proof) with RT_iface's
    [malloc_contract] into W5A RT_iface's own [malloc_post] at rt_zalloc's caller: a caller walks to rt_zalloc's entry
    and continues exactly as gzio's walks continue after zcalloc's malloc.
    Premises beyond malloc's: the 16-byte frame below sp ([lo + RT_STACK + 16 <= sp]), the frame-pointer chain
    stopping at once ([s0 < sp - 16]: deflateInit2_ keeps strm + 48 there), and [RAZ : In         ALLOC_RAS]
    (a section hypothesis: RT_iface's ALLOC_RAS is still gzio's list;             's fix, booked by the    at       ,
    makes it a computation).  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS ubsan_halts.Lib.Arr ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB Core.ZL2W.U_rt_zalloc
  AsanUbsan.ZL2W.UB_rt_alloc.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(**         r2: B's ALLOC_RAS holds rt_zalloc's malloc return         (W5B/A/RT_iface l.86-89) *)
Lemma RAZ_zB : In 0x85474 ALLOC_RAS.
Proof. unfold ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). Qed.

Section ZAL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MAL : malloc_contractV_gen RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem rtzalloc_proofV :
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  vmgrow_stable PMc -> mat_stable PMc ->
  1 <= n <= 0x8000000 -> U_rt_zalloc.rt_zalloc_n a1 a2 = n -> tp = Z_to_bv 64 0x5fd150 ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  (*         r2: OURS' trivial-trace premise (B: the harness calls reach rt_zalloc with s0 = 1) *)
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> lo + RT_STACK + 16 <= bv_unsigned sp ->
  bv_unsigned s0 < bv_unsigned sp - 16 ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc RtImageB.rtb_zalloc_entry m)))
            (malloc_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).
Proof.
  intros until lo. intros FDO MST HN HZN HTP LIVB CRED ART0 MI0 COK LOR S0L.
  intros T c Hc Hk.
  pose proof COK as (STK0 & LOW & LRT & SPT & SPA). pose proof STK0 as (LO0 & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  remember (bv_unsigned sp) as sp_ eqn:Esp.
  assert (ESP : sp = wz sp_) by (rewrite Esp; symmetry; apply Z_to_bv_bv_unsigned).
  unfold RT_STACK, USTACK_TOP in *.
  (* rt_zalloc to its malloc call *)
  pose proof (UB_rt_alloc.rtb_zalloc_s1_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m lo ltac:(rewrite <- Esp; exact STK0) ltac:(rewrite <- Esp; lia) MI0) as W.
  unfold entry_st in Hc.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (a1' & a2' & jk & m1 & -> & FR1 & STK1 & MU1 & WM1 & MI1) & Hc1'). clear Hc1.
  rewrite <- Esp in FR1, STK1, MU1.
  assert (WC1 : wclient [(sp_ - 16, sp_)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  pose proof (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1 WC1) as ART1.
  assert (EU16 : bv_unsigned (wz (sp_ - 16)) = sp_ - 16) by (apply unsigned_lit; lia).
  (* malloc *)
  eapply (cps_realizes asegs _ _ T c1).
  { apply (MAL Σ PMc (wz UB_rt_alloc.rtb_zalloc_ret1) (wz (sp_ - 16)) gp tp t0 t1 t2 s0 s1 (wz (U_rt_zalloc.rt_zalloc_n a1 a2)) a1' a2'
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 n lo FDO MST).
    - exact HN.
    - rewrite HZN. reflexivity.
    - exact HTP.
    - exact LIVB.
    - exact CRED.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU16. split; [exact STK1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA. Z.div_mod_to_equations. lia.
    (*         r2: OURS' unwind (B's W5BR/A/ZAr_rtzalloc l.87-88), with RAZ by computation *)
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU16; lia].
      rewrite unsigned_lit by (unfold UB_rt_alloc.rtb_zalloc_ret1; lia). exact RAZ_zB. }
  { rewrite <- Esp in Hc1'. unfold entry_st, UB_rt_alloc.rtb_zalloc_ret1, RtImageB.rtb_malloc, e_malloc in *. exact Hc1'. }
  clear Hc1'. intros c2 (Σ1 & p & Hc2 & LV1 & FRS1 & SP1 & VSH1 & CR1 & P0 & P16 & PT).
  destruct (ASTA_unpack RT Σ1 _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WR2 & ACC2) & Hc2'). clear Hc2.
  destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
  rewrite EU16 in ST2, PRES2.
  rewrite (ret_pc_even UB_rt_alloc.rtb_zalloc_ret1) in Hc2' by (unfold UB_rt_alloc.rtb_zalloc_ret1; lia).
  assert (FR2 : rw_cells asegs m2 (sp_ - 16) [CB 8 jk; C8 ra]).
  { assert (KEEP2 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ - 16) x) -> agree_on P m1 m2)
      by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES2 HP)).
    apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). apply KEEP2. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    left. unfold USTACK_TOP in *. lia. }
  (* rt_zalloc's return *)
  pose proof (UB_rt_alloc.rtb_zalloc_s2_proof (wz UB_rt_alloc.rtb_zalloc_ret1) (wz (sp_ - 16)) gp tp u0 u1 u2 s0 s1 (wz p)
                b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 ra jk F2 fc m2 lo
                ltac:(rewrite EU16; exact ST2) ltac:(rewrite EU16; lia) ltac:(rewrite EU16; exact FR2)
                ltac:(unfold USTACK_TOP in PT; rewrite unsigned_lit by lia; lia) MI2) as W.
  walk_cps W c2 Hc2' Σ1 MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ c3 Hc3) as (ms3 & (-> & ST3) & Hc3'). clear Hc3.
  rewrite EU16 in ST3. replace (sp_ - 16 + 16) with sp_ in ST3 by lia.
  apply Hk. exists Σ1, p. split.
  - eapply ASTA_conseq; [exact Hc3'|]. intros ms <-. rewrite <- Esp.
    exists m2. split.
    { unfold ret_st. do 15 eexists. rewrite EU16. replace (sp_ - 16 + 16) with sp_ by lia. rewrite <- ESP. reflexivity. }
    split; [split; [exact ART2| split; [exact MI2| split; [exact (wmono_trans _ _ _ _ WM1 WM2)| exact ST3]]]|].
    split; [| split; [exact WR2| exact ACC2]].
    intros a Ha.
    rewrite (PRES2 a) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
    apply MU1. pose proof (aclient_low RT AF Σ m sp_ lo _ ART0 LOW Ha) as AL. cbn [outside]. split; [lia| exact I].
  - split; [exact LV1|]. split; [exact FRS1|]. split; [exact SP1|]. split; [exact VSH1|]. split; [exact CR1|].
    split; [exact P0|]. split; [exact P16| exact PT].
Qed.

End ZAL.
