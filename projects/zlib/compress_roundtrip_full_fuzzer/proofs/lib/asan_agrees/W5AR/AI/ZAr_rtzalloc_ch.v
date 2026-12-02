(* TWIN at the round-trip allocator words, e3 V class (pc-inflate                        ): from                         md5                                 ; global table                    (3 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(** * W5A.A.ZAr_rtzalloc_ch — mmap-port W5AR/A/ZAr_rtzalloc.rtzalloc_proof with the unwinder chain CONTINUED (pc-inflate,
                ,           s1, catch 10 fix (T): the window allocation inside inflate, which calls rt_zalloc from a frame
      whose s0 is the frame pointer of inflate, so the trace is         then the caller frames, e.g. [       ;        ]).
      rtzalloc_proof_ch = rtzalloc_proof with its one-frame premise (s0 < sp - 16, and RAZ) replaced by the chain premise
      [exists ras, In (        :: ras) SITE_TRACES /\\ ras <> [] /\\ uw_chain USTACK_TOP m sp s0 ras]; rt_zalloc keeps s0
      (no frame record), so the chain at malloc is the same chain lowered to sp - 16 (ZA_ikit.uw_chain_lower / _agree).
      Generated from the c14 text by                      NEW. The source header follows.
    (mmap-port) the round trip's rt_zalloc (       ) as a malloc-shaped CPS contract on the ASan image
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS Arr Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA U_rt_zalloc UA_rt_alloc.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ZAL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MAL : malloc_contractV_gen RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem rtzalloc_proof_ch :
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  vmgrow_stable PMc -> mat_stable PMc ->
  1 <= n <= 0x8000000 -> U_rt_zalloc.rt_zalloc_n a1 a2 = n -> tp = Z_to_bv 64 0x5fa550 ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> lo + RT_STACK + 16 <= bv_unsigned sp ->
  (exists ras, In (UA_rt_alloc.rta_zalloc_ret1 :: ras) SITE_TRACES /\ ras <> [] /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras) ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc RtImageA.rta_zalloc_entry m)))
            (malloc_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m).
Proof.
  intros until lo. intros FDO MST HN HZN HTP LIVB CRED ART0 MI0 COK LOR CHP.
  intros T c Hc Hk.
  pose proof COK as (STK0 & LOW & LRT & SPT & SPA). pose proof STK0 as (LO0 & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  remember (bv_unsigned sp) as sp_ eqn:Esp.
  assert (ESP : sp = wz sp_) by (rewrite Esp; symmetry; apply Z_to_bv_bv_unsigned).
  unfold RT_STACK, USTACK_TOP in *.
  (* rt_zalloc to its malloc call *)
  pose proof (UA_rt_alloc.rta_zalloc_s1_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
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
  { apply (MAL Σ PMc (wz UA_rt_alloc.rta_zalloc_ret1) (wz (sp_ - 16)) gp tp t0 t1 t2 s0 s1 (wz (U_rt_zalloc.rt_zalloc_n a1 a2)) a1' a2'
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
    - destruct CHP as (ras & INT & NE & CH). exists ras. split; [rewrite unsigned_lit by (unfold UA_rt_alloc.rta_zalloc_ret1; lia); exact INT|].
      rewrite EU16. try rewrite <- Esp in CH. destruct ras as [|r ras']; [exfalso; apply NE; reflexivity|].
      apply (uw_chain_lower _ m1 r ras' sp_); [| lia].
      apply (uw_chain_agree _ m m1 (r :: ras') sp_ (bv_unsigned s0) CH); [lia| lia|].
      intros a Ha. apply MU1. unfold wa. rewrite unsigned_lit by lia. cbn [outside]. split; [lia| exact I]. }
  { rewrite <- Esp in Hc1'. unfold entry_st, UA_rt_alloc.rta_zalloc_ret1, RtImageA.rta_malloc, e_malloc in *. exact Hc1'. }
  clear Hc1'. intros c2 (Σ1 & p & Hc2 & LV1 & FRS1 & SP1 & VSH1 & CR1 & P0 & P16 & PT).
  destruct (ASTA_unpack RT Σ1 _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WR2 & ACC2) & Hc2'). clear Hc2.
  destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
  rewrite EU16 in ST2, PRES2.
  rewrite (ret_pc_even UA_rt_alloc.rta_zalloc_ret1) in Hc2' by (unfold UA_rt_alloc.rta_zalloc_ret1; lia).
  assert (FR2 : rw_cells asegs m2 (sp_ - 16) [CB 8 jk; C8 ra]).
  { assert (KEEP2 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ - 16) x) -> agree_on P m1 m2)
      by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES2 HP)).
    apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). apply KEEP2. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    left. unfold USTACK_TOP in *. lia. }
  (* rt_zalloc's return *)
  pose proof (UA_rt_alloc.rta_zalloc_s2_proof (wz UA_rt_alloc.rta_zalloc_ret1) (wz (sp_ - 16)) gp tp u0 u1 u2 s0 s1 (wz p)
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
