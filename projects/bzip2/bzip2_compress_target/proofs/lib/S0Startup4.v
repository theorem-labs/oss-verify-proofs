(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the start-up over the launch input ProcInput, the CONFIG_RSEQ flag and the new auxv). *)
(* Modified by Theorem Labs, 2026-11: its comments call the build cluster by its name. *)
(* [comment removed for export] *)

From Stdlib Require Lia. Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.bzip2.bzip2_compress_target.images Require Import Plain.
From OSSVerify.Proofs.bzip2.bzip2_compress_target.lib Require Import
  StartupTac ArgvEnv RefLayout StartupRnd S0Img S0StartupDefs
  S0_code_1337c_1378c S0_code_1ed68_1f620 S0_code_1f620_20620 S0_code_256f4_26728 S0_code_26728_26f04.
(* [comment removed for export] *)
From OSSVerify.Proofs.bzip2.bzip2_compress_target.lib Require WalkHideSt.
Import WalkHideSt.OptIn.
Import ListNotations.
From OSSVerify.Proofs.bzip2.bzip2_compress_target.lib Require NatLitLia.
Local Ltac Lia.lia ::= NatLitLia.lia_natlit_goal.   (* [comment removed for export] *)
Open Scope bv_scope.

(* [comment removed for export] *)
From OSSVerify.Proofs.bzip2.bzip2_compress_target.lib.Lib Require Import CpsOpen.

Abbreviation SEGS := Plain.M.loaded_segments.
Abbreviation RPH := Plain.M.phdrs.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section P.
  Variable v : VaSize.
  Variable inp : ProcInput.
  Variable mbase : word.
  Variable entry : word.
  Variable sp0 brk : word.
  Variable Jb : word -> option byte.   (* [comment removed for export] *)
  Variable rnd : EntryDraw.
  Local Notation av := (in_argv inp) (only parsing).
  Local Notation ev := (in_envp inp) (only parsing).
  Local Notation uid := (in_uid inp) (only parsing).
  Local Notation hw := (in_hwcap inp) (only parsing).
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis Hvl : valid_launch inp.
  Hypothesis Hlau : entry_launch_ok_va v (mkEntry sp0 brk mbase rnd) inp.
  Hypothesis Hlo : (0x7fff80000000 <= bv_unsigned sp0)%Z.
  Hypothesis Hhi : (bv_unsigned sp0 <= 0x800000000000)%Z.
  Hypothesis Hal : (bv_unsigned sp0 mod 16 = 0)%Z.

  Local Notation CM := (cmem sp0 (wrap_mem inp mbase RPH entry sp0 rnd)) (only parsing).

  (* LPS 08b1429: read a slot of [J_aux]: unfold it and split on the rseq flag ([J_rseq]). *)
  Ltac uJb := unfold J_aux, J_rseq, J_lsm, aux_base; destruct (kb_rseq (in_kernel inp)); cbv iota.

  Lemma Hsp_lo' : (sp_window_lo <= bv_unsigned sp0)%Z. Proof. exact Hlo. Qed.
  Lemma Hsp_hi' : (bv_unsigned sp0 <= sp_window_hi)%Z. Proof. exact Hhi. Qed.
  Lemma len_av : (1 <= Z.of_nat (length av) <= 1024)%Z.
  Proof. destruct Hva as [[H1 H2] _]. lia. Qed.
  Lemma len_ev : (Z.of_nat (length ev) <= 256)%Z.
  Proof. destruct Hve as [H1 _]. lia. Qed.

  Lemma rnd_bounds :
    (bv_unsigned sp0 <= bv_unsigned (rnd_w inp sp0))%Z
    /\ (bv_unsigned (rnd_w inp sp0) + 16 < 2^64)%Z
    /\ (bv_unsigned (rnd_w inp sp0) mod 8 = 0)%Z.
  Proof.
    assert (RF := rnd_facts SEGS v inp mbase RPH entry sp0 brk rnd).
    repeat match type of RF with ?P -> _ =>
      specialize (RF ltac:(first [exact Hva | exact Hve | exact Hvl | exact Hlau | exact Hsp_lo' | exact Hsp_hi' | exact Hal])) end.
    cps_destruct RF as (A & B & C & D & _).
    unfold rnd_w. repeat split; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma rd_rnd : forall J D j n, (j + n <= 16)%nat ->
    rdn SEGS (CM J D) (Z_to_bv 64 (bv_unsigned (rnd_w inp sp0) + Z.of_nat j)) n = Some (rnd_bytes rnd j n).
  Proof.
    intros J D j n Hjn.
    assert (RF := rnd_facts SEGS v inp mbase RPH entry sp0 brk rnd).
    repeat match type of RF with ?P -> _ =>
      specialize (RF ltac:(first [exact Hva | exact Hve | exact Hvl | exact Hlau | exact Hsp_lo' | exact Hsp_hi' | exact Hal])) end.
    cps_destruct RF as (A & B & C & D' & E).
    unfold rnd_w. rewrite rdn_cmem_above by (unorm; lia).
    rewrite rdn_wrap_stack_above by (unorm; lia). apply E. exact Hjn.
  Qed.

  Lemma rdn_addr : forall segs m (a a' : word) n (r : option (list byte)),
    rdn segs m a' n = r -> a = a' -> rdn segs m a n = r.
  Proof. intros; subst; reflexivity. Qed.

  Ltac RD_RND j n :=
    eapply rdn_addr; [apply (rd_rnd _ _ j n); cbn; lia
                     | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; first [reflexivity | symmetry; apply at_self | f_equal; lia] ].

  (* [comment removed for export] *)
  Ltac ANDI_RND :=
    let RB := ident:(RB) in gres; pin; imm_norm;
    apply v_andi_3_aligned;
    cps_pose rnd_bounds as (_ & _ & RB); unorm;
    first [ rewrite <- (Z.mod_mod_divide _ 8 4) by (exists 2%Z; reflexivity); rewrite RB; reflexivity
          | exact RB | lia ].

  Lemma slli_argc : v_slli (argc_w inp) 3 = Z_to_bv 64 (8 * Z.of_nat (length av)).
  Proof.
    pose proof len_av. unfold argc_w, v_slli. rewrite (u_argcN inp Hva).
    f_equal. rewrite Z.shiftl_mul_pow2 by lia. change (2^3)%Z with 8%Z. lia.
  Qed.

  (* [comment removed for export] *)
  Ltac RD_CANARY :=
    rewrite rdn_cmem_data by region_side;
    apply (rdn_canary SEGS _ 371024 rnd); lia.

  (* [comment removed for export] *)
  Lemma fin_c6 : forall G, bwd SEGS G -> forall regs rom (s1v tid : word),
    wfJ sp0 Jb ->
    getr regs 2 = Z_to_bv 64 (bv_unsigned sp0 - 416) ->
    getr regs 3 = Z_to_bv 64 67584 ->
    getr regs 4 = Z_to_bv 64 239328 ->
    getr regs 19 = Z_to_bv 64 0 ->
    getr regs 20 = Z_to_bv 64 0 ->
    getr regs 21 = Z_to_bv 64 0 ->
    getr regs 22 = Z_to_bv 64 0 ->
    getr regs 23 = Z_to_bv 64 0 ->
    getr regs 24 = Z_to_bv 64 0 ->
    getr regs 25 = Z_to_bv 64 0 ->
    getr regs 26 = Z_to_bv 64 0 ->
    getr regs 27 = Z_to_bv 64 0 ->
    (forall regs',
        getr regs' 2 = (Z_to_bv 64 (bv_unsigned sp0 - 416)) ->
        getr regs' 3 = (Z_to_bv 64 67584) ->
        getr regs' 4 = (Z_to_bv 64 239328) ->
        getr regs' 19 = (Z_to_bv 64 0) ->
        getr regs' 20 = (Z_to_bv 64 0) ->
        getr regs' 21 = (Z_to_bv 64 0) ->
        getr regs' 22 = (Z_to_bv 64 0) ->
        getr regs' 23 = (Z_to_bv 64 0) ->
        getr regs' 24 = (Z_to_bv 64 0) ->
        getr regs' 25 = (Z_to_bv 64 0) ->
        getr regs' 26 = (Z_to_bv 64 0) ->
        getr regs' 27 = (Z_to_bv 64 0) ->
        regs_agree (fun r => In r [1; 2; 10; 11; 12; 13; 14; 15]%list) regs regs' ->
        G (mkst regs' (0x1ef80 : word) (CM (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126840))) (Z_to_bv 64 (bv_unsigned sp0 - 432)) (word_to_le_bytes 8 ((pn_w inp rnd)))) (Z_to_bv 64 (bv_unsigned sp0 - 440)) (word_to_le_bytes 8 (s1v))) (Z_to_bv 64 (bv_unsigned sp0 - 448)) (word_to_le_bytes 8 (Z_to_bv 64 371056))) (Z_to_bv 64 (bv_unsigned sp0 - 456)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 464)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 472)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126848))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (D_libc inp sp0 rnd) (Z_to_bv 64 370440) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370456) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370448) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 371080) (word_to_le_bytes 8 (Z_to_bv 64 224))) (Z_to_bv 64 371088) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 239344) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 239320) (word_to_le_bytes 8 (Z_to_bv 64 239344))) (Z_to_bv 64 239128) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 371056) ([Z_to_bv 8 1])) (Z_to_bv 64 239168) (word_to_le_bytes 4 (Z_to_bv 64 2))) (Z_to_bv 64 239160) (word_to_le_bytes 4 (tid))) (Z_to_bv 64 239280) (word_to_le_bytes 8 (Z_to_bv 64 371112))) (Z_to_bv 64 239248) (word_to_le_bytes 8 (Z_to_bv 64 239248))) (Z_to_bv 64 239136) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239144) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239152) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 371024) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 0 4)))))) (Z_to_bv 64 371028) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 4 4)))))) (Z_to_bv 64 371025) ([Z_to_bv 8 0])) (Z_to_bv 64 239312) (word_to_le_bytes 8 ((canary_w rnd))))) rom)) ->
    G (mkst regs (0x1ef78 : word) (CM (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126840))) (Z_to_bv 64 (bv_unsigned sp0 - 432)) (word_to_le_bytes 8 ((pn_w inp rnd)))) (Z_to_bv 64 (bv_unsigned sp0 - 440)) (word_to_le_bytes 8 (s1v))) (Z_to_bv 64 (bv_unsigned sp0 - 448)) (word_to_le_bytes 8 (Z_to_bv 64 371056))) (Z_to_bv 64 (bv_unsigned sp0 - 456)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 464)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 472)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (D_libc inp sp0 rnd) (Z_to_bv 64 370440) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370456) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370448) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 371080) (word_to_le_bytes 8 (Z_to_bv 64 224))) (Z_to_bv 64 371088) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 239344) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 239320) (word_to_le_bytes 8 (Z_to_bv 64 239344))) (Z_to_bv 64 239128) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 371056) ([Z_to_bv 8 1])) (Z_to_bv 64 239168) (word_to_le_bytes 4 (Z_to_bv 64 2))) (Z_to_bv 64 239160) (word_to_le_bytes 4 (tid))) (Z_to_bv 64 239280) (word_to_le_bytes 8 (Z_to_bv 64 371112))) (Z_to_bv 64 239248) (word_to_le_bytes 8 (Z_to_bv 64 239248))) (Z_to_bv 64 239136) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239144) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239152) (word_to_le_bytes 8 (Z_to_bv 64 0)))) rom).
  Proof.
    intros G HG regs rom s1v tid HJ H2 H3 H4 H19 H20 H21 H22 H23 H24 H25 H26 H27 Hk.
    pose proof len_av as Hlen. pose proof len_ev as Hlev. cps_pose rnd_bounds as (Hr1 & Hr2 & Hr3). pose proof (u64_range tid) as Htid.
    pose proof (u64_range uid) as Huid. pose proof (u64_range hw) as Hhw.
    (* LPS 08b1429 (coturn RefStartup3/4's build-cluster-verified shape): [J_aux] ends in the rseq layer
       [J_rseq], an [if] on [kb_rseq]; it stays folded, stores into the window use [HJA], and a read
       of a slot inside it is split on the flag and read in each layout ([uJb]). *)
    assert (HJA : wfJ sp0 (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)))
      by (unfold J_aux, J_rseq, J_lsm; destruct (kb_rseq (in_kernel inp)); cbv iota; repeat apply wfJ_wbytes; exact HJ).
    unfold D_libc, argv_w in *.
    eapply HG.
    { ld_step F_1ee7c D_1ee7c (word_to_le_bytes 8 ((rnd_w inp sp0))) ((rnd_w inp sp0)) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      sn F_1ee80 D_1ee80.  (* [comment removed for export] *)
      sv F_1f5d0 D_1f5d0 (Z_to_bv 64 (bv_unsigned sp0 - 432)).  (* [comment removed for export] *)
      stw F_1f5d4 D_1f5d4 (Z_to_bv 64 (bv_unsigned sp0 - 424)) (Z_to_bv 64 126848) ltac:(ok_win HJA).  (* [comment removed for export] *)
      stepb_ft F_1f5d8 D_1f5d8 ltac:(pin; apply c_eq_0_false; pose proof rnd_bounds; lia).  (* [comment removed for export] *)  (* [comment removed for export] *)
      sv F_1f5dc D_1f5dc ((rnd_w inp sp0)).  (* [comment removed for export] *)
      sn F_1f5e0 D_1f5e0.  (* [comment removed for export] *)
      ld_step F_1f5e4 D_1f5e4 (word_to_le_bytes 8 (Z_to_bv 64 371024)) (Z_to_bv 64 371024) ltac:(rd_img img_27fa8_8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      sn F_1f5e8 D_1f5e8.  (* [comment removed for export] *)
      sn F_1f5ec D_1f5ec.  (* [comment removed for export] *)
      stepiv F_26534 D_26534 (Z_to_bv 64 0) ltac:(ANDI_RND).  (* [comment removed for export] *)
      stepb_tk F_26538 D_26538 ltac:(pin; cond_compute).  (* [comment removed for export] *)
      sn F_26648 D_26648.  (* [comment removed for export] *)
      sn F_2664c D_2664c.  (* [comment removed for export] *)
      stepb_ft F_26650 D_26650 ltac:(pin; cond_compute).  (* [comment removed for export] *)
      sn F_26654 D_26654.  (* [comment removed for export] *)
      stepb_tk F_26658 D_26658 ltac:(pin; cond_compute).  (* [comment removed for export] *)
      sn F_26690 D_26690.  (* [comment removed for export] *)
      stepb_ft F_26694 D_26694 ltac:(pin; cond_compute).  (* [comment removed for export] *)
      ld_step F_26698 D_26698 (rnd_bytes rnd 0 4) (lew (rnd_bytes rnd 0 4)) ltac:(RD_RND 0%nat 4%nat) ltac:(apply lew_ok; rewrite length_rnd_bytes; lia).  (* [comment removed for export] *)
      ld_step F_2669c D_2669c (rnd_bytes rnd 4 4) (lew (rnd_bytes rnd 4 4)) ltac:(RD_RND 4%nat 4%nat) ltac:(apply lew_ok; rewrite length_rnd_bytes; lia).  (* [comment removed for export] *)
      stw F_266a0 D_266a0 (Z_to_bv 64 371024) ((v_lw (lew (rnd_bytes rnd 0 4)))) ltac:(ok_data).  (* [comment removed for export] *)
      stw F_266a4 D_266a4 (Z_to_bv 64 371028) ((v_lw (lew (rnd_bytes rnd 4 4)))) ltac:(ok_data).  (* [comment removed for export] *)
      sn F_266a8 D_266a8.  (* [comment removed for export] *)
      sv F_266ac D_266ac (Z_to_bv 64 (bv_unsigned (rnd_w inp sp0) + 8)).  (* [comment removed for export] *)
      sn F_266b0 D_266b0.  (* [comment removed for export] *)
      stepb_tk F_266b4 D_266b4 ltac:(pin; cond_compute).  (* [comment removed for export] *)
      sn F_268f4 D_268f4.  (* [comment removed for export] *)
      stepb_ft F_268f8 D_268f8 ltac:(pin; cond_compute).  (* [comment removed for export] *)
      sn F_268fc D_268fc.  (* [comment removed for export] *)
      stepb_ft F_26900 D_26900 ltac:(pin; cond_compute).  (* [comment removed for export] *)
      stepret F_26904 D_26904 (0x1f874 : word) ltac:(pin; first [reflexivity | bveq]).  (* [comment removed for export] *)
      sn F_1f5f0 D_1f5f0.  (* [comment removed for export] *)
      sn F_1f60c D_1f60c.  (* [comment removed for export] *)
      ld_step F_1f610 D_1f610 (word_to_le_bytes 8 (Z_to_bv 64 371024)) (Z_to_bv 64 371024) ltac:(rd_img img_27fa8_8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      stw F_1f614 D_1f614 (Z_to_bv 64 371025) (Z_to_bv 64 0) ltac:(ok_data).  (* [comment removed for export] *)
      ld_step F_1f618 D_1f618 (canary_bytes rnd) (canary_w rnd) ltac:(RD_CANARY) ltac:(apply canary_ok).  (* [comment removed for export] *)
      sn F_1f61c D_1f61c.  (* [comment removed for export] *)
      stw F_1f620 D_1f620 (Z_to_bv 64 239312) ((canary_w rnd)) ltac:(ok_data).  (* [comment removed for export] *)
      ld_step F_1f624 D_1f624 (word_to_le_bytes 8 (Z_to_bv 64 126848)) (Z_to_bv 64 126848) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      sv F_1f628 D_1f628 (Z_to_bv 64 (bv_unsigned sp0 - 416)).  (* [comment removed for export] *)
      stepret F_1f62c D_1f62c (0x1ef80 : word) ltac:(pin; first [reflexivity | bveq]).  (* [comment removed for export] *)
      apply mst_refl. }
    apply Hk; try (gres; pin; first [reflexivity | f_equal; lia | bveq]).
    ra_chain.
  Qed.

  (* [comment removed for export] *)
  Lemma fin_c7 : forall G, bwd SEGS G -> forall regs rom (s1v tid : word),
    wfJ sp0 Jb ->
    getr regs 2 = Z_to_bv 64 (bv_unsigned sp0 - 416) ->
    getr regs 3 = Z_to_bv 64 67584 ->
    getr regs 4 = Z_to_bv 64 239328 ->
    getr regs 19 = Z_to_bv 64 0 ->
    getr regs 20 = Z_to_bv 64 0 ->
    getr regs 21 = Z_to_bv 64 0 ->
    getr regs 22 = Z_to_bv 64 0 ->
    getr regs 23 = Z_to_bv 64 0 ->
    getr regs 24 = Z_to_bv 64 0 ->
    getr regs 25 = Z_to_bv 64 0 ->
    getr regs 26 = Z_to_bv 64 0 ->
    getr regs 27 = Z_to_bv 64 0 ->
    (forall regs',
        getr regs' 1 = (Z_to_bv 64 0) ->
        getr regs' 2 = (Z_to_bv 64 (bv_unsigned sp0 + 0)) ->
        getr regs' 3 = (Z_to_bv 64 67584) ->
        getr regs' 4 = (Z_to_bv 64 239328) ->
        getr regs' 8 = (Z_to_bv 64 0) ->
        getr regs' 9 = (Z_to_bv 64 0) ->
        getr regs' 10 = (Z_to_bv 64 79176) ->
        getr regs' 11 = ((argc_w inp)) ->
        getr regs' 12 = (Z_to_bv 64 (bv_unsigned sp0 + 8)) ->
        getr regs' 18 = (Z_to_bv 64 0) ->
        getr regs' 19 = (Z_to_bv 64 0) ->
        getr regs' 20 = (Z_to_bv 64 0) ->
        getr regs' 21 = (Z_to_bv 64 0) ->
        getr regs' 22 = (Z_to_bv 64 0) ->
        getr regs' 23 = (Z_to_bv 64 0) ->
        getr regs' 24 = (Z_to_bv 64 0) ->
        getr regs' 25 = (Z_to_bv 64 0) ->
        getr regs' 26 = (Z_to_bv 64 0) ->
        getr regs' 27 = (Z_to_bv 64 0) ->
        regs_agree (fun r => In r [1; 2; 6; 8; 9; 10; 11; 12; 18]%list) regs regs' ->
        G (mkst regs' (0x1f140 : word) (CM (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126840))) (Z_to_bv 64 (bv_unsigned sp0 - 432)) (word_to_le_bytes 8 ((pn_w inp rnd)))) (Z_to_bv 64 (bv_unsigned sp0 - 440)) (word_to_le_bytes 8 (s1v))) (Z_to_bv 64 (bv_unsigned sp0 - 448)) (word_to_le_bytes 8 (Z_to_bv 64 371056))) (Z_to_bv 64 (bv_unsigned sp0 - 456)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 464)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 472)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126848))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (D_libc inp sp0 rnd) (Z_to_bv 64 370440) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370456) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370448) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 371080) (word_to_le_bytes 8 (Z_to_bv 64 224))) (Z_to_bv 64 371088) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 239344) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 239320) (word_to_le_bytes 8 (Z_to_bv 64 239344))) (Z_to_bv 64 239128) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 371056) ([Z_to_bv 8 1])) (Z_to_bv 64 239168) (word_to_le_bytes 4 (Z_to_bv 64 2))) (Z_to_bv 64 239160) (word_to_le_bytes 4 (tid))) (Z_to_bv 64 239280) (word_to_le_bytes 8 (Z_to_bv 64 371112))) (Z_to_bv 64 239248) (word_to_le_bytes 8 (Z_to_bv 64 239248))) (Z_to_bv 64 239136) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239144) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239152) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 371024) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 0 4)))))) (Z_to_bv 64 371028) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 4 4)))))) (Z_to_bv 64 371025) ([Z_to_bv 8 0])) (Z_to_bv 64 239312) (word_to_le_bytes 8 ((canary_w rnd))))) rom)) ->
    G (mkst regs (0x1ef80 : word) (CM (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126840))) (Z_to_bv 64 (bv_unsigned sp0 - 432)) (word_to_le_bytes 8 ((pn_w inp rnd)))) (Z_to_bv 64 (bv_unsigned sp0 - 440)) (word_to_le_bytes 8 (s1v))) (Z_to_bv 64 (bv_unsigned sp0 - 448)) (word_to_le_bytes 8 (Z_to_bv 64 371056))) (Z_to_bv 64 (bv_unsigned sp0 - 456)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 464)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 472)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126848))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (D_libc inp sp0 rnd) (Z_to_bv 64 370440) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370456) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370448) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 371080) (word_to_le_bytes 8 (Z_to_bv 64 224))) (Z_to_bv 64 371088) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 239344) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 239320) (word_to_le_bytes 8 (Z_to_bv 64 239344))) (Z_to_bv 64 239128) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 371056) ([Z_to_bv 8 1])) (Z_to_bv 64 239168) (word_to_le_bytes 4 (Z_to_bv 64 2))) (Z_to_bv 64 239160) (word_to_le_bytes 4 (tid))) (Z_to_bv 64 239280) (word_to_le_bytes 8 (Z_to_bv 64 371112))) (Z_to_bv 64 239248) (word_to_le_bytes 8 (Z_to_bv 64 239248))) (Z_to_bv 64 239136) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239144) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239152) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 371024) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 0 4)))))) (Z_to_bv 64 371028) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 4 4)))))) (Z_to_bv 64 371025) ([Z_to_bv 8 0])) (Z_to_bv 64 239312) (word_to_le_bytes 8 ((canary_w rnd))))) rom).
  Proof.
    intros G HG regs rom s1v tid HJ H2 H3 H4 H19 H20 H21 H22 H23 H24 H25 H26 H27 Hk.
    pose proof len_av as Hlen. pose proof len_ev as Hlev. cps_pose rnd_bounds as (Hr1 & Hr2 & Hr3). pose proof (u64_range tid) as Htid.
    pose proof (u64_range uid) as Huid. pose proof (u64_range hw) as Hhw.
    (* LPS 08b1429 (coturn RefStartup3/4's build-cluster-verified shape): [J_aux] ends in the rseq layer
       [J_rseq], an [if] on [kb_rseq]; it stays folded, stores into the window use [HJA], and a read
       of a slot inside it is split on the flag and read in each layout ([uJb]). *)
    assert (HJA : wfJ sp0 (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)))
      by (unfold J_aux, J_rseq, J_lsm; destruct (kb_rseq (in_kernel inp)); cbv iota; repeat apply wfJ_wbytes; exact HJ).
    unfold D_libc, argv_w in *.
    eapply HG.
    { ld_step F_1ee84 D_1ee84 (word_to_le_bytes 8 (in_uid inp)) (in_uid inp) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1ee88 D_1ee88 (word_to_le_bytes 8 (in_uid inp)) (in_uid inp) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      stepb_ft F_1ee8c D_1ee8c ltac:(pin; apply c_eq_refl).  (* [comment removed for export] *)  (* [comment removed for export] *)
      (* LPS 08b1429: the auxv now carries AT_GID/AT_EGID (both [in_gid inp]) where the old stack read zeros *)
      ld_step F_1ee90 D_1ee90 (word_to_le_bytes 8 (in_gid inp)) (in_gid inp) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).
      ld_step F_1ee94 D_1ee94 (word_to_le_bytes 8 (in_gid inp)) (in_gid inp) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).
      stepb_ft F_1ee98 D_1ee98 ltac:(pin; apply c_eq_refl).
      ld_step F_1ee9c D_1ee9c (word_to_le_bytes 8 (Z_to_bv 64 0)) (Z_to_bv 64 0) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      stepb_tk F_1eea0 D_1eea0 ltac:(pin; cond_compute).  (* [comment removed for export] *)
      ld_step F_1ef80 D_1ef80 (word_to_le_bytes 8 (Z_to_bv 64 127252)) (Z_to_bv 64 127252) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1ef84 D_1ef84 (word_to_le_bytes 8 (Z_to_bv 64 (bv_unsigned sp0 + 8))) (Z_to_bv 64 (bv_unsigned sp0 + 8)) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1ef88 D_1ef88 (word_to_le_bytes 8 ((argc_w inp))) ((argc_w inp)) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1ef8c D_1ef8c (word_to_le_bytes 8 (Z_to_bv 64 79176)) (Z_to_bv 64 79176) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      sv F_1ef90 D_1ef90 (Z_to_bv 64 (bv_unsigned sp0 - 32)).  (* [comment removed for export] *)
      stepret F_1ef94 D_1ef94 (0x1f114 : word) ltac:(pin; first [reflexivity | bveq]).  (* [comment removed for export] *)
      sn F_1f018 D_1f018.  (* [comment removed for export] *)
      sn F_1f01c D_1f01c.  (* [comment removed for export] *)
      sn F_1f020 D_1f020.  (* [comment removed for export] *)
      sv F_1f024 D_1f024 ((argc_w inp)).  (* [comment removed for export] *)
      sv F_1f028 D_1f028 (Z_to_bv 64 (bv_unsigned sp0 + 8)).  (* [comment removed for export] *)
      ld_step F_1f02c D_1f02c (word_to_le_bytes 8 (Z_to_bv 64 0)) (Z_to_bv 64 0) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1f030 D_1f030 (word_to_le_bytes 8 (Z_to_bv 64 0)) (Z_to_bv 64 0) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1f034 D_1f034 (word_to_le_bytes 8 (Z_to_bv 64 0)) (Z_to_bv 64 0) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1f038 D_1f038 (word_to_le_bytes 8 (Z_to_bv 64 0)) (Z_to_bv 64 0) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      sv F_1f03c D_1f03c (Z_to_bv 64 (bv_unsigned sp0 + 0)).  (* [comment removed for export] *)
      stepret F_1f040 D_1f040 (0x1f140 : word) ltac:(pin; first [reflexivity | bveq]).  (* [comment removed for export] *)
      apply mst_refl. }
    apply Hk; try (gres; pin; first [reflexivity | f_equal; lia | bveq]).
    ra_chain.
  Qed.

  (* [comment removed for export] *)
  Lemma fin_c8 : forall G, bwd SEGS G -> forall regs rom (s1v tid : word),
    wfJ sp0 Jb ->
    getr regs 1 = Z_to_bv 64 0 ->
    getr regs 2 = Z_to_bv 64 (bv_unsigned sp0 + 0) ->
    getr regs 3 = Z_to_bv 64 67584 ->
    getr regs 4 = Z_to_bv 64 239328 ->
    getr regs 8 = Z_to_bv 64 0 ->
    getr regs 9 = Z_to_bv 64 0 ->
    getr regs 10 = Z_to_bv 64 79176 ->
    getr regs 11 = (argc_w inp) ->
    getr regs 12 = Z_to_bv 64 (bv_unsigned sp0 + 8) ->
    getr regs 18 = Z_to_bv 64 0 ->
    getr regs 19 = Z_to_bv 64 0 ->
    getr regs 20 = Z_to_bv 64 0 ->
    getr regs 21 = Z_to_bv 64 0 ->
    getr regs 22 = Z_to_bv 64 0 ->
    getr regs 23 = Z_to_bv 64 0 ->
    getr regs 24 = Z_to_bv 64 0 ->
    getr regs 25 = Z_to_bv 64 0 ->
    getr regs 26 = Z_to_bv 64 0 ->
    getr regs 27 = Z_to_bv 64 0 ->
    (forall regs',
        getr regs' 1 = (Z_to_bv 64 127172) ->
        getr regs' 2 = (Z_to_bv 64 (bv_unsigned sp0 - 80)) ->
        getr regs' 3 = (Z_to_bv 64 67584) ->
        getr regs' 4 = (Z_to_bv 64 239328) ->
        getr regs' 8 = (Z_to_bv 64 165328) ->
        getr regs' 9 = (Z_to_bv 64 165320) ->
        getr regs' 18 = (Z_to_bv 64 79176) ->
        getr regs' 19 = (Z_to_bv 64 (bv_unsigned sp0 + 16 + 8 * Z.of_nat (length av))) ->
        getr regs' 20 = (Z_to_bv 64 0) ->
        getr regs' 21 = (Z_to_bv 64 0) ->
        getr regs' 22 = (Z_to_bv 64 0) ->
        getr regs' 23 = (Z_to_bv 64 0) ->
        getr regs' 24 = (Z_to_bv 64 0) ->
        getr regs' 25 = (Z_to_bv 64 0) ->
        getr regs' 26 = (Z_to_bv 64 0) ->
        getr regs' 27 = (Z_to_bv 64 0) ->
        regs_agree (fun r => In r [1; 2; 8; 9; 10; 11; 18; 19]%list) regs regs' ->
        G (mkst regs' (0x13444 : word) (CM (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126840))) (Z_to_bv 64 (bv_unsigned sp0 - 432)) (word_to_le_bytes 8 ((pn_w inp rnd)))) (Z_to_bv 64 (bv_unsigned sp0 - 440)) (word_to_le_bytes 8 (s1v))) (Z_to_bv 64 (bv_unsigned sp0 - 448)) (word_to_le_bytes 8 (Z_to_bv 64 371056))) (Z_to_bv 64 (bv_unsigned sp0 - 456)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 464)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 472)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126848))) (Z_to_bv 64 (bv_unsigned sp0 - 8)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 16)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 24)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 32)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 40)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 56)) (word_to_le_bytes 8 (Z_to_bv 64 127348))) (Z_to_bv 64 (bv_unsigned sp0 - 64)) (word_to_le_bytes 8 (Z_to_bv 64 (bv_unsigned sp0 + 8)))) (Z_to_bv 64 (bv_unsigned sp0 - 72)) (word_to_le_bytes 8 ((argc_w inp)))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (D_libc inp sp0 rnd) (Z_to_bv 64 370440) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370456) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370448) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 371080) (word_to_le_bytes 8 (Z_to_bv 64 224))) (Z_to_bv 64 371088) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 239344) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 239320) (word_to_le_bytes 8 (Z_to_bv 64 239344))) (Z_to_bv 64 239128) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 371056) ([Z_to_bv 8 1])) (Z_to_bv 64 239168) (word_to_le_bytes 4 (Z_to_bv 64 2))) (Z_to_bv 64 239160) (word_to_le_bytes 4 (tid))) (Z_to_bv 64 239280) (word_to_le_bytes 8 (Z_to_bv 64 371112))) (Z_to_bv 64 239248) (word_to_le_bytes 8 (Z_to_bv 64 239248))) (Z_to_bv 64 239136) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239144) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239152) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 371024) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 0 4)))))) (Z_to_bv 64 371028) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 4 4)))))) (Z_to_bv 64 371025) ([Z_to_bv 8 0])) (Z_to_bv 64 239312) (word_to_le_bytes 8 ((canary_w rnd))))) rom)) ->
    G (mkst regs (0x1f140 : word) (CM (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126840))) (Z_to_bv 64 (bv_unsigned sp0 - 432)) (word_to_le_bytes 8 ((pn_w inp rnd)))) (Z_to_bv 64 (bv_unsigned sp0 - 440)) (word_to_le_bytes 8 (s1v))) (Z_to_bv 64 (bv_unsigned sp0 - 448)) (word_to_le_bytes 8 (Z_to_bv 64 371056))) (Z_to_bv 64 (bv_unsigned sp0 - 456)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 464)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 472)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126848))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (D_libc inp sp0 rnd) (Z_to_bv 64 370440) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370456) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370448) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 371080) (word_to_le_bytes 8 (Z_to_bv 64 224))) (Z_to_bv 64 371088) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 239344) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 239320) (word_to_le_bytes 8 (Z_to_bv 64 239344))) (Z_to_bv 64 239128) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 371056) ([Z_to_bv 8 1])) (Z_to_bv 64 239168) (word_to_le_bytes 4 (Z_to_bv 64 2))) (Z_to_bv 64 239160) (word_to_le_bytes 4 (tid))) (Z_to_bv 64 239280) (word_to_le_bytes 8 (Z_to_bv 64 371112))) (Z_to_bv 64 239248) (word_to_le_bytes 8 (Z_to_bv 64 239248))) (Z_to_bv 64 239136) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239144) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239152) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 371024) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 0 4)))))) (Z_to_bv 64 371028) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 4 4)))))) (Z_to_bv 64 371025) ([Z_to_bv 8 0])) (Z_to_bv 64 239312) (word_to_le_bytes 8 ((canary_w rnd))))) rom).
  Proof.
    intros G HG regs rom s1v tid HJ H1 H2 H3 H4 H8 H9 H10 H11 H12 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 Hk.
    pose proof len_av as Hlen. pose proof len_ev as Hlev. cps_pose rnd_bounds as (Hr1 & Hr2 & Hr3). pose proof (u64_range tid) as Htid.
    pose proof (u64_range uid) as Huid. pose proof (u64_range hw) as Hhw.
    (* LPS 08b1429 (coturn RefStartup3/4's build-cluster-verified shape): [J_aux] ends in the rseq layer
       [J_rseq], an [if] on [kb_rseq]; it stays folded, stores into the window use [HJA], and a read
       of a slot inside it is split on the flag and read in each layout ([uJb]). *)
    assert (HJA : wfJ sp0 (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)))
      by (unfold J_aux, J_rseq, J_lsm; destruct (kb_rseq (in_kernel inp)); cbv iota; repeat apply wfJ_wbytes; exact HJ).
    unfold D_libc, argv_w in *.
    eapply HG.
    { sv F_1f044 D_1f044 (Z_to_bv 64 (bv_unsigned sp0 - 48)).  (* [comment removed for export] *)
      stw F_1f048 D_1f048 (Z_to_bv 64 (bv_unsigned sp0 - 8)) (Z_to_bv 64 0) ltac:(ok_win HJA).  (* [comment removed for export] *)
      stw F_1f04c D_1f04c (Z_to_bv 64 (bv_unsigned sp0 - 16)) (Z_to_bv 64 0) ltac:(ok_win HJA).  (* [comment removed for export] *)
      stw F_1f050 D_1f050 (Z_to_bv 64 (bv_unsigned sp0 - 24)) (Z_to_bv 64 0) ltac:(ok_win HJA).  (* [comment removed for export] *)
      stw F_1f054 D_1f054 (Z_to_bv 64 (bv_unsigned sp0 - 32)) (Z_to_bv 64 0) ltac:(ok_win HJA).  (* [comment removed for export] *)
      stw F_1f058 D_1f058 (Z_to_bv 64 (bv_unsigned sp0 - 40)) (Z_to_bv 64 0) ltac:(ok_win HJA).  (* [comment removed for export] *)
      sv F_1f05c D_1f05c (Z_to_bv 64 (bv_unsigned sp0 + 8)).  (* [comment removed for export] *)
      sv F_1f060 D_1f060 ((argc_w inp)).  (* [comment removed for export] *)
      sn F_1f064 D_1f064.  (* [comment removed for export] *)
      stepiv F_1f068 D_1f068 (Z_to_bv 64 (8 * Z.of_nat (length av))) ltac:(gres; pin; imm_norm; apply slli_argc).  (* [comment removed for export] *)
      sv F_1f06c D_1f06c (Z_to_bv 64 (bv_unsigned sp0 + 8 + 8 * Z.of_nat (length av))).  (* [comment removed for export] *)
      sv F_1f070 D_1f070 (Z_to_bv 64 (bv_unsigned sp0 + 16 + 8 * Z.of_nat (length av))).  (* [comment removed for export] *)
      sn F_1f074 D_1f074.  (* [comment removed for export] *)
      sv F_1ef98 D_1ef98 (Z_to_bv 64 (bv_unsigned sp0 - 80)).  (* [comment removed for export] *)
      stw F_1ef9c D_1ef9c (Z_to_bv 64 (bv_unsigned sp0 - 56)) (Z_to_bv 64 127348) ltac:(ok_win HJA).  (* [comment removed for export] *)
      stw F_1efa0 D_1efa0 (Z_to_bv 64 (bv_unsigned sp0 - 64)) (Z_to_bv 64 (bv_unsigned sp0 + 8)) ltac:(ok_win HJA).  (* [comment removed for export] *)
      stw F_1efa4 D_1efa4 (Z_to_bv 64 (bv_unsigned sp0 - 72)) ((argc_w inp)) ltac:(ok_win HJA).  (* [comment removed for export] *)
      sn F_1efa8 D_1efa8.  (* [comment removed for export] *)
      stepret F_1ed68 D_1ed68 (0x1f0a8 : word) ltac:(pin; first [reflexivity | bveq]).  (* [comment removed for export] *)
      sn F_1efac D_1efac.  (* [comment removed for export] *)
      sn F_1efb0 D_1efb0.  (* [comment removed for export] *)
      ld_step F_1efb4 D_1efb4 (word_to_le_bytes 8 (Z_to_bv 64 165328)) (Z_to_bv 64 165328) ltac:(rd_img img_27f98_8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1efb8 D_1efb8 (word_to_le_bytes 8 (Z_to_bv 64 165320)) (Z_to_bv 64 165320) ltac:(rd_img img_27fa0_8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      stepb_ft F_1efbc D_1efbc ltac:(pin; cond_compute).  (* [comment removed for export] *)
      ld_step F_1efc0 D_1efc0 (word_to_le_bytes 8 (Z_to_bv 64 78916)) (Z_to_bv 64 78916) ltac:(rd_img img_27f08_8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      stepjr F_1efc4 D_1efc4 (0x13444 : word) ltac:(gres; pin; first [reflexivity | bveq]).  (* [comment removed for export] *)
      apply mst_refl. }
    apply Hk; try (gres; pin; first [reflexivity | f_equal; lia | bveq]).
    ra_chain.
  Qed.

  (* [comment removed for export] *)
  Lemma fin_c9 : forall G, bwd SEGS G -> forall regs rom (s1v tid : word),
    wfJ sp0 Jb ->
    getr regs 1 = Z_to_bv 64 127172 ->
    getr regs 2 = Z_to_bv 64 (bv_unsigned sp0 - 80) ->
    getr regs 3 = Z_to_bv 64 67584 ->
    getr regs 4 = Z_to_bv 64 239328 ->
    getr regs 8 = Z_to_bv 64 165328 ->
    getr regs 9 = Z_to_bv 64 165320 ->
    getr regs 18 = Z_to_bv 64 79176 ->
    getr regs 19 = Z_to_bv 64 (bv_unsigned sp0 + 16 + 8 * Z.of_nat (length av)) ->
    getr regs 20 = Z_to_bv 64 0 ->
    getr regs 21 = Z_to_bv 64 0 ->
    getr regs 22 = Z_to_bv 64 0 ->
    getr regs 23 = Z_to_bv 64 0 ->
    getr regs 24 = Z_to_bv 64 0 ->
    getr regs 25 = Z_to_bv 64 0 ->
    getr regs 26 = Z_to_bv 64 0 ->
    getr regs 27 = Z_to_bv 64 0 ->
    (forall regs',
        getr regs' 1 = (Z_to_bv 64 127364) ->
        getr regs' 2 = (Z_to_bv 64 (bv_unsigned sp0 - 48)) ->
        getr regs' 3 = (Z_to_bv 64 67584) ->
        getr regs' 4 = (Z_to_bv 64 239328) ->
        getr regs' 8 = (Z_to_bv 64 (bv_unsigned sp0 + 8)) ->
        getr regs' 9 = ((argc_w inp)) ->
        getr regs' 10 = ((argc_w inp)) ->
        getr regs' 11 = (Z_to_bv 64 (bv_unsigned sp0 + 8)) ->
        getr regs' 12 = (Z_to_bv 64 (bv_unsigned sp0 + 16 + 8 * Z.of_nat (length av))) ->
        getr regs' 18 = (Z_to_bv 64 79176) ->
        getr regs' 19 = (Z_to_bv 64 (bv_unsigned sp0 + 16 + 8 * Z.of_nat (length av))) ->
        getr regs' 20 = (Z_to_bv 64 0) ->
        getr regs' 21 = (Z_to_bv 64 0) ->
        getr regs' 22 = (Z_to_bv 64 0) ->
        getr regs' 23 = (Z_to_bv 64 0) ->
        getr regs' 24 = (Z_to_bv 64 0) ->
        getr regs' 25 = (Z_to_bv 64 0) ->
        getr regs' 26 = (Z_to_bv 64 0) ->
        getr regs' 27 = (Z_to_bv 64 0) ->
        regs_agree (fun r => In r [1; 2; 8; 9; 10; 11; 12]%list) regs regs' ->
        G (mkst regs' (0x13548 : word) (CM (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126840))) (Z_to_bv 64 (bv_unsigned sp0 - 432)) (word_to_le_bytes 8 ((pn_w inp rnd)))) (Z_to_bv 64 (bv_unsigned sp0 - 440)) (word_to_le_bytes 8 (s1v))) (Z_to_bv 64 (bv_unsigned sp0 - 448)) (word_to_le_bytes 8 (Z_to_bv 64 371056))) (Z_to_bv 64 (bv_unsigned sp0 - 456)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 464)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 472)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126848))) (Z_to_bv 64 (bv_unsigned sp0 - 8)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 16)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 24)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 32)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 40)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 56)) (word_to_le_bytes 8 (Z_to_bv 64 127348))) (Z_to_bv 64 (bv_unsigned sp0 - 64)) (word_to_le_bytes 8 (Z_to_bv 64 (bv_unsigned sp0 + 8)))) (Z_to_bv 64 (bv_unsigned sp0 - 72)) (word_to_le_bytes 8 ((argc_w inp)))) (Z_to_bv 64 (bv_unsigned sp0 - 88)) (word_to_le_bytes 8 (Z_to_bv 64 127172))) (Z_to_bv 64 (bv_unsigned sp0 - 96)) (word_to_le_bytes 8 (Z_to_bv 64 165328))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (D_libc inp sp0 rnd) (Z_to_bv 64 370440) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370456) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370448) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 371080) (word_to_le_bytes 8 (Z_to_bv 64 224))) (Z_to_bv 64 371088) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 239344) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 239320) (word_to_le_bytes 8 (Z_to_bv 64 239344))) (Z_to_bv 64 239128) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 371056) ([Z_to_bv 8 1])) (Z_to_bv 64 239168) (word_to_le_bytes 4 (Z_to_bv 64 2))) (Z_to_bv 64 239160) (word_to_le_bytes 4 (tid))) (Z_to_bv 64 239280) (word_to_le_bytes 8 (Z_to_bv 64 371112))) (Z_to_bv 64 239248) (word_to_le_bytes 8 (Z_to_bv 64 239248))) (Z_to_bv 64 239136) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239144) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239152) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 371024) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 0 4)))))) (Z_to_bv 64 371028) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 4 4)))))) (Z_to_bv 64 371025) ([Z_to_bv 8 0])) (Z_to_bv 64 239312) (word_to_le_bytes 8 ((canary_w rnd)))) (Z_to_bv 64 173456) ([Z_to_bv 8 1]))) rom)) ->
    G (mkst regs (0x13444 : word) (CM (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126840))) (Z_to_bv 64 (bv_unsigned sp0 - 432)) (word_to_le_bytes 8 ((pn_w inp rnd)))) (Z_to_bv 64 (bv_unsigned sp0 - 440)) (word_to_le_bytes 8 (s1v))) (Z_to_bv 64 (bv_unsigned sp0 - 448)) (word_to_le_bytes 8 (Z_to_bv 64 371056))) (Z_to_bv 64 (bv_unsigned sp0 - 456)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 464)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 472)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 126848))) (Z_to_bv 64 (bv_unsigned sp0 - 8)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 16)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 24)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 32)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 40)) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 (bv_unsigned sp0 - 56)) (word_to_le_bytes 8 (Z_to_bv 64 127348))) (Z_to_bv 64 (bv_unsigned sp0 - 64)) (word_to_le_bytes 8 (Z_to_bv 64 (bv_unsigned sp0 + 8)))) (Z_to_bv 64 (bv_unsigned sp0 - 72)) (word_to_le_bytes 8 ((argc_w inp)))) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (D_libc inp sp0 rnd) (Z_to_bv 64 370440) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370456) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 370448) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 371080) (word_to_le_bytes 8 (Z_to_bv 64 224))) (Z_to_bv 64 371088) (word_to_le_bytes 8 (Z_to_bv 64 8))) (Z_to_bv 64 239344) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 239320) (word_to_le_bytes 8 (Z_to_bv 64 239344))) (Z_to_bv 64 239128) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 371056) ([Z_to_bv 8 1])) (Z_to_bv 64 239168) (word_to_le_bytes 4 (Z_to_bv 64 2))) (Z_to_bv 64 239160) (word_to_le_bytes 4 (tid))) (Z_to_bv 64 239280) (word_to_le_bytes 8 (Z_to_bv 64 371112))) (Z_to_bv 64 239248) (word_to_le_bytes 8 (Z_to_bv 64 239248))) (Z_to_bv 64 239136) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239144) (word_to_le_bytes 8 (Z_to_bv 64 239128))) (Z_to_bv 64 239152) (word_to_le_bytes 8 (Z_to_bv 64 0))) (Z_to_bv 64 371024) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 0 4)))))) (Z_to_bv 64 371028) (word_to_le_bytes 4 ((v_lw (lew (rnd_bytes rnd 4 4)))))) (Z_to_bv 64 371025) ([Z_to_bv 8 0])) (Z_to_bv 64 239312) (word_to_le_bytes 8 ((canary_w rnd))))) rom).
  Proof.
    intros G HG regs rom s1v tid HJ H1 H2 H3 H4 H8 H9 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 Hk.
    pose proof len_av as Hlen. pose proof len_ev as Hlev. cps_pose rnd_bounds as (Hr1 & Hr2 & Hr3). pose proof (u64_range tid) as Htid.
    pose proof (u64_range uid) as Huid. pose proof (u64_range hw) as Hhw.
    (* LPS 08b1429 (coturn RefStartup3/4's build-cluster-verified shape): [J_aux] ends in the rseq layer
       [J_rseq], an [if] on [kb_rseq]; it stays folded, stores into the window use [HJA], and a read
       of a slot inside it is split on the flag and read in each layout ([uJb]). *)
    assert (HJA : wfJ sp0 (J_aux inp mbase entry sp0 rnd (J_lsm inp sp0 Jb)))
      by (unfold J_aux, J_rseq, J_lsm; destruct (kb_rseq (in_kernel inp)); cbv iota; repeat apply wfJ_wbytes; exact HJ).
    unfold D_libc, argv_w in *.
    eapply HG.
    { sv F_133c4 D_133c4 (Z_to_bv 64 (bv_unsigned sp0 - 96)).  (* [comment removed for export] *)
      stw F_133c8 D_133c8 (Z_to_bv 64 (bv_unsigned sp0 - 88)) (Z_to_bv 64 127172) ltac:(ok_win HJA).  (* [comment removed for export] *)
      stw F_133cc D_133cc (Z_to_bv 64 (bv_unsigned sp0 - 96)) (Z_to_bv 64 165328) ltac:(ok_win HJA).  (* [comment removed for export] *)
      sv F_133d0 D_133d0 (Z_to_bv 64 (bv_unsigned sp0 - 80)).  (* [comment removed for export] *)
      sn F_133d4 D_133d4.  (* [comment removed for export] *)
      sn F_133d8 D_133d8.  (* [comment removed for export] *)
      lb_step F_133dc D_133dc (Z_to_bv 8 0) ltac:(rd_img img_29ec0_1).  (* [comment removed for export] *)
      sn F_133e0 D_133e0.  (* [comment removed for export] *)
      stepb_tk F_133e4 D_133e4 ltac:(pin; cond_compute).  (* [comment removed for export] *)
      sn F_133f0 D_133f0.  (* [comment removed for export] *)
      sn F_133f4 D_133f4.  (* [comment removed for export] *)
      sn F_133f8 D_133f8.  (* [comment removed for export] *)
      stw F_133fc D_133fc (Z_to_bv 64 173456) (Z_to_bv 64 1) ltac:(ok_data).  (* [comment removed for export] *)
      sn F_13400 D_13400.  (* [comment removed for export] *)
      ld_step F_13404 D_13404 (word_to_le_bytes 8 (Z_to_bv 64 0)) (Z_to_bv 64 0) ltac:(rd_img img_27f48_8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      stepb_tk F_13408 D_13408 ltac:(pin; cond_compute).  (* [comment removed for export] *)
      ld_step F_13428 D_13428 (word_to_le_bytes 8 (Z_to_bv 64 127172)) (Z_to_bv 64 127172) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1342c D_1342c (word_to_le_bytes 8 (Z_to_bv 64 165328)) (Z_to_bv 64 165328) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      sv F_13430 D_13430 (Z_to_bv 64 (bv_unsigned sp0 - 80)).  (* [comment removed for export] *)
      stepret F_13434 D_13434 (0x1f0c4 : word) ltac:(pin; first [reflexivity | bveq]).  (* [comment removed for export] *)
      sn F_1efc8 D_1efc8.  (* [comment removed for export] *)
      stepb_ft F_1efcc D_1efcc ltac:(pin; cond_compute).  (* [comment removed for export] *)
      ld_step F_1efd0 D_1efd0 (word_to_le_bytes 8 (Z_to_bv 64 127348)) (Z_to_bv 64 127348) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1efd4 D_1efd4 (word_to_le_bytes 8 (Z_to_bv 64 (bv_unsigned sp0 + 8))) (Z_to_bv 64 (bv_unsigned sp0 + 8)) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      ld_step F_1efd8 D_1efd8 (word_to_le_bytes 8 ((argc_w inp))) ((argc_w inp)) ltac:(rewrite rdn_cmem_win by region_side; uJb; rd_hit8) ltac:(apply bytes_le_to_Z_8).  (* [comment removed for export] *)
      sv F_1efdc D_1efdc (Z_to_bv 64 (bv_unsigned sp0 - 48)).  (* [comment removed for export] *)
      stepret F_1efe0 D_1efe0 (0x1f174 : word) ltac:(pin; first [reflexivity | bveq]).  (* [comment removed for export] *)
      sv F_1f078 D_1f078 ((argc_w inp)).  (* [comment removed for export] *)
      sv F_1f07c D_1f07c (Z_to_bv 64 (bv_unsigned sp0 + 8)).  (* [comment removed for export] *)
      sv F_1f080 D_1f080 (Z_to_bv 64 (bv_unsigned sp0 + 16 + 8 * Z.of_nat (length av))).  (* [comment removed for export] *)
      stepjr F_1f084 D_1f084 (0x13548 : word) ltac:(gres; pin; first [reflexivity | bveq]).  (* [comment removed for export] *)
      apply mst_refl. }
    apply Hk; try (gres; pin; first [reflexivity | f_equal; lia | bveq]).
    ra_chain.
  Qed.

End P.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
