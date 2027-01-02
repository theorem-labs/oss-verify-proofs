(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*          (               )           , lps           the round trip's AsanNodesStartXInit,                 api
   tree's D17b/AS/AsanNodesStartXInit (          , md5         ): AsanNodesStartX is model-free now; this file
   discharges its argument-block hypotheses for AsanInit's SINV0 / argH0 from W5B/AS/AsanInitMem (the block's
   pieces) and AsanInit's facts. Changes from the donor: no vDSO tail parameter, no valid_hwcap hypothesis, SINV0's
   two clauses (e_str0 is linear in the initial variables), the round trip's imports. *)

(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec Core.CatExec
  ubsan_halts.GzW.S1.CatSim Core.SeqExec Core.StoreOk Asan.AS.ShapeAlg Asan.AS.SpinAlg Asan.AS.AgentLib Core.Hoare
  Asan.AS.RefLayout Asan.AS.ArgvEnv Asan.AS.StartupAux Asan.AS.AsanAcct Asan.AS.AsanAcctShape.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3
  Asan.AS.AxSymExec3Sound Asan.AS.AxSymRun3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanCore
  AsanUbsan.W5B.AS.AsanPlan AsanUbsan.W5B.AS.AsanPlanSound AsanUbsan.W5B.AS.AsanInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanNodesAux. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanStartLoops. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanNodesStartX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanCeil.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5A.AS.AsanInitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Mem ubsan_halts.Lib.Arr.
(* [comment removed for export] *)
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Notation uE := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.AS.AsanPlanSound.APS.uE.

Lemma flatten_hd : forall l : list (list byte), (0 < length l)%nat ->
  exists rest, flatten_strings l = (nth 0 l [] ++ [Z_to_bv 8 0]) ++ rest.
Proof. intros [|s l] H; [cbn in H; lia|]. exists (flatten_strings l). reflexivity. Qed.

(* feed H: discharge every leading non-dependent premise of H from the context *)
Ltac feed H := repeat match type of H with ?P -> _ => let h := fresh "hf" in assert (h : P) by assumption; specialize (H h); clear h end.

Lemma byte_at_slice : forall (s : list byte) j, (j <= length s)%nat ->
  firstn 1 (skipn j (s ++ [Z_to_bv 8 0])) = [byte_at s j].
Proof.
  intros s j Hj. unfold byte_at. apply firstn1_skipn_nth. rewrite app_length. cbn [length]. lia.
Qed.

Section GenericInit.
  (* [comment removed for export] *)
  Variable segs : list Segment.
  Variable VT : list Segment.   (*                      the run's tail (the vDSO pair) *)
  Hypothesis VT_nx : Forall (fun s => seg_executable s = false) VT.
  Variable A : atable.
  Variable ph : PhdrInfo.
  Hypothesis SEGS_wx : wx_segs_nowrap segs.
  Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment segs (bv_unsigned a) 1 = None.
  Hypothesis HULL_ok : hull_ok A.

  (* [comment removed for export] *)
  Variables we1 we2 we3 wp0 wp1 wp2 wp3 wp4 : bv 32.
  Hypothesis Xenv : 0 <= x_envscan A /\ x_envscan A + 12 < 2 ^ 64 /\ x_envscan_k A = x_envscan A + 12.
  Hypothesis Fe1 : fetch_word segs (Z_to_bv 64 (x_envscan A)) = Some we1.
  Hypothesis Fe2 : fetch_word segs (Z_to_bv 64 (x_envscan A + 4)) = Some we2.
  Hypothesis Fe3 : fetch_word segs (Z_to_bv 64 (x_envscan A + 8)) = Some we3.
  Hypothesis Ee : is_ecall we1 = false /\ is_ecall we2 = false /\ is_ecall we3 = false.
  Hypothesis De1 : decode_any we1 = Some (Load SZ8 true 10 9 0, 4%Z).
  Hypothesis De2 : decode_any we2 = Some (OpImm ALU_ADD 9 9 8, 4%Z).
  Hypothesis De3 : decode_any we3 = Some (Branch BC_NE 10 0 8184, 4%Z).
  Hypothesis Xpn : 8 <= x_pnscan A /\ x_pnscan A + 12 < 2 ^ 64 /\ x_pnscan_k A = x_pnscan A + 12.
  Hypothesis Fp0 : fetch_word segs (Z_to_bv 64 (x_pnscan A - 8)) = Some wp0.
  Hypothesis Fp1 : fetch_word segs (Z_to_bv 64 (x_pnscan A - 4)) = Some wp1.
  Hypothesis Fp2 : fetch_word segs (Z_to_bv 64 (x_pnscan A)) = Some wp2.
  Hypothesis Fp3 : fetch_word segs (Z_to_bv 64 (x_pnscan A + 4)) = Some wp3.
  Hypothesis Fp4 : fetch_word segs (Z_to_bv 64 (x_pnscan A + 8)) = Some wp4.
  Hypothesis Ep : is_ecall wp0 = false /\ is_ecall wp1 = false /\ is_ecall wp2 = false /\ is_ecall wp3 = false /\ is_ecall wp4 = false.
  Hypothesis Dp0 : decode_any wp0 = Some (Store SZ8 10 11 0, 4%Z).
  Hypothesis Dp1 : decode_any wp1 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
  Hypothesis Dp2 : decode_any wp2 = Some (Load SZ1 false 13 11 4095, 4%Z).
  Hypothesis Dp3 : decode_any wp3 = Some (Branch BC_EQ 13 12 8180, 4%Z).
  Hypothesis Dp4 : decode_any wp4 = Some (Branch BC_NE 13 0 8180, 4%Z).

  (* the launch: AsanInit's Section variables and hypotheses *)
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Variable FS0 : Fs.Fs.
  Hypothesis IMG : img_facts segs A ph.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk segs brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
  Hypothesis Huid : valid_id (in_uid inp).
  Local Notation argv := (in_argv inp).
  Local Notation envp := (in_envp inp).
  Local Notation execfn := (in_execfn inp).
  Local Notation top := (ed_top draw).
  Local Notation FULL := (FULL0 A ph sp mbase inp draw).

  (* [comment removed for export] *)
  Variable SINV : env -> (word -> option byte) -> Prop.
  Hypothesis SINV_SINV0 : forall E M, SINV E M -> SINV0 A ph sp brk0 mbase inp draw E M.
  Hypothesis SINV_frame : forall E M M', (forall a, argH0 sp inp draw E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  (* [comment removed for export] *)
  Variable nx0 : nat.
  Hypothesis Hnx0 : (NX0 <= nx0)%nat.
  Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

  Lemma argH0_agree_nx : forall E E' (a : word), env_agree nx0 E E' -> argH0 sp inp draw E a = argH0 sp inp draw E' a.
  Proof. intros E E' a [Hag Hb]. reflexivity. Qed.

  Lemma argH0_high_i : forall E (a : word), argH0 sp inp draw E a = true -> CEIL <= bv_unsigned a.
  Proof. intros E a H. eapply argH0_high; eassumption. Qed.

  Let usp := bv_unsigned sp.
  Let argc := Z.of_nat (length argv).
  Let envc := Z.of_nat (length envp).
  Let s0 := nth 0 argv [].
  Let SB := Asan.W5A.AS.AsanInitMem.str_base top argv envp execfn.
  Let EA := usp + 8 * argc + 16.
  Let EP := Asan.W5A.AS.AsanInitMem.envp_ptrs top argv envp execfn.
  Definition ep0 (k : nat) : word := nth k (Asan.W5A.AS.AsanInitMem.envp_ptrs (ed_top draw) (in_argv inp) (in_envp inp)
    (in_execfn inp)) (Z_to_bv 64 0).

  Lemma usp_b : 0x7fff80000000 <= usp <= 0x800000000000.
  Proof. destruct Hsp as (H1 & H2 & _). unfold usp, sp_window_lo, sp_window_hi in *. lia. Qed.
  Lemma len_ev_b : 0 <= envc <= 256.
  Proof. unfold envc. destruct Hve as [H _]. lia. Qed.
  Lemma len_av_b : 1 <= argc <= 1024.
  Proof. unfold argc. destruct Hva as [H _]. lia. Qed.
  Lemma L0_b : 0 <= Z.of_nat (length s0) <= 131071.
  Proof. unfold s0. pose proof (valid_argv_str_len argv 0 Hva ltac:(destruct Hva as [Hl _]; lia)). lia. Qed.
  Lemma SB_b : usp + 8 * argc + 8 * envc + 472 <= SB /\ SB + Z.of_nat (length s0) + 10 <= bv_unsigned top /\ bv_unsigned top <= 2 ^ 47.
  Proof.
    assert (S1 : usp + 8 * argc + 8 * envc + 472 <= SB).
    { pose proof (Asan.W5A.AS.AsanInitMem.str_base_ge (kb_rseq (in_kernel inp)) sp top argv envp execfn
                    (Asan.W5A.AS.AsanInitMem.geom_of_launch Sv48 inp sp brk0 mbase draw LOK)) as G.
      pose proof (Asan.W5A.AS.AsanInitMem.head_len_ge (kb_rseq (in_kernel inp)) argv envp) as HG.
      assert (HA : 432 <= Z.of_nat (auxv_size (kb_rseq (in_kernel inp))))
        by (unfold auxv_size, auxv_count; generalize (kb_rseq (in_kernel inp)); intros []; cbn; lia).
      unfold Asan.W5A.AS.AsanInitMem.argc, Asan.W5A.AS.AsanInitMem.envc in HG. unfold usp, argc, envc, SB. lia. }
    split; [exact S1|]. split.
    - eapply SB_hi; eassumption.
    - pose proof (Asan.W5A.AS.AsanInitMem.top_of_launch inp sp brk0 mbase draw LOK) as T. unfold sp_window_hi in T. lia.
  Qed.

  Lemma HEA_i : usp + 16 <= EA /\ EA + 8 * Z.of_nat (length envp) + 16 < 2 ^ 64.
  Proof. pose proof usp_b. pose proof len_ev_b. pose proof len_av_b. unfold EA, envc in *. lia. Qed.
  Lemma HSTR0_i : usp <= SB /\ SB + Z.of_nat (length s0) + 2 < 2 ^ 64.
  Proof. pose proof SB_b as (S1 & S2 & S3). pose proof len_av_b. pose proof len_ev_b. pose proof L0_b. lia. Qed.
  Lemma Hs0nz_i : ~ In (Z_to_bv 8 0) s0.
  Proof. unfold s0. exact (valid_argv_str_nz argv 0 Hva ltac:(destruct Hva as [Hl _]; lia)). Qed.
  Lemma Hep_i : forall k, (k < length envp)%nat -> bv_unsigned (ep0 k) <> 0.
  Proof.
    intros k Hk. pose proof (Asan.W5A.AS.AsanInitMem.envp_ptrs_nz _ sp top argv envp execfn
      (Asan.W5A.AS.AsanInitMem.geom_of_launch Sv48 inp sp brk0 mbase draw LOK)) as F.
    rewrite Forall_forall in F. apply F. unfold ep0. apply nth_In. rewrite Asan.W5A.AS.AsanInitMem.envp_ptrs_length.
      exact Hk.
  Qed.

  (* reading FULL0 back from a piece of the block *)
  Lemma rdn_full : forall off bs, usp <= off -> off + Z.of_nat (length bs) <= bv_unsigned top ->
    Mem.bytes_at segs FULL off bs -> rdn segs FULL (Z_to_bv 64 off) (length bs) = Some bs.
  Proof.
    intros off bs H1 H2 B. pose proof SB_b as (_ & _ & S3). pose proof usp_b.
    apply rdn_pointwise; [reflexivity | rewrite u64_lit; lia |].
    intros j Hj. rewrite u64_lit by lia.
    pose proof (full_of_bytes segs A ph sp brk0 mbase inp draw) as F. feed F.
    exact (F off bs H1 H2 B j Hj).
  Qed.

  Lemma envp_pieces : Mem.bytes_at segs FULL EA (Arr.u64s EP) /\ Mem.bytes_at segs FULL (EA + 8 * envc) (Mem.le8 (Z_to_bv 64 0)).
  Proof.
    pose proof (pieces segs A ph sp brk0 mbase inp draw) as PC. feed PC.
    destruct PC as (_ & _ & P2 & _).
    unfold Asan.W5A.AS.AsanInitMem.envp_addr, Asan.W5A.AS.AsanInitMem.argc in P2.
    apply Mem.bytes_at_app in P2. destruct P2 as [Q1 Q2]. apply Mem.bytes_at_app in Q2. destruct Q2 as [Q2 _].
    rewrite Arr.u64s_length, Asan.W5A.AS.AsanInitMem.envp_ptrs_length in Q2.
    split.
    - apply (Asan.W5A.AS.AsanInitMem.bytes_at_eqa segs FULL _ _ _ Q1). unfold EA, usp, argc. lia.
    - apply (Asan.W5A.AS.AsanInitMem.bytes_at_eqa segs FULL _ _ _ Q2). unfold EA, usp, argc, envc. lia.
  Qed.

  Lemma FB_envp_i : forall k, (k < length envp)%nat ->
    rdn segs FULL (Z_to_bv 64 (EA + 8 * Z.of_nat k)) 8 = Some (word_to_le_bytes 8 (ep0 k)).
  Proof.
    intros k Hk. destruct envp_pieces as [Q1 _]. pose proof SB_b as (S1 & S2 & S3). pose proof usp_b. pose proof len_av_b. pose proof len_ev_b. pose proof L0_b.
    assert (HlE : length EP = length envp) by apply Asan.W5A.AS.AsanInitMem.envp_ptrs_length.
    assert (Hk8 : (8 * k + 8 <= length (Arr.u64s EP))%nat) by (rewrite Arr.u64s_length; lia).
    pose proof (Asan.W5A.AS.AsanInitMem.bytes_at_slice segs FULL _ _ (8 * k) 8 Q1 Hk8) as S.
    rewrite (u64s_slice EP k ltac:(lia)) in S.
    assert (B1 : usp <= EA + Z.of_nat (8 * k)) by (unfold EA in *; lia).
    assert (B2 : EA + Z.of_nat (8 * k) + Z.of_nat (length (Mem.le8 (nth k EP (Z_to_bv 64 0)))) <= bv_unsigned top)
      by (rewrite Mem.length_le8; unfold EA, envc, usp, argc in *; lia).
    pose proof (rdn_full _ _ B1 B2 S) as R.
    rewrite Mem.length_le8 in R. replace (EA + 8 * Z.of_nat k) with (EA + Z.of_nat (8 * k)) by lia. exact R.
  Qed.

  Lemma FB_null_i : rdn segs FULL (Z_to_bv 64 (EA + 8 * Z.of_nat (length envp))) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0)).
  Proof.
    destruct envp_pieces as [_ Q2]. pose proof SB_b as (S1 & S2 & S3). pose proof usp_b. pose proof len_av_b. pose proof len_ev_b. pose proof L0_b.
    assert (B1 : usp <= EA + 8 * envc) by (unfold EA in *; lia).
    assert (B2 : EA + 8 * envc + Z.of_nat (length (Mem.le8 (Z_to_bv 64 0))) <= bv_unsigned top)
      by (rewrite Mem.length_le8; unfold EA, envc, usp, argc in *; lia).
    pose proof (rdn_full _ _ B1 B2 Q2) as R.
    rewrite Mem.length_le8 in R. exact R.
  Qed.

  Lemma FB_str0_i : forall j, (j <= length s0)%nat ->
    rdn segs FULL (Z_to_bv 64 (SB + Z.of_nat j)) 1 = Some [byte_at s0 j].
  Proof.
    intros j Hj. pose proof SB_b as (S1 & S2 & S3). pose proof usp_b. pose proof len_av_b. pose proof len_ev_b. pose proof L0_b.
    pose proof (pieces segs A ph sp brk0 mbase inp draw) as PC. feed PC.
    destruct PC as (_ & _ & _ & _ & _ & P5 & _).
    assert (Hl0 : (0 < length argv)%nat) by (destruct Hva as [Hl _]; lia).
    destruct (flatten_hd argv Hl0) as [rest Hf]. rewrite Hf in P5.
    apply Mem.bytes_at_app in P5. destruct P5 as [P5 _].
    assert (Hj1 : (j + 1 <= length (nth 0 argv [] ++ [Z_to_bv 8 0]))%nat) by (rewrite app_length; cbn [length]; fold s0; lia).
    pose proof (Asan.W5A.AS.AsanInitMem.bytes_at_slice segs FULL _ _ j 1 P5 Hj1) as S.
    fold s0 in S. rewrite (byte_at_slice s0 j Hj) in S.
    assert (B1 : usp <= SB + Z.of_nat j) by lia.
    assert (B2 : SB + Z.of_nat j + Z.of_nat (length [byte_at s0 j]) <= bv_unsigned top) by (cbn [length]; lia).
    exact (rdn_full _ _ B1 B2 S).
  Qed.

  (* [comment removed for export] *)
  Lemma SINV0_vals : forall E M, SINV E M ->
    uE E e_envp = EA /\ ev E V_ENVC = Z_to_bv 64 envc /\ uE E e_str0 = SB.
  Proof.
    intros E M HS. apply SINV_SINV0 in HS. destruct HS as [Hev _].
    assert (U1 : uE (E0 A ph sp brk0 mbase inp draw) e_envp = usp + 8 * argc + 16) by (eapply u_e_envp; eassumption).
    assert (U3 : uE (E0 A ph sp brk0 mbase inp draw) e_str0 = SB) by (eapply u_e_str0; eassumption).
    assert (U2 : uE (E0 A ph sp brk0 mbase inp draw) (EVar V_ENVC) = envc).
    { pose proof (uE0 A ph sp brk0 mbase inp draw) as F. feed F. destruct F as (_ & _ & _ & F4 & _). exact F4. }
    assert (Hev7 : forall n, (n < NX0)%nat -> ev E n = ev (E0 A ph sp brk0 mbase inp draw) n) by (intros n Hn; apply Hev; exact Hn).
    unfold uE in *.
    rewrite (edenot_ev_agree NX0 E (E0 A ph sp brk0 mbase inp draw) e_envp eq_refl Hev7).
    rewrite (edenot_ev_agree NX0 E (E0 A ph sp brk0 mbase inp draw) e_str0 eq_refl Hev7).
    split; [exact U1|]. split; [|exact U3].
    change (ev E V_ENVC) with (edenot E (EVar V_ENVC)).
    rewrite (edenot_ev_agree NX0 E (E0 A ph sp brk0 mbase inp draw) (EVar V_ENVC) eq_refl Hev7).
    apply bv_eq. rewrite U2. pose proof len_ev_b. rewrite u64_lit by lia. reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma SINV0_sp0 : forall E M, SINV E M -> uE E e_sp0 = usp.
  Proof.
    intros E M HS. apply SINV_SINV0 in HS. destruct HS as [Hev _].
    assert (Hev7 : forall n, (n < NX0)%nat -> ev E n = ev (E0 A ph sp brk0 mbase inp draw) n) by (intros n Hn; apply Hev; exact Hn).
    assert (U : uE (E0 A ph sp brk0 mbase inp draw) e_sp0 = usp) by (eapply u_e_sp0; eassumption).
    unfold uE in *. rewrite (edenot_ev_agree NX0 E (E0 A ph sp brk0 mbase inp draw) e_sp0 eq_refl Hev7). exact U.
  Qed.

  Lemma SINV0_envp : forall E M (a : word), SINV E M ->
    EA <= bv_unsigned a < EA + 8 * envc + 8 -> M a = FULL a.
  Proof.
    intros E M a HS Ha. apply SINV_SINV0 in HS. destruct HS as [_ HM]. apply HM. unfold argH0. apply orb_true_intro. left.
    apply andb_true_intro. unfold EA, usp, argc, envc in Ha. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
  Qed.

  Lemma SINV0_str0 : forall E M (a : word), SINV E M ->
    SB <= bv_unsigned a <= SB + Z.of_nat (length s0) -> M a = FULL a.
  Proof.
    intros E M a HS Ha. apply SINV_SINV0 in HS. destruct HS as [_ HM]. apply HM. unfold argH0. apply orb_true_intro. right.
    pose proof SB_b as (S1 & S2 & S3).
    apply andb_true_intro. unfold SB in *. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
  Qed.

  Theorem init_x_sound_envscan :
    x_stmt segs VT A nx0 LIMIT SINV (argH0 sp inp draw) FS0 XEnvScan.
  Proof.
    exact (x_sound_envscan segs VT VT_nx A nx0 LIMIT SINV (argH0 sp inp draw) FS0
              SEGS_wx SEGS_in_hull HULL_ok SINV_frame
              we1 we2 we3 Xenv Fe1 Fe2 Fe3 Ee De1 De2 De3
              FULL usp EA SB (length envp) s0 ep0 usp_b HEA_i Hep_i FB_envp_i FB_null_i SINV0_vals SINV0_sp0 SINV0_envp).
  Qed.

  Theorem init_x_sound_pnscan :
    x_stmt segs VT A nx0 LIMIT SINV (argH0 sp inp draw) FS0 XPnScan.
  Proof.
    exact (x_sound_pnscan segs VT VT_nx A nx0 LIMIT SINV (argH0 sp inp draw) FS0
              SEGS_wx SEGS_in_hull HULL_ok
              argH0_high_i argH0_agree_nx SINV_frame SINV_agree
              wp0 wp1 wp2 wp3 wp4 Xpn Fp0 Fp1 Fp2 Fp3 Fp4 Ep Dp0 Dp1 Dp2 Dp3 Dp4
              FULL usp EA SB (length envp) s0 usp_b HSTR0_i Hs0nz_i FB_str0_i SINV0_vals SINV0_sp0 SINV0_str0).
  Qed.
  Theorem init_x_sound_layout :
    x_stmt segs VT A nx0 LIMIT SINV (argH0 sp inp draw) FS0 XLayout.
  Proof. apply x_sound_layout. Qed.
End GenericInit.
