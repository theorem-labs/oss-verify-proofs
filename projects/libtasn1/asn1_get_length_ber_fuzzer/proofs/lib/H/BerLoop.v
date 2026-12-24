(* Modified by KAI-YUE, 2026-12: made from a part of projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/H/GldHarness.v at commit theorem-labs/oss-verify-proofs@2f21ce7a9: the tactic setup; the rest is new. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RProgAt.
Import OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require Import RProgNotJ. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require Import RProgNot. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib Require Import NElim. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RegFold. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RProgAt. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require JunkAbs.


From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.H Require Import LenPlain BerTag.
Import ListNotations.
Open Scope bv_scope.

Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.step2_with rp rpm vh ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2_with rp rpm vh.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.SysStep.step_ecall ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep_ecall.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.solve_load ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.asolve_load.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.solve_cond ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.asolve_cond.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.step ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.stepz ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.stepz_fast ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2_fast.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.SysStep.sys_nret ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.asys_nret.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Tac.post_call segs m ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.apost_call segs m.

(* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.simp_regs ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RegFold.simp_regs_f.
(* [comment removed for export] *)
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.find_t_eval k t ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.find_t_eval_at k t.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.split_for_access H segs m A cs kn n ::=
  OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.JunkAbs.split_for_access_abs H segs m A cs kn n.

Lemma sx32_lit : forall z, (0 <= z < 2^31)%Z -> sx32 (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
  intros z H. unfold sx32. rewrite ?unsigned_lit by lia.
  rewrite (bv_swrap_small 32) by (change (bv_half_modulus 32) with (2^31)%Z; lia). reflexivity.
Qed.

Ltac norm := repeat match goal with |- context [sx32 (Z_to_bv 64 ?z)] => rewrite (sx32_lit z) by lia end;
             repeat match goal with |- context [bv_unsigned (Z_to_bv 64 ?z)] => rewrite (unsigned_lit z) by lia end; sw32.

(* What the loop needs of a length: a non-negative amount to skip, -1, or an error. *)
Lemma gld_res_cases : forall N r v, (0 <= N)%Z -> gld_res N r v ->
  (exists R V, r = Z_to_bv 64 R /\ v = Z_to_bv 64 V /\ 0 <= R /\ 0 <= V /\ R + V <= N)%Z
  \/ (r = Z_to_bv 64 (-1) /\ v = Z_to_bv 64 1 /\ 1 <= N)%Z
  \/ (r = Z_to_bv 64 (-2) \/ r = Z_to_bv 64 (-4)).
Proof.
  intros N r v H0 [(N0 & -> & ->) | [(R & V' & -> & -> & HR & HV' & HS) | [GR | GR]]].
  - left. exists 0%Z, 0%Z. repeat split; lia.
  - left. exists R, V'. repeat split; lia.
  - right. left. exact GR.
  - right. right. exact GR.
Qed.

Section Img.
  Context {IMG : RImg}.
  Context {CODE_ber : CodeAtT img_segs (sym 0x12ae0) ber_prog}.
  Context {RB_ber : RelCode (sym 0x12ae0) 872}.
  Context {SPEC_len : len_contract}.

(* _asn1_get_indefinite_length_string: walks tag-length-value items until 00 00.
   It returns to its caller having changed only its 112-byte frame below sp and *len.
   P is the input, Q the caller's *len. *)
Definition ind_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P S Q lo : Z) (der : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 r a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' v',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom img_segs)
    /\ munch [(S, S + 112); (Q, Q + 4)]%Z m m' /\ wmono img_segs m m'
    /\ stk img_segs m' lo (S + 112) /\ bytes_at img_segs m' P der /\ rw_cells img_segs m' Q [C4 v'].

Section Loop.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (F : bvmap 5 word) (fc : bv 32) (P S Q lo : Z) (der : list byte) (m : word -> option byte).
  Hypothesis LEN : (length der <= 512)%nat.
  Hypothesis PR : (0 < P)%Z.
  Hypothesis DISJ : (P + Z.of_nat (length der) <= lo)%Z.
  Hypothesis LOS : (0 <= lo <= S)%Z.
  Hypothesis SQ : (S + 112 <= Q)%Z.
  Hypothesis QR : (Q + 4 < 2^64)%Z.
  Hypothesis ESP : sp = Z_to_bv 64 (S + 112).
  Abbreviation n := (Z.of_nat (length der)).
  Abbreviation W := [(S, S + 112); (Q, Q + 4)]%Z.
  Abbreviation SAVED := [C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Abbreviation POST := (ind_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P S Q lo der m).
  (* what memory holds throughout the loop *)
  Definition inv (mm : word -> option byte) : Prop :=
    (exists jk, rw_cells img_segs mm S [CB 24 jk]) /\ rw_cells img_segs mm (S + 24) SAVED
    /\ (exists v, rw_cells img_segs mm Q [C4 v]) /\ stk img_segs mm lo S /\ bytes_at img_segs mm P der
    /\ munch W m mm /\ wmono img_segs m mm.
  Abbreviation ST off xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x7 x8 x9 t3 t4 t5 t6 mm :=
    (MS (mkR xra (Z_to_bv 64 S) gp tp t0 t1 t2 (Z_to_bv 64 Q) (Z_to_bv 64 P) a0 a1 a2 a3 a4 a5 a6 a7
             x2 x3 x4 (Z_to_bv 64 2) (Z_to_bv 64 (-1)) x7 x8 x9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (sym 0x12ae0 + off)) fc None mm (seg_rom img_segs)).

  (* 0x12e10: restore the saved registers and return. *)
  Lemma ind_exit : forall mm xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x7 x8 x9 t3 t4 t5 t6,
    inv mm -> evt img_segs POST (ST 816 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x7 x8 x9 t3 t4 t5 t6 mm).
  Proof.
    intros. destruct H as ((jk & FR) & SV & (v & LQ) & STK & DER & MU & WM).
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    pose proof (rw_cells_app_join img_segs mm S [_] _ FR SV) as FA.
    eapply stk_release in FA; [|exact STK|lia].
    rewrite <- ESP.
    zstep. finish; try exact FA.
    all: try eassumption. all: cbn [cells_size csize Nat.add app] in FA.
  Qed.

  Definition at_loop (c : Z) : Prop := forall lev mm xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x9 t3 t4 t5 t6,
    (0 <= lev <= c)%Z -> inv mm ->
    evt img_segs POST (ST 652 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (n - c)) x3 x4 (Z_to_bv 64 c) (Z_to_bv 64 lev) x9 t3 t4 t5 t6 mm).

  Lemma inv_len : forall mm c, bytes_at img_segs mm P der -> (0 <= c <= n)%Z ->
    bytes_at img_segs mm (P + c) (skipn (Z.to_nat c) der) /\ Z.of_nat (length (skipn (Z.to_nat c) der)) = (n - c)%Z.
  Proof.
    intros mm c H Hc. split; [|rewrite length_skipn; lia].
    rewrite <- (firstn_skipn (Z.to_nat c) der) in H. apply bytes_at_app in H. destruct H as [_ H].
    rewrite length_firstn in H. replace (P + Z.of_nat (Nat.min (Z.to_nat c) (length der)))%Z with (P + c)%Z in H by lia. exact H.
  Qed.

  (* the three pieces of the locals, back in one block *)
  Lemma glue : forall mm j v r, rw_cells img_segs mm S [CB 16 j] -> rw_cells img_segs mm (S + 16) [C4 v] ->
    rw_cells img_segs mm (S + 20) [C4 r] -> exists jk, rw_cells img_segs mm S [CB 24 jk].
  Proof.
    intros mm j v r A B C.
    assert (B' : rw_cells img_segs mm (S + 16) ([C4 v] ++ [C4 r])).
    { apply rw_cells_app_join; [exact B|]. cbn [cells_size csize Nat.add]. rewrite <- Z.add_assoc. exact C. }
    pose proof (rw_cells_app_join img_segs mm S [_] _ A B') as D. apply rw_cells_forget in D. exact D.
  Qed.

  Ltac reglue := match goal with A : rw_cells _ ?mm S [CB 16 _], B : rw_cells _ ?mm (S + 16) _, C : rw_cells _ ?mm (S + 20) _ |- _ =>
      let jk' := fresh "jk'" in let FR' := fresh "FR'" in pose proof (glue _ _ _ _ A B C) as [jk' FR'] end.
  Ltac pack := split; [eexists; eassumption|]; split; [eassumption|]; split; [eexists; eassumption|];
               split; [eassumption|]; split; [eassumption|]; split; eassumption.

  (* 0x12d84: one item, not the end marker.  Every way on has consumed at least its tag. *)
  Lemma ind_item : forall c lev mm xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x3 x4 x9 t3 t4 t5 t6,
    (forall c', (c < c' <= n)%Z -> at_loop c') ->
    (0 <= c <= n)%Z -> (0 <= lev <= c)%Z -> inv mm ->
    evt img_segs POST (ST 676 xra t0 t1 t2 (Z_to_bv 64 (P + c)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (n - c)) x3 x4 (Z_to_bv 64 c) (Z_to_bv 64 lev) x9 t3 t4 t5 t6 mm).
  Proof.
    intros c lev mm xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x3 x4 x9 t3 t4 t5 t6 IH Hc Hl ((jk & FR) & SV & (v & LQ) & STK & DER & MU & WM).
    pose proof (inv_len mm c DER Hc) as [DC LC].
    zstep. zstep. zstep. zstep. zstep.
    call tag_spec.
    all: try eassumption; try lia.
    zstep.
    match goal with H : tag_res _ _ _ |- _ => rename H into TR end.
    match goal with H : rw_cells _ ?mm S ?cs, T : tag_res _ _ ?cs |- _ => rename H into FR1 end.
    destruct TR as [[-> SZ] | (-> & j & V & -> & HV)].
    { (* no tag *) zstep. if_true.
      apply rw_cells_forget in FR1. rewrite SZ in FR1. destruct FR1 as (jk' & FR').
      apply ind_exit. pack. }
    zstep. if_false. rewrite LC in HV.
    zstep. rewrite sx32_lit by lia. zstep. rewrite ?unsigned_lit by lia. sw32. zstep. brk K; sgn K. { exfalso. lia. }
    zstep. rewrite ?unsigned_lit by lia. sw32. zstep. zstep. zstep. zstep.
    replace (P + (V + c))%Z with (P + (c + V))%Z by lia.
    match goal with D : bytes_at _ ?mm P der |- _ => destruct (inv_len mm (c + V)%Z D ltac:(lia)) as [DV LV] end.
    replace (V + c)%Z with (c + V)%Z by lia. replace (n - c - V)%Z with (n - (c + V))%Z by lia.
    apply (rw_cells_split_CB _ _ _ [] 20 j _ [16; 4]%nat) in FR1; [|reflexivity]. cbn [app mk_CB_cells] in FR1.
    apply (rw_cells_app_split img_segs _ S [_] [_; _]) in FR1. destruct FR1 as [FA FB].
    cbn [cells_size csize Nat.add] in FB. change (Z.of_nat 16) with 16%Z in FB.
    apply (rw_cells_app_split img_segs _ (S + 16) [_] [_]) in FB. destruct FB as [FB FC].
    cbn [cells_size csize Nat.add] in FC. rewrite <- Z.add_assoc in FC. change (16 + Z.of_nat 4)%Z with 20%Z in FC.
    call SPEC_len. all: try eassumption; try lia.
    match goal with H : gld_res _ _ _ |- _ => rename H into GR end. rewrite LV in GR.
    apply gld_res_cases in GR; [|lia].
    destruct GR as [(R & V' & -> & -> & HR & HV' & HS) | [(-> & -> & HN) | GR]].
    - (* a length: skip the item *)
      zstep. zstep. brk K1; sgn K1; [exfalso; lia|]. zstep. brk K2; [exfalso; lia|].
      zstep. norm. zstep. norm. zstep. norm. zstep. norm. zstep. brk K3; [|exfalso; lia].
      reglue.
      replace (n - (c + V) - (V' + R))%Z with (n - (c + V + V' + R))%Z by lia.
      replace (V' + R + (c + V))%Z with (c + V + V' + R)%Z by lia.
      eapply (IH (c + V + V' + R)%Z); [lia | lia | pack].
    - (* the indefinite form: one level deeper *)
      zstep. zstep. brk K1; sgn K1; [exfalso; lia|]. zstep. if_true.
      zstep. norm. zstep. norm. zstep. norm. zstep. brk K3; [|exfalso; lia].
      reglue. zstep. zstep.
      replace (n - (c + V) + -1)%Z with (n - (c + V + 1))%Z by lia.
      eapply (IH (c + V + 1)%Z); [lia | lia | pack].
    - (* an error *)
      destruct GR as [-> | ->]; (zstep; zstep; if_true; reglue; apply ind_exit; pack).
  Qed.

  (* 0x12d6c: the loop head. *)
  Lemma ind_loop : forall k c, k = Z.to_nat (n - c) -> (0 <= c <= n)%Z -> at_loop c.
  Proof.
    induction k as [k IHk] using lt_wf_ind. intros c Hk Hc.
    assert (IH : forall c', (c < c' <= n)%Z -> at_loop c') by (intros c' Hc'; apply (IHk (Z.to_nat (n - c'))); lia).
    clear IHk Hk k. unfold at_loop.
    intros lev mm xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x9 t3 t4 t5 t6 Hl I.
    pose proof I as ((jk & FR) & SV & (v & LQ) & STK & DER & MU & WM).
    zstep. zstep. brk K; sgn K. { apply ind_item; assumption. }
    destruct (nth_error der (Z.to_nat c)) as [b0|] eqn:N0; [|apply nth_error_None in N0; lia].
    destruct (nth_error der (Z.to_nat (c + 1))) as [b1|] eqn:N1; [|apply nth_error_None in N1; lia].
    pose proof (u8ro_read img_segs mm P der c b0 (Z_to_bv 64 (P + c)) DER N0 ltac:(lia) ltac:(reflexivity)) as RD.
    zstep. zstep. brk K0. { apply ind_item; assumption. }
    pose proof (u8ro_read img_segs mm P der (c + 1) b1 (Z_to_bv 64 (P + c + 1)) DER N1 ltac:(lia) ltac:(rewrite Z.add_assoc; reflexivity)) as RD1.
    zstep. zstep. brk K1; [| apply ind_item; assumption].
    (* 00 00: one level up, or done *)
    zstep. norm. zstep. norm. zstep. norm. zstep. brk K2; sgn K2.
    - zstep. zstep.
      replace (n - c + -2)%Z with (n - (c + 2))%Z by lia.
      eapply (IH (c + 2)%Z); [lia | lia | exact I].
    - zstep. zstep. apply ind_exit. pack.
  Qed.
End Loop.
End Img.
