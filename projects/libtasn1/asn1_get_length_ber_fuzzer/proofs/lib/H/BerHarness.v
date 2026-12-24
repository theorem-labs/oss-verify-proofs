(* Modified by KAI-YUE, 2026-12: made from a part of projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/H/GldHarness.v at commit theorem-labs/oss-verify-proofs@2f21ce7a9: the tactic setup; the rest is new. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RProgAt.
Import OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require Import RProgNotJ. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require Import RProgNot. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib Require Import NElim. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RegFold. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RProgAt. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require JunkAbs.


From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.H Require Import LenPlain BerTag BerLoop.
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

Lemma bytes_skip : forall segs mm P der c, bytes_at segs mm P der -> (0 <= c <= Z.of_nat (length der))%Z ->
  bytes_at segs mm (P + c) (skipn (Z.to_nat c) der) /\ Z.of_nat (length (skipn (Z.to_nat c) der)) = (Z.of_nat (length der) - c)%Z.
Proof.
  intros segs mm P der c H Hc. split; [|rewrite length_skipn; lia].
  rewrite <- (firstn_skipn (Z.to_nat c) der) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (P + Z.of_nat (Nat.min (Z.to_nat c) (length der)))%Z with (P + c)%Z in H by lia. exact H.
Qed.

Section Img.
  Context {IMG : RImg}.
  Context {CODE_ber : CodeAtT img_segs (sym 0x12ae0) ber_prog}.
  Context {RB_ber : RelCode (sym 0x12ae0) 872}.
  Context {SPEC_len : len_contract}.

Lemma ind_spec : forall (S lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (der : list byte) (v : word) (P Q N : Z),
  bytes_at img_segs m P der -> (0 < P)%Z -> N = Z.of_nat (length der) -> (N <= 512)%Z -> (P + N <= lo)%Z -> (lo <= S)%Z ->
  (S + 112 <= Q)%Z -> (Q + 4 < 2^64)%Z -> sp = Z_to_bv 64 (S + 112) -> stk img_segs m lo (S + 112) ->
  rw_cells img_segs m Q [C4 v] ->
  evt img_segs (ind_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P S Q lo der m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 N) (Z_to_bv 64 Q) a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (sym 0x12ae0 + 572)) fc None m (seg_rom img_segs)).
Proof.
  intros until N. intros DER PR -> LEN DISJ LOS SQ QR ESP ST LQ.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(S, S + 112); (Q, Q + 4)]%Z m) as MU. pose proof (wmono_refl img_segs m) as WM.
  rewrite ESP at 2.
  zstep.
  destruct (stk_carve img_segs m lo (S + 112) 112%nat ST ltac:(lia)) as (ST' & jk & FR).
  replace (S + 112 - Z.of_nat 112)%Z with S in * by lia.
  do 11 zstep.
  apply (rw_cells_app_split img_segs _ S [_] [_; _; _; _; _; _; _; _; _; _; _]) in FR. destruct FR as [FR SV].
  cbn [cells_size csize Nat.add] in FR, SV. change (Z.of_nat 24) with 24%Z in SV.
  do 8 zstep.
  assert (A : at_loop ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P S Q lo der m 0).
  { eapply (@ind_loop IMG CODE_ber RB_ber SPEC_len); try reflexivity; try eassumption; lia. }
  unfold at_loop in A. rewrite Z.sub_0_r in A. eapply A; [lia|].
  split; [eexists; eassumption|]; split; [eassumption|]; split; [eexists; eassumption|]; auto.
Qed.

(* asn1_get_length_ber: T is sp, U the harness's len.  144 bytes of stack. *)
Definition ber_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P T U lo : Z) (der : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 r a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' v',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom img_segs)
    /\ munch [(T - 144, T); (U, U + 4)]%Z m m' /\ wmono img_segs m m'
    /\ stk img_segs m' lo T /\ bytes_at img_segs m' P der /\ rw_cells img_segs m' U [C4 v'].

Lemma ber_spec : forall (T lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (der : list byte) bs (P U N : Z),
  bytes_at img_segs m P der -> (0 < P)%Z -> N = Z.of_nat (length der) -> (N <= 512)%Z -> (P + N <= lo)%Z -> (lo <= T - 144)%Z ->
  (T <= U)%Z -> (U + 4 < 2^64)%Z -> sp = Z_to_bv 64 T -> stk img_segs m lo T ->
  rw_cells img_segs m U [CB 4 bs] ->
  evt img_segs (ber_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P T U lo der m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 N) (Z_to_bv 64 U) a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (sym 0x12ae0 + 468)) fc None m (seg_rom img_segs)).
Proof.
  intros until N. intros DER PR -> LEN DISJ LOS TU UR ESP ST LU.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(T - 144, T); (U, U + 4)]%Z m) as MU. pose proof (wmono_refl img_segs m) as WM.
  rewrite ESP at 2.
  destruct (stk_carve img_segs m lo T 32%nat ST ltac:(lia)) as (ST' & jk & FR). clear ST.
  change (Z.of_nat 32) with 32%Z in *.
  zstep. replace (T + -32)%Z with (T - 32)%Z by lia.
  do 6 zstep.
  (* 0x12d08: the epilogue, whatever is in a0 *)
  assert (EX : forall mm xra t0 t1 t2 y0 y1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j r v',
    rw_cells img_segs mm (T - 32) [CB 4 j; C4 r; C8 s1; C8 s0; C8 ra] -> stk img_segs mm lo (T - 32) ->
    bytes_at img_segs mm P der -> rw_cells img_segs mm U [C4 v'] ->
    munch [(T - 144, T); (U, U + 4)]%Z m mm -> wmono img_segs m mm ->
    evt img_segs (ber_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P T U lo der m)
      (MS (mkR xra (Z_to_bv 64 (T - 32)) gp tp t0 t1 t2 y0 y1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (sym 0x12ae0 + 552)) fc None mm (seg_rom img_segs))).
  { intros mm xra t0' t1' t2' y0 y1 a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' j r v' FR' STK DER' LU' MU' WM'.
    zstep. zstep. zstep. zstep. replace (T - 32 + 32)%Z with T by lia. rewrite <- ESP.
    pose proof (stk_release img_segs mm lo (T - 32) _ STK FR' ltac:(lia)) as FA. cbn [cells_size csize Nat.add] in FA.
    change (Z.of_nat 32) with 32%Z in FA. replace (T - 32 + 32)%Z with T in FA by lia.
    zstep. finish; try exact FA; try eassumption. }
  call SPEC_len. all: try eassumption; try lia.
  match goal with H : gld_res _ _ _ |- _ => apply gld_res_cases in H; [rename H into GR|lia] end.
  zstep. zstep.
  zstep. brk K; sgn K. { zstep. eapply EX; eassumption. }
  zstep. zstep.
  destruct GR as [(R & V & -> & -> & HR & HV & HS) | [(-> & -> & HN) | [-> | ->]]].
  { brk K1; [|exfalso; lia]. zstep. eapply EX; eassumption. }
  2:{ if_true. zstep. eapply EX; eassumption. }
  2:{ if_true. zstep. eapply EX; eassumption. }
  if_false.
  (* the indefinite form: hand the rest to the walker *)
  zstep. zstep. norm. zstep. zstep.
  match goal with FR : rw_cells _ _ (T - 32) _ |- _ => apply (rw_cells_app_split img_segs _ (T - 32) [_] [_; _; _; _]) in FR; destruct FR as [F1 F2] end.
  cbn [cells_size csize Nat.add] in F2. change (Z.of_nat 4) with 4%Z in F2. replace (T - 32 + 4)%Z with (T - 28)%Z in * by lia.
  apply (rw_cells_app_split img_segs _ (T - 28) [_] [_; _; _]) in F2. destruct F2 as [F2 F3].
  cbn [cells_size csize Nat.add] in F3. change (Z.of_nat 4) with 4%Z in F3. replace (T - 28 + 4)%Z with (T - 24)%Z in * by lia.
  match goal with D : bytes_at _ ?mm P der |- _ => destruct (bytes_skip _ mm P der 1 D ltac:(lia)) as [DV LV] end.
  replace (Z.of_nat (length der) + -1)%Z with (Z.of_nat (length der) - 1)%Z by lia.
  replace (T - 32)%Z with (T - 144 + 112)%Z in ST' by lia.
  call (ind_spec (T - 144) lo). all: try eassumption; try lia. { f_equal. lia. }
  match goal with H : stk _ _ lo (T - 144 + 112) |- _ => replace (T - 144 + 112)%Z with (T - 32)%Z in H by lia end.
  zstep.
  (* put the frame back together *)
  match goal with A : rw_cells _ ?mm (T - 28) [C4 ?w], B : rw_cells _ ?mm (T - 32) [CB 4 ?j] |- _ =>
    assert (FJ : rw_cells img_segs mm (T - 32) ([CB 4 j] ++ [C4 w] ++ [C8 s1; C8 s0; C8 ra]));
    [ apply rw_cells_app_join; [exact B|]; cbn [cells_size csize Nat.add]; change (Z.of_nat 4) with 4%Z;
      replace (T - 32 + 4)%Z with (T - 28)%Z by lia; apply rw_cells_app_join; [exact A|];
      cbn [cells_size csize Nat.add]; change (Z.of_nat 4) with 4%Z; replace (T - 28 + 4)%Z with (T - 24)%Z by lia; exact F3
    | clear A B F3; cbn [app] in FJ ] end.
  brk K1.
  - zstep. zstep. eapply EX; eassumption.
  - zstep. zstep. eapply EX; eassumption.
Qed.
End Img.
