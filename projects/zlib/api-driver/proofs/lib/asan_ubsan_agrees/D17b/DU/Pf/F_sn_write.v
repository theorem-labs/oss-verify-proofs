(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import F_syscalls F_memcpy StdioFiles Stdio_kit Stdio_kit2 F_fwritex_gen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_snfile.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* build-time tuning (Lib/StoreFast), as DP/Pf/F_vfprintf.v *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= lia3.

Notation mem := (word -> option byte).
Ltac fixK K := try (rewrite ?swrap32_small in K by lia); try (rewrite ?signed_of_Z in K by lia); try (rewrite ?Z.add_0_r in K).
Ltac brf K := if_cases K; zify_cond K; fixK K.
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Lemma le1_zero : le1 (Z_to_bv 64 0) = [Z_to_bv 8 0].
Proof. reflexivity. Qed.
Lemma rw_CB_length : forall m A n (bs : list byte), rw_cells psegs m A [CB n bs] -> length bs = n.
Proof. intros m A n bs [[[H _] _] _]. exact H. Qed.

(** min as the branchy code computes it *)
Lemma firstn_app_min : forall (p l K : nat) (pend bs : list byte),
  length pend = p -> length bs = l -> (K <= p + l)%nat ->
  firstn K (pend ++ bs) = firstn (Nat.min K p) pend ++ firstn (K - p) bs.
Proof.
  intros p l K pend bs Lp Lb HK. rewrite firstn_app, Lp.
  destruct (Nat.le_gt_cases K p) as [Hle|Hgt].
  - rewrite Nat.min_l by lia. replace (K - p)%nat with 0%nat by lia. reflexivity.
  - rewrite Nat.min_r by lia. rewrite firstn_all2 by lia. rewrite (firstn_all2 pend) by lia. reflexivity.
Qed.

Definition hide (P : Prop) := P.

(** the callee frame of sn_write: [CB 8 junk; s5 s4 s3 s2 s1 s0 ra] at sp-64 *)
Definition snw_frame (j8 : list byte) (s5v s4v s3v s2v s1v s0v rav : word) : list cell :=
  [CB 8 j8; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav].

(* ================================================================= *)
(** ** part 2, from        : k2 = min(c->n, l) is in s3 (x19); the second copy, the NUL, the FILE reset, the epilogue *)
(* ================================================================= *)
Definition snw2_post (rav spv gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp cs cn Dlo Dhi bufp Sa l k2 : Z) (flags mode : word) (wend wpos wbase bsz : Z) (bs : list byte) (dn : nat) (junk : list byte) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR rav spv gp tp t0 t1 t2 s0v s1v (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rav) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned spv); (Fp + 232, Fp + 248); (Dlo, Dhi); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned spv)
    /\ rw_cells psegs m' Fp (snfile_cells flags wend bufp bufp bufp bsz mode (Fp + 232))
    /\ rw_cells psegs m' (Fp + 232) [C8 (Z_to_bv 64 (cs + k2)); C8 (Z_to_bv 64 (cn - k2))]
    /\ rw_cells psegs m' cs [CB (Z.to_nat k2) (firstn (Z.to_nat k2) bs); CB 1 [Z_to_bv 8 0]; CB (dn - S (Z.to_nat k2)) (skipn (S (Z.to_nat k2)) junk)]
    /\ (l = 0 \/ bytes_at psegs m' Sa bs).

Lemma snw2 : forall (x1 gp tp t0 t1 t2 x11 x12 a3 a4 a5 a6 a7 x20 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rav spv s0v s1v s2v s3v s4v s5v : word) (j8 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m0 m : mem)
    (Fp cs cn Dlo Dhi bufp Sa l k2 : Z) (flags mode : word) (wend wpos wbase bsz : Z) (bs junk : list byte) (dn : nat) (lo : Z),
  let sp := (bv_unsigned spv - 64)%Z in
  k2 = Z.min cn l ->
  rw_cells psegs m sp (snw_frame j8 s5v s4v s3v s2v s1v s0v rav) ->
  rw_cells psegs m Fp (snfile_cells flags wend wpos wbase bufp bsz mode (Fp + 232)) ->
  rw_cells psegs m (Fp + 232) [C8 (Z_to_bv 64 cs); C8 (Z_to_bv 64 cn)] ->
  rw_cells psegs m cs [CB dn junk] -> Z.of_nat dn = cn + 1 ->
  (l = 0 \/ bytes_at psegs m Sa bs) -> zlength bs = l ->
  (0 <= cn) -> (cs + cn + 1 <= 2^47) -> (0 <= bufp < 2^64) -> (0 <= Sa) -> (Sa + l < 2^63) -> (0 <= l) ->
  (Fp + 248 <= 2^47) ->
  stk psegs m lo sp -> (lo + 64 <= bv_unsigned spv) -> (0 <= lo) -> (bv_unsigned spv + SNB_OFF <= Fp) -> mem_inv psegs m ->
  munch [(lo, bv_unsigned spv); (Fp + 232, Fp + 248); (Dlo, Dhi); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m0 m -> wmono psegs m0 m ->
  (Fp + 248 <= cs) -> (Dlo <= cs) -> (cs + cn + 1 <= Dhi) ->
  (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned spv <= Sa) /\ (Sa + l <= Fp - SNB_OFF \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))) ->
  evt psegs (snw2_post rav spv gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc Fp cs cn Dlo Dhi bufp Sa l k2 flags mode wend wpos wbase bsz bs dn junk lo m0)
    (MS (mkR x1 (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 cs) x11 x12 a3 a4 a5 a6 a7
             (Z_to_bv 64 Sa) (Z_to_bv 64 k2) x20 (Z_to_bv 64 (Fp + 232)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_sn_write + 0x7c))) fc None m (seg_rom psegs)).
Proof.
  intros until lo. cbv zeta. intros Ek2 FR FC CKC DST Hdn CH LB Hcn Hhi Hbufp HS HSl Hl HFhi ST LO LO0 SPF MI MU WM DSEP DLO DHI CHSEP.
  unfold SNB_OFF in *.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  pose proof (rw_CB_length _ _ _ _ DST) as LJ.
  unfold zlength in *.
  pose_word_ranges.
  assert (Hk2 : 0 <= k2 <= cn /\ k2 <= l) by (destruct (Z.min_spec cn l) as [[? E]|[? E]]; rewrite E in Ek2; lia).
  change (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned spv <= Sa) /\ (Sa + l <= Fp - 352 \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa)))%Z
    with (hide (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned spv <= Sa) /\ (Sa + l <= Fp - 352 \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))))%Z in CHSEP.
  assert (CHb : hide (l = 0 \/ bytes_at psegs m Sa bs)) by exact CH. clear CH.
  unfold snfile_cells in FC. unfold snw_frame in FR.
  (* the common end from        : a0 = c->s (after the copy), *c->s = 0; wpos = wbase = buf; return l.
     [csq] = cs + k2; the dest split as [copied | NUL slot + rest] *)
  assert (TAIL : forall (m1 : mem) (y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31 : word) (restj : list byte),
    rw_cells psegs m1 (bv_unsigned spv - 64) [CB 8 j8; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
    rw_cells psegs m1 Fp (snfile_cells flags wend wpos wbase bufp bsz mode (Fp + 232)) ->
    rw_cells psegs m1 (Fp + 232) [C8 (Z_to_bv 64 (cs + k2)); C8 (Z_to_bv 64 (cn - k2))] ->
    rw_cells psegs m1 cs [CB (Z.to_nat k2) (firstn (Z.to_nat k2) bs)] ->
    rw_cells psegs m1 (cs + k2) [CB (dn - Z.to_nat k2) restj] -> restj = skipn (Z.to_nat k2) junk ->
    (l = 0 \/ (bytes_at psegs m1 Sa bs /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa) /\ (Sa + l <= Fp - 352 \/ Fp + 248 <= Sa))) ->
    stk psegs m1 lo (bv_unsigned spv - 64) -> mem_inv psegs m1 ->
    munch [(lo, bv_unsigned spv); (Fp + 232, Fp + 248); (Dlo, Dhi); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m0 m1 -> wmono psegs m0 m1 ->
    evt psegs (snw2_post rav spv gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc Fp cs cn Dlo Dhi bufp Sa l k2 flags mode wend wpos wbase bsz bs dn junk lo m0)
      (MS (mkR y1 (Z_to_bv 64 (bv_unsigned spv - 64)) gp tp y5 y6 y7 (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 (cs + k2)) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 Sa) (Z_to_bv 64 k2) x20 (Z_to_bv 64 (Fp + 232)) s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrU.f_sn_write + 0xa4))) fc None m1 (seg_rom psegs))).
  { intros m1 y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31 restj FR1 FC1 CK1 DC1 DR1 Erest CH1 ST1 MI1 MU1 WM1.
    clear FR FC CKC DST CHb CHSEP ST MI MU WM.
    unfold snfile_cells in FC1.
    pose proof (rw_CB_length _ _ _ _ DR1) as LR.
    pose proof (rw_cells_bound _ _ _ _ DR1) as RB. cbn [cells_size csize Nat.add] in RB.
    pose proof (u8arr_of_rw_cells _ _ _ _ _ DR1) as DA.
    pose proof (u8arr_store_ok psegs _ _ _ 0%Z (Z_to_bv 64 (cs + k2)) DA ltac:(rewrite LR; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    1: destruct CH1 as [L0 | (BY & CSa & CSb)].
2: zs. 2: replace (Z_to_bv 64 (cs + k2)) with (wa (cs + k2 + 0)) by (unfold wa; f_equal; lia). 2: pose proof (u8arr_write psegs _ _ _ 0%Z (Z_to_bv 8 0) DA ltac:(rewrite LR; lia)) as DA2. 2: clear DA DR1. 2: store_done. 2: pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DR. 2: rewrite upd_length, LR in DR. 2: clear DA2. 2: rewrite upd_firstn_skipn in DR by (rewrite LR; lia). 2: change (firstn 0 restj) with (@nil byte) in DR. 2: rewrite app_nil_l in DR. 2: do 4 zs. 2: do 9 zs. 2: release_frame FR1 ST1 (bv_unsigned spv). 2: try replace (bv_unsigned spv - 64 + 64)%Z with (bv_unsigned spv) by lia. 2: rewrite ?(Z_to_bv_bv_unsigned spv). 2: apply evt_done. 2: unfold snw2_post. 2: repeat (lazymatch goal with |- ex _ => eexists end). 2: split; [cbv delta [mkR]; reflexivity|]. 2: split; [exact MU1|]. 2: split; [exact WM1|]. 2: split; [assumption|]. 2: split; [exact ST1|]. 2: split; [unfold snfile_cells; match goal with H : rw_cells _ _ Fp _ |- _ => exact H end|]. 2: split; [exact CK1|]. 2: split; [ apply (proj2 (rw_cells_app psegs _ _ [_] _)); split; [exact DC1|];
        cbn [cells_size csize Nat.add]; rewrite Nat.add_0_r, Z2Nat.id by lia;
        apply (rw_cells_split_CB psegs _ _ [] (dn - Z.to_nat k2) _ [] [1; dn - Z.to_nat k2 - 1]%nat) in DR; [ | cbn; lia ];
        cbn [mk_CB_cells app firstn skipn] in DR; rewrite Erest, ?skipn_skipn in DR;
        replace (S (Z.to_nat 0 + Z.to_nat k2))%nat with (S (Z.to_nat k2)) in DR by lia; rewrite firstn_O in DR;
        replace (dn - S (Z.to_nat k2))%nat with (dn - Z.to_nat k2 - 1)%nat by lia;
        rewrite firstn_all2 in DR by (rewrite length_skipn, LJ; lia);
        first [exact DR | let t := type of DR in idtac "DR:" t; match goal with |- ?g => idtac "GOAL:" g end; fail]
      | first [left; exact L0 | right; assumption] ].
1: zs. 1: replace (Z_to_bv 64 (cs + k2)) with (wa (cs + k2 + 0)) by (unfold wa; f_equal; lia). 1: pose proof (u8arr_write psegs _ _ _ 0%Z (Z_to_bv 8 0) DA ltac:(rewrite LR; lia)) as DA2. 1: clear DA DR1. 1: store_done. 1: pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DR. 1: rewrite upd_length, LR in DR. 1: clear DA2. 1: rewrite upd_firstn_skipn in DR by (rewrite LR; lia). 1: change (firstn 0 restj) with (@nil byte) in DR. 1: rewrite app_nil_l in DR. 1: do 4 zs. 1: do 9 zs. 1: release_frame FR1 ST1 (bv_unsigned spv). 1: try replace (bv_unsigned spv - 64 + 64)%Z with (bv_unsigned spv) by lia. 1: rewrite ?(Z_to_bv_bv_unsigned spv). 1: apply evt_done. 1: unfold snw2_post. 1: repeat (lazymatch goal with |- ex _ => eexists end). 1: split; [cbv delta [mkR]; reflexivity|]. 1: split; [exact MU1|]. 1: split; [exact WM1|]. 1: split; [assumption|]. 1: split; [exact ST1|]. 1: split; [unfold snfile_cells; match goal with H : rw_cells _ _ Fp _ |- _ => exact H end|]. 1: split; [exact CK1|]. 1: split; [ apply (proj2 (rw_cells_app psegs _ _ [_] _)); split; [exact DC1|];
        cbn [cells_size csize Nat.add]; rewrite Nat.add_0_r, Z2Nat.id by lia;
        apply (rw_cells_split_CB psegs _ _ [] (dn - Z.to_nat k2) _ [] [1; dn - Z.to_nat k2 - 1]%nat) in DR; [ | cbn; lia ];
        cbn [mk_CB_cells app firstn skipn] in DR; rewrite Erest, ?skipn_skipn in DR;
        replace (S (Z.to_nat 0 + Z.to_nat k2))%nat with (S (Z.to_nat k2)) in DR by lia; rewrite firstn_O in DR;
        replace (dn - S (Z.to_nat k2))%nat with (dn - Z.to_nat k2 - 1)%nat by lia;
        rewrite firstn_all2 in DR by (rewrite length_skipn, LJ; lia);
        first [exact DR | let t := type of DR in idtac "DR:" t; match goal with |- ?g => idtac "GOAL:" g end; fail]
      | first [left; exact L0 | right; assumption] ]. }
  zs. brf K.
  - (* k2 = 0: nothing to copy *)
    replace (Z_to_bv 64 cs : word) with (Z_to_bv 64 (cs + k2) : word) by (rewrite K, Z.add_0_r; reflexivity).
    eapply (TAIL m x1 x11 x12 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 junk); try eassumption.
    + replace (cs + k2)%Z with cs by lia. replace (cn - k2)%Z with cn by lia. exact CKC.
    + rewrite K. cbn [Z.to_nat firstn]. apply (rw_cells_split_CB psegs _ _ [] dn junk [] [0; dn]%nat) in DST; [|cbn; lia].
      cbn [mk_CB_cells app firstn skipn] in DST. apply (proj1 (rw_cells_app psegs _ _ [_] _)) in DST. exact (proj1 DST).
    + rewrite K, Z.add_0_r. replace (dn - Z.to_nat 0)%nat with dn by lia. exact DST.
    + rewrite K. reflexivity.
    + unfold hide in CHb, CHSEP. destruct CHb as [L0 | CH]; [left; exact L0|]. destruct CHSEP as [L0 | (CS1 & CS2 & CS3)]; [left; exact L0|].
      right. split; [exact CH|]. split; [exact CS3 | exact CS2].
  - (* k2 <> 0: memcpy(c->s, s, k2) *)
    unfold hide in CHb, CHSEP. destruct CHb as [L0 | CH]; [exfalso; lia|]. destruct CHSEP as [L0 | (CS1 & CS2 & CS3)]; [exfalso; lia|].
    pose proof (bytes_at_bound _ _ _ _ CH) as BSB.
    apply (rw_cells_split_CB psegs _ _ [] dn junk [] [Z.to_nat k2; dn - Z.to_nat k2]%nat) in DST; [ | cbn; lia ].
    cbn [mk_CB_cells app] in DST.
    apply (proj1 (rw_cells_app psegs _ _ [_] _)) in DST. destruct DST as [DSTa DSTb]. cbn [cells_size csize Nat.add] in DSTb.
    (* the             first k2 bytes of the chunk *)
    pose proof (bytes_at_app psegs m Sa (firstn (Z.to_nat k2) bs) (skipn (Z.to_nat k2) bs)) as BAPP. rewrite firstn_skipn in BAPP.
    destruct (proj1 BAPP CH) as [SRCa SRCb]. clear BAPP.
    zs. zs. zs.
    eapply evt_cut.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.F_fwritex_gen.memcpy_callw with (src := firstn (Z.to_nat k2) bs) (junk := firstn (Z.to_nat k2) junk);
        [ exact SRCa | rewrite length_firstn; lia | exact DSTa | lia | lia | lia | lia | exact MI ]. }
    cbv beta. intros ms' P. unfold memcpy_postv in P.
    destruct P as (x5' & x6' & x7' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28' & x29' & x30' & x31' & m' & -> & MUc & WMc & MIc & DSTa' & SRCa').
    clear SRCa.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    (* c->s += k2; c->n -= k2 *)
    zs. zs. zs. zs. zs. zs.
    eapply TAIL; try eassumption.
    + rewrite Nat.add_0_r in DSTb. rewrite firstn_all2 in DSTb by (rewrite length_skipn, LJ; lia).
      eapply (fun HH => HH). replace (cs + k2)%Z with (cs + Z.of_nat (Z.to_nat k2))%Z by lia. exact DSTb.
    + reflexivity.
    + right. split; [|split; [exact CS3 | exact CS2]].
      match goal with H : bytes_at _ ?mm Sa bs |- bytes_at _ ?mm Sa bs => exact H | |- ?g => idtac "CHUNK GOAL:" g; repeat match goal with H : bytes_at _ _ _ _ |- _ => let t := type of H in idtac "HAVE:" t; fail end end.
Qed.

(* ================================================================= *)
(** ** part 1b, from        : k2 = MIN(c->n, l) then part 2.  s3 (x19) = c->n, a0 (x10) = c->s *)
(* ================================================================= *)
Lemma snw1b : forall (x1 gp tp t0 t1 t2 x11 x12 a3 a4 a5 a6 a7 x20 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rav spv s0v s1v s2v s3v s4v s5v : word) (j8 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m0 m : mem)
    (Fp cs cn Dlo Dhi bufp Sa l : Z) (flags mode : word) (wend wpos wbase bsz : Z) (bs junk : list byte) (dn : nat) (lo : Z),
  let sp := (bv_unsigned spv - 64)%Z in
  rw_cells psegs m sp (snw_frame j8 s5v s4v s3v s2v s1v s0v rav) ->
  rw_cells psegs m Fp (snfile_cells flags wend wpos wbase bufp bsz mode (Fp + 232)) ->
  rw_cells psegs m (Fp + 232) [C8 (Z_to_bv 64 cs); C8 (Z_to_bv 64 cn)] ->
  rw_cells psegs m cs [CB dn junk] -> Z.of_nat dn = cn + 1 ->
  (l = 0 \/ bytes_at psegs m Sa bs) -> zlength bs = l ->
  (0 <= cn) -> (cs + cn + 1 <= 2^47) -> (0 <= bufp < 2^64) -> (0 <= Sa) -> (Sa + l < 2^63) -> (0 <= l) ->
  (Fp + 248 <= 2^47) ->
  stk psegs m lo sp -> (lo + 64 <= bv_unsigned spv) -> (0 <= lo) -> (bv_unsigned spv + SNB_OFF <= Fp) -> mem_inv psegs m ->
  munch [(lo, bv_unsigned spv); (Fp + 232, Fp + 248); (Dlo, Dhi); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m0 m -> wmono psegs m0 m ->
  (Fp + 248 <= cs) -> (Dlo <= cs) -> (cs + cn + 1 <= Dhi) ->
  (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned spv <= Sa) /\ (Sa + l <= Fp - SNB_OFF \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))) ->
  evt psegs (snw2_post rav spv gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc Fp cs cn Dlo Dhi bufp Sa l (Z.min cn l) flags mode wend wpos wbase bsz bs dn junk lo m0)
    (MS (mkR x1 (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 cs) x11 x12 a3 a4 a5 a6 a7
             (Z_to_bv 64 Sa) (Z_to_bv 64 cn) x20 (Z_to_bv 64 (Fp + 232)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_sn_write + 0x74))) fc None m (seg_rom psegs)).
Proof.
  intros until lo. cbv zeta. intros FR FC CKC DST Hdn CH LB Hcn Hhi Hbufp HS HSl Hl HFhi ST LO LO0 SPF MI MU WM DSEP DLO DHI CHSEP.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  unfold SNB_OFF in *. unfold zlength in *.
  pose_word_ranges.
  assert (CHb : hide (l = 0 \/ bytes_at psegs m Sa bs)) by exact CH. clear CH.
  change (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned spv <= Sa) /\ (Sa + l <= Fp - 352 \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa)))%Z
    with (hide (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned spv <= Sa) /\ (Sa + l <= Fp - 352 \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))))%Z in CHSEP.
  zs. brf K.
  - (* cn <u l : k2 = cn *)
    rewrite (Z.min_l cn l) by lia.
    eapply snw2; unfold hide in *; try eassumption; try lia.
  - (* k2 = l *)
    zs. rewrite (Z.min_r cn l) by lia.
    eapply snw2; unfold hide in *; try eassumption; try lia.
Qed.

(* ================================================================= *)
(** ** the whole function *)
(* ================================================================= *)
Definition sn_write_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp cs cn bufp Sa l : Z) (flags mode : word) (wend bsz : Z) (pend bs : list byte) (dn : nat) (junk : list byte) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    let K := Z.min cn (zlength pend + l) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (Fp + 232, Fp + 248); (cs, cs + cn + 1); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' Fp (snfile_cells flags wend bufp bufp bufp bsz mode (Fp + 232))
    /\ rw_cells psegs m' (Fp + 232) [C8 (Z_to_bv 64 (cs + K)); C8 (Z_to_bv 64 (cn - K))]
    /\ rw_cells psegs m' cs [CB (Z.to_nat K) (firstn (Z.to_nat K) (pend ++ bs)); CB 1 [Z_to_bv 8 0];
                          CB (dn - S (Z.to_nat K)) (skipn (S (Z.to_nat K)) junk)]
    /\ bytes_at psegs m' (Fp - SNB_OFF) pend
    /\ (l = 0 \/ bytes_at psegs m' Sa bs).

(** [sn_write(f, s, l)] in the geometry of vsnprintf: a0 = f = Fp (the FILE, [snfile_cells] with
    wbase = the lent buffer Fp - 352 holding the [pend] buffered bytes and the cookie at Fp + 232 =
    (cs, cn)), a1 = s, a2 = l; the destination [cs, cs + cn + 1) lies above Fp + 248; the chunk
    [bs] (read only when l > 0) lies in rodata / frames below the lent buffer / above the cookie,
    never inside the destination. *)
Lemma sn_write_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp cs cn bufp Sa l : Z) (flags mode : word) (wend bsz : Z) (pend bs junk : list byte) (dn : nat) (lo : Z),
  a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 Sa -> a2 = Z_to_bv 64 l ->
  rw_cells psegs m Fp (snfile_cells flags wend (Fp - SNB_OFF + zlength pend) (Fp - SNB_OFF) bufp bsz mode (Fp + 232)) ->
  rw_cells psegs m (Fp + 232) [C8 (Z_to_bv 64 cs); C8 (Z_to_bv 64 cn)] ->
  rw_cells psegs m cs [CB dn junk] -> Z.of_nat dn = cn + 1 ->
  bytes_at psegs m (Fp - SNB_OFF) pend -> (zlength pend <= 80) ->
  (l = 0 \/ bytes_at psegs m Sa bs) -> zlength bs = l ->
  (0 <= cn) -> (cs + cn + 1 <= 2^47) -> (0 <= bufp < 2^64) -> (0 <= Sa) -> (Sa + l < 2^63) ->
  (Fp + 248 <= 2^47) ->
  stk psegs m lo (bv_unsigned sp) -> (lo + 64 <= bv_unsigned sp) -> (0 <= lo) -> (bv_unsigned sp + SNB_OFF <= Fp) -> mem_inv psegs m ->
  (Fp + 248 <= cs) ->
  (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned sp <= Sa) /\ (Sa + l <= Fp - SNB_OFF \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))) ->
  evt psegs (sn_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp cs cn bufp Sa l flags mode wend bsz pend bs dn junk lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 SN_WRITE) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros -> -> -> FC CKC DST Hdn PEND LP CH LB Hcn Hhi Hbufp HS HSl HFhi ST LO LO0 SPF MI DSEP CHSEP.
  unfold SN_WRITE, SNB_OFF in *.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  pose proof (bytes_at_bound _ _ _ _ PEND) as BB.
  pose proof (rw_CB_length _ _ _ _ DST) as LJ.
  unfold zlength in *.
  set (p := Z.of_nat (length pend)) in *.
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp + 232, Fp + 248); (cs, cs + cn + 1); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose_word_ranges.
  change (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned sp <= Sa) /\ (Sa + l <= Fp - 352 \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa)))%Z
    with (hide (l = 0 \/ ((Sa + l <= lo \/ bv_unsigned sp <= Sa) /\ (Sa + l <= Fp - 352 \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))))%Z in CHSEP.
  assert (CHb : hide (l = 0 \/ bytes_at psegs m Sa bs)) by exact CH. clear CH.
  unfold snfile_cells in FC.
  destruct (stk_split psegs _ lo (bv_unsigned sp - 64) (bv_unsigned sp) ST ltac:(lia)) as [STlo ST'].
  carve_frame 64%nat ST'.
  do 8 zs.
  (* x8 = l, x18 = s, x9 = f; c = f->cookie; k1 = MIN(c->n, wpos - wbase) *)
  do 7 zs.
  zs. replace (Fp - 352 + p - (Fp - 352))%Z with p by lia.
  zs.
  (* the common continuation at         (part 1b) after the first block, with k1 bytes of the buffer copied *)
  assert (MID : forall (m1 : mem) (y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 x20 y28 y29 y30 y31 : word) (k1 : Z),
    k1 = Z.min cn p ->
    rw_cells psegs m1 (bv_unsigned sp - 64) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 junk0))))))); C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegs m1 Fp (snfile_cells flags wend (Fp - 352 + p) (Fp - 352) bufp bsz mode (Fp + 232)) ->
    rw_cells psegs m1 (Fp + 232) [C8 (Z_to_bv 64 (cs + k1)); C8 (Z_to_bv 64 (cn - k1))] ->
    rw_cells psegs m1 cs [CB (Z.to_nat k1) (firstn (Z.to_nat k1) pend)] ->
    rw_cells psegs m1 (cs + k1) [CB (dn - Z.to_nat k1) (skipn (Z.to_nat k1) junk)] ->
    bytes_at psegs m1 (Fp - 352) pend -> (l = 0 \/ bytes_at psegs m1 Sa bs) ->
    stk psegs m1 lo (bv_unsigned sp - 64) -> mem_inv psegs m1 ->
    munch [(lo, bv_unsigned sp); (Fp + 232, Fp + 248); (cs, cs + cn + 1); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m m1 -> wmono psegs m m1 ->
    evt psegs (sn_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp cs cn bufp Sa l flags mode wend bsz pend bs dn junk lo m)
      (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp - 64)) gp tp y5 y6 y7 (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 (cs + k1)) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 Sa) (Z_to_bv 64 (cn - k1)) x20 (Z_to_bv 64 (Fp + 232)) s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrU.f_sn_write + 0x74))) fc None m1 (seg_rom psegs))).
  { intros m1 y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 x20 y28 y29 y30 y31 k1 Ek1 FR1 FC1 CK1 DC1 DR1 PEND1 CH1 ST1 MI1 MU1 WM1.
    assert (Hk1 : 0 <= k1 <= cn /\ k1 <= p) by (destruct (Z.min_spec cn p) as [[? E]|[? E]]; rewrite E in Ek1; lia).
    pose proof (rw_CB_length _ _ _ _ DR1) as LR1.
    eapply evt_mono.
    { eapply (snw1b y1 gp tp y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x20 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 ra sp s0 s1 s2 s3 s4 s5 _ F fc m1 m1
                     Fp (cs + k1) (cn - k1) (cs + k1) (cs + cn + 1) bufp Sa l flags mode wend (Fp - 352 + p) (Fp - 352) bsz bs (skipn (Z.to_nat k1) junk) (dn - Z.to_nat k1)%nat lo);
        unfold hide in *; unfold SNB_OFF; try eassumption; try lia; try apply munch_refl; try apply wmono_refl.
      all: match goal with |- ?g => idtac "REMAINING:" g end.
      all: destruct CHSEP as [L0|(C1 & C2 & C3)]; [left; exact L0 | right]; split; [exact C1|]; split; [exact C2 | lia]. }
    cbv beta. intros ms' P. unfold snw2_post in P. unfold sn_write_post. unfold SNB_OFF.
    destruct P as (z5 & z6 & z7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z28 & z29 & z30 & z31 & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & CK2 & DST2 & CH2).
    exists z5, z6, z7, b1, b2, b3, b4, b5, b6, b7, z28, z29, z30, z31, m2. cbv zeta. unfold zlength. fold p.
    set (k2 := Z.min (cn - k1) l) in *.
    assert (Hk2 : 0 <= k2 <= cn - k1 /\ k2 <= l) by (destruct (Z.min_spec (cn - k1) l) as [[? E]|[? E]]; unfold k2; rewrite E; lia).
    assert (EK : Z.min cn (p + l) = k1 + k2).
    { unfold k2. destruct (Z.min_spec cn p) as [[? E]|[? E]]; rewrite E in Ek1; destruct (Z.min_spec (cn - k1) l) as [[? E']|[? E']]; rewrite E';
      destruct (Z.min_spec cn (p + l)) as [[? E'']|[? E'']]; rewrite E''; lia. }
    rewrite EK.
    split; [reflexivity|].
    split. { eapply munch_trans; [exact MU1 |]. eapply munch_weaken; [|exact MU2]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2]|]. split; [exact MI2|]. split; [exact ST2|]. split; [exact FC2|].
    split. { replace (cs + (k1 + k2))%Z with (cs + k1 + k2)%Z by lia. replace (cn - (k1 + k2))%Z with (cn - k1 - k2)%Z by lia. exact CK2. }
    split.
    { (* the destination: [k1 buffered | k2 chunk | NUL | rest] *)
      assert (DC1' : rw_cells psegs m2 cs [CB (Z.to_nat k1) (firstn (Z.to_nat k1) pend)]).
      { eapply rw_cells_transport; [exact DC1 | exact MU2 | exact WM2 | cbn [disjoint_from cells_size csize Nat.add]; lia]. }
      replace (Z.to_nat (k1 + k2)) with (Z.to_nat k1 + Z.to_nat k2)%nat by lia.
      rewrite (firstn_app_min (Z.to_nat p) (Z.to_nat l) (Z.to_nat k1 + Z.to_nat k2) pend bs) by lia.
      replace (Nat.min (Z.to_nat k1 + Z.to_nat k2) (Z.to_nat p)) with (Z.to_nat k1) by lia.
      replace (Z.to_nat k1 + Z.to_nat k2 - Z.to_nat p)%nat with (Z.to_nat k2) by lia.
      lazymatch goal with |- rw_cells _ _ cs (?c1 :: ?rest) =>
        change (c1 :: rest) with ([] ++ [CB (Z.to_nat k1 + Z.to_nat k2) (firstn (Z.to_nat k1) pend ++ firstn (Z.to_nat k2) bs)] ++ rest) end.
      replace (CB (Z.to_nat k1 + Z.to_nat k2) (firstn (Z.to_nat k1) pend ++ firstn (Z.to_nat k2) bs))
        with (CB (cells_size [CB (Z.to_nat k1) (firstn (Z.to_nat k1) pend); CB (Z.to_nat k2) (firstn (Z.to_nat k2) bs)])
                 (cells_bytes [CB (Z.to_nat k1) (firstn (Z.to_nat k1) pend); CB (Z.to_nat k2) (firstn (Z.to_nat k2) bs)]))
        by (cbn [cells_size cells_bytes csize cbytes app]; rewrite Nat.add_0_r, app_nil_r; reflexivity).
      apply rw_cells_merge. cbn [app].
      apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact DC1'|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      rewrite skipn_skipn in DST2. replace (S (Z.to_nat k2) + Z.to_nat k1)%nat with (S (Z.to_nat k1 + Z.to_nat k2)) in DST2 by lia.
      replace (dn - Z.to_nat k1 - S (Z.to_nat k2))%nat with (dn - S (Z.to_nat k1 + Z.to_nat k2))%nat in DST2 by lia.
      exact DST2. }
    split. { pose proof (bytes_at_bound _ _ _ _ PEND1) as PB1. eapply bytes_at_transport; [exact PEND1 | exact MU2 | cbn [disjoint_from]; unfold SNB_OFF in *; subst p; lia]. }
    exact CH2. }
  (* from         with k1 = MIN(c->n, p) in s4 (x20): copy the buffered bytes, update the cookie, then MID *)
  assert (MID0 : forall (k1 : Z) (y13 : word), k1 = Z.min cn p ->
    evt psegs (sn_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp cs cn bufp Sa l flags mode wend bsz pend bs dn junk lo m)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 64)) gp tp t0 t1 t2 (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 p) (Z_to_bv 64 (Fp - 352)) (Z_to_bv 64 l) y13 a4 a5 a6 a7
               (Z_to_bv 64 Sa) (Z_to_bv 64 cn) (Z_to_bv 64 k1) (Z_to_bv 64 (Fp + 232)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_sn_write + 0x4c))) fc None m0 (seg_rom psegs))).
  { intros k1 y13 Ek1.
    assert (Hk1 : 0 <= k1 <= cn /\ k1 <= p) by (destruct (Z.min_spec cn p) as [[? E]|[? E]]; rewrite E in Ek1; lia).
    (* the chunk in the current memory (the prologue only wrote the frame) *)
    assert (CH0 : l = 0 \/ bytes_at psegs m0 Sa bs).
    { unfold hide in CHb, CHSEP. destruct CHb as [L0|CH]; [left; exact L0|]. destruct CHSEP as [L0|(C1 & C2 & C3)]; [left; exact L0|right].
      pose proof (bytes_at_bound _ _ _ _ CH) as CBND.
      eapply bytes_at_transport; [exact CH | exact MU | cbn [disjoint_from]; lia]. }
    clear CHb.
    zs. zs. brf K2.
    - (* k1 = 0 *)
      replace (Z_to_bv 64 cs : word) with (Z_to_bv 64 (cs + k1) : word) by (rewrite K2, Z.add_0_r; reflexivity).
      replace (Z_to_bv 64 cn : word) with (Z_to_bv 64 (cn - k1) : word) by (rewrite K2, Z.sub_0_r; reflexivity).
      eapply (MID m0); try eassumption.
      + rewrite K2, Z.add_0_r, Z.sub_0_r. exact CKC.
      + rewrite K2. cbn [Z.to_nat firstn]. apply (rw_cells_split_CB psegs _ _ [] dn junk [] [0; dn]%nat) in DST; [|cbn; lia].
        cbn [mk_CB_cells app firstn skipn] in DST. apply (proj1 (rw_cells_app psegs _ _ [_] _)) in DST. exact (proj1 DST).
      + rewrite K2, Z.add_0_r. replace (dn - Z.to_nat 0)%nat with dn by lia. exact DST.
    - (* k1 > 0: memcpy(c->s, wbase, k1) *)
      apply (rw_cells_split_CB psegs _ _ [] dn junk [] [Z.to_nat k1; dn - Z.to_nat k1]%nat) in DST; [ | cbn; lia ].
      cbn [mk_CB_cells app] in DST.
      apply (proj1 (rw_cells_app psegs _ _ [_] _)) in DST. destruct DST as [DSTa DSTb]. cbn [cells_size csize Nat.add] in DSTb.
      pose proof (bytes_at_app psegs m0 (Fp - 352) (firstn (Z.to_nat k1) pend) (skipn (Z.to_nat k1) pend)) as BAPP. rewrite firstn_skipn in BAPP.
      destruct (proj1 BAPP PEND) as [SRCa SRCb]. clear BAPP.
      (* the chunk: either absent (l = 0) or a plain fact with its separation, so that it rides along *)
      assert (CASES : l = 0 \/ (bytes_at psegs m0 Sa bs /\ (Sa + l <= lo \/ bv_unsigned sp <= Sa) /\ (Sa + l <= Fp - 352 \/ Fp + 248 <= Sa) /\ (Sa + l <= cs \/ cs + cn + 1 <= Sa))%Z).
      { unfold hide in CHSEP. destruct CHSEP as [L0|(C1 & C2 & C3)]; [left; exact L0|]. destruct CH0 as [L0|CH]; [left; exact L0|right]. split; [exact CH|]. split; [exact C1|]. split; [exact C2|exact C3]. }
      clear CH0 CHSEP.
      1: destruct CASES as [L0 | (CH & C1 & C2 & C3)].
2: ( zs; zs;
        eapply evt_cut;
        [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.F_fwritex_gen.memcpy_callw with (src := firstn (Z.to_nat k1) pend) (junk := firstn (Z.to_nat k1) junk);
          [ exact SRCa | rewrite length_firstn; lia | exact DSTa | lia | lia | lia | lia | exact MI ]
        | ];
        cbv beta; intros ms' P; unfold memcpy_postv in P;
        destruct P as (x5' & x6' & x7' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28' & x29' & x30' & x31' & m' & -> & MUc & WMc & MIc & DSTa' & SRCa');
        clear SRCa SRCb;
        lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc; clear MUc WMc; try clear MI end;
        fix_ret;
        (* c->s += k1; c->n -= k1 *)
        do 6 zs;
        eapply (MID _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k1 Ek1); try eassumption;
        [ rewrite Nat.add_0_r in DSTb; rewrite firstn_all2 in DSTb by (rewrite length_skipn, LJ; lia);
          eapply (fun HH => HH); replace (cs + k1)%Z with (cs + Z.of_nat (Z.to_nat k1))%Z by lia; exact DSTb
        | first [ left; exact L0 | right; match goal with H : bytes_at _ ?mm Sa bs |- bytes_at _ ?mm Sa bs => exact H end ] ] ).
1: ( zs; zs;
        eapply evt_cut;
        [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.F_fwritex_gen.memcpy_callw with (src := firstn (Z.to_nat k1) pend) (junk := firstn (Z.to_nat k1) junk);
          [ exact SRCa | rewrite length_firstn; lia | exact DSTa | lia | lia | lia | lia | exact MI ]
        | ];
        cbv beta; intros ms' P; unfold memcpy_postv in P;
        destruct P as (x5' & x6' & x7' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28' & x29' & x30' & x31' & m' & -> & MUc & WMc & MIc & DSTa' & SRCa');
        clear SRCa SRCb;
        lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc; clear MUc WMc; try clear MI end;
        fix_ret;
        (* c->s += k1; c->n -= k1 *)
        do 6 zs;
        eapply (MID _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k1 Ek1); try eassumption;
        [ rewrite Nat.add_0_r in DSTb; rewrite firstn_all2 in DSTb by (rewrite length_skipn, LJ; lia);
          eapply (fun HH => HH); replace (cs + k1)%Z with (cs + Z.of_nat (Z.to_nat k1))%Z by lia; exact DSTb
        | first [ left; exact L0 | right; match goal with H : bytes_at _ ?mm Sa bs |- bytes_at _ ?mm Sa bs => exact H end ] ] ). }
  zs. brf K1.
  - (* cn <u p : k1 = cn *) eapply MID0. rewrite Z.min_l by lia. reflexivity.
  - zs. eapply MID0. rewrite Z.min_r by lia. reflexivity.
Qed.
