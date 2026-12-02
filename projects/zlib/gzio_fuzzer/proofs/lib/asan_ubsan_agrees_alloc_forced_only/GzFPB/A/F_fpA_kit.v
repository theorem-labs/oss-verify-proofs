(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/F_pad.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 85 of its 135 lines of code are new or changed and 260 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/GzFPB/A/F_fpA_kit.v of this fuzz target, with its module paths changed; 2 of its 135 lines of code are new or changed and 2 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import FX_lib F_memcpy F_fwritex Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import R_m2s I_consts I_qck D_kit F_achk I_memsetw F_fwritex_fit F_fwritex_sn.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Definition FP_PFX_A : Z := 79898.
Definition FP_DOT_A : Z := 82472.
Definition FP_inf_A : Z := 0x16fcc.   Definition FP_INF_A : Z := 0x18ecc.
Definition FP_NAN_A : Z := 0x1dfa9.   Definition FP_nan_A : Z := 0x1ea2d.
Definition rod_chk_fp (m : mem) : Prop :=
  chkr m FP_PFX_A 18 /\ chkr m FP_DOT_A 1 /\ chkr m FP_inf_A 3 /\ chkr m FP_INF_A 3 /\ chkr m FP_NAN_A 3 /\ chkr m FP_nan_A 3.


Definition frx_cell (m : mem) : Prop := ro_cells bsegs m 0xca7a8 [C8 (Z_to_bv 64 0xba714)].

Definition fpA_ctx (m : mem) (lo q : Z) : Prop :=
  kHighShadowEnd + 8 <= lo /\ ictx m /\ (forall p n, lo <= p -> p + n <= q -> chkr m p n) /\ rod_chk_fp m /\ frx_cell m.


Fixpoint above (lo : Z) (W : list (Z * Z)) : Prop :=
  match W with [] => True | (a, _) :: W' => lo <= a /\ above lo W' end.

Lemma above_outside : forall lo W x, above lo W -> x < lo -> outside W x.
Proof. induction W as [|[a b] W IH]; intros x H Hx; cbn in *; [exact I|]. destruct H as [H1 H2]. split; [lia | apply IH; assumption]. Qed.

Lemma chkr_above : forall W m m' lo p n, chkr m p n -> munch W m m' -> above lo W -> kHighShadowEnd + 8 <= lo -> chkr m' p n.
Proof.
  intros W m m' lo p n C MU AB HLO. apply (chkr_munch W m m' p n C MU).
  intros x Hx. apply (above_outside lo W x AB). unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *. lia.
Qed.

Lemma ictx_above : forall W m m' lo, ictx m -> munch W m m' -> wmono bsegs m m' -> above lo W -> kHighShadowEnd + 8 <= lo -> ictx m'.
Proof.
  intros W m m' lo C MU WM AB HLO. apply (ictx_munch W m m' C MU WM).
  intros x Hx. apply (above_outside lo W x AB). unfold in_rl, ICR, kHighShadowEnd in *. lia.
Qed.

Lemma fpA_ctx_munch : forall W m m' lo q, fpA_ctx m lo q -> munch W m m' -> wmono bsegs m m' -> above lo W -> fpA_ctx m' lo q.
Proof.
  intros W m m' lo q (HLO & IC & CK & (R1 & R2 & R3 & R4 & R5 & R6) & FRX) MU WM AB.
  split; [exact HLO|]. split; [exact (ictx_above W m m' lo IC MU WM AB HLO)|].
  split; [intros p n H1 H2; exact (chkr_above W m m' lo p n (CK p n H1 H2) MU AB HLO)|].
  split; [repeat split; eapply chkr_above; eauto|].
  unfold frx_cell in *. apply (ro_cells_agree bsegs m m' _ _ FRX). apply (agree_of_munch W m m' _ MU).
  intros x Hx. apply (above_outside lo W x AB). cbn [cells_size csize Nat.add] in Hx. unfold kHighShadowEnd in *. lia.
Qed.


Lemma fpA_ctx_sub : forall m lo q lo' q', fpA_ctx m lo q -> lo <= lo' -> q' <= q -> fpA_ctx m lo' q'.
Proof.
  intros m lo q lo' q' (HLO & IC & CK & ROD & FRX) H1 H2.
  split; [lia|]. split; [exact IC|]. split; [intros p n A1 A2; apply CK; lia|]. split; [exact ROD | exact FRX].
Qed.


Lemma rod_fp_pfx : forall m prefix pl, rod_chk_fp m -> 0 <= prefix -> 0 <= pl -> prefix + pl <= 18 -> chkr m (FP_PFX_A + prefix) pl.
Proof. intros m prefix pl (R1 & _) H1 H2 H3. apply (chkr_sub m FP_PFX_A 18); [exact R1 | lia | lia | lia]. Qed.




Section WithRIP.
Hypothesis RIP : rip_stmt.


Notation FWX_DEPTH := 2304%Z (only parsing).


Definition fwritex_postZ (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0)
    (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk : list byte)
    (S : Z) (bs : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.of_nat (length bs))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(q - FWX_DEPTH, q);
              (B + Z.of_nat (length content), B + Z.of_nat (length content) + Z.of_nat (length bs));
              (Fp + 40, Fp + 48)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' (q - FWX_DEPTH) q
    /\ wfile m' Fp fl0 j1 j2 lbfw B (content ++ bs) (skipn (length bs) junk)
    /\ bytes_at bsegs m' S bs.

Lemma fwritex_call : forall ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (q S L Fp : Z)
    (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk bs : list byte),
  wfile m Fp fl0 j1 j2 lbfw B content junk ->
  bytes_at bsegs m S bs ->
  Z.of_nat (length bs) = L ->
  (length bs <= length junk)%nat ->
  stk bsegs m (q - FWX_DEPTH) q ->
  mem_inv bsegs m ->
  (FWX_DEPTH <= q < 2^63)%Z -> (0 <= S)%Z -> (S + L < 2^64)%Z -> (0 <= Fp)%Z ->
  (Fp + 148 <= q - FWX_DEPTH \/ q <= Fp)%Z ->
  (B + Z.of_nat (length content) + Z.of_nat (length junk) <= q - FWX_DEPTH \/ q <= B)%Z ->
  (S + L <= q - FWX_DEPTH \/ q <= S)%Z ->
  (S + L <= B + Z.of_nat (length content) \/ B + Z.of_nat (length content) + L <= S)%Z ->
  (S + L <= Fp \/ Fp + 148 <= S)%Z ->

  (kHighShadowEnd + 8 <= q - FWX_DEPTH)%Z -> chkr m S L -> chkr m B (Z.of_nat (length content) + Z.of_nat (length junk)) -> ictx m ->
  evt bsegs (fwritex_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp fl0 j1 j2 lbfw B content junk S bs m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) (Z_to_bv 64 Fp) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xbdf08) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until bs. intros WF SRC LEN LE ST MI Hq HS HSL HFp SEP1 SEP2 SEP3 SEP4 SEP5 HSH CS CB IC.
  assert (HF : (Fp + 148 <= 2^64)%Z).
  { destruct WF as (FC & _). pose proof (rw_cells_bound _ _ _ _ FC) as BF. unfold FILE_cells in BF. cbn [cells_size csize Nat.add length] in BF.
    lia. }
  pose proof (chkr_bound _ _ _ CB) as (B0 & _).
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  assert (Es : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
  assert (El : bv_unsigned (Z_to_bv 64 L) = L) by (apply unsigned_lit; lia).
  assert (Ef : bv_unsigned (Z_to_bv 64 Fp) = Fp) by (apply unsigned_lit; lia).
  eapply evt_mono.
  { eapply (fwritex_spec_A RIP ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) (Z_to_bv 64 Fp)) with (lo := (q - 2304)%Z);
      rewrite ?Eq, ?Es, ?El, ?Ef; eauto; try lia.
    - rewrite LEN. exact CS.
    - apply (chkr_sub m B (Z.of_nat (length content) + Z.of_nat (length junk))); [exact CB | lia | lia | lia]. }
  intros ms' P. unfold fwritex_postA in P. rewrite !Eq, !Es, !Ef in P. exact P.
Qed.


Definition memset_postZ (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0)
    (D C N : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(D, D + N); (q - IMEMSET_DEPTH, q)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' (q - IMEMSET_DEPTH) q
    /\ rw_cells bsegs m' D [CB (Z.to_nat N) (repeat (Z_to_bv 8 (C mod 256)) (Z.to_nat N))].

Lemma memset_callZ : forall ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (q D C N : Z) (junk : list byte),
  rw_cells bsegs m D [CB (Z.to_nat N) junk] ->
  mem_inv bsegs m ->
  (0 <= q < 2^63)%Z -> (0 <= D)%Z -> (0 <= C < 2^64)%Z -> (0 <= N)%Z ->

  stk bsegs m (q - IMEMSET_DEPTH) q -> (kHighShadowEnd + 8 <= q - IMEMSET_DEPTH)%Z -> (D + N <= 2^47)%Z ->
  (N = 0 \/ D + N <= q - IMEMSET_DEPTH \/ q <= D)%Z -> chkr m D N -> ictx m ->
  evt bsegs (memset_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D C N m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 C) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x56ee0) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until junk. intros DST MI Hq HD HC HN ST HSH DN SEP CK (_ & ICM & _ & M2S).
  pose proof (chkr_chk_ok m D N CK) as CHK.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  zstep.
  eapply evt_mono.
  { eapply (imemset_spec RIP ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 C) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D C N junk (q - IMEMSET_DEPTH)%Z);
      rewrite ?Eq.
    all: first [reflexivity | exact ST | exact DST | exact MI | exact ICM | exact M2S | exact CHK | lia]. }
  cbv beta. intros ms' PS. unfold imemset_post in PS. rewrite !Eq in PS.
  destruct PS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU' & WM' & MI' & ST' & DC).
  unfold memset_postZ. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact ST'| exact DC].
Qed.
End WithRIP.
