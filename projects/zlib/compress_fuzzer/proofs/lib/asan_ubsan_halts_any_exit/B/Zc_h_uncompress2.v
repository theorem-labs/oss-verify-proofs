(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the reservation the system-call return clears and the path bound below the stack top). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_open.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 1244 of its 1263 lines of code are new or changed and 443 lines of the source are left out. *)
(* compress A's graded 1.4 edits carried onto cB2's B text by a 3-way merge,
   then B's 1.4 uncompress2_z register shapes: B keeps PL in s3 and left in s5, shad PS
   in the slot spa+16 (A: s5), so B's U2ST (and TDS here) has no s5v; the code after U2_END goes to s6 over U2_MAX. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApi ZHarness ZHarnessL ZInst ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_deflate Zc_u2facts Zc_ibridge Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface ZApiInst ZApiInstC ZApiOkC ZLoopFactsC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_unwind_chain RT_iface D_defs D_kit D_clx D_libiface I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ikit Zg_infl_ifaceA Zc_iface Zc_iendA Zc_u2walk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InflateBufC RefZApi RefInflateSafeD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation za := the_zapiC.
#[local] Transparent the_zapiC the_zapi.

Lemma outside_map_ranges : forall (ch : list (Z * Z)) x, (forall q k, In (q, k) ch -> ~ (q <= x < q + k)) ->
  outside (map (fun c => (fst c, fst c + snd c)) ch) x.
Proof.
  induction ch as [|[q k] ch IH]; intros x H; [exact I|]. cbn [map outside fst snd]. split; [exact (H q k (or_introl eq_refl))|].
  apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
Qed.

Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

(* the three uncompress traces end at uncompress2_z's record (RT_iface c70) *)
Lemma u2_trace_iinit : In [ZA_IINIT_RA; ZHC_UNC_RA] SITE_TRACES.
Proof. unfold SITE_TRACES. apply in_or_app. right. cbn. tauto. Qed.
Lemma u2_trace_infl1 : In [ZA_UPDW_RA; U2_RA_I1; ZHC_UNC_RA] SITE_TRACES.
Proof. unfold SITE_TRACES. apply in_or_app. right. cbn. tauto. Qed.
Lemma u2_trace_infl2 : In [ZA_UPDW_RA; U2_RA_I2; ZHC_UNC_RA] SITE_TRACES.
Proof. unfold SITE_TRACES. apply in_or_app. right. cbn. tauto. Qed.

Notation u2_tin := Zc_u2facts.u2_tin.
Notation u2_tout := Zc_u2facts.u2_tout.
Notation U2I := Zc_u2facts.U2I.

Definition u2pc (x : u2L za) : Z := if u2_aout za x =? 0 then U2_HA else U2_HB.

Definition destc (uc : list Z) (x : u2L za) : list Z := rev (u2_orev za x) ++ skipn (length (u2_orev za x)) uc.

Lemma destc_length : forall uc x, (length (u2_orev za x) <= length uc)%nat -> length (destc uc x) = length uc.
Proof. intros uc x H. unfold destc. rewrite length_app, length_rev, length_skipn. lia. Qed.

Section U2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable R : zrepsA.

Variables (PMc : Model -> Prop) (gp : word).
Variables (usp spa lo Fr U dlen PL C PS sp00 : Z) (src uc : list Z) (live0 : list (Z * Z)) (fr0 : list (Z * nat)) (m0 : word -> option byte).
Variables (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 : word).
Local Notation slen := (Prelim.zlength src).
Local Notation cra := (wz ZHC_UNC_RA).
Local Notation SS := (Fr + 32).
Local Notation mem := (word -> option byte).

Hypothesis G_low : sp00 - STACK_WIN <= lo.
Hypothesis G_room : lo + ZHC_WRAP_STACK <= usp.
Hypothesis G_top : usp + 16 <= USTACK_TOP.
Hypothesis G_sp0 : usp <= sp00.
Hypothesis G_sp0w : 0x7fff80000000 <= sp00 <= USTACK_TOP.
Hypothesis G_spa : usp + -176 <= spa <= usp + -160.
Hypothesis G_spa32 : spa mod 32 = 0.
Hypothesis G_usp : usp mod 16 = 0.
Hypothesis G_F64 : Fr mod 64 = 0.
Hypothesis G_Fseg : SEGTOP_A <= Fr.
Hypothesis G_Fhi : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis G_Flo : Fr + 256 <= lo.

Hypothesis G_fr0 : forall f k, In (f, k) fr0 ->
  0 < f /\ f + fs_size k <= lo /\ SEGTOP_A <= f /\ (f + fs_size k <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ (Fr + 256 <= f \/ f + fs_size k <= Fr) /\ (f + fs_size k <= shad Fr \/ shad Fr + 32 <= f) /\ (Fr + 256 <= shad f \/ shad (f + fs_size k) <= Fr).
Hypothesis G_fr0n : (length fr0 <= 1)%nat.

Definition apart (q k : Z) : Prop :=
  0 < q /\ q + k <= lo /\ (q + k <= 0x10000 \/ SEGTOP_A <= q) /\ (Fr + 256 <= q \/ q + k <= Fr) /\ (q + k <= shad Fr \/ shad Fr + 32 <= q)
  /\ (forall f j, In (f, j) fr0 -> (f + fs_size j <= q \/ q + k <= f) /\ (q + k <= shad f \/ shad (f + fs_size j) <= q)).
Hypothesis G_live0 : forall q k, In (q, k) live0 -> apart q k.
Hypothesis G_U : In (U, dlen) live0.
Hypothesis G_C : exists pd kd, In (pd, kd) live0 /\ pd <= C /\ C + slen <= pd + kd.
Hypothesis G_CU : C + slen <= U \/ U + dlen <= C.

(* destLen is the wrapper's stack copy above this frame, sourceLen's copy just below it (Zc_iface) *)
Hypothesis G_PLlo : usp <= PL.
Hypothesis G_PLhi : PL + 8 <= USTACK_TOP - 16.
Hypothesis G_PSPL : PS + 8 <= PL.
Hypothesis G_PL8 : PL mod 8 = 0.

Hypothesis G_PSlo : usp <= PS.
Hypothesis G_PShi : PS + 8 <= USTACK_TOP - 16.
Hypothesis G_PS8 : PS mod 8 = 0.
Hypothesis G_fp : fp_stop usp (bv_unsigned c0).   (* the caller's s0 ends the frame chain at this record *)
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZHC_WRAP_STACK, ZA_STACK in *; lia.

Lemma SEPH : Fr + 256 <= shad Fr \/ shad Fr + 32 <= Fr.
Proof. unfold shad, SHB, SEGTOP_A in *. clear - G_Fseg G_Fhi. Z.div_mod_to_equations. lia. Qed.
Lemma SHLO : shad Fr + 32 <= lo.
Proof. unfold shad, SHB, SEGTOP_A, STACK_WIN, ZHC_WRAP_STACK, ZA_STACK in *. clear - G_Fseg G_Fhi G_Flo G_low G_sp0w G_room G_sp0. Z.div_mod_to_equations. lia. Qed.

Lemma PL_facts : 0 < PL /\ usp <= PL /\ SEGTOP_A <= PL /\ PL + 8 < 2^47
  /\ (PL + 8 <= Fr \/ Fr + 256 <= PL) /\ (PL + 8 <= shad Fr \/ shad Fr + 32 <= PL)
  /\ (shad PL + 1 <= Fr \/ Fr + 256 <= shad PL) /\ shad PL + 1 <= lo /\ (PL + 8 <= shad PL \/ shad PL + 1 <= PL)
  /\ (forall q k, apart q k -> (q + k <= PL \/ PL + 8 <= q) /\ q + k <= PL + 8).
Proof.
  (* above lo, so above every frame / chunk / their shadows *)
  pose proof SHLO as SL. unfold SEGTOP_A, STACK_WIN, USTACK_TOP, ZHC_WRAP_STACK, ZA_STACK in *.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [unfold shad, SHB in *; clear - G_Fhi G_room G_top G_low G_sp0w G_PLlo G_PLhi; Z.div_mod_to_equations; lia|].
  split; [unfold shad, SHB in *; clear - G_room G_top G_low G_sp0w G_PLlo G_PLhi; Z.div_mod_to_equations; lia|].
  split; [unfold shad, SHB in *; clear - G_room G_top G_low G_sp0w G_PLlo G_PLhi; Z.div_mod_to_equations; lia|].
  intros q j (A0 & A1 & _). split; lia.
Qed.
(* a stack cell's shadow is no frame's shadow *)

Lemma shad_hi : shad 140737488355304 = 17594333495293.
Proof. reflexivity. Qed.
Lemma shad_lo : shad 0 = 2147450880.
Proof. reflexivity. Qed.
Lemma PS_facts : 0 < PS /\ PS + 8 < 2^47 /\ Fr + 256 <= PS /\ spa + 56 <= PS /\ shad Fr + 32 <= shad PS
  /\ (shad PS + 1 <= Fr \/ Fr + 256 <= shad PS) /\ shad PS + 1 <= spa /\ (PS + 8 <= shad PS \/ shad PS + 1 <= PS)
  /\ (PL + 8 <= PS \/ PS + 8 <= PL) /\ (shad PL + 1 <= PS \/ PS + 8 <= shad PL) /\ (PL + 8 <= shad PS \/ shad PS + 1 <= PL)
  /\ shad PS + 1 <= shad PL
  /\ (forall q k, apart q k -> q + k <= PS).
Proof.
  pose proof PL_facts as (B0 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9). pose proof SHLO as SL. pose proof SEPH as SH.
  unfold SEGTOP_A, STACK_WIN, USTACK_TOP, ZHC_WRAP_STACK, ZA_STACK in *.
  pose proof (shad_mono PS 140737488355304 ltac:(lia)) as HI. rewrite shad_hi in HI.
  pose proof (shad_mono 0 PS ltac:(lia)) as LO. rewrite shad_lo in LO.
  assert (X1 : shad Fr + 32 <= shad PS).
  { rewrite <- (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). apply shad_mono. lia. }
  assert (X5 : shad PS + 1 <= shad PL).
  { change 1 with (8 / 8) at 1. rewrite <- (shad_add PS 8) by (clear - G_PS8; Z.div_mod_to_equations; lia). apply shad_mono. lia. }
  split; [clear - G_PSlo G_room G_low G_sp0w G_sp0; lia|]. split; [clear - G_PShi; lia|]. split; [clear - G_PSlo G_room G_Flo; lia|].
  split; [clear - G_PSlo G_spa; lia|]. split; [exact X1|].
  split; [clear - G_Fhi LO HI; destruct G_Fhi as [H|H]; [right| left]; lia|]. split; [clear - HI G_spa G_room G_low G_sp0w G_sp0; lia|].
  split; [right; clear - HI G_PSlo G_room G_low G_sp0w G_sp0; lia|].
  split; [right; exact G_PSPL|]. split; [left; clear - B7 G_room G_PSlo; lia|].
  split; [right; clear - HI G_PLlo G_room G_low G_sp0w G_sp0; lia|]. split; [exact X5|].
  intros q j (A0 & A1 & A2 & A3 & A4 & A5). clear - A1 G_room G_PSlo. lia.
Qed.

Definition TDPFa (x : Z) : Prop :=
  spa <= x < usp \/ Fr <= x < Fr + 24 \/ shad Fr <= x < shad Fr + 32 \/ C <= x < C + slen \/ PL <= x < PL + 0.   (* read off ART (TDP_plsh) *)
Definition TDPF (x : Z) : Prop := TDPFa x \/ usp <= x < USTACK_TOP.
Definition CP (x : Z) : Prop := aclient live0 fr0 usp x /\ ~ (U <= x < U + dlen) /\ ~ (PL <= x < PL + 8) /\ ~ (PS <= x < PS + 8).
Definition KEEP (x : Z) : Prop := TDPF x \/ CP x.

Lemma keep_client : forall live x, (forall e, In e live0 -> In e live) -> KEEP x -> aclient live ((Fr, 2%nat) :: fr0) spa x.
Proof.
  intros live x HL [[[H|[H|[H|[H|H]]]]|H]|(H & _ & _ & _)].
  - left. ul.
  - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256. lia.
  - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
    rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32. exact H.
  - destruct G_C as (pd & kd & Hin & H1 & H2). right; right; left. exists pd, kd. split; [apply HL; exact Hin| lia].
  - lia.
  - left. ul.
  - destruct H as [H|[H|[(p & k & Hin & H')|[(f & k & Hin & H')|(f & k & Hin & H')]]]].
    + left. ul.
    + right; left. exact H.
    + right; right; left. exists p, k. split; [apply HL; exact Hin| exact H'].
    + right; right; right; left. exists f, k. split; [right; exact Hin| exact H'].
    + right; right; right; right. exists f, k. split; [right; exact Hin| exact H'].
Qed.

Lemma keep_not_strm : forall x, KEEP x -> ~ (SS <= x < SS + 112).
Proof.
  intros x [[[H|[H|[H|[H|H]]]]|H]|(H & _ & _ & _)].
  - clear - H G_Flo G_room G_spa. ul.
  - clear - H. lia.
  - pose proof SEPH. clear - H H0. lia.
  - destruct G_C as (pd & kd & Hin & H1 & H2). destruct (G_live0 pd kd Hin) as (_ & _ & _ & A & _). clear - H H1 H2 A. lia.
  - pose proof PL_facts as (_ & _ & _ & _ & _ & _ & B6 & _). clear - H B6. lia.
  - clear - H G_Flo G_room. ul.
  - destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + clear - H G_Flo G_room. ul.
    + pose proof (client_static_range x H). clear - H0 G_Fseg. ul.
    + destruct (G_live0 p k Hin) as (_ & _ & _ & A & _). clear - H A. lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A & _). pose proof (fs_size_nonneg k). clear - H A H0. lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & _ & _ & A). clear - H A. lia.
Qed.

Lemma keep_not_U : forall x, KEEP x -> ~ (U <= x < U + dlen).
Proof.
  intros x [[[H|[H|[H|[H|H]]]]|H]|(_ & H & _)]; [| | | | | | exact H]; destruct (G_live0 U dlen G_U) as (_ & A1 & _ & A3 & A4 & _).
  - clear - H A1 G_room G_spa. ul.
  - clear - H A3. lia.
  - clear - H A4. lia.
  - clear - H G_CU. lia.
  - pose proof PL_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & B9). destruct (B9 U dlen (G_live0 U dlen G_U)) as [_ B]. clear - H B. lia.
  - clear - H A1 G_room. ul.
Qed.

(* PL is a stack cell above usp, so only the frame-local part of KEEP misses it *)
Lemma keep_not_PL : forall x, TDPFa x -> ~ (PL <= x < PL + 8).
Proof.
  intros x [H|[H|[H|[H|H]]]]; pose proof PL_facts as (_ & B1 & _ & _ & B4 & B5 & _ & _ & B8 & B9).
  - clear - H B1 G_room G_spa. ul.
  - clear - H B4. lia.
  - clear - H B5. lia.
  - destruct G_C as (pd & kd & Hin & H1 & H2). destruct (B9 pd kd (G_live0 pd kd Hin)) as [B _]. clear - H B H1 H2. lia.
  - clear - H. lia.
Qed.

Lemma keep_not_chunk : forall q k x, apart q k -> (forall p k', In (p, k') live0 -> q + k <= p \/ p + k' <= q) -> KEEP x -> ~ (q <= x < q + k).
Proof.
  intros q k x (A0 & A1 & A2 & A3 & A4 & A5) DJ [[[H|[H|[H|[H|H]]]]|H]|(H & _ & _ & _)].
  - clear - H A1 G_room G_spa. ul.
  - clear - H A3. lia.
  - clear - H A4. lia.
  - destruct G_C as (pd & kd & Hin & H1 & H2). pose proof (DJ pd kd Hin). clear - H H0 H1 H2. lia.
  - pose proof PL_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & B9). destruct (B9 q k (conj A0 (conj A1 (conj A2 (conj A3 (conj A4 A5)))))) as [_ B]. clear - H B. lia.
  - clear - H A1 G_room. ul.
  - destruct H as [H|[H|[(p & k' & Hin & H)|[(f & k' & Hin & H)|(f & k' & Hin & H)]]]].
    + clear - H A1 G_room. ul.
    + pose proof (client_static_range x H). clear - H0 A2. ul.
    + pose proof (DJ p k' Hin). clear - H H0. lia.
    + destruct (A5 f k' Hin) as [B _]. pose proof (fs_size_nonneg k'). clear - H B H0. lia.
    + destruct (A5 f k' Hin) as [_ B]. clear - H B. lia.
Qed.

Definition TDPa (m : mem) : Prop :=
  (exists cs0, rw_cells bsegs m spa cs0 /\ Z.of_nat (cells_size cs0) = 8)
  /\ rw_cells bsegs m (spa + 8) [C8 (wz (shad PL)); C8 (wz (shad PS)); C8 (wz U)]   (* the slots (B's u2_wB: shad PS at spa+16) *)
  /\ (exists cs4, rw_cells bsegs m (spa + 32) cs4 /\ Z.of_nat (cells_size cs4) = 16)
  /\ rw_cells bsegs m (spa + 48) [C8 (wz Fr)]
  /\ (exists cs, rw_cells bsegs m (spa + 56) cs /\ Z.of_nat (cells_size cs) = usp + -104 - (spa + 56))
  /\ rw_cells bsegs m (usp + -104) (u2_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)
  /\ (exists h0 h1 h2, rw_cells bsegs m Fr [C8 h0; C8 h1; C8 h2])
  /\ rw_cells bsegs m (shad Fr) u2_sh0 /\ (exists js2, rw_cells bsegs m (shad Fr + 24) [CB 8 js2])
  /\ bytes_at bsegs m C (to_bytes src)
  /\ True.   (* TDP_plsh, off ART *)

Definition TDP (m : mem) : Prop :=
  TDPa m /\ rw_cells bsegs m PS [C8 (wz slen)] /\ True.

Lemma TDPa_agree : forall m m', TDPa m -> agree_on TDPFa m m' -> TDPa m'.
Proof.
  intros m m' ((cs0 & LOW0 & LSZ0) & SL & (cs4 & LOW4 & LSZ4) & SL48 & (cs & LOWC & LSZ) & SAV & (h0 & h1 & h2 & HDR) & SH & (js2 & SH2) & DB & PSH) AG.
  split. { exists cs0. split; [| exact LSZ0]. apply (rw_cells_agree_nw bsegs m m' _ _ LOW0). eapply agree_sub; [exact AG|]. intros x Hx. left. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SL). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. lia. }
  split. { exists cs4. split; [| exact LSZ4]. apply (rw_cells_agree_nw bsegs m m' _ _ LOW4). eapply agree_sub; [exact AG|]. intros x Hx. left. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SL48). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. lia. }
  split. { exists cs. split; [| exact LSZ]. apply (rw_cells_agree_nw bsegs m m' _ _ LOWC). eapply agree_sub; [exact AG|]. intros x Hx. left. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SAV). eapply agree_sub; [exact AG|]. intros x Hx. unfold u2_saved in Hx. cbn [cells_size csize Nat.add] in Hx. left. lia. }
  split. { exists h0, h1, h2. apply (rw_cells_agree_nw bsegs m m' _ _ HDR). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. right; left. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SH). eapply agree_sub; [exact AG|]. intros x Hx. unfold u2_sh0 in Hx. cbn [cells_size csize Nat.add] in Hx. right; right; left. lia. }
  split. { exists js2. apply (rw_cells_agree_nw bsegs m m' _ _ SH2). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. right; right; left. lia. }
  split. { apply (D_kit.bytes_at_agree bsegs m m' _ _ DB). eapply agree_sub; [exact AG|]. intros x Hx. right; right; right; left.
           unfold to_bytes in Hx. rewrite length_map in Hx. unfold Prelim.zlength. exact Hx. }
  exact I.
Qed.

Lemma TDP_agree : forall m m', TDP m -> agree_on TDPF m m' -> TDP m'.
Proof.
  intros m m' (TA & PSC & CH) AG.
  split; [apply (TDPa_agree m m' TA); eapply agree_sub; [exact AG|]; intros x Hx; left; exact Hx|].
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ PSC). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. right. ul. }
  exact I.
Qed.

Lemma TDP_plsh : forall (Σ : rts RT) (m : mem), ART RT Σ m -> rt_sp0 RT Σ = sp00 -> ro_cells bsegs m (shad PL) [C1 z8].
Proof.
  (* its shadow byte comes off ART, as PS's *)
  intros Σ m ART1 SP0.
  pose proof (af_acc_stack RT AF Σ m PL 8 ART1 ltac:(rewrite SP0; ul) ltac:(ul)) as ACC.
  pose proof (acc_granule0 m PL G_PL8 ACC) as BY.
  split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact BY]. pose proof (proj1 BY). lia.
Qed.

Lemma ps_shadow : forall (Σ : rts RT) (m : mem), ART RT Σ m -> rt_sp0 RT Σ = sp00 -> ro_cells bsegs m (shad PS) [C1 z8].
Proof.
  intros Σ m ART1 SP0.
  pose proof (af_acc_stack RT AF Σ m PS 8 ART1 ltac:(rewrite SP0; ul) ltac:(ul)) as ACC.
  pose proof (acc_granule0 m PS G_PS8 ACC) as BY.
  split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact BY]. pose proof (proj1 BY). lia.
Qed.

Lemma TDP_acc : forall m, TDPa m -> acc bsegs m SS ZS_SIZEOF.
Proof.
  intros m (_ & _ & _ & _ & _ & _ & _ & SH & _). unfold u2_sh0 in SH.
  change [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
          C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]
    with ([C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15))] ++
          [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
           C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ++
          [C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]) in SH.
  apply rw_cells_app in SH as (_ & SH). apply rw_cells_app in SH as (SH & _). cbn [cells_size csize Nat.add] in SH.
  apply rw_cells_bytes in SH. cbn [cells_bytes cbytes app] in SH.
  change ZS_SIZEOF with (8 * Z.of_nat 14). apply acc_of_zero_bytes; [clear - G_F64; Z.div_mod_to_equations; lia| unfold SEGTOP_A in *; lia|].
  rewrite (shad_add Fr 32) by (clear - G_F64; Z.div_mod_to_equations; lia). exact SH.
Qed.

Lemma SOK : forall (Σ : rts RT) (m : mem), rt_frames RT Σ = (Fr, 2%nat) :: fr0 -> TDPa m -> strm_ok RT Σ m SS.
Proof.
  intros Σ m A1 A2. split; [clear - G_F64; Z.div_mod_to_equations; lia|].
  split; [exists Fr, 2%nat; rewrite A1; split; [left; reflexivity| change (fs_size 2) with 256; unfold ZS_SIZEOF; lia]| exact (TDP_acc m A2)].
Qed.

Lemma ZAE : forall (Σ : rts RT) (m : mem), ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo spa -> rt_sp0 RT Σ = sp00 ->
  rt_frames RT Σ = (Fr, 2%nat) :: fr0 -> za_env RT Σ m (wz spa) lo.
Proof.
  intros Σ m A1 A2 A3 A4 A5. unfold za_env. rewrite unsigned_lit by ul. rewrite A4, A5. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact G_low|]. split; [ul|]. split; [ul|]. split; [clear - G_spa32; Z.div_mod_to_equations; lia|]. split; [ul|].
  cbn [length]. unfold FRAMES_MAX, ZA_FRAMES. clear - G_fr0n. lia.
Qed.

Lemma UW : forall (m : mem) (pre : list Z), TDP m -> In (pre ++ [ZHC_UNC_RA]) SITE_TRACES ->
  exists ras, In (pre ++ ras) SITE_TRACES /\ za_chain m (wz spa) (wz usp) ras.
Proof.
  intros m pre ((_ & _ & _ & _ & _ & SAV & _) & _ & _) IN. exists [ZHC_UNC_RA]. split; [exact IN|]. split; [discriminate|].
  unfold u2_saved in SAV.
  change [C8 c11; C8 c10; C8 c9; C8 c8; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1; C8 c0; C8 cra]
    with ([C8 c11; C8 c10; C8 c9; C8 c8; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1] ++ [C8 c0; C8 cra]) in SAV.
  apply rw_cells_app in SAV as (_ & REC). cbn [cells_size csize Nat.add] in REC. replace (usp + -104 + Z.of_nat 88) with (usp + -16) in REC by lia.
  assert (R0 : 0 <= bv_unsigned c0 < 2^64) by apply bv_unsigned_in_range.
  rewrite !unsigned_lit by ul. cbn [uw_chain]. split; [lia|]. split; [clear - G_usp; Z.div_mod_to_equations; lia|]. split; [ul|].
  exists (bv_unsigned c0). split; [exact R0|]. split; [rewrite !Z_to_bv_bv_unsigned; unfold ZHC_UNC_RA; exact REC| exact G_fp].
Qed.

Lemma chunks_apart : forall (Σ : rts RT) (m : mem) (ch : list (Z * Z)), ART RT Σ m -> rt_live RT Σ = ch ++ live0 -> rt_frames RT Σ = (Fr, 2%nat) :: fr0 ->
  rt_sp0 RT Σ = sp00 ->
  forall q k, In (q, k) ch -> apart q k /\ (forall p k', In (p, k') live0 -> q + k <= p \/ p + k' <= q).
Proof.
  intros Σ m ch ART1 LV FRS SP0 q k Hin.
  assert (INL : In (q, k) (rt_live RT Σ)) by (rewrite LV; apply in_or_app; left; exact Hin).
  assert (INF : In (Fr, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  destruct (af_live_range RT AF Σ m q k ART1 INL) as (R0 & R1 & R2). rewrite SP0 in R1.
  destruct (af_frames_range RT AF Σ m Fr 2%nat ART1 INF) as (_ & _ & _ & R3). change (fs_size 2) with 256 in R3.
  destruct (af_fshadow_apart RT AF Σ m Fr 2%nat ART1 INF) as (R4 & _). change (fs_size 2) with 256 in R4.
  rewrite (shad_add Fr 256) in R4 by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32 in R4.
  split.
  - split; [exact R0|]. split; [clear - R1 G_low; lia|]. split; [exact R2|]. split; [exact (R3 q k INL)|]. split; [exact (R4 q k INL)|].
    intros f j INf. assert (INF' : In (f, j) (rt_frames RT Σ)) by (rewrite FRS; right; exact INf).
    destruct (af_frames_range RT AF Σ m f j ART1 INF') as (_ & _ & _ & R5). destruct (af_fshadow_apart RT AF Σ m f j ART1 INF') as (R6 & _).
    split; [exact (R5 q k INL)| exact (R6 q k INL)].
  - intros p k' Hp. destruct (in_split _ _ Hin) as (l1 & l2 & E). rewrite E, <- app_assoc in LV. cbn [app] in LV.
    apply (af_live_disj RT AF Σ m q k p k' l1 (l2 ++ live0) ART1 LV). apply in_or_app. right. apply in_or_app. right. exact Hp.
Qed.

Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HINFL : inflate_cpsG RT R.
Hypothesis G_dlen : 0 < dlen <= zc_bound za (ZC_MAX - 3).
Hypothesis G_slen : 0 <= slen <= zc_bound za (ZC_MAX - 3).
Hypothesis G_bytes : Forall (fun c => 0 <= c < 256) src.
Hypothesis G_C0 : 0 < C.
Hypothesis G_U0 : 0 < U.
Hypothesis G_uc : Prelim.zlength uc = dlen.
Hypothesis G_LIVE : Z.of_nat (length live0) + 3 <= LIVE_MAX.

Lemma G_bnd : 0 < dlen <= ZC_MAX + 328 /\ 0 <= slen <= ZC_MAX + 328 /\ 0 < dlen <= ZBC_MAX /\ slen <= ZBC_MAX.
Proof.
  pose proof G_dlen as D. pose proof G_slen as SL. rewrite zc_bound_eqn in D, SL by (unfold ZC_MAX; lia).
  unfold ZBC_MAX, ZC_MAX in *. clear - D SL. split; [lia|]. split; [lia|]. split; lia.
Qed.

(* B/Zc_u2walk's U2ST: s2 = s9 = Fr, s3 = PL, s4 = PS, s5 = left (s3v), s6 = U2_MAX (then
   the code after U2_END), s7 = &stream, s8 = shad Fr, s10 = SHB, s11 = len; shad PS sits in the slot spa+16 *)
Definition TDS (pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s6v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR x1 (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
          (wz Fr) (wz PL) (wz PS) s3v s6v (wz SS) (wz (shad Fr)) (wz Fr) (wz SHB) s11v t3 t4 t5 t6) F pc fc None m (seg_rom bsegs).

Definition TDSL (x : u2L za) (m : mem) : machine_state -> Prop :=
  fun ms => exists x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc,
    ms = TDS (wz (u2pc x)) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (u2_left za x)) (wz U2_MAX) (wz (u2_len za x)) t3 t4 t5 t6 F fc m.

Definition TDSX (err : Z) (x : u2L za) (m : mem) : machine_state -> Prop :=
  fun ms => exists x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc,
    ms = TDS (wz U2_END) x1 t0 t1 t2 (wint err) a1 a2 a3 a4 a5 a6 a7 (wz (u2_left za x)) (wz U2_MAX) (wz (u2_len za x)) t3 t4 t5 t6 F fc m.

(* the error code's range, and avail_in in range after a Z_BUF_ERROR (1.4's rc rule reads len + avail_in) *)
Definition ERR (err : Z) (x : u2L za) : Prop := - 2^31 <= err < 2^31 /\ (err = -5 -> 0 <= u2_ain za x <= slen).

Lemma W_F0 : 0x61c000 <= Fr. Proof. unfold SEGTOP_A in *. clear - G_Fseg. lia. Qed.
Lemma W_FH : Fr + 256 < 2^47. Proof. clear - G_Flo G_room G_top. ul. Qed.
Lemma W_SPA : 0x7fff7f800000 <= spa < 2^63. Proof. clear - G_spa G_room G_low G_sp0w G_top. ul. Qed.
Lemma W_USP : 0 <= usp < 2^63. Proof. clear - G_room G_low G_sp0w G_top. ul. Qed.
Lemma W_SEPS : Fr + 256 <= spa. Proof. clear - G_Flo G_room G_spa. ul. Qed.
Lemma W_PL0 : 0 < PL. Proof. exact (proj1 PL_facts). Qed.
Lemma W_PLH : PL + 8 < 2^47. Proof. pose proof PL_facts as (_ & _ & _ & H & _). exact H. Qed.
Lemma W_PS0 : 0 < PS. Proof. exact (proj1 PS_facts). Qed.
Lemma W_PSH : PS + 8 < 2^47. Proof. exact (proj1 (proj2 PS_facts)). Qed.
Lemma W_UR : 0 < U < 2^64. Proof. destruct (G_live0 U dlen G_U) as (A0 & A1 & _). clear - A0 A1 G_dlen G_room G_top. ul. Qed.

Local Ltac walk_cps W c Hc Σ := to_cps RT AF W c Hc Σ MST.
Local Ltac zl := unfold Prelim.zlength, ZIface.zlength, ZC_MAX, ZC_MIN, ZBC_MAX, ZC_UMAX in *.

Lemma pl_client : forall live, forall x, PL <= x < PL + 8 -> aclient live ((Fr, 2%nat) :: fr0) spa x.
Proof. intros live x Hx. left. ul. Qed.   (* a stack cell above spa *)

Lemma orev_le : forall x, U2I dlen src x -> Prelim.zlength (u2_orev za x) <= dlen /\ u2_tout x = Prelim.zlength (u2_orev za x).
Proof.
  intros x UX. pose proof (Zc_u2facts.U2I_shape dlen src x UX) as SH. cbv zeta in SH.
  destruct SH as (TIN0 & TINS & EREST & TOUT & SUM & LA & LO & AIN0 & LEN0 & SUMI & AOUT0 & LEFT0 & RESTF & TO64).
  clear - TOUT SUM AOUT0 LEFT0. split; [lia| exact TOUT].
Qed.
Lemma destc_tb_len : forall x, Prelim.zlength (u2_orev za x) <= dlen -> Z.of_nat (length (to_bytes (destc uc x))) = dlen.
Proof. intros x OL. rewrite to_bytes_length, destc_length; clear - OL G_uc; zl; lia. Qed.

Definition TDI0 (Σ : rts RT) (m : mem) (x : u2L za) (w : option Z) (As : Z) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo spa
  /\ rt_live RT Σ = i_chunks w As ++ live0 /\ rt_frames RT Σ = (Fr, 2%nat) :: fr0 /\ rt_sp0 RT Σ = sp00
  /\ (forall q k, In (q, k) (i_chunks w As) -> apart q k /\ (forall p k', In (p, k') live0 -> q + k <= p \/ p + k' <= q))
  /\ Zlib_iface.zr_iA R m SS (i_chunks w As) (u2_is za x)
  /\ bytes_at bsegs m U (to_bytes (destc uc x))
  /\ rw_cells bsegs m PL [C8 (wz dlen)]   (* 1.4 writes *destLen only at the exit *)
  /\ TDP m /\ agree_on CP m0 m
  /\ U2I dlen src x.

Definition TDI (Σ : rts RT) (m : mem) (x : u2L za) (w : option Z) (As : Z) : Prop :=
  TDI0 Σ m x w As
  /\ (exists p1 p2, rw_cells bsegs m SS (zs_pub (C + u2_tin x) (u2_ain za x) (u2_tin x) (U + u2_tout x) (u2_aout za x) (u2_tout x) p1 p2)).

Definition XF (x : u2L za) : Prop :=
  u2_len za x = 0 /\ u2_left za x = 0 /\ (0 <= u2_aout za x < 2^31 /\ u2_aout za x <= dlen) /\ Prelim.zlength (u2_orev za x) <= dlen /\ 0 <= u2_tout x < 2^64.
Definition TDIw (Σ : rts RT) (m : mem) (x : u2L za) (w : option Z) (As : Z) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo spa
  /\ rt_live RT Σ = i_chunks w As ++ live0 /\ rt_frames RT Σ = (Fr, 2%nat) :: fr0 /\ rt_sp0 RT Σ = sp00
  /\ (forall q k, In (q, k) (i_chunks w As) -> apart q k /\ (forall p k', In (p, k') live0 -> q + k <= p \/ p + k' <= q))
  /\ Zlib_iface.zr_iA R m SS (i_chunks w As) (u2_is za x)
  /\ bytes_at bsegs m U (to_bytes (destc uc x))
  /\ rw_cells bsegs m PL [C8 (wz dlen)]
  /\ TDP m /\ agree_on CP m0 m
  /\ XF x
  /\ (exists ni no p1 p2, rw_cells bsegs m SS (zs_pub ni (u2_ain za x) (u2_tin x) no (u2_aout za x) (u2_tout x) p1 p2)).

Lemma TDI0_pub : forall Σ m m' x w As,
  TDI0 Σ m x w As -> munch [(SS, Fr + 80)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' -> TDI0 Σ m' x w As.
Proof.
  intros Σ m m' x w As (ART1 & MI & ST & LV & FRS & SP0 & GCH & ZR & CBY & PLC & TDPm & CPm & UX) MU WM MI'.
  assert (AG : agree_on (fun y => ~ (SS <= y < SS + 48)) m m') by (apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn [outside]; split; [lia| exact I]).
  assert (AGK : agree_on KEEP m m') by (eapply agree_sub; [exact AG|]; intros y Hy; cbv beta; pose proof (keep_not_strm y Hy); lia).
  pose proof PL_facts as (_ & _ & _ & _ & B4 & _).
  split. { apply (af_frame RT AF Σ m m' spa ART1); [rewrite SP0; clear - G_low G_room G_spa; ul| | exact WM]. intros a Ha. apply AG. intros Hin. apply Ha.
           rewrite FRS. right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia]. }
  split; [exact MI'|].
  split. { apply (stk_agree_nw bsegs m m' _ _ ST). eapply agree_sub; [exact AG|]. intros y Hy. cbv beta. clear - Hy G_Flo G_room. ul. }
  split; [exact LV|]. split; [exact FRS|]. split; [exact SP0|]. split; [exact GCH|].
  split. { apply (Zlib_iface.zr_iA_frame R m m' SS _ _ ZR). eapply agree_sub; [exact AG|]. intros y [Hy|(q & k & Hin & Hy)]; cbv beta; [unfold ZS_PUB, ZS_SIZEOF in Hy; lia|].
           destruct (GCH q k Hin) as ((_ & _ & _ & A & _) & _). clear - Hy A. lia. }
  split. { pose proof (orev_le x UX) as [OL _].
           apply (D_kit.bytes_at_agree bsegs m m' _ _ CBY). eapply agree_sub; [exact AG|]. intros y Hy. cbv beta.
           rewrite (destc_tb_len x OL) in Hy. destruct (G_live0 U dlen G_U) as (_ & _ & _ & A & _). clear - Hy A. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ PLC). eapply agree_sub; [exact AG|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. lia. }
  split; [apply (TDP_agree m m' TDPm); eapply agree_sub; [exact AGK|]; intros y Hy; cbv beta; left; exact Hy|].
  split; [apply (agree_trans _ m0 m m' CPm); eapply agree_sub; [exact AGK|]; intros y Hy; cbv beta; right; exact Hy| exact UX].
Qed.

Lemma ztake_all : forall l : list Z, ztake (Prelim.zlength l) l = l.
Proof. intros l. unfold ztake, Prelim.zlength. rewrite Nat2Z.id. apply firstn_all. Qed.

Lemma destc_step : forall x is' consumed bs, (length (u2_orev za x) + length bs <= length uc)%nat ->
  destc uc (Zc_u2facts.u2_next x src dlen is' consumed bs) = zstore (destc uc x) (Prelim.zlength (u2_orev za x)) bs.
Proof.
  intros x is' consumed bs HL. unfold destc, Zc_u2facts.u2_next. cbn [u2_orev]. rewrite rev_append_rev, rev_app_distr, rev_involutive, length_app, length_rev.
  replace (Prelim.zlength (u2_orev za x)) with (Z.of_nat (length (rev (u2_orev za x)))) by (rewrite length_rev; reflexivity).
  rewrite (P.Z_deflate.zstore_split bs (rev (u2_orev za x))) by (rewrite length_skipn; lia).
  rewrite skipn_skipn, <- app_assoc. repeat f_equal; lia.
Qed.

Lemma u2_call_cps : forall (Σ : rts RT) (m : mem) (x : u2L za) (w : option Z) (As : Z)
    (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (p1 p2 : list byte),
  TDI0 Σ m x w As ->
  rw_cells bsegs m SS (zs_pub (C + u2_tin x) (slen - u2_tin x) (u2_tin x) (U + u2_tout x) (dlen - u2_tout x) (u2_tout x) p1 p2) ->
  (ra = wz U2_RA_I1 \/ ra = wz U2_RA_I2) -> ZCA_BLK_COST + ZA_INFL_COSTC <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (TDS (wz e_inflate) ra t0 t1 t2 (wz SS) (wz Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz 0) (wz U2_MAX) (wz 0) t3 t4 t5 t6 F fc m)))
    (fun c => exists (Σ' : rts RT) (m' : mem) (w' : option Z),
       match u2_stepP za true x with
       | inl x' => ASTA RT Σ' PMc (TDSL x' m') c /\ TDI Σ' m' x' w' As
       | inr (Some (x', err)) => ASTA RT Σ' PMc (TDSX err x' m') c /\ TDIw Σ' m' x' w' As /\ err <> Z_OK /\ ERR err x'
       | inr None => False
       end /\ rt_credit RT Σ - (ZCA_BLK_COST + ZA_INFL_COSTC) <= rt_credit RT Σ').
Proof.
  intros Σ m x w As ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc p1 p2 INV PUB HRA CRED.
  pose proof INV as (ART1 & MI & ST & LV & FRS & SP0 & GCH & ZR & CBY & PLC & TDPm & CPm & UX).
  pose proof TDPm as (TDPa_m & PSC & CH). pose proof TDPa_m as (_ & _ & _ & _ & _ & _ & _ & _ & _ & SBY & _).
  pose proof G_bnd as (BD & BS & NB & SB). pose proof PL_facts as (B0 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  pose proof (Zc_u2facts.U2I_shape dlen src x UX) as SH. cbv zeta in SH.
  destruct SH as (TIN0 & TINS & EREST & TOUT & SUM & LA & LO & AIN0 & LEN0 & SUMI & AOUT0 & LEFT0 & RESTF & TO64).
  pose proof (Zc_u2facts.u2_trip dlen src x true NB SB UX) as TR. cbv zeta in TR.
  pose proof (Zc_ibridge.bridge_inflate src slen x (dlen - u2_tout x) true ltac:(clear - TIN0 TINS; zl; lia) ltac:(clear; lia)) as BR. rewrite ztake_all in BR.
  (* inflate's consumed count is in range after a Z_BUF_ERROR (Z/InflateBufC) *)
  pose proof (InflateBufC.zic_buf_consumed (zdrop (u2_tin x) src) (u2_is za x) (dlen - u2_tout x) true
                (ZLoopFactsC.JC_INV _ (proj1 (proj1 (proj2 UX))))
                ltac:(unfold RefZApi.bytes_ok; change (@Prelim.zdrop) with (@ZIface.zskipn Z) in *; rewrite EREST in RESTF; exact RESTF)
                ltac:(rewrite <- EREST; change (@ZIface.zlength) with (@Prelim.zlength); clear - TINS TIN0 BS; zl; lia)
                ltac:(clear - SUM TOUT AOUT0 LEFT0 BD; zl; lia)) as BUFC.
  change (ZApiInstC.zic_inflate (zdrop (u2_tin x) src) (u2_is za x) (dlen - u2_tout x) true)
    with (ic_inflate za (zdrop (u2_tin x) src) (u2_is za x) (dlen - u2_tout x) true) in BUFC.
  destruct (ic_inflate za (zdrop (u2_tin x) src) (u2_is za x) (dlen - u2_tout x) true) as [[[is' consumed] bs] rc] eqn:EINF.
  try rewrite EINF in BUFC. cbv beta iota in BUFC.
  destruct TR as (BSR & TO64' & RCR & KOK & KNZ & _).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; pose proof W_SPA; lia).
  destruct (G_live0 U dlen G_U) as (AU0 & AU1 & AU2 & AU3 & AU4 & AU5).
  destruct G_C as (pd & kd & INd & Hd1 & Hd2). pose proof (G_live0 pd kd INd) as (AD0 & AD1 & AD2 & AD3 & AD4 & AD5).
  pose proof (orev_le x UX) as [OL _].
  assert (LDC : Prelim.zlength (destc uc x) = dlen) by (unfold Prelim.zlength; rewrite destc_length; clear - OL G_uc; zl; lia).
  intros T c Hc Hk.
  apply (HINFL Σ PMc ra (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz SS) (wz Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz Fr) (wz PL) (wz PS) (wz 0) (wz U2_MAX)
           (wz SS) (wz (shad Fr)) (wz Fr) (wz SHB) (wz 0) t3 t4 t5 t6 F fc m SS C slen U dlen As w live0 src (destc uc x) (u2_is za x)
           (slen - u2_tin x) (u2_tout x) (dlen - u2_tout x) p1 p2 lo FDO MST eq_refl eq_refl eq_refl PUB ZR LV (SOK Σ m FRS TDPa_m) (ZAE Σ m ART1 MI ST SP0 FRS))
    with (T := T) (c := c);
    try change (i_total_in the_zapi (u2_is za x)) with (u2_tin x); try change (i_total_out the_zapi (u2_is za x)) with (u2_tout x).
  - apply (UW m [ZA_UPDW_RA; bv_unsigned ra] TDPm). destruct HRA as [-> | ->]; rewrite unsigned_lit by (unfold U2_RA_I1, U2_RA_I2; lia); [exact u2_trace_infl1| exact u2_trace_infl2].
  - exact SBY.
  - exact G_bytes.
  - reflexivity.
  - exact G_C0.
  - exists pd, kd. split; [exact INd|]. clear - Hd1 Hd2. lia.
  - exact CBY.
  - exact LDC.
  - exact G_U0.
  - exists U, dlen. split; [exact G_U|]. clear. lia.
  - clear - G_CU. lia.
  - exact TIN0.
  - clear - TIN0 TINS. zl. lia.
  - clear - TINS. zl. lia.
  - clear - TINS TIN0 BS. zl. lia.
  - clear - TO64. lia.
  - clear - OL TOUT. lia.
  - clear. lia.
  - clear - OL TOUT BD. zl. lia.
  - clear - TO64. lia.
  - clear - OL TOUT BD. zl. lia.
  - rewrite LV, length_app, Nat2Z.inj_add. assert (Z.of_nat (length (i_chunks w As)) <= 2) by (unfold i_chunks; destruct w; cbn; lia). clear - H G_LIVE. lia.
  - unfold ZA_INFLATE_COSTG, ZCA_BLK_COST, ZA_INFL_COSTC, mcost in *. cbn [z_wsize the_zapi ZApiInst.zinst].
    clear - CRED TINS TIN0 BS BD OL TOUT. zl. destruct (_ <=? 64512) eqn:E; [lia| apply Z.leb_gt in E; lia].
  - exact Hc.
  - intros c' (Σ' & w' & p1' & p2' & ni' & POST). rewrite BR in POST. try rewrite EINF in POST. cbv zeta iota beta in POST. cbn [fst snd] in POST.
    destruct POST as (Hc' & WREL & LV' & FRS' & SP0' & CR').
    destruct (ASTA_unpack RT Σ' _ _ c' Hc') as (ms' & (m' & RS' & AFT & PRES & PUB' & NIE & ZR' & CBY') & Hc''). clear Hc'.
    rewrite EUS in AFT, PRES.
    destruct RS' as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    destruct AFT as (ART' & MI' & WM' & ST'). rewrite FRS in FRS'. rewrite SP0 in SP0'.
    change (i_total_in the_zapi is') with (u2_tin (Zc_u2facts.u2_next x src dlen is' consumed bs)) in PUB', NIE.
    change (i_total_out the_zapi is') with (u2_tout (Zc_u2facts.u2_next x src dlen is' consumed bs)) in PUB'.
    set (x' := Zc_u2facts.u2_next x src dlen is' consumed bs) in *.
    assert (AGK : agree_on KEEP m m').
    { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta in Hy. split.
      - rewrite LV, FRS. apply keep_client; [intros e He; apply in_or_app; right; exact He| exact Hy].
      - cbn [app outside]. split; [unfold ZS_SIZEOF; exact (keep_not_strm y Hy)|].
        split; [pose proof (keep_not_U y Hy); clear - H TO64; lia|]. apply outside_map_ranges. intros q k' Hin.
        destruct (GCH q k' Hin) as (A & DJ). exact (keep_not_chunk q k' y A DJ Hy). }
    assert (PLC' : rw_cells bsegs m' PL [C8 (wz dlen)]).
    { apply (rw_cells_agree_nw bsegs m m' _ _ PLC). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta in Hy. cbn [cells_size csize Nat.add] in Hy. split.
      - rewrite LV, FRS. apply (pl_client (i_chunks w As ++ live0)). lia.
      - cbn [app outside]. split; [unfold ZS_SIZEOF; clear - Hy B4; lia|]. split; [destruct (B9 U dlen (G_live0 U dlen G_U)) as [B _]; clear - Hy B TO64; lia|].
        apply outside_map_ranges. intros q k' Hin. destruct (B9 q k' (proj1 (GCH q k' Hin))) as [B _]. clear - Hy B. lia. }
    pose proof (chunks_apart Σ' m' _ ART' LV' FRS' SP0') as GCH'.
    assert (CBYx : bytes_at bsegs m' U (to_bytes (destc uc x'))).
    { subst x'. rewrite destc_step by (clear - OL BSR TOUT G_uc; zl; lia). rewrite <- TOUT. exact CBY'. }
    assert (TDP' : TDP m') by (apply (TDP_agree m m' TDPm); eapply agree_sub; [exact AGK|]; intros y Hy; left; exact Hy).
    assert (CP' : agree_on CP m0 m') by (apply (agree_trans _ m0 m m' CPm); eapply agree_sub; [exact AGK|]; intros y Hy; right; exact Hy).

    assert (AO' : 0 <= dlen - u2_tout x - Prelim.zlength bs < 2 ^ 31) by (clear - BSR OL TOUT BD; zl; lia).
    assert (FIN : forall cf, (rc <> 0 /\ ASTA RT Σ' PMc (TDSX rc x' m') cf) \/ (rc = 0 /\ ASTA RT Σ' PMc (TDSL x' m') cf) -> rz bsegs cf T).
    { intros cf HH. apply Hk. exists Σ', m', w'. split.
      2:{ revert CR' WREL. unfold ZA_INFLATE_COSTG, ZCA_BLK_COST, ZA_INFL_COSTC, mcost. cbn [z_wsize the_zapi ZApiInst.zinst]. clear - TINS TIN0 BS BD OL TOUT.
          zl. destruct (_ <=? 64512) eqn:E; [| apply Z.leb_gt in E; lia]. destruct (i_wantsGA _ _ _ _ _); intros; lia. }
      destruct (u2_stepP za true x) as [x1|[[x1 err]|]] eqn:EST.
      - destruct (KOK x1 eq_refl) as (EX1 & RC0 & CONS & UI'). subst x1.
        destruct HH as [[NE _]|[_ HA]]; [exfalso; apply NE; rewrite RC0; reflexivity|]. split; [exact HA|].
        split.
        + split; [exact ART'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact LV'|]. split; [exact FRS'|]. split; [exact SP0'|].
          split; [exact GCH'|]. split; [subst x'; exact ZR'|]. split; [exact CBYx|]. split; [exact PLC'|]. split; [exact TDP'|]. split; [exact CP'|].
          exact (UI' eq_refl).
        + exists p1', p2'. rewrite (NIE RC0) in PUB'.
          pose proof (Zc_u2facts.U2I_shape dlen src x' (UI' eq_refl)) as SH'. cbv zeta in SH'. destruct SH' as (_ & _ & _ & TOUT' & _).
          replace (U + u2_tout x') with (U + u2_tout x + Prelim.zlength bs)
            by (rewrite TOUT', TOUT; subst x'; unfold Zc_u2facts.u2_next; cbn [u2_orev]; rewrite rev_append_rev; unfold Prelim.zlength; rewrite length_app, length_rev; lia).
          subst x'. unfold Zc_u2facts.u2_next in PUB' |- *. cbn [u2_is u2_ain u2_aout] in PUB' |- *. exact PUB'.
      - destruct (KNZ x1 err eq_refl) as (EX1 & -> & RCNZ). subst x1.
        destruct HH as [[_ HA]|[E0 _]]; [| exfalso; exact (RCNZ E0)]. split; [exact HA|].
        assert (EAI : rc = -5 -> 0 <= u2_ain za x' <= slen).
        { intros EB. destruct (BUFC ltac:(rewrite EB; reflexivity)) as [K1 K2].
          change (@ZIface.zlength) with (@Prelim.zlength) in K2. rewrite <- EREST in K2.
          subst x'. unfold Zc_u2facts.u2_next. cbn [u2_ain]. clear - K1 K2 TIN0 TINS. zl. lia. }
        split; [| split; [exact RCNZ| exact (conj RCR EAI)]].
        split; [exact ART'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact LV'|]. split; [exact FRS'|]. split; [exact SP0'|].
        split; [exact GCH'|]. split; [subst x'; exact ZR'|]. split; [exact CBYx|]. split; [exact PLC'|]. split; [exact TDP'|]. split; [exact CP'|].
        split.
        + unfold XF. subst x'. unfold Zc_u2facts.u2_next. cbn [u2_len u2_left u2_aout u2_orev]. unfold Zc_u2facts.u2_next in TO64'.
          split; [reflexivity|]. split; [reflexivity|]. split; [split; [exact AO'| clear - BSR OL TOUT; zl; lia]|].
          rewrite rev_append_rev. unfold Prelim.zlength in *. rewrite length_app, length_rev. split; [clear - OL BSR TOUT; lia| exact TO64'].
        + exists ni', (U + u2_tout x + Prelim.zlength bs), p1', p2'.
          subst x'. unfold Zc_u2facts.u2_next in PUB' |- *. cbn [u2_is u2_ain u2_aout] in PUB' |- *. exact PUB'.
      - exfalso. pose proof (ZApiOkC.u2_step dlen x true NB (proj1 (proj2 UX))) as STP.
        change (u2_stepP ZApiInstC.zinstC true x) with (u2_stepP za true x) in STP. rewrite EST in STP. exact STP. }
    destruct HRA as [-> | ->].
    + pose proof (u2_wR1 usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR rc _ _ _ _ _ _ p1' p2' (wz 0) (wz 0)
                    t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m' RCR AO' PUB' MI') as W.
      walk_cps W c' Hc'' Σ'. intros cf Hcf. apply FIN.
      destruct (ASTA_unpack RT Σ' _ _ cf Hcf) as (msf & [[NE ->]|[E0 (a0' & ->)]] & Hcf'); clear Hcf.
      * left. split; [exact NE|]. apply (ASTA_conseq RT Σ' _ _ _ cf Hcf'). intros ms <-. unfold TDSX, TDS. subst x'. unfold Zc_u2facts.u2_next. cbn [u2_len u2_left]. do 17 eexists. reflexivity.
      * right. split; [exact E0|]. apply (ASTA_conseq RT Σ' _ _ _ cf Hcf'). intros ms <-. unfold TDSL, TDS, u2pc. subst x'. unfold Zc_u2facts.u2_next. cbn [u2_len u2_left u2_aout]. do 18 eexists. reflexivity.
    + pose proof (u2_wR2 usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR rc _ _ _ _ _ _ p1' p2' (wz 0) (wz 0)
                    t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m' RCR AO' PUB' MI') as W.
      walk_cps W c' Hc'' Σ'. intros cf Hcf. apply FIN.
      destruct (ASTA_unpack RT Σ' _ _ cf Hcf) as (msf & [[NE ->]|[E0 (a0' & ->)]] & Hcf'); clear Hcf.
      * left. split; [exact NE|]. apply (ASTA_conseq RT Σ' _ _ _ cf Hcf'). intros ms <-. unfold TDSX, TDS. subst x'. unfold Zc_u2facts.u2_next. cbn [u2_len u2_left]. do 17 eexists. reflexivity.
      * right. split; [exact E0|]. apply (ASTA_conseq RT Σ' _ _ _ cf Hcf'). intros ms <-. unfold TDSL, TDS, u2pc. subst x'. unfold Zc_u2facts.u2_next. cbn [u2_len u2_left u2_aout]. do 18 eexists. reflexivity.
Qed.

Lemma u2_trip_cps : forall (Σ : rts RT) (m : mem) (x : u2L za) (w : option Z) (As : Z),
  TDI Σ m x w As -> ZCA_BLK_COST + ZA_INFL_COSTC <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (TDSL x m))
    (fun c => exists (Σ' : rts RT) (m' : mem) (w' : option Z),
       match u2_stepP za true x with
       | inl x' => ASTA RT Σ' PMc (TDSL x' m') c /\ TDI Σ' m' x' w' As
       | inr (Some (x', err)) => ASTA RT Σ' PMc (TDSX err x' m') c /\ TDIw Σ' m' x' w' As /\ err <> Z_OK /\ ERR err x'
       | inr None => False
       end /\ rt_credit RT Σ - (ZCA_BLK_COST + ZA_INFL_COSTC) <= rt_credit RT Σ').
Proof.
  intros Σ m x w As INV CRED T c Hc Hk.
  pose proof INV as (INV0 & (p1 & p2 & PUB)). pose proof INV0 as (ART1 & MI & ST & LV & FRS & SP0 & GCH & ZR & CBY & PLC & TDPm & CPm & UX).
  pose proof G_bnd as (BD & BS & NB & SB).
  pose proof (Zc_u2facts.U2I_shape dlen src x UX) as SH. cbv zeta in SH.
  destruct SH as (TIN0 & TINS & EREST & TOUT & SUM & LA & LO & AIN0 & LEN0 & SUMI & AOUT0 & LEFT0 & RESTF & TO64).
  pose proof (orev_le x UX) as [OL _].
  destruct (ASTA_unpack RT Σ _ _ c Hc) as (ms & (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & ->) & Hc0). clear Hc.
  unfold TDS, u2pc in Hc0.

  assert (CALL : forall (ra : word) (m1 : mem) cf,
            (ra = wz U2_RA_I1 \/ ra = wz U2_RA_I2) -> munch [(SS, Fr + 80)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
            rw_cells bsegs m1 SS (zs_pub (C + u2_tin x) (slen - u2_tin x) (u2_tin x) (U + u2_tout x) (dlen - u2_tout x) (u2_tout x) p1 p2) ->
            ASTA RT Σ PMc (eq (TDS (wz e_inflate) ra t0 t1 t2 (wz SS) (wz Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz 0) (wz U2_MAX) (wz 0) t3 t4 t5 t6 F fc m1)) cf ->
            rz bsegs cf T).
  { intros ra m1 cf HRA MU WM MI1 PUB1 Hcf.
    apply (u2_call_cps Σ m1 x w As ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc p1 p2 (TDI0_pub Σ m m1 x w As INV0 MU WM MI1) PUB1 HRA CRED) with (c := cf);
      [exact Hcf| exact Hk]. }
  destruct (Z.eqb_spec (u2_aout za x) 0) as [A0|A0].
  -
    rewrite A0 in PUB.
    assert (Elo : u2_left za x = dlen - u2_tout x) by (clear - A0 SUM TOUT; lia).
    pose proof (u2_wHA usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR
                  (u2_len za x) (u2_left za x) (C + u2_tin x) (u2_ain za x) (u2_tin x) (U + u2_tout x) (u2_tout x) p1 p2
                  x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
                  ltac:(clear - LEN0 AIN0 SUMI TINS TIN0 BS; unfold U2_MAX; zl; lia) ltac:(clear - Elo OL TOUT BD TO64; unfold U2_MAX; zl; lia)
                  ltac:(clear - AIN0 SUMI LEN0 TINS TIN0 BS; zl; lia)
                  ltac:(intros NE; clear - NE LA; destruct LA as [E|E]; [exact E| exfalso; exact (NE E)]) PUB MI) as W.
    walk_cps W c Hc0 Σ. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & MU & WM & MI1 & ARMS) & Hc1'). clear Hc1.
    destruct ARMS as [(NE & -> & PUB1)|(E0 & -> & PUB1)].
    + assert (Eai : u2_ain za x = slen - u2_tin x) by (clear - NE LA SUMI TINS; destruct LA as [E|E]; [zl; lia| exfalso; exact (NE E)]).
      apply (CALL (wz U2_RA_I1) m1 cf1 (or_introl eq_refl) MU WM MI1); [rewrite <- Eai, <- Elo; exact PUB1| exact Hc1'].
    + assert (Eai : u2_len za x = slen - u2_tin x) by (clear - E0 SUMI TINS; zl; lia).
      apply (CALL (wz U2_RA_I2) m1 cf1 (or_intror eq_refl) MU WM MI1); [rewrite <- Eai, <- Elo; exact PUB1| exact Hc1'].
  -
    assert (L0 : u2_left za x = 0) by (clear - LO A0; destruct LO as [E|E]; [exact E| exfalso; exact (A0 E)]).
    assert (Eao : u2_aout za x = dlen - u2_tout x) by (clear - L0 SUM TOUT; lia).
    pose proof (u2_wHB usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR
                  (u2_len za x) (u2_left za x) (C + u2_tin x) (u2_ain za x) (u2_tin x) (U + u2_tout x) (u2_aout za x) (u2_tout x) p1 p2
                  x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
                  ltac:(clear - LEN0 AIN0 SUMI TINS TIN0 BS; unfold U2_MAX; zl; lia) ltac:(clear - L0; lia)
                  ltac:(clear - AIN0 SUMI LEN0 TINS TIN0 BS; zl; lia)
                  ltac:(intros NE; clear - NE LA; destruct LA as [E|E]; [exact E| exfalso; exact (NE E)])
                  ltac:(clear - Eao OL TOUT BD TO64; zl; lia) PUB MI) as W.
    walk_cps W c Hc0 Σ. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & MU & WM & MI1 & ARMS) & Hc1'). clear Hc1.
    destruct ARMS as [(NE & -> & PUB1)|(E0 & -> & PUB1)]; rewrite L0 in Hc1'.
    + assert (Eai : u2_ain za x = slen - u2_tin x) by (clear - NE LA SUMI TINS; destruct LA as [E|E]; [zl; lia| exfalso; exact (NE E)]).
      apply (CALL (wz U2_RA_I1) m1 cf1 (or_introl eq_refl) MU WM MI1); [rewrite <- Eai, <- Eao; exact PUB1| exact Hc1'].
    + assert (Eai : u2_len za x = slen - u2_tin x) by (clear - E0 SUMI TINS; zl; lia).
      apply (CALL (wz U2_RA_I2) m1 cf1 (or_intror eq_refl) MU WM MI1); [rewrite <- Eai, <- Eao; exact PUB1| exact Hc1'].
Qed.

Lemma u2_two_cps : forall (Σ : rts RT) (m : mem) (w : option Z) (As : Z) (xf : u2L za) (err : Z),
  TDI Σ m (u2_x0 za dlen src) w As -> u2_loop za dlen src = Some (xf, err) ->
  2 * (ZCA_BLK_COST + ZA_INFL_COSTC) <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (TDSL (u2_x0 za dlen src) m))
    (fun c => exists (Σ' : rts RT) (m' : mem) (w' : option Z),
       ASTA RT Σ' PMc (TDSX err xf m') c /\ TDIw Σ' m' xf w' As /\ err <> Z_OK /\ ERR err xf
       /\ rt_credit RT Σ - 2 * (ZCA_BLK_COST + ZA_INFL_COSTC) <= rt_credit RT Σ').
Proof.
  intros Σ m w As xf err INV LOOP CRED T c Hc Hk.
  pose proof G_bnd as (BD & BS & NB & SB).
  rewrite u2_loop_after in LOOP.
  assert (FUEL : exists k, Z.to_nat (U2_FUEL dlen (Prelim.zlength src)) = S (S k)).
  { exists (Z.to_nat (U2_FUEL dlen (Prelim.zlength src)) - 2)%nat. unfold U2_FUEL. clear - BD BS. zl. lia. }
  destruct FUEL as [k EK]. rewrite EK, u2_after_S in LOOP.
  eapply (cps_realizes bsegs _ _ T c); [apply (u2_trip_cps Σ m _ w As INV); clear - CRED; unfold ZCA_BLK_COST, ZA_INFL_COSTC, ZC_MAX in *; lia| exact Hc|].
  intros cf1 (Σ1 & m1 & w1 & POST & CR1).
  destruct (u2_stepP za true (u2_x0 za dlen src)) as [x1|[[x1 e1]|]] eqn:EST1.
  -
    destruct POST as (Hc1 & INV1). rewrite u2_after_S in LOOP.
    pose proof (zo_u2twoC za the_zapiC_ok dlen src x1 true NB SB G_bytes EST1) as [r2 EST2].
    eapply (cps_realizes bsegs _ _ T cf1); [apply (u2_trip_cps Σ1 m1 x1 w1 As INV1); clear - CRED CR1; unfold ZCA_BLK_COST, ZA_INFL_COSTC, ZC_MAX in *; lia| exact Hc1|].
    intros cf2 (Σ2 & m2 & w2 & POST2 & CR2). rewrite EST2 in POST2, LOOP.
    destruct r2 as [[x2 e2]|]; [| destruct POST2]. injection LOOP as <- <-.
    destruct POST2 as (Hc2 & INV2 & NE & RCR). apply Hk. exists Σ2, m2, w2.
    split; [exact Hc2|]. split; [exact INV2|]. split; [exact NE|]. split; [exact RCR|]. clear - CR1 CR2. lia.
  -
    injection LOOP as <- <-. destruct POST as (Hc1 & INV1 & NE & RCR). apply Hk. exists Σ1, m1, w1.
    split; [exact Hc1|]. split; [exact INV1|]. split; [exact NE|]. split; [exact RCR|]. clear - CR1. unfold ZCA_BLK_COST, ZA_INFL_COSTC, ZC_MAX in *. lia.
  - destruct POST.
Qed.

Hypothesis HIEND : inflateEnd_cpsX RT R.

Definition SURV (x : Z) : Prop := lo <= x < usp \/ CP x \/ U <= x < U + dlen \/ PL <= x < PL + 8 \/ PS <= x < PS + 8.

Lemma surv_not_frame : forall x, SURV x -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32).
Proof.
  pose proof SHLO as SL. pose proof PS_facts as (_ & _ & Q2 & _ & Q4 & _).
  intros x [H|[(H & _ & _ & _)|[H|[H|H]]]].
  - clear - H SL G_Flo. lia.
  - destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + clear - H SL G_Flo G_room. ul.
    + pose proof (client_static_range x H). unfold shad, SHB, SEGTOP_A in *. clear - H H0 G_Fseg. lia.
    + destruct (G_live0 p k Hin) as (_ & _ & _ & A3 & A4 & _). clear - H A3 A4. lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A3 & A4 & _). pose proof (fs_size_nonneg k). clear - H A3 A4 H0. lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A3 & _ & A5). pose proof (fs_size_nonneg k). unfold shad, SHB in *. clear - H H0 A3 A5 G_F64. Z.div_mod_to_equations. lia.
  - destruct (G_live0 U dlen G_U) as (_ & _ & _ & A3 & A4 & _). clear - H A3 A4. lia.
  - pose proof PL_facts as (_ & _ & _ & _ & B4 & B5 & _). clear - H B4 B5. lia.
  - assert (shad Fr + 32 <= PS) by (clear - SL G_room G_PSlo; ul). clear - H Q2 H0. lia.
Qed.

Lemma surv_not_flag : forall x fl, SURV x -> ~ aclient live0 ((Fr, 2%nat) :: fr0) USTACK_TOP fl -> fl + 1 <= sp00 - STACK_WIN -> x <> fl.
Proof.
  intros x fl [H|[(H & _ & _ & _)|[H|[H|H]]]] NC FL E; subst x.
  - clear - H FL G_low. lia.
  - destruct H as [H|[H|[H|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + clear - H FL G_low G_room. ul.
    + apply NC. right; left. exact H.
    + apply NC. right; right; left. exact H.
    + apply NC. right; right; right; left. exists f, k. split; [right; exact Hin| exact H].
    + apply NC. right; right; right; right. exists f, k. split; [right; exact Hin| exact H].
  - apply NC. right; right; left. exists U, dlen. split; [exact G_U| exact H].
  - clear - H FL G_low G_room G_PLlo. ul.
  - clear - H FL G_low G_room G_PSlo. ul.
Qed.

(* the rc rule on len + avail_in (len = 0 at the exit; avail_in read as a 32-bit field) *)
Lemma u2rcw_rc : forall err x rem, rem = 0 + u2_ain za x mod 4294967296 -> - 2^31 <= err < 2^31 -> u2_len za x = 0 ->
  (err = -5 -> 0 <= u2_ain za x < 2^32) -> u2rcw err rem = u2_rc za err x.
Proof.
  intros err x rem -> HE HL HB. unfold u2rcw, u2_rc, ZApi.Z_STREAM_END, ZApi.Z_OK, ZApiC.Z_NEED_DICT, ZApiC.Z_DATA_ERROR, ZApiC.Z_BUF_ERROR. rewrite HL.
  destruct (Z.eqb_spec err 1); [reflexivity|]. destruct (Z.eqb_spec err 2); [reflexivity|].
  destruct (Z.eqb_spec err (-5)) as [E|E]; [| reflexivity].
  specialize (HB E). rewrite (Z.mod_small (u2_ain za x)) by lia. reflexivity.
Qed.

Lemma u2_tail_cps : forall (Σ : rts RT) (m : mem) (xf : u2L za) (err : Z) (w : option Z) (As : Z),
  TDIw Σ m xf w As -> err <> Z_OK -> ERR err xf -> ZA_END_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (TDSX err xf m))
    (fun c => exists (Σ' : rts RT) (psv : word),
       ASTA RT Σ' PMc (fun ms => exists (m' : mem), ret_st cra (wz usp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wint (u2_rc za err xf)) m' ms
          /\ rt_after_f RT Σ' usp lo m0 m' /\ agree_on CP m0 m' /\ bytes_at bsegs m' U (to_bytes (destc uc xf))
          /\ rw_cells bsegs m' PL [C8 (wz (dlen - (u2_left za xf + u2_aout za xf)))] /\ rw_cells bsegs m' PS [C8 psv]) c
       /\ rt_live RT Σ' = live0 /\ rt_frames RT Σ' = fr0 /\ rt_sp0 RT Σ' = sp00 /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').
Proof.
  intros Σ m xf err w As INV NE RCR CRED T c Hc Hk. destruct RCR as (RCR & EAI).
  destruct (ASTA_unpack RT Σ _ _ c Hc) as (ms & (x1 & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & ->) & Hc0). clear Hc.
  pose proof INV as (ART1 & MI & ST & LV & FRS & SP0 & GCH & ZR & CBY & PLC & TDPm & CPm & XFf & (ni & no & p1 & p2 & PUB)).
  pose proof TDPm as (TDPa_m & PSC & _). pose proof XFf as (LEN0 & LEFT0 & AO & OL & TO64).
  pose proof PL_facts as (B0 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  pose proof PS_facts as (Q0 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12).
  pose proof G_bnd as (BD & BS & NB & SB).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; pose proof W_SPA; lia).
  unfold TDS in Hc0. rewrite LEN0 in Hc0.
  assert (LDC : Z.of_nat (length (to_bytes (destc uc xf))) = dlen) by (exact (destc_tb_len xf OL)).
  destruct (G_live0 U dlen G_U) as (AU0 & AU1 & AU2 & AU3 & AU4 & AU5).
  assert (EAI' : err = -5 -> 0 <= u2_ain za xf < 2^32) by (intros E; specialize (EAI E); clear - EAI BS; zl; lia).

  (* U2_END to inflateEnd: *sourceLen and *destLen written (1.4: destLen := dlen - (left + avail_out)) *)
  pose proof (TDP_plsh Σ m ART1 SP0) as PLS. pose proof (ps_shadow Σ m ART1 SP0) as PSS.
  pose proof TDPa_m as (_ & SLOTS & _).
  pose proof (u2_wX usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR err dlen 0 (u2_left za xf) slen
                ni (u2_ain za xf) (u2_tin xf) no (u2_aout za xf) (u2_tout xf) p1 p2 x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
                RCR ltac:(clear; lia) ltac:(clear - BS; zl; lia) ltac:(clear - LEFT0; lia) ltac:(clear - BD; zl; lia)
                Q3 G_PSPL ltac:(clear - B7 G_room G_spa; ul) Q11 Q5 B6 PUB SLOTS PLC PLS PSC PSS MI) as W.
  walk_cps W c Hc0 Σ. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & PSC1 & PLC1 & PUB1 & SLOTS1) & Hc1'). clear Hc1.
  set (rem := 0 + u2_ain za xf mod 4294967296) in *.
  set (ul1 := dlen + - (u2_left za xf + u2_aout za xf mod 4294967296)) in *.
  set (sl1 := slen + - rem) in *.
  assert (AG1 : agree_on (fun y => ~ (PS <= y < PS + 8) /\ ~ (PL <= y < PL + 8)) m m1)
    by (apply (agree_of_munch _ _ _ _ MU1); intros y [Hy1 Hy2]; cbn [outside]; split; [exact Hy1| split; [exact Hy2| exact I]]).
  assert (AGa : agree_on TDPFa m m1).
  { eapply agree_sub; [exact AG1|]. intros y Hy. cbv beta.
    pose proof (keep_not_PL y Hy) as NP. split; [| exact NP].
    destruct Hy as [Hy|[Hy|[Hy|[Hy|Hy]]]].
    - clear - Hy G_PSlo. lia.
    - clear - Hy Q2. lia.
    - assert (shad Fr + 32 <= PS) by (pose proof SHLO; clear - H G_room G_PSlo; ul). clear - Hy H. lia.
    - destruct G_C as (pd & kd & Hin & H1 & H2). pose proof (Q12 pd kd (G_live0 pd kd Hin)). clear - Hy H H1 H2. lia.
    - clear - Hy. lia. }
  assert (ART2 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 spa ART1); [rewrite SP0; clear - G_low G_room G_spa; ul| | exact WM1]. intros a Ha. apply AG1. split; intros Hin; apply Ha; rewrite LV, FRS.
    - left. clear - Hin G_PSlo G_PShi G_spa. ul.
    - exact (pl_client _ _ Hin). }
  assert (ST1 : stk bsegs m1 lo spa) by (apply (stk_agree_nw bsegs m m1 _ _ ST); eapply agree_sub; [exact AG1|]; intros y Hy; cbv beta; clear - Hy B1 G_room G_spa G_PSlo; ul).
  assert (TDPa1 : TDPa m1) by (exact (TDPa_agree m m1 TDPa_m AGa)).
  assert (CP1 : agree_on CP m0 m1) by (apply (agree_trans _ m0 m m1 CPm); eapply agree_sub; [exact AG1|]; intros y (_ & _ & H2 & H3); split; [exact H3| exact H2]).
  assert (CBY1 : bytes_at bsegs m1 U (to_bytes (destc uc xf))).
  { apply (D_kit.bytes_at_agree bsegs m m1 _ _ CBY). eapply agree_sub; [exact AG1|]. intros y Hy. cbv beta. rewrite LDC in Hy.
    destruct (B9 U dlen (G_live0 U dlen G_U)) as [B _]. pose proof (Q12 U dlen (G_live0 U dlen G_U)). clear - Hy B H. lia. }
  assert (ZR1 : Zlib_iface.zr_iA R m1 SS (i_chunks w As) (u2_is za xf)).
  { apply (Zlib_iface.zr_iA_frame R m m1 SS _ _ ZR). eapply agree_sub; [exact AG1|]. intros y [Hy|(q & k & Hin & Hy)]; cbv beta.
    - unfold ZS_PUB, ZS_SIZEOF in Hy. clear - Hy B4 Q2. lia.
    - destruct (GCH q k Hin) as (A & _). destruct (B9 q k A) as [B _]. pose proof (Q12 q k A). clear - Hy B H. lia. }

  apply (HIEND Σ PMc (wz U2_RA_IE) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz SS) (wz ul1) (wz slen) a3 a4 a5 a6 a7
           (wz Fr) (wz PL) (wz PS) (wz (u2_left za xf)) (wint err) (wz SS) (wz (shad Fr)) (wz Fr) (wz SHB) (wz rem) t3 t4 t5 t6 F fc m1
           SS As w live0 (u2_is za xf) ni (u2_ain za xf) (u2_tin xf) no (u2_aout za xf) (u2_tout xf) p1 p2 lo FDO MST eq_refl eq_refl PUB1 ZR1 LV
           (SOK Σ m1 FRS TDPa1) (ZAE Σ m1 ART2 MI1 ST1 SP0 FRS) CRED) with (T := T) (c := cf1); [exact Hc1'|].
  intros cf2 (Σ1 & Hc2 & LV1 & FRS1 & SP1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS & (ART3 & MI2 & ST2) & PRES & (j & STR2)) & Hc2'). clear Hc2.
  rewrite EUS in ST2, PRES. rewrite FRS in PRES, FRS1.
  destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
  apply rw_cells_app in STR2 as [PUB2 _].

  assert (AGK : agree_on KEEP m1 m2).
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta. split; [apply keep_client; [auto| exact Hy]|].
    cbn [outside]. split; [unfold ZS_SIZEOF; exact (keep_not_strm y Hy)| exact I]. }
  assert (AGP : agree_on (fun y => PL <= y < PL + 8) m1 m2).
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta in Hy. split; [exact (pl_client live0 _ Hy)|].
    cbn [outside]. split; [unfold ZS_SIZEOF; clear - Hy B4; lia| exact I]. }
  assert (TDPa2 : TDPa m2) by (apply (TDPa_agree m1 m2 TDPa1); eapply agree_sub; [exact AGK|]; intros y Hy; left; left; exact Hy).
  assert (CP2 : agree_on CP m0 m2) by (apply (agree_trans _ m0 m1 m2 CP1); eapply agree_sub; [exact AGK|]; intros y Hy; right; exact Hy).
  assert (CBY2 : bytes_at bsegs m2 U (to_bytes (destc uc xf))).
  { apply (D_kit.bytes_at_agree bsegs m1 m2 _ _ CBY1). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta in Hy. rewrite LDC in Hy.
    split; [right; right; left; exists U, dlen; split; [exact G_U| clear - Hy; lia]|]. cbn [outside]. split; [| exact I]. unfold ZS_SIZEOF. clear - Hy AU3. lia. }
  assert (PLC2 : rw_cells bsegs m2 PL [C8 (wz ul1)]) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ PLC1); eapply agree_sub; [exact AGP|]; intros y Hy; cbv beta; cbn [cells_size csize Nat.add] in Hy; lia).
  assert (PSC2 : rw_cells bsegs m2 PS [C8 (wz sl1)]).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ PSC1). eapply agree_sub; [exact AGK|]. intros y Hy. cbn [cells_size csize Nat.add] in Hy. left; right. clear - Hy G_PSlo G_PShi. ul. }
  pose proof TDPa2 as ((cs0 & LOW0 & LSZ0) & SL2 & (cs4 & LOW4 & LSZ4) & SL48 & (csr & LOWC & LSZ) & SAV & (h0 & h1 & h2 & HDR) & SH & (js2 & SH2) & _).
  assert (HDR0 : rw_cells bsegs m2 Fr [C8 h0]) by (apply (rw_cells_app m2 Fr [C8 h0] [C8 h1; C8 h2]) in HDR; exact (proj1 HDR)).

  (* inflateEnd's return to U2_EXIT: the code by 1.4's rule *)
  change (wint Z_OK) with (wint ZApi.Z_OK) in Hc2'.
  pose proof (u2_wE0 usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR err rem (u2_left za xf)
                t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m2
                RCR ltac:(unfold rem; pose proof (Z.mod_pos_bound (u2_ain za xf) 4294967296 ltac:(lia)); lia)) as W0.
  walk_cps W0 cf2 Hc2' Σ1. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (a0v & a1v & -> & EA0) & Hc3'). clear Hc3.
  rewrite (u2rcw_rc err xf rem eq_refl RCR LEN0 EAI') in EA0.

  pose proof (u2_wE1a usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR u2_sh0 js2 h0
                (wz U2_RA_IE) a0v (wz (u2_left za xf)) (wint err) (wz rem)
                t0' t1' t2' a1v a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m2 eq_refl SH SH2 HDR0 MI2) as W1.
  walk_cps W1 cf3 Hc3' Σ1. intros cf4 Hc4.
  destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & (m3 & a1w & -> & MU3 & WM3 & MI3) & Hc4'). clear Hc4.
  assert (AG3 : agree_on SURV m2 m3).
  { apply (agree_of_munch _ _ _ _ MU3). intros y Hy. destruct (surv_not_frame y Hy) as (N1 & N2). cbn [outside]. split; [exact N2| split; [clear - N1; lia| exact I]]. }
  assert (ART4 : ART RT Σ1 m3).
  { apply (af_frame RT AF Σ1 m2 m3 spa ART3); [rewrite SP1, SP0; clear - G_low G_room G_spa; ul| | exact WM3]. intros a Ha. apply MU3. cbn [outside].
    split; [| split; [| exact I]]; intros Hin; apply Ha; rewrite FRS1.
    - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
      rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). exact Hin.
    - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; clear - Hin; lia]. }

  destruct (af_frame_release RT AF Σ1 m3 Fr 2%nat fr0 ART4 FRS1) as (Σ2 & fl & FLC & FLN & FL0 & FLB & FLP & REL).
  change (fs_size 2) with 256 in FLP. replace (Fr + 256 - 8) with (Fr + 248) in FLP by lia. rewrite LV1, FRS1 in FLN. rewrite SP1, SP0 in FLB.
  pose proof (u2_wE1b usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR fl (Z_to_bv 8 1)
                (wz U2_RA_IE) a0v (wz (u2_left za xf)) (wint err) (wz rem)
                t0' t1' t2' a1w a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m3 ltac:(clear - FL0 FLB G_low G_room G_top; ul) FLP FLC MI3) as W2.
  walk_cps W2 cf4 Hc4' Σ1. intros cf5 Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms5 & (m4 & -> & MU4 & WM4 & MI4 & FLC4) & Hc5'). clear Hc5.
  destruct (REL m4 MU4 WM4 FLC4) as (ART5 & FRS5 & LV5 & SP5 & CR5 & AL5 & ARTM5).
  assert (AG4 : agree_on SURV m3 m4).
  { apply (agree_of_munch _ _ _ _ MU4). intros y Hy. pose proof (surv_not_flag y fl Hy FLN FLB). cbn [outside]. split; [clear - H; lia| exact I]. }
  assert (AGS : agree_on SURV m2 m4) by (exact (agree_trans _ m2 m3 m4 AG3 AG4)).

  assert (SAV4 : rw_cells bsegs m4 (usp + -104) (u2_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree_nw bsegs m2 m4 _ _ SAV). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. unfold u2_saved in Hy.
    cbn [cells_size csize Nat.add] in Hy. left. clear - Hy G_room G_spa; ul. }
  pose proof (u2_wE2 usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR
                (wz U2_RA_IE) (wz (u2_left za xf)) (wint err) (wz rem)
                t0' t1' t2' a0v (wz fl) a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra F' fc' m4 SAV4 MI4) as W4.
  walk_cps W4 cf5 Hc5' Σ1. intros cf6 Hc6. apply Hk.
  assert (EUL : ul1 = dlen - (u2_left za xf + u2_aout za xf)) by (unfold ul1; rewrite (Z.mod_small (u2_aout za xf)) by (clear - AO; lia); lia).
  exists Σ2, (wz sl1). split; [| split; [rewrite LV5; exact LV1| split; [exact FRS5| split; [rewrite SP5, SP1; exact SP0| rewrite CR5; exact CR1]]]].
  eapply ASTA_conseq; [exact (ASTA_switch RT Σ1 Σ2 _ _ cf6 Hc6 AL5 ARTM5)|]. intros ms RS. exists m4. rewrite <- EA0. split; [exact RS|].
  split; [split; [exact ART5| split; [exact MI4|]]|].
  {
    assert (ST4 : stk bsegs m4 lo spa) by (apply (stk_agree_nw bsegs m2 m4 _ _ ST2); eapply agree_sub; [exact AGS|]; intros y Hy; cbv beta; left; clear - Hy G_room G_spa; ul).
    assert (LOWX : rw_cells bsegs m4 spa (cs0 ++ [C8 (wz (shad PL)); C8 (wz (shad PS)); C8 (wz U)] ++ cs4 ++ [C8 (wz Fr)] ++ csr)).
    { apply rw_cells_app. split.
      - apply (rw_cells_agree_nw bsegs m2 m4 _ _ LOW0). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. left. clear - Hy LSZ0 G_room G_spa; ul.
      - rewrite LSZ0. apply rw_cells_app. split.
        + apply (rw_cells_agree_nw bsegs m2 m4 _ _ SL2). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. left. clear - Hy G_room G_spa; ul.
        + cbn [cells_size csize Nat.add]. replace (spa + 8 + 24) with (spa + 32) by lia. apply rw_cells_app. split.
          * apply (rw_cells_agree_nw bsegs m2 m4 _ _ LOW4). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. left. clear - Hy LSZ4 G_room G_spa; ul.
          * rewrite LSZ4. replace (spa + 32 + 16) with (spa + 48) by lia. apply rw_cells_app. split.
            -- apply (rw_cells_agree_nw bsegs m2 m4 _ _ SL48). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. left. clear - Hy G_room G_spa; ul.
            -- cbn [cells_size csize Nat.add]. replace (spa + 48 + 8) with (spa + 56) by lia.
               apply (rw_cells_agree_nw bsegs m2 m4 _ _ LOWC). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. left. clear - Hy LSZ G_room G_spa; ul. }
    pose proof (stk_release bsegs m4 lo spa _ ST4 LOWX ltac:(clear - G_Flo G_room G_spa; ul)) as ST5. rewrite !cells_size_app, !Nat2Z.inj_add, LSZ0, LSZ4, LSZ in ST5.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in ST5. replace (spa + (8 + (24 + (16 + (8 + (usp + -104 - (spa + 56))))))) with (usp + -104) in ST5 by lia.
    pose proof (stk_release bsegs m4 lo (usp + -104) _ ST5 SAV4 ltac:(clear - G_room G_spa G_Flo; ul)) as ST6. unfold u2_saved in ST6. cbn [cells_size csize Nat.add] in ST6.
    replace (usp + -104 + Z.of_nat 104) with usp in ST6 by lia. exact ST6. }
  split; [apply (agree_trans _ m0 m2 m4 CP2); eapply agree_sub; [exact AGS|]; intros y Hy; cbv beta; right; left; exact Hy|].
  split.
  { apply (D_kit.bytes_at_agree bsegs m2 m4 _ _ CBY2). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. right; right; left. rewrite LDC in Hy. exact Hy. }
  split.
  { rewrite <- EUL. apply (rw_cells_agree_nw bsegs m2 m4 _ _ PLC2). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. right; right; right; left. lia. }
  apply (rw_cells_agree_nw bsegs m2 m4 _ _ PSC2). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. do 4 right. lia.
Qed.

Definition KEEPC (x : Z) : Prop := KEEP x \/ U <= x < U + dlen \/ PL <= x < PL + 8.
Definition TDQ (m : mem) : Prop := TDP m /\ agree_on CP m0 m /\ bytes_at bsegs m U (to_bytes uc) /\ rw_cells bsegs m PL [C8 (wz dlen)].

Lemma TDQ_agree : forall m m', TDQ m -> agree_on KEEPC m m' -> TDQ m'.
Proof.
  intros m m' (TDPm & CPm & CBY & PLC) AG.
  split; [apply (TDP_agree m m' TDPm); eapply agree_sub; [exact AG|]; intros x Hx; left; left; exact Hx|].
  split; [apply (agree_trans _ m0 m m' CPm); eapply agree_sub; [exact AG|]; intros x Hx; left; right; exact Hx|].
  split.
  - apply (D_kit.bytes_at_agree bsegs m m' _ _ CBY). eapply agree_sub; [exact AG|]. intros x Hx. cbv beta in Hx. right; left.
    rewrite to_bytes_length in Hx. clear - Hx G_uc. zl. lia.
  - apply (rw_cells_agree_nw bsegs m m' _ _ PLC). eapply agree_sub; [exact AG|]. intros x Hx. cbv beta in Hx. cbn [cells_size csize Nat.add] in Hx. right; right. lia.
Qed.

Lemma keepc_client : forall live x, (forall e, In e live0 -> In e live) -> KEEPC x -> aclient live ((Fr, 2%nat) :: fr0) spa x.
Proof.
  intros live x HL [H|[H|H]]; [exact (keep_client live x HL H)| |].
  - right; right; left. exists U, dlen. split; [apply HL; exact G_U| exact H].
  - exact (pl_client live x H).
Qed.

Lemma keepc_not_frame : forall x, KEEPC x -> ~ (Fr + 24 <= x < Fr + 256).
Proof.
  pose proof PL_facts as (_ & _ & _ & _ & B4 & _ & B6 & _). pose proof SEPH as SH.
  intros x [[[[H|[H|[H|[H|H]]]]|H]|(H & _ & _ & _)]|[H|H]].
  - clear - H G_Flo G_room G_spa. ul.
  - clear - H. lia.
  - clear - H SH. lia.
  - destruct G_C as (pd & kd & Hin & H1 & H2). destruct (G_live0 pd kd Hin) as (_ & _ & _ & A & _). clear - H H1 H2 A. lia.
  - clear - H B6. lia.
  - clear - H G_Flo G_room. ul.
  - destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + clear - H G_Flo G_room. ul.
    + pose proof (client_static_range x H). clear - H0 G_Fseg. ul.
    + destruct (G_live0 p k Hin) as (_ & _ & _ & A & _). clear - H A. lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A & _). pose proof (fs_size_nonneg k). clear - H A H0. lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & _ & _ & A). clear - H A. lia.
  - destruct (G_live0 U dlen G_U) as (_ & _ & _ & A & _). clear - H A. lia.
  - clear - H B4. lia.
Qed.

Lemma ro_C1_of_bytes : forall (m : mem) a b, bytes_at bsegs m a [b] -> ro_cells bsegs m a [C1 b].
Proof.
  intros m a b H. split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact H]. pose proof (proj1 H). lia.
Qed.

Lemma strm_cells_of_junk2 : forall (m : mem) S ni ai (j jz jr : list byte),
  rw_cells bsegs m S [C8 (wz ni); C4 (wz ai)] -> rw_cells bsegs m (S + 12) [CB 52 j] -> rw_cells bsegs m (S + 64) [CB 24 jz] ->
  bytes_at bsegs m (S + 64) (repeat z8 24) -> rw_cells bsegs m (S + 88) [CB 24 jr] ->
  exists ti no ao to p1 p2 jmsg jstate,
    rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 jr]).
Proof.
  intros m S ni ai j jz jr H1 H2 H3 ZB H4.
  assert (H : rw_cells bsegs m S ([C8 (wz ni); C4 (wz ai)] ++ [CB 52 j] ++ [CB 24 jz] ++ [CB 24 jr])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize Nat.add]. apply rw_cells_app. split; [exact H2|]. cbn [cells_size csize Nat.add].
    replace (S + 12 + 52) with (S + 64) by lia. apply rw_cells_app. split; [exact H3|]. cbn [cells_size csize Nat.add]. replace (S + 64 + 24) with (S + 88) by lia. exact H4. }
  cbn [app] in H. clear H1 H2 H3 H4.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & _ & L2 & L3 & L4 & _).
  assert (E3 : jz = repeat z8 24).
  { change [C8 (wz ni); C4 (wz ai); CB 52 j; CB 24 jz; CB 24 jr] with ([C8 (wz ni); C4 (wz ai); CB 52 j] ++ [CB 24 jz] ++ [CB 24 jr]) in H.
    pose proof H as H'. apply rw_cells_app in H' as (_ & H3). apply rw_cells_app in H3 as (H3 & _). cbn [cells_size csize Nat.add] in H3.
    apply rw_cells_bytes in H3. cbn [cells_bytes cbytes app] in H3. rewrite app_nil_r in H3.
    apply (bytes_at_inj m (S + 64) jz (repeat z8 24)); [exact H3| exact ZB| rewrite L3, repeat_length; reflexivity]. }
  pose proof (mk_CB_cells_bytes [4; 8; 8; 4; 4; 8; 8; 8]%nat j L2) as EB.
  pose proof (mk_CB_cells_wf [4; 8; 8; 4; 4; 8; 8; 8]%nat j L2) as WFj.
  cbn [mk_CB_cells] in EB, WFj. cbn [cells_wf cell_wf] in WFj.
  destruct WFj as (K0 & K1 & K2 & K3 & K4 & K5 & K6 & K7 & _).
  set (q0 := firstn 4 j) in *. set (r0 := skipn 4 j) in *.
  set (q1 := firstn 8 r0) in *. set (r1 := skipn 8 r0) in *.
  set (q2 := firstn 8 r1) in *. set (r2 := skipn 8 r1) in *.
  set (q3 := firstn 4 r2) in *. set (r3 := skipn 4 r2) in *.
  set (q4 := firstn 4 r3) in *. set (r4 := skipn 4 r3) in *.
  set (q5 := firstn 8 r4) in *. set (r5 := skipn 8 r4) in *.
  set (q6 := firstn 8 r5) in *. set (r6 := skipn 8 r5) in *.
  set (q7 := firstn 8 r6) in *.
  destruct (le8_of_bytes q1 K1) as (ti & _ & Eti). destruct (le8_of_bytes q2 K2) as (no & _ & Eno).
  destruct (le4_of_bytes q3 K3) as (ao & _ & Eao). destruct (le8_of_bytes q5 K5) as (to & _ & Eto).
  destruct (le8_of_bytes q6 K6) as (z6 & _ & E6). destruct (le8_of_bytes q7 K7) as (z7 & _ & E7).
  exists ti, no, ao, to, q0, q4, (Z_to_bv 64 z6), (Z_to_bv 64 z7).
  apply (rw_cells_recast m S _ _ H).
  - unfold zs_pub. cbn [cells_wf cell_wf app]. repeat split; try exact I; assumption.
  - unfold zs_pub. cbn [cells_bytes cbytes app] in EB |- *. rewrite Eti, Eno, Eao, Eto, E6, E7, E3. rewrite <- EB.
    rewrite <- !app_assoc. reflexivity.
Qed.

Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis HIINIT : inflateInit_cpsA RT R.
Hypothesis G_Cw : 0 <= C < 2^64.

Lemma u2_body_cps : forall (Σ1 : rts RT) (m2 : mem) (cs0 : list cell) (ja jb jc j4 j5 : list byte) (csr : list cell) (uout : list Z) (ulen rc : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s2v s5v s8v s9v s11v : word) F fc,
  ART RT Σ1 m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo spa ->
  rt_live RT Σ1 = live0 -> rt_frames RT Σ1 = (Fr, 2%nat) :: fr0 -> rt_sp0 RT Σ1 = sp00 ->
  ZHC_U2_COST - 1 <= rt_credit RT Σ1 ->
  wr_at bsegs m2 Fr 248 -> wr_at bsegs m2 (shad Fr) 32 ->
  rw_cells bsegs m2 spa cs0 -> Z.of_nat (cells_size cs0) = 8 -> rw_cells bsegs m2 (spa + 8) [CB 8 ja; CB 8 jb; CB 8 jc] ->
  rw_cells bsegs m2 (spa + 32) [CB 16 j4] -> rw_cells bsegs m2 (spa + 48) [CB 8 j5] -> rw_cells bsegs m2 (spa + 56) csr -> Z.of_nat (cells_size csr) = usp + -104 - (spa + 56) ->
  rw_cells bsegs m2 (usp + -104) (u2_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  bytes_at bsegs m2 C (to_bytes src) -> bytes_at bsegs m2 U (to_bytes uc) -> rw_cells bsegs m2 PL [C8 (wz dlen)] ->
  rw_cells bsegs m2 PS [C8 (wz slen)] ->
  agree_on CP m0 m2 ->
  u2_pure za dlen src = Some (uout, ulen, rc) ->
  cps bsegs (ASTA RT Σ1 PMc (eq (MS (mkR (wz U2_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
                                         s2v (wz PL) (wz PS) s5v (wz C) (wz U) s8v s9v (wz SHB) s11v t3 t4 t5 t6) F (ret_pc (wz U2_RA_SM)) fc None m2 (seg_rom bsegs))))
    (fun c => exists (Σ' : rts RT) (psv : word),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st cra (wz usp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wint rc) m' ms
          /\ rt_after_f RT Σ' usp lo m0 m' /\ agree_on CP m0 m' /\ bytes_at bsegs m' U (to_bytes (zstore uc 0 uout))
          /\ Prelim.zlength uout <= dlen /\ 0 <= ulen < 2^64 /\ rw_cells bsegs m' PL [C8 (wz ulen)] /\ rw_cells bsegs m' PS [C8 psv]) c
       /\ rt_live RT Σ' = live0 /\ rt_frames RT Σ' = fr0 /\ rt_sp0 RT Σ' = sp00 /\ rt_credit RT Σ1 - (ZHC_U2_COST - 1) <= rt_credit RT Σ').
Proof.
  intros Σ1 m2 cs0 ja jb jc j4 j5 csr uout ulen rc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s2v s5v s8v s9v s11v F fc.
  intros ART2 MI2 ST2 LV1 FRS1 SP1 CRED WF WS LOW0 LSZ0 SL3 LOW4 SLOT LOWR LSZR SAV SBY CZ PLC PSC CP2 PURE T c Hc Hk.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; pose proof W_SPA; lia).
  pose proof SEPH as SEPH'. pose proof SHLO as SHLO'. pose proof G_bnd as (BD & BS & NB & SB).
  pose proof PL_facts as (B0 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  pose proof PS_facts as (Q0 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12).
  destruct (G_live0 U dlen G_U) as (AU0 & AU1 & AU2 & AU3 & AU4 & AU5).
  assert (PLFR : shad PL + 1 <= shad Fr \/ shad Fr + 32 <= shad PL).
  { destruct B4 as [H|H].
    - left. change 1 with (8 / 8) at 1. rewrite <- (shad_add PL 8) by (clear - G_PL8; Z.div_mod_to_equations; lia). apply shad_mono. exact H.
    - right. rewrite <- (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). apply shad_mono. exact H. }
  destruct (wr_at_rw_CB m2 Fr 24 (wr_at_sub m2 Fr 248 Fr 24 WF ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
  destruct (wr_at_rw_CB m2 (Fr + 32) 12 (wr_at_sub m2 Fr 248 (Fr + 32) 12 WF ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (j12 & SS12).
  destruct (wr_at_rw_CB m2 (shad Fr) 24 (wr_at_sub m2 (shad Fr) 32 (shad Fr) 24 WS ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (js & SHA).
  destruct (wr_at_rw_CB m2 (shad Fr + 24) 8 (wr_at_sub m2 (shad Fr) 32 (shad Fr + 24) 8 WS ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (js2 & SHA2).
  change (Z.to_nat 24) with 24%nat in HDR, SHA. change (Z.to_nat 8) with 8%nat in SHA2. change (Z.to_nat 12) with 12%nat in SS12.
  apply (rw_cells_split_CB bsegs _ _ [] 12 _ [] [8; 4]%nat) in SS12; [| reflexivity]. cbn [mk_CB_cells app] in SS12.
  pose proof (TDP_plsh Σ1 m2 ART2 SP1) as PLS. pose proof (ps_shadow Σ1 m2 ART2 SP1) as PSS.

  pose proof (u2_wB usp spa Fr U PL C PS dlen slen jh (firstn 8 j12) (firstn 4 (skipn 8 j12)) js ja jb jc j5 gp (wz TP_A) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2v s5v s8v s9v s11v t3 t4 t5 t6 F fc m2
                W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS ltac:(clear - G_C0 G_Cw; lia) W_UR B0 B3 G_PL8 ltac:(clear - BD; zl; lia)
                Q0 Q1 G_PS8 ltac:(clear - BS; zl; lia) Q3 G_PSPL ltac:(clear - B7 G_room G_spa; ul) Q11 Q5 B6 (or_intror Q4) PLFR
                HDR SS12 SHA SL3 SLOT PLC PLS PSC PSS MI2) as W.
  walk_cps W c Hc Σ1. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & h0 & h1 & h2 & -> & MU3 & WM3 & MI3 & HDR3 & SS3 & SH3 & SL33 & SLOT3 & PLC3 & PSC3) & Hc3'). clear Hc3.
  assert (AG3 : agree_on (fun x => ~ (Fr <= x < Fr + 24) /\ ~ (Fr + 32 <= x < Fr + 44) /\ ~ (shad Fr <= x < shad Fr + 24) /\ ~ (spa + 8 <= x < spa + 32) /\ ~ (spa + 48 <= x < spa + 56)) m2 m3).
  { apply (agree_of_munch _ _ _ _ MU3). intros x (H1 & H2 & H3 & H4 & H5). cbn [outside]. exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 I))))). }
  assert (ART3 : ART RT Σ1 m3).
  { apply (af_frame RT AF Σ1 m2 m3 spa ART2); [rewrite SP1; clear - G_low G_room G_spa; ul| | exact WM3]. intros a Ha. apply AG3. rewrite LV1, FRS1 in Ha.
    split; [| split; [| split; [| split]]]; intros Hin; apply Ha.
    - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; clear - Hin; lia].
    - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; clear - Hin; lia].
    - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
      rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32. clear - Hin. lia.
    - left. clear - Hin G_spa G_top; ul.
    - left. clear - Hin G_spa G_top; ul. }
  assert (TDQ3 : TDQ m3).
  { assert (AGX : agree_on (fun x => (spa <= x < spa + 8 \/ spa + 32 <= x < spa + 48 \/ spa + 56 <= x < usp \/ CP x \/ U <= x < U + dlen \/ C <= x < C + slen
                                      \/ shad Fr + 24 <= x < shad Fr + 32 \/ usp <= x < USTACK_TOP)) m2 m3).
    { eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta.
      destruct Hx as [Hx|[Hx|[Hx|[(Hx & HxU & HxP & HxS)|[Hx|[Hx|[Hx|Hx]]]]]]].
      - clear - Hx SEPH' SHLO' G_Flo G_room G_spa B1. ul.
      - clear - Hx SEPH' SHLO' G_Flo G_room G_spa B1. ul.
      - clear - Hx SEPH' SHLO' G_Flo G_room G_spa B1. ul.
      - split; [| split; [| split; [| split]]]; destruct Hx as [Hx|[Hx|[(p & k & Hin & Hx)|[(f & k & Hin & Hx)|(f & k & Hin & Hx)]]]].
        + clear - Hx G_Flo G_room; ul. + pose proof (client_static_range x Hx); clear - H G_Fseg; ul. + destruct (G_live0 p k Hin) as (_ & A1 & _ & A3 & _); clear - Hx A3; lia.
        + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A & _); pose proof (fs_size_nonneg k); clear - Hx A H; lia. + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & _ & _ & A); clear - Hx A; lia.
        + clear - Hx G_Flo G_room; ul. + pose proof (client_static_range x Hx); clear - H G_Fseg; ul. + destruct (G_live0 p k Hin) as (_ & A1 & _ & A3 & _); clear - Hx A3; lia.
        + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A & _); pose proof (fs_size_nonneg k); clear - Hx A H; lia. + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & _ & _ & A); clear - Hx A; lia.
        + clear - Hx SHLO' G_Flo G_room; ul. + pose proof (client_static_range x Hx); unfold shad, SHB, SEGTOP_A in *; clear - H Hx G_Fseg; lia. + destruct (G_live0 p k Hin) as (_ & A1 & _ & _ & A4 & _); clear - Hx A4; lia.
        + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & _ & A & _); pose proof (fs_size_nonneg k); clear - Hx A H; lia.
        + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A3 & _ & A5); pose proof (fs_size_nonneg k); unfold shad, SHB in *; clear - Hx A3 A5 H G_F64; Z.div_mod_to_equations; lia.
        + clear - Hx G_spa; ul. + pose proof (client_static_range x Hx); clear - H G_room G_spa G_low G_sp0w; ul. + destruct (G_live0 p k Hin) as (_ & A1 & _); clear - Hx A1 G_room G_spa; ul.
        + destruct (G_fr0 f k Hin) as (_ & A1 & _); pose proof (fs_size_nonneg k); clear - Hx A1 H G_room G_spa; ul.
        + destruct (G_fr0 f k Hin) as (_ & A1 & _); unfold shad, SHB, STACK_WIN, ZHC_WRAP_STACK, ZA_STACK in *; clear - Hx A1 G_room G_spa G_low G_sp0w; Z.div_mod_to_equations; lia.
        + clear - Hx G_spa; ul. + pose proof (client_static_range x Hx); clear - H G_room G_spa G_low G_sp0w; ul. + destruct (G_live0 p k Hin) as (_ & A1 & _); clear - Hx A1 G_room G_spa; ul.
        + destruct (G_fr0 f k Hin) as (_ & A1 & _); pose proof (fs_size_nonneg k); clear - Hx A1 H G_room G_spa; ul.
        + destruct (G_fr0 f k Hin) as (_ & A1 & _); unfold shad, SHB, STACK_WIN, ZHC_WRAP_STACK, ZA_STACK in *; clear - Hx A1 G_room G_spa G_low G_sp0w; Z.div_mod_to_equations; lia.
      - destruct (B9 U dlen (G_live0 U dlen G_U)) as [B _]. split; [clear - Hx AU3; lia|]. split; [clear - Hx AU3; lia|]. split; [clear - Hx AU4; lia|].
        split; [clear - Hx AU1 G_room G_spa; ul| clear - Hx AU1 G_room G_spa; ul].
      - destruct G_C as (pd & kd & Hin & H1 & H2). destruct (G_live0 pd kd Hin) as (_ & A1 & _ & A3 & A4 & _). destruct (B9 pd kd (G_live0 pd kd Hin)) as [B _].
        split; [clear - Hx H1 H2 A3; lia|]. split; [clear - Hx H1 H2 A3; lia|]. split; [clear - Hx H1 H2 A4; lia|].
        split; [clear - Hx H1 H2 A1 G_room G_spa; ul| clear - Hx H1 H2 A1 G_room G_spa; ul].
      - split; [clear - Hx SEPH'; lia|]. split; [clear - Hx SEPH'; lia|]. split; [clear - Hx; lia|]. split; [clear - Hx SHLO' G_room G_spa; ul| clear - Hx SHLO' G_room G_spa; ul].
      - split; [clear - Hx G_Flo G_room; ul|]. split; [clear - Hx G_Flo G_room; ul|]. split; [clear - Hx SHLO' G_room; ul|]. split; [clear - Hx G_spa; lia| clear - Hx G_spa; lia]. }
    split; [| split; [| split]].
    - split; [| split; [| ]].
      + split. { exists cs0. split; [| exact LSZ0]. apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOW0). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. left. clear - Hx LSZ0. lia. }
        split; [exact SL33|].
        split. { exists [CB 16 j4]. split; [| reflexivity]. apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOW4). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. cbn [cells_size csize Nat.add] in Hx. right; left. lia. }
        split; [exact SLOT3|].
        split. { exists csr. split; [| exact LSZR]. apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOWR). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. right; right; left. clear - Hx LSZR. lia. }
        split. { apply (rw_cells_agree_nw bsegs m2 m3 _ _ SAV). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. unfold u2_saved in Hx. cbn [cells_size csize Nat.add] in Hx. right; right; left. clear - Hx G_spa. lia. }
        split; [exists h0, h1, h2; exact HDR3|]. split; [exact SH3|].
        split. { exists js2. apply (rw_cells_agree_nw bsegs m2 m3 _ _ SHA2). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. cbn [cells_size csize Nat.add] in Hx. do 6 right; left. lia. }
        split. { apply (D_kit.bytes_at_agree bsegs m2 m3 _ _ SBY). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. rewrite to_bytes_length in Hx. do 5 right; left. unfold Prelim.zlength. exact Hx. }
        exact I.
      + exact PSC3.
      + exact I.
    - apply (agree_trans _ m0 m2 m3 CP2). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. right; right; right; left. exact Hx.
    - apply (D_kit.bytes_at_agree bsegs m2 m3 _ _ CZ). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. rewrite to_bytes_length in Hx. do 4 right; left. clear - Hx G_uc. zl. lia.
    - exact PLC3. }

  assert (ST3 : stk bsegs m3 lo spa) by exact (stk_wmono' m2 m3 _ _ ST2 WM3).
  assert (COK3 : call_ok RT Σ1 m3 (wz spa) lo).
  { unfold call_ok. rewrite EUS, SP1. split; [exact ST3|]. split; [exact G_low|]. split; [clear - G_room G_spa; ul|]. split; [clear - G_top G_spa; ul|]. clear - G_spa32. Z.div_mod_to_equations. lia. }
  pose proof TDQ3 as (TDP3 & _). pose proof TDP3 as (TDPa3 & _).
  pose proof (TDP_acc m3 TDPa3) as ACC3.
  assert (INF : In (Fr, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  eapply (cps_realizes bsegs _ _ T cf3).
  { apply (MSET Σ1 PMc (wz U2_RA_MS) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 96)) (wz 0) (wz 24) (wz (shad PS)) a4 a5 a6 a7
             (wz Fr) (wz PL) (wz PS) (wz dlen) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) (wz slen) t3 t4 t5 t6 F fc m3 (Fr + 96) 24 z8 lo FDO MST
             eq_refl eq_refl eq_refl); [clear - G_Fseg G_Flo G_room G_top; ul| lia| | exact ART3| exact MI3| exact COK3].
    split; [intros _; split|split].
    - apply (acc_sub _ m3 SS ZS_SIZEOF); [exact ACC3| lia| unfold ZS_SIZEOF; lia].
    - right; left. exists Fr, 2%nat. split; [exact INF| change (fs_size 2) with 256; lia].
    - intros i Hi. rewrite FRS1. right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia].
    - apply (wr_at_wmono' m2 m3 _ _ (wr_at_sub m2 Fr 248 (Fr + 96) 24 WF ltac:(lia) ltac:(lia) ltac:(lia)) WM3). }
  { exact Hc3'. }
  clear Hc3'. intros cf4 Hc4. unfold icpt_post in Hc4.
  destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & ZB4) & Hc4'). clear Hc4.
  rewrite EUS in ST4, PRES4. rewrite LV1, FRS1 in PRES4.
  destruct RS4 as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F4 & fc4 & ->).
  assert (TDQ4 : TDQ m4).
  { apply (TDQ_agree m3 m4 TDQ3). apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES4). intros x Hx.
    split; [apply keepc_client; [auto| exact Hx]| pose proof (keepc_not_frame x Hx); clear - H; lia]. }
  assert (SS4 : rw_cells bsegs m4 (Fr + 32) [C8 (wz C); C4 (wz 0)]).
  { apply (rw_cells_agree_nw bsegs m3 m4 _ _ SS3). apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES4). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [right; right; right; left; exists Fr, 2%nat; split; [left; reflexivity| change (fs_size 2) with 256; lia]| lia]. }

  pose proof (u2_wC usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR u0 u1 u2 (wz (Fr + 96)) v1 v2 v3 v4 v5 v6 v7
                (wz dlen) (wz C) (wz slen) u3 u4 u5 u6 F4 fc4 m4) as W4.
  walk_cps W4 cf4 Hc4' Σ1. intros cf5 Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms5 & -> & Hc5'). clear Hc5.
  assert (WS4 : wr_at bsegs m4 Fr 248) by (apply (wr_at_wmono' m3 m4 _ _ (wr_at_wmono' m2 m3 _ _ WF WM3) WM4)).
  destruct (wr_at_rw_CB m4 (SS + 12) 52 (wr_at_sub m4 Fr 248 (SS + 12) 52 WS4 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (j52 & J52).
  destruct (wr_at_rw_CB m4 (SS + 64) 24 (wr_at_sub m4 Fr 248 (SS + 64) 24 WS4 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jz & JZ).
  destruct (wr_at_rw_CB m4 (SS + 88) 24 (wr_at_sub m4 Fr 248 (SS + 88) 24 WS4 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jr & JR).
  change (Z.to_nat 52) with 52%nat in J52. change (Z.to_nat 24) with 24%nat in JZ, JR, ZB4. replace (Fr + 96) with (SS + 64) in ZB4 by lia.
  destruct (strm_cells_of_junk2 m4 SS C 0 j52 jz jr SS4 J52 JZ ZB4 JR) as (ti & no & ao & to & p1 & p2 & jmsg & jstate & STRM).
  pose proof TDQ4 as (TDP4 & CP4 & CZ4 & PLC4). pose proof TDP4 as (TDPa4 & _).
  eapply (cps_realizes bsegs _ _ T cf5).
  { apply (HIINIT Σ1 PMc (wz U2_RA_II) (wz spa) gp (wz TP_A) u0 u1 u2 (wz usp) (wz spa) (wz SS) (wz A_ZVERSION) (wz ZS_SIZEOF) v3 v4 v5 v6 v7
             (wz Fr) (wz PL) (wz PS) (wz dlen) (wz C) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz SHB) (wz slen) u3 u4 u5 u6 F4 fc4 m4 SS C 0 ti no ao to p1 p2
             jmsg jstate jr lo FDO MST eq_refl eq_refl eq_refl eq_refl STRM (SOK Σ1 m4 FRS1 TDPa4) (ZAE Σ1 m4 ART4 MI4 ST4 SP1 FRS1)).
    - exact (UW m4 [ZA_IINIT_RA] TDP4 u2_trace_iinit).
    - rewrite LV1. clear - G_LIVE. lia.
    - unfold ZHC_U2_COST, ZA_IINIT_COST, ZCA_BLK_COST, mcost in CRED |- *. cbn [z_isize the_zapi ZApiInst.zinst]. clear - CRED.
      destruct (_ <=? 64512) eqn:E; [| apply Z.leb_gt in E; lia]. unfold ZA_INFL_COSTC, ZA_END_COST, ZC_MAX in *. lia. }
  { exact Hc5'. }
  clear Hc5'. intros cf6 (Σ2 & As & Hc6 & LV2 & FRS2 & SP2 & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ cf6 Hc6) as (ms6 & (m6 & RS6 & (ART6 & MI6 & WM6 & ST6) & PRES6 & PUB6 & ZR6) & Hc6'). clear Hc6.
  rewrite EUS in ST6, PRES6. rewrite LV1, FRS1 in PRES6. rewrite LV1 in LV2. rewrite FRS1 in FRS2. rewrite SP1 in SP2.
  destruct RS6 as (w0 & w1 & w2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & w3 & w4 & w5 & w6 & F6 & fc6 & ->).
  assert (TDQ6 : TDQ m6).
  { apply (TDQ_agree m4 m6 TDQ4). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES6). intros x Hx.
    split; [apply keepc_client; [auto| exact Hx]|]. cbn [outside]. split; [| exact I]. unfold ZS_SIZEOF. pose proof (keepc_not_frame x Hx). clear - H. lia. }

  pose proof TDQ6 as (TDP6 & CP6 & CZ6 & PLC6). pose proof TDP6 as (TDPa6 & _). pose proof TDPa6 as (_ & SL6 & _ & _ & _ & _ & _ & SH6 & _).
  pose proof (u2_wD usp spa Fr PL PS U gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH W_PS0 W_PSH W_UR C 0 0 no ao 0 p1 p2
                w0 w1 w2 x1 x2 x3 x4 x5 x6 x7 (wz dlen) (wz C) (wz slen) w3 w4 w5 w6 F6 fc6 m6 PUB6 SH6 SL6 MI6) as W6.
  walk_cps W6 cf6 Hc6' Σ2. intros cf7 Hc7.
  destruct (ASTA_unpack RT Σ2 _ _ cf7 Hc7) as (ms7 & (m7 & a0' & a1' & -> & MU7 & WM7 & MI7 & PUB7 & SH7) & Hc7'). clear Hc7.

  pose proof (chunks_apart Σ2 m6 (i_chunks None As) ART6 LV2 FRS2 SP2) as GCH.
  set (x0 := u2_x0 za dlen src).
  pose proof (Zc_ibridge.u2_x0_totals dlen src) as [TIN0 TOUT0]. fold x0 in TIN0, TOUT0.
  assert (UX0 : U2I dlen src x0) by (exact (Zc_u2facts.U2I_init dlen src NB SB G_bytes)).
  assert (INV6 : TDI0 Σ2 m6 x0 None As).
  { split; [exact ART6|]. split; [exact MI6|]. split; [exact ST6|]. split; [exact LV2|]. split; [exact FRS2|]. split; [exact SP2|].
    split; [exact GCH|]. split; [subst x0; unfold u2_x0; cbn [u2_is]; exact ZR6|].
    split; [subst x0; unfold destc, u2_x0; cbn [u2_orev rev length skipn app]; exact CZ6|].
    split; [exact PLC6|]. split; [exact TDP6|]. split; [exact CP6| exact UX0]. }
  assert (MU7' : munch [(SS, Fr + 80)] m6 m7) by (intros a Ha; apply MU7; cbn [outside] in Ha |- *; destruct Ha as [Ha _]; split; [clear - Ha; lia| exact I]).
  assert (INV7 : TDI Σ2 m7 x0 None As).
  { split; [exact (TDI0_pub Σ2 m6 m7 x0 None As INV6 MU7' WM7 MI7)|]. exists p1, p2. rewrite TIN0, TOUT0, !Z.add_0_r.
    subst x0. unfold u2_x0. cbn [u2_ain u2_aout]. exact PUB7. }

  unfold u2_pure in PURE. destruct (u2_loop za dlen src) as [[xf err]|] eqn:LOOP; [| discriminate PURE].
  unfold u2_result in PURE. injection PURE as Eout Etout Erc.
  unfold ZHC_U2_COST, ZA_IINIT_COST in CRED, CR2.
  eapply (cps_realizes bsegs _ _ T cf7).
  { apply (u2_two_cps Σ2 m7 None As xf err INV7 LOOP).
    unfold mcost in CRED, CR2 |- *. cbn [z_isize the_zapi ZApiInst.zinst] in CRED, CR2 |- *. clear - CRED CR2.
    destruct (_ <=? 64512) eqn:E; [| apply Z.leb_gt in E; lia]. unfold ZCA_BLK_COST, ZA_INFL_COSTC, ZA_END_COST, ZC_MAX in *. lia. }
  { apply (ASTA_conseq RT Σ2 _ _ _ cf7 Hc7'). intros ms <-. unfold TDSL, TDS, u2pc. subst x0. unfold u2_x0. cbn [u2_aout u2_len u2_left Z.eqb]. do 18 eexists. reflexivity. }
  clear Hc7'. intros cf8 (Σ3 & m8 & w8 & Hc8 & INV8 & NE8 & RCR8 & CR8).
  eapply (cps_realizes bsegs _ _ T cf8).
  { apply (u2_tail_cps Σ3 m8 xf err w8 As INV8 NE8 RCR8).
    unfold mcost in CRED, CR2 |- *. cbn [z_isize the_zapi ZApiInst.zinst] in CRED, CR2 |- *. clear - CRED CR2 CR8.
    destruct (_ <=? 64512) eqn:E; [| apply Z.leb_gt in E; lia]. unfold ZCA_BLK_COST, ZA_INFL_COSTC, ZA_END_COST, ZC_MAX in *. lia. }
  { exact Hc8. }
  clear Hc8. intros cf9 (Σ4 & psv & Hc9 & LV4 & FRS4 & SP4 & CR4). apply Hk. exists Σ4, psv.
  split; [| split; [exact LV4| split; [exact FRS4| split; [exact SP4|]]]].
  2:{ unfold mcost in CRED, CR2 |- *. cbn [z_isize the_zapi ZApiInst.zinst] in CRED, CR2 |- *. clear - CRED CR2 CR8 CR4.
      destruct (_ <=? 64512) eqn:E; [| apply Z.leb_gt in E; lia]. unfold ZHC_U2_COST, ZA_IINIT_COST, ZCA_BLK_COST, ZA_INFL_COSTC, ZA_END_COST, mcost, ZC_MAX in *. lia. }
  pose proof INV8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & XF8 & _). destruct XF8 as (_ & L8 & A8 & OL8 & TO8).
  apply (ASTA_conseq RT Σ4 _ _ _ cf9 Hc9). intros ms (m' & RS & AFT & CPF & CBY' & PLC' & PSC'). exists m'.
  split; [rewrite <- Erc; exact RS|]. split; [exact AFT|]. split; [exact CPF|].
  split. { rewrite <- Eout. unfold destc in CBY'. rewrite rev_append_rev, app_nil_r.
           rewrite (P.Z_deflate.zstore_at uc 0 (rev (u2_orev za xf))); [cbn [Z.to_nat firstn skipn app]; rewrite length_rev; exact CBY'| lia|].
           cbn [Z.to_nat]. rewrite length_rev. clear - OL8 G_uc. zl. lia. }
  split; [rewrite <- Eout; rewrite rev_append_rev, app_nil_r; unfold Prelim.zlength in *; rewrite length_rev; exact OL8|].
  split; [rewrite <- Etout; pose proof G_bnd as (BD8 & _); clear - L8 A8 BD8; zl; lia|].
  split; [rewrite <- Etout; exact PLC'| exact PSC'].
Qed.

End U2.

Section Main.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM2 : stack_malloc_contract RT 2.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Variable R : zrepsA.
Hypothesis HIINIT : inflateInit_cpsA RT R.
Hypothesis HINFL : inflate_cpsG RT R.
Hypothesis HIEND : inflateEnd_cpsX RT R.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZHC_WRAP_STACK, ZA_STACK in *; lia.

Theorem runcompress2_proofA : runcompress2_cpsA RT.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m U dlen PL C slen PS src uc uout ulen rc lo.
  intros FDO MST -> -> -> -> -> -> PURE UBY UCL U0 INU SBY SF SL C0 INC CU PSC PS8 PSLO PSHI PLC0 PL8 PLLO PLHI PSPL Gd Gs ENV FPS LIVB CRED T c Hc Hk.
  destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRN).
  set (usp := bv_unsigned sp) in *. subst slen.
  pose proof Gd as Gd'. pose proof Gs as Gs'. rewrite zc_bound_eqn in Gd', Gs' by (unfold ZC_MAX; lia). unfold ZC_MAX in Gd', Gs'.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hc.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct INC as (pd & kd & INd & Hd1 & Hd2). pose proof (af_live_range RT AF Σ m pd kd ART0 INd) as (PD0 & PD1 & _).
  pose proof (af_live_range RT AF Σ m U dlen ART0 INU) as (PU0 & PU1 & _).
  assert (CR : 0 <= C < 2^64) by (clear - C0 Hd1 Hd2 PD1 SP0R Gs'; ul).

  assert (MID : forall (spa : Z) (m1 : mem) (a1' : word) (cs0 csr : list cell) (ja jb jc j4 j5 : list byte),
            usp + -176 <= spa <= usp + -160 -> spa mod 32 = 0 -> agree_on (fun y => y < spa \/ usp <= y) m m1 -> wmono bsegs m m1 ->
            mem_inv bsegs m1 -> stk bsegs m1 lo spa ->
            rw_cells bsegs m1 spa cs0 -> Z.of_nat (cells_size cs0) = 8 -> rw_cells bsegs m1 (spa + 8) [CB 8 ja; CB 8 jb; CB 8 jc] ->
            rw_cells bsegs m1 (spa + 32) [CB 16 j4] -> rw_cells bsegs m1 (spa + 48) [CB 8 j5] -> rw_cells bsegs m1 (spa + 56) csr -> Z.of_nat (cells_size csr) = usp + -104 - (spa + 56) ->
            rw_cells bsegs m1 (usp + -104) (u2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz ZHC_UNC_RA)) ->
            forall cf, ASTA RT Σ PMc (eq (entry_st (wz U2_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz 192) a1' (wz 1) (wz PS) a4 a5 a6 a7
                                            s2 (wz PL) (wz PS) s5 (wz C) (wz U) s8 s9 (wz SHB) s11 t3 t4 t5 t6 F fc (e_stack_malloc 2) m1)) cf ->
            rz bsegs cf T).
  { intros spa m1 a1' cs0 csr ja jb jc j4 j5 SPA1 SPA2 AG1 WM1 MI1 ST1 LOW0 LSZ0 SL3 LOW4 SLOT LOWR LSZR SAV cf Hcf.
    assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; clear - SPA1 LOR LOW SP0W SP0R SPT; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 spa ART0 ltac:(clear - SPA1 LOR LOW; ul)); [| exact WM1].
      intros a Ha. apply AG1. destruct (Z_lt_le_dec (bv_unsigned a) spa) as [H|H]; [left; exact H|].
      destruct (Z_lt_le_dec (bv_unsigned a) usp) as [H'|H']; [exfalso; apply Ha; left; clear - H H' SPT; ul| right; exact H']. }
    eapply (cps_realizes bsegs _ _ T cf).
    { eapply (SM2 Σ PMc (wz U2_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz 192) a1' (wz 1) (wz PS) a4 a5 a6 a7
                s2 (wz PL) (wz PS) s5 (wz C) (wz U) s8 s9 (wz SHB) s11 t3 t4 t5 t6 F fc m1 lo FDO MST); try reflexivity.
      - right; left; reflexivity.
      - clear - FRN. unfold FRAMES_MAX. lia.
      - unfold ZHC_U2_COST, ZCA_BLK_COST in CRED. clear - CRED. unfold ZA_INFL_COSTC, ZA_END_COST, ZC_MAX in *. lia.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUS. split; [exact ST1|]. split; [exact LOW|]. split; [clear - SPA1 LOR; ul|]. split; [clear - SPA1 SPT; ul|]. clear - SPA2. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & Fr & Hc2 & FRS1 & LV1 & SP1 & CR1 & F0 & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2'). clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & fc2 & ->).
    rewrite EUS in ST2, PR2.
    change (fs_size 2) with 256 in WF2, WS2. change (256 - 8) with 248 in WF2. change (256 / 8) with 32 in WS2.
    assert (INF : In (Fr, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 Fr 2 ART2 INF) as (_ & FR1' & _ & FRA). change (fs_size 2) with 256 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_align RT AF Σ1 m2 Fr 2 ART2 INF) as (_ & FSEG).
    pose proof (af_frames_hi RT AF Σ1 m2 Fr 2 ART2 INF) as FPL. change (fs_size 2) with 256 in FPL.
    pose proof (af_fshadow_apart RT AF Σ1 m2 Fr 2 ART2 INF) as (FSA & FSB). change (fs_size 2) with 256 in FSA, FSB.
    rewrite (shad_add Fr 256) in FSA, FSB by (clear - F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32 in FSA, FSB.

    assert (GFR0 : forall f k, In (f, k) (rt_frames RT Σ) ->
      0 < f /\ f + fs_size k <= lo /\ SEGTOP_A <= f /\ (f + fs_size k <= 0x7fff7000 \/ 0x10007fff8000 <= f)
      /\ (Fr + 256 <= f \/ f + fs_size k <= Fr) /\ (f + fs_size k <= shad Fr \/ shad Fr + 32 <= f) /\ (Fr + 256 <= shad f \/ shad (f + fs_size k) <= Fr)).
    { intros f k Hin. assert (Hin1 : In (f, k) (rt_frames RT Σ1)) by (rewrite FRS1; right; exact Hin).
      pose proof (af_frames_range RT AF Σ1 m2 f k ART2 Hin1) as (X0 & X1 & _ & _). rewrite SP1 in X1.
      pose proof (af_frames_align RT AF Σ1 m2 f k ART2 Hin1) as (_ & X2). pose proof (af_frames_hi RT AF Σ1 m2 f k ART2 Hin1) as X3.
      pose proof (af_frames_disj RT AF Σ1 m2 Fr 2 f k [] (rt_frames RT Σ) ART2 ltac:(rewrite FRS1; reflexivity) Hin) as X4. change (fs_size 2) with 256 in X4.
      pose proof (af_fshadow_apart RT AF Σ1 m2 f k ART2 Hin1) as (_ & X6). specialize (X6 Fr 2%nat INF). change (fs_size 2) with 256 in X6.
      split; [exact X0|]. split; [clear - X1 LOW; lia|]. split; [exact X2|]. split; [exact X3|]. split; [clear - X4; lia|]. split; [exact (FSB f k Hin1)| clear - X6; lia]. }

    assert (GLV0 : forall q k, In (q, k) (rt_live RT Σ) -> apart lo Fr (rt_frames RT Σ) q k).
    { intros q k Hin. rewrite <- LV1 in Hin. destruct (af_live_range RT AF Σ1 m2 q k ART2 Hin) as (R0 & R1 & R2). rewrite SP1 in R1.
      split; [exact R0|]. split; [clear - R1 LOW; lia|]. split; [exact R2|]. split; [exact (FRA q k Hin)|]. split; [exact (FSA q k Hin)|].
      intros f j INf. assert (Hin1 : In (f, j) (rt_frames RT Σ1)) by (rewrite FRS1; right; exact INf).
      pose proof (af_frames_range RT AF Σ1 m2 f j ART2 Hin1) as (_ & _ & _ & X5). pose proof (af_fshadow_apart RT AF Σ1 m2 f j ART2 Hin1) as (X6 & _).
      split; [exact (X5 q k Hin)| exact (X6 q k Hin)]. }

    assert (AGC2 : forall (P : Z -> Prop), (forall y, P y -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa y) -> agree_on P m1 m2).
    { intros P H. exact (agree_of_pres _ _ _ _ _ _ PR2 H). }
    assert (AG02 : forall (P : Z -> Prop), (forall y, P y -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa y /\ (y < spa \/ usp <= y)) -> agree_on P m m2).
    { intros P H. apply (agree_trans _ m m1 m2); [eapply agree_sub; [exact AG1|]; intros y Hy; exact (proj2 (H y Hy))| apply AGC2; intros y Hy; exact (proj1 (H y Hy))]. }
    assert (LOW0' : rw_cells bsegs m2 spa cs0) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ LOW0); apply AGC2; intros y Hy; left; clear - Hy SPA1 SPT LSZ0; ul).
    assert (SL2 : rw_cells bsegs m2 (spa + 8) [CB 8 ja; CB 8 jb; CB 8 jc]) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ SL3); apply AGC2; intros y Hy; cbn [cells_size csize Nat.add] in Hy; left; clear - Hy SPA1 SPT; ul).
    assert (LOW4' : rw_cells bsegs m2 (spa + 32) [CB 16 j4]) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ LOW4); apply AGC2; intros y Hy; cbn [cells_size csize Nat.add] in Hy; left; clear - Hy SPA1 SPT; ul).
    assert (SLOT2 : rw_cells bsegs m2 (spa + 48) [CB 8 j5]) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ SLOT); apply AGC2; intros y Hy; cbn [cells_size csize Nat.add] in Hy; left; clear - Hy SPA1 SPT; ul).
    assert (LOWR2 : rw_cells bsegs m2 (spa + 56) csr) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ LOWR); apply AGC2; intros y Hy; left; clear - Hy SPA1 SPT LSZR; ul).
    assert (SAV2 : rw_cells bsegs m2 (usp + -104) (u2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz ZHC_UNC_RA))).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAV). apply AGC2. intros y Hy. unfold u2_saved in Hy. cbn [cells_size csize Nat.add] in Hy. left. clear - Hy SPA1 SPT; ul. }
    assert (SBY2 : bytes_at bsegs m2 C (to_bytes src)).
    { apply (D_kit.bytes_at_agree bsegs m m2 _ _ SBY). apply AG02. intros y Hy. rewrite to_bytes_length in Hy. unfold Prelim.zlength in *.
      split; [right; right; left; exists pd, kd; split; [exact INd| clear - Hy Hd1 Hd2; lia]| left; clear - Hy Hd1 Hd2 PD1 SPA1 LOW LOR; ul]. }
    assert (CZ2 : bytes_at bsegs m2 U (to_bytes uc)).
    { apply (D_kit.bytes_at_agree bsegs m m2 _ _ UBY). apply AG02. intros y Hy. rewrite to_bytes_length in Hy. unfold Prelim.zlength in *.
      split; [right; right; left; exists U, dlen; split; [exact INU| clear - Hy UCL; lia]| left; clear - Hy UCL PU1 SPA1 LOW LOR; ul]. }
    assert (PLC2 : rw_cells bsegs m2 PL [C8 (wz dlen)]).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ PLC0). apply AG02. intros y Hy. cbn [cells_size csize Nat.add] in Hy.
      split; [left; clear - Hy PLLO PLHI SPA1; ul| right; clear - Hy PLLO; lia]. }
    assert (PSC2 : rw_cells bsegs m2 PS [C8 (wz (Prelim.zlength src))]).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ PSC). apply AG02. intros y Hy. cbn [cells_size csize Nat.add] in Hy. split; [left; clear - Hy PSLO PSHI SPA1; ul| right; clear - Hy PSLO; lia]. }
    assert (CP2 : agree_on (CP usp U dlen PL PS (rt_live RT Σ) (rt_frames RT Σ)) m m2).
    { apply AG02. intros y (Hy & _ & _ & _). split; [apply (aclient_mono _ _ _ _ _ _ _ Hy); [auto| auto| clear - SPA1; lia]|].
      destruct Hy as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]]; [right; clear - H; lia| left; pose proof (client_static_range y H); clear - H0 SPA1 LOR LOW SP0R; ul| | |].
      - destruct (af_live_range RT AF Σ m p k ART0 Hin) as (_ & R1 & _). left. clear - H R1 SPA1 LOW LOR; ul.
      - destruct (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & R1 & _). pose proof (fs_size_nonneg k). left. clear - H R1 H0 SPA1 LOW LOR; ul.
      - destruct (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & R1 & _). pose proof (fs_size_nonneg k). left. unfold shad, SHB in *.
        clear - H R1 H0 SP0R SP0W LOW SPA1 LOR. unfold STACK_WIN, SEGTOP_A, ZHC_WRAP_STACK, ZA_STACK in *. Z.div_mod_to_equations. lia. }

    eapply (cps_realizes bsegs _ _ T cf2).
    { apply (u2_body_cps RT AF R PMc gp usp spa lo Fr U dlen PL C PS (rt_sp0 RT Σ) src uc (rt_live RT Σ) (rt_frames RT Σ) m s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0
               LOW LOR SPT SP0 (conj SP0W (proj2 SP0R)) SPA1 SPA2 SPA F64 FSEG FPL ltac:(clear - FR1' LOW; lia) GFR0 FRN GLV0 INU (ex_intro _ pd (ex_intro _ kd (conj INd (conj Hd1 Hd2)))) CU
               PLLO PLHI PSPL PL8 PSLO PSHI PS8 FPS FDO MST HINFL Gd Gs SF C0 U0 UCL LIVB HIEND MSET HIINIT CR
               Σ1 m2 cs0 ja jb jc j4 j5 csr uout ulen rc w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 s2 s5 s8 s9 s11 F2 fc2); try assumption.
      - rewrite CR1. unfold ZHC_U2_COST in *. lia. }
    { exact Hc2'. }
    intros cf3 (Σ' & psv & Hc3 & LV' & FRS' & SP' & CR'). apply Hk. exists Σ', (bv_unsigned psv). split; [| split; [exact LV'| split; [exact FRS'| split; [exact SP'| rewrite CR1 in CR'; clear - CR'; lia]]]].
    apply (ASTA_conseq RT Σ' _ _ _ cf3 Hc3). intros ms (m' & RS & AFT & CPF & CBY' & OLEN' & TOUT & PLC' & PSC'). exists m'. rewrite ESP.
    split; [exact RS|]. split; [exact AFT|]. split.
    { intros a Ha Ho. apply CPF. split; [exact Ha|]. cbn [outside] in Ho. exact (conj (proj1 Ho) (conj (proj1 (proj2 Ho)) (proj1 (proj2 (proj2 Ho))))). }
    split; [exact CBY'|]. split; [exact OLEN'|]. split; [exact TOUT|]. split; [exact PLC'|]. rewrite Z_to_bv_bv_unsigned. exact PSC'. }

  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - SPA; Z.div_mod_to_equations; lia).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m ART0).
  destruct A32 as [A32|A32].
  - pose proof (u2_wA0 usp lo U PL C PS (wz ZHC_UNC_RA) gp (wz TP_A) t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  ST0 ltac:(clear - LOR; ul) ltac:(clear - LOW SP0W; ul) ltac:(clear - SPT; ul) A32 CC MI0) as W.
    to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & j1 & j2 & j3 & j4 & j5 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
    change ([C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3; CB 16 j4; CB 8 j5] ++ u2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz ZHC_UNC_RA))
      with ([C8 (wz 0)] ++ [CB 8 j1; CB 8 j2; CB 8 j3] ++ [CB 16 j4] ++ [CB 8 j5] ++ [] ++ u2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz ZHC_UNC_RA)) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). apply rw_cells_app in FR1 as (FRb & FR1). apply rw_cells_app in FR1 as (FRc & FR1).
    apply rw_cells_app in FR1 as (FRd & FR1). apply rw_cells_app in FR1 as (FRe & FR1). cbn [cells_size csize Nat.add app] in FRb, FRc, FRd, FRe, FR1.
    replace (usp + -160 + 8 + 24) with (usp + -160 + 32) in FRc by lia. replace (usp + -160 + 8 + 24 + 16) with (usp + -160 + 48) in FRd by lia.
    replace (usp + -160 + 8 + 24 + 16 + 8) with (usp + -160 + 56) in FRe by lia. replace (usp + -160 + 8 + 24 + 16 + 8 + 0) with (usp + -104) in FR1 by lia.
    apply (MID (usp + -160) m1 a1' [C8 (wz 0)] [] j1 j2 j3 j4 j5 ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)); try assumption.
    + apply (agree_of_munch _ _ _ _ MU1). intros y Hy. cbn [outside]. split; [clear - Hy; lia| exact I].
    + reflexivity.
    + cbn. lia.
  - pose proof (u2_wA16 usp lo U PL C PS (wz ZHC_UNC_RA) gp (wz TP_A) t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  ST0 ltac:(clear - LOR; ul) ltac:(clear - LOW SP0W; ul) ltac:(clear - SPT; ul) A32 CC MI0) as W.
    to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & j0 & j1 & j3 & j4 & j5 & j6 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
    change ([CB 8 j0; CB 8 j1; C8 (wz 0); CB 8 j3; CB 16 j4; CB 8 j5; CB 16 j6] ++ u2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz ZHC_UNC_RA))
      with ([CB 8 j0] ++ [CB 8 j1; C8 (wz 0); CB 8 j3] ++ [CB 16 j4] ++ [CB 8 j5] ++ [CB 16 j6] ++ u2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 (wz ZHC_UNC_RA)) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). apply rw_cells_app in FR1 as (FRb & FR1). apply rw_cells_app in FR1 as (FRc & FR1).
    apply rw_cells_app in FR1 as (FRd & FR1). apply rw_cells_app in FR1 as (FRe & FR1). cbn [cells_size csize Nat.add app] in FRb, FRc, FRd, FRe, FR1.
    replace (usp + -176 + 8 + 24) with (usp + -176 + 32) in FRc by lia. replace (usp + -176 + 8 + 24 + 16) with (usp + -176 + 48) in FRd by lia.
    replace (usp + -176 + 8 + 24 + 16 + 8) with (usp + -176 + 56) in FRe by lia. replace (usp + -176 + 8 + 24 + 16 + 8 + 16) with (usp + -104) in FR1 by lia.
    assert (SLx : rw_cells bsegs m1 (usp + -176 + 8) [CB 8 j1; CB 8 (le8 (wz 0)); CB 8 j3]).
    { pose proof (proj1 (proj1 FRb)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (L1 & _ & L3 & _).
      apply (rw_cells_recast m1 _ _ _ FRb); [cbn [cells_wf cell_wf]; repeat split; try exact I; try assumption; reflexivity| cbn [cells_bytes cbytes]; rewrite ?app_nil_r, <- ?app_assoc; reflexivity]. }
    apply (MID (usp + -176) m1 a1' [CB 8 j0] [CB 16 j6] j1 (le8 (wz 0)) j3 j4 j5 ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)); try assumption.
    + apply (agree_of_munch _ _ _ _ MU1). intros y Hy. cbn [outside]. split; [clear - Hy; lia| exact I].
    + reflexivity.
    + cbn. lia.
Qed.

End Main.
