(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_lift.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 1216 of its 1254 lines of code are new or changed and 464 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApi ZHarness ZHarnessL ZInst ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_deflate Zc_zrd.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateSafe ZApiInst ZApiInstC ZApiOkC ZLoopFactsC ZTaint ZTaintC ZDeflateRc.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA Z_zriA Zg_dinit_ifaceGA Zg_defl_iface2A Zg_dend2A Zc_iface Zc_zrdA Zc_deflateA Zc_c2walk.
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

Lemma zc_version_byte : forall (m : word -> option byte), mem_inv bsegs m -> bytes_at bsegs m ZC_VERSION_C [Z_to_bv 8 49].
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold ZC_VERSION_C; lia| cbn; unfold ZC_VERSION_C; lia| apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

Definition c2tin (x : c2L za) : Z := ZIface.zs_total_in (ZApiInst.dz_z (c2_ds za x)).
Definition c2tout (x : c2L za) : Z := ZIface.zs_total_out (ZApiInst.dz_z (c2_ds za x)).

Definition c2pc (x : c2L za) : Z := if c2_aout za x =? 0 then C2_LA else C2_LB.

Definition destc (oldc : list Z) (x : c2L za) : list Z := rev (c2_orev za x) ++ skipn (length (c2_orev za x)) oldc.

Section C2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Variables (PMc : Model -> Prop) (gp : word).
Variables (usp spa lo Fr C cl PL NI lv sp00 : Z) (src oldc : list Z) (live0 : list (Z * Z)) (fr0 : list (Z * nat)) (m0 : word -> option byte).
Variables (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word).
Local Notation n := (Prelim.zlength src).
Local Notation SS := (Fr + 32).
Local Notation mem := (word -> option byte).

Hypothesis G_low : sp00 - STACK_WIN <= lo.
Hypothesis G_room : lo + ZHC_WRAP_STACK <= usp + 32.   (* the wrapper's 32-byte frame sits above usp *)
Hypothesis G_top : usp + 16 <= USTACK_TOP.
Hypothesis G_sp0 : usp <= sp00.
Hypothesis G_sp0w : 0x7fff80000000 <= sp00 <= USTACK_TOP.
Hypothesis G_spa : usp + -176 <= spa <= usp + -160.
Hypothesis G_spa32 : spa mod 32 = 0.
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
Hypothesis G_C : In (C, cl) live0.
Hypothesis G_NI : exists pd kd, In (pd, kd) live0 /\ pd <= NI /\ NI + n <= pd + kd.
Hypothesis G_NIC : NI + n <= C \/ C + cl <= NI.

Hypothesis G_PLs : PL = usp.   (* compress2_z's destLen is the wrapper's copy at the body's entry sp *)
Hypothesis G_PL8 : PL mod 8 = 0.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZHC_WRAP_STACK, ZA_STACK in *; lia.

Lemma SEPH : Fr + 256 <= shad Fr \/ shad Fr + 32 <= Fr.
Proof. unfold shad, SHB, SEGTOP_A in *. Z.div_mod_to_equations. lia. Qed.
Lemma SHLO : shad Fr + 32 <= lo.
Proof. unfold shad, SHB, SEGTOP_A, STACK_WIN in *. Z.div_mod_to_equations. lia. Qed.

Lemma PL_facts : 0 < PL /\ usp <= PL /\ SEGTOP_A <= PL /\ PL + 8 < 2^47
  /\ (PL + 8 <= Fr \/ Fr + 256 <= PL) /\ (PL + 8 <= shad Fr \/ shad Fr + 32 <= PL)
  /\ (shad PL + 1 <= Fr \/ Fr + 256 <= shad PL) /\ shad PL + 1 <= lo /\ (PL + 8 <= shad PL \/ shad PL + 1 <= PL)
  /\ (forall q k, apart q k -> (q + k <= PL \/ PL + 8 <= q) /\ q + k <= PL + 8).
Proof.
  (* above lo, so above every frame / chunk / their shadows *)
  rewrite G_PLs. pose proof SHLO as SL. unfold SEGTOP_A, STACK_WIN, USTACK_TOP, ZHC_WRAP_STACK, ZA_STACK in *.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [unfold shad, SHB in *; clear - G_Fhi G_room G_top G_low G_sp0w; Z.div_mod_to_equations; lia|].
  split; [unfold shad, SHB in *; clear - G_room G_top G_low G_sp0w; Z.div_mod_to_equations; lia|].
  split; [unfold shad, SHB in *; clear - G_room G_top G_low G_sp0w; Z.div_mod_to_equations; lia|].
  intros q j (A0 & A1 & _). split; lia.
Qed.
(* a stack cell's shadow is no frame's shadow *)

Definition TDPF (x : Z) : Prop := spa <= x < usp \/ Fr <= x < Fr + 24 \/ shad Fr <= x < shad Fr + 32 \/ NI <= x < NI + n \/ PL <= x < PL + 0.   (* read off ART *)
Definition CP (x : Z) : Prop := aclient live0 fr0 usp x /\ ~ (C <= x < C + cl) /\ ~ (PL <= x < PL + 8).
Definition KEEP (x : Z) : Prop := TDPF x \/ CP x.

Lemma keep_client : forall live x, (forall e, In e live0 -> In e live) -> KEEP x -> aclient live ((Fr, 2%nat) :: fr0) spa x.
Proof.
  intros live x HL [[H|[H|[H|[H|H]]]]|(H & _ & _)].
  - left. ul.
  - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256. lia.
  - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
    rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32. exact H.
  - destruct G_NI as (pd & kd & Hin & H1 & H2). right; right; left. exists pd, kd. split; [apply HL; exact Hin| lia].
  - lia.
  - destruct H as [H|[H|[(p & k & Hin & H')|[(f & k & Hin & H')|(f & k & Hin & H')]]]].
    + left. ul.
    + right; left. exact H.
    + right; right; left. exists p, k. split; [apply HL; exact Hin| exact H'].
    + right; right; right; left. exists f, k. split; [right; exact Hin| exact H'].
    + right; right; right; right. exists f, k. split; [right; exact Hin| exact H'].
Qed.

Lemma keep_not_strm : forall x, KEEP x -> ~ (SS <= x < SS + 112).
Proof.
  intros x [[H|[H|[H|[H|H]]]]|(H & _ & _)].
  - ul.
  - lia.
  - pose proof SEPH. lia.
  - destruct G_NI as (pd & kd & Hin & H1 & H2). destruct (G_live0 pd kd Hin) as (_ & _ & _ & A & _). lia.
  - pose proof PL_facts as (_ & _ & _ & _ & _ & _ & B6 & _). lia.
  - destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + ul.
    + pose proof (client_static_range x H). ul.
    + destruct (G_live0 p k Hin) as (_ & _ & _ & A & _). lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A & _). pose proof (fs_size_nonneg k). lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & _ & _ & A). lia.
Qed.

Lemma keep_not_C : forall x, KEEP x -> ~ (C <= x < C + cl).
Proof.
  intros x [[H|[H|[H|[H|H]]]]|(_ & H & _)]; [| | | | | exact H]; destruct (G_live0 C cl G_C) as (_ & A1 & _ & A3 & A4 & _).
  - ul.
  - lia.
  - lia.
  - lia.
  - pose proof PL_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & B9). destruct (B9 C cl (G_live0 C cl G_C)) as [_ B]. lia.
Qed.

Lemma keep_not_PL : forall x, KEEP x -> ~ (PL <= x < PL + 8).
Proof.
  intros x [[H|[H|[H|[H|H]]]]|(_ & _ & H)]; [| | | | | exact H]; pose proof PL_facts as (_ & B1 & _ & _ & B4 & B5 & _ & _ & B8 & B9).
  - ul.
  - lia.
  - lia.
  - destruct G_NI as (pd & kd & Hin & H1 & H2). destruct (B9 pd kd (G_live0 pd kd Hin)) as [B _]. lia.
  - lia.
Qed.

Lemma keep_not_chunk : forall q k x, apart q k -> (forall p k', In (p, k') live0 -> q + k <= p \/ p + k' <= q) -> KEEP x -> ~ (q <= x < q + k).
Proof.
  intros q k x (A0 & A1 & A2 & A3 & A4 & A5) DJ [[H|[H|[H|[H|H]]]]|(H & _ & _)].
  - ul.
  - lia.
  - lia.
  - destruct G_NI as (pd & kd & Hin & H1 & H2). pose proof (DJ pd kd Hin). lia.
  - pose proof PL_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & B9). destruct (B9 q k (conj A0 (conj A1 (conj A2 (conj A3 (conj A4 A5)))))) as [_ B]. lia.
  - destruct H as [H|[H|[(p & k' & Hin & H)|[(f & k' & Hin & H)|(f & k' & Hin & H)]]]].
    + ul.
    + pose proof (client_static_range x H). ul.
    + pose proof (DJ p k' Hin). lia.
    + destruct (A5 f k' Hin) as [B _]. pose proof (fs_size_nonneg k'). lia.
    + destruct (A5 f k' Hin) as [_ B]. lia.
Qed.

Definition TDP (m : mem) : Prop :=
  (exists cs0, rw_cells bsegs m spa cs0 /\ Z.of_nat (cells_size cs0) = 24)
  /\ rw_cells bsegs m (spa + 24) [C8 (wz C)]   (* the slot holds dest (c2_wB) *)
  /\ (exists cs, rw_cells bsegs m (spa + 32) cs /\ Z.of_nat (cells_size cs) = usp + -104 - (spa + 32))
  /\ rw_cells bsegs m (usp + -104) (c2_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)
  /\ (exists h0 h1 h2, rw_cells bsegs m Fr [C8 h0; C8 h1; C8 h2])
  /\ rw_cells bsegs m (shad Fr) c2_sh0 /\ (exists js2, rw_cells bsegs m (shad Fr + 24) [CB 8 js2])
  /\ bytes_at bsegs m NI (to_bytes src)
  /\ True.   (* TDP_plsh, off ART *)

Lemma TDP_agree : forall m m', TDP m -> agree_on TDPF m m' -> TDP m'.
Proof.
  intros m m' ((cs0 & LOW0 & LSZ0) & SL & (cs & LOWC & LSZ) & SAV & (h0 & h1 & h2 & HDR) & SH & (js2 & SH2) & DB & PSH) AG.
  split. { exists cs0. split; [| exact LSZ0]. apply (rw_cells_agree_nw bsegs m m' _ _ LOW0). eapply agree_sub; [exact AG|]. intros x Hx. left. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SL). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. lia. }
  split. { exists cs. split; [| exact LSZ]. apply (rw_cells_agree_nw bsegs m m' _ _ LOWC). eapply agree_sub; [exact AG|]. intros x Hx. left. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SAV). eapply agree_sub; [exact AG|]. intros x Hx. unfold c2_saved in Hx. cbn [cells_size csize Nat.add] in Hx. left. lia. }
  split. { exists h0, h1, h2. apply (rw_cells_agree_nw bsegs m m' _ _ HDR). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. right; left. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SH). eapply agree_sub; [exact AG|]. intros x Hx. unfold c2_sh0 in Hx. cbn [cells_size csize Nat.add] in Hx. right; right; left. lia. }
  split. { exists js2. apply (rw_cells_agree_nw bsegs m m' _ _ SH2). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. right; right; left. lia. }
  split. { apply (D_kit.bytes_at_agree bsegs m m' _ _ DB). eapply agree_sub; [exact AG|]. intros x Hx. right; right; right; left.
           unfold to_bytes in Hx. rewrite length_map in Hx. unfold Prelim.zlength. exact Hx. }
  exact I.
Qed.

Lemma TDP_plsh : forall (Σ : rts RT) m, ART RT Σ m -> rt_sp0 RT Σ = sp00 -> ro_cells bsegs m (shad PL) [C1 z8].
Proof.
  intros Σ m HA SP.
  assert (ACC : acc bsegs m PL 8) by (apply (af_acc_stack RT AF Σ m PL 8 HA); rewrite ?SP, G_PLs; unfold STACK_WIN, USTACK_TOP, ZHC_WRAP_STACK, ZA_STACK in *; lia).
  pose proof (acc_granule0 m PL G_PL8 ACC) as PSH. split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact PSH].
  pose proof (proj1 PSH). lia.
Qed.

Lemma TDP_acc : forall m, TDP m -> acc bsegs m SS ZS_SIZEOF.
Proof.
  intros m (_ & _ & _ & _ & _ & SH & _). unfold c2_sh0 in SH.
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

Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HDEFL : deflate_cpsC RT RCA.
Hypothesis G_n : ZC_MIN - 3 <= n <= ZC_MAX - 3.
Hypothesis G_cl : cl = zc_bound za n.
Hypothesis G_bytes : Forall (fun c => 0 <= c < 256) src.
Hypothesis G_NI0 : 0 < NI.
Hypothesis G_lv : 0 <= lv <= 9.
Hypothesis G_oldc : Prelim.zlength oldc = cl.

Hypothesis G_LIB : LIB_A m0.

Lemma G_clr : ZC_MIN + 10 <= cl <= ZC_MAX + 328.
Proof. rewrite G_cl, zc_bound_eqn by (unfold ZC_MIN, ZC_MAX in *; lia). unfold ZC_MIN, ZC_MAX in *. clear - G_n. Z.div_mod_to_equations. lia. Qed.

Definition TDS (pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR x1 (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
          (wz Fr) (wz PL) s4v s5v s6v (wz lv) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz (shad PL)) t3 t4 t5 t6) F pc fc None m (seg_rom bsegs).

Definition TDSL (x : c2L za) (m : mem) : machine_state -> Prop :=
  fun ms => exists x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc,
    ms = TDS (wz (c2pc x)) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (c2_slen za x)) (wz (c2_left za x)) (wz C2_MAX) t3 t4 t5 t6 F fc m.

Definition TDSX (err : Z) (x : c2L za) (m : mem) : machine_state -> Prop :=
  fun ms => exists x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc,
    ms = TDS (wz C2_EXIT) x1 t0 t1 t2 (wint err) a1 a2 a3 a4 a5 a6 a7 (wz (c2_slen za x)) (wz (c2_left za x)) (wz C2_MAX) t3 t4 t5 t6 F fc m.

Lemma W_F0 : 0x61c000 <= Fr. Proof. unfold SEGTOP_A in *. lia. Qed.
Lemma W_FH : Fr + 256 < 2^47. Proof. ul. Qed.
Lemma W_SPA : 0x7fff7f800000 <= spa < 2^63. Proof. ul. Qed.
Lemma W_USP : 0 <= usp < 2^63. Proof. ul. Qed.
Lemma W_SEPS : Fr + 256 <= spa. Proof. ul. Qed.
Lemma W_PL0 : 0 < PL. Proof. exact (proj1 PL_facts). Qed.
Lemma W_PLH : PL + 8 < 2^47. Proof. pose proof PL_facts as (_ & _ & _ & H & _). exact H. Qed.

Local Ltac walk_cps W c Hc Σ := to_cps RT AF W c Hc Σ MST.
Local Ltac zl := unfold Prelim.zlength, ZIface.zlength, ZC_MAX, ZC_MIN, ZBC_MAX, ZC_UMAX, dsc_tin, dsc_tout in *.

Lemma lib_of_cp : forall m, agree_on CP m0 m -> LIB_A m.
Proof.
  intros m AG. destruct (G_live0 C cl G_C) as (_ & _ & A & _). pose proof PL_facts as (_ & _ & B & _).
  apply (LIB_A_loc m0 m G_LIB). intros a Ha. apply AG. pose proof (proj1 (LIB_img _ Ha)) as CS. pose proof (client_static_range _ CS).
  split; [right; left; exact CS|]. unfold SEGTOP_A in *. lia.
Qed.

Section Loops.
Variable ch : list (Z * Z).
Hypothesis G_ch : forall q k, In (q, k) ch -> apart q k /\ (forall p k', In (p, k') live0 -> q + k <= p \/ p + k' <= q).

Lemma keep_outside_defl : forall x to k, KEEP x -> 0 <= to -> 0 <= k -> to + k <= cl ->
  outside ([(SS, SS + ZS_SIZEOF); (C + to, C + to + k)] ++ map (fun c => (fst c, fst c + snd c)) ch) x.
Proof.
  intros x to k HK H0 Hk Hc. cbn [app outside]. split; [unfold ZS_SIZEOF; exact (keep_not_strm x HK)|].
  split; [pose proof (keep_not_C x HK); lia|]. apply outside_map_ranges. intros q k' Hin.
  destruct (G_ch q k' Hin) as (A & DJ). exact (keep_not_chunk q k' x A DJ HK).
Qed.

Lemma pl_outside_defl : forall x to k, PL <= x < PL + 8 -> 0 <= to -> 0 <= k -> to + k <= cl ->
  outside ([(SS, SS + ZS_SIZEOF); (C + to, C + to + k)] ++ map (fun c => (fst c, fst c + snd c)) ch) x.
Proof.
  intros x to k HK H0 Hk Hc. pose proof PL_facts as (_ & _ & _ & _ & B4 & _ & _ & _ & _ & B9). cbn [app outside].
  split; [unfold ZS_SIZEOF; lia|]. split; [destruct (B9 C cl (G_live0 C cl G_C)) as [B _]; lia|].
  apply outside_map_ranges. intros q k' Hin. destruct (B9 q k' (proj1 (G_ch q k' Hin))) as [B _]. lia.
Qed.

Lemma pl_client : forall live, aclient live ((Fr, 2%nat) :: fr0) spa PL /\ (forall x, PL <= x < PL + 8 -> aclient live ((Fr, 2%nat) :: fr0) spa x).
Proof.
  intros live.
  assert (H : forall x, PL <= x < PL + 8 -> aclient live ((Fr, 2%nat) :: fr0) spa x).
  { intros x Hx. left. rewrite G_PLs in Hx. ul. }   (* a stack cell above spa *)
  split; [apply H; lia| exact H].
Qed.

Definition TDI0 (Σ : rts RT) (m : mem) (x : c2L za) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo spa
  /\ rt_live RT Σ = ch ++ live0 /\ rt_frames RT Σ = (Fr, 2%nat) :: fr0 /\ rt_sp0 RT Σ = sp00
  /\ zr_dCA m SS ch (c2_ds za x)
  /\ bytes_at bsegs m C (to_bytes (destc oldc x)) /\ Prelim.zlength (destc oldc x) = cl
  /\ rw_cells bsegs m PL [C8 (wz 0)]
  /\ TDP m /\ agree_on CP m0 m
  /\ c2tin x + Prelim.zlength (c2_rest za x) = n /\ Forall (fun c => 0 <= c < 256) (c2_orev za x).
Definition TDI (Σ : rts RT) (m : mem) (x : c2L za) : Prop :=
  TDI0 Σ m x
  /\ (exists p1 p2, rw_cells bsegs m SS (zs_pub (NI + (n - Prelim.zlength (c2_rest za x))) (c2_ain za x) (c2tin x)
                                                (C + c2tout x) (c2_aout za x) (c2tout x) p1 p2)).

Lemma TDI0_pub : forall Σ m m' x,
  TDI0 Σ m x -> munch [(SS, Fr + 80)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' -> TDI0 Σ m' x.
Proof.
  intros Σ m m' x (ART1 & MI & ST & LV & FRS & SP0 & ZR & CBY & OLEN & PLC & TDPm & CPm & TIN & OB) MU WM MI'.
  assert (AG : agree_on (fun y => ~ (SS <= y < SS + 48)) m m') by (apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn [outside]; split; [lia| exact I]).
  assert (AGK : agree_on KEEP m m') by (eapply agree_sub; [exact AG|]; intros y Hy; cbv beta; pose proof (keep_not_strm y Hy); lia).
  pose proof PL_facts as (_ & _ & _ & _ & B4 & _).
  split. { apply (af_frame RT AF Σ m m' spa ART1); [rewrite SP0; ul| | exact WM]. intros a Ha. apply AG. intros Hin. apply Ha.
           rewrite FRS. right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia]. }
  split; [exact MI'|].
  split. { apply (stk_agree_nw bsegs m m' _ _ ST). eapply agree_sub; [exact AG|]. intros y Hy. cbv beta. ul. }
  split; [exact LV|]. split; [exact FRS|]. split; [exact SP0|].
  split. { apply (zr_dCA_frame m m' SS ch _ ZR). eapply agree_sub; [exact AG|]. intros y [Hy|(q & k & Hin & Hy)]; cbv beta; [unfold ZS_PUB, ZS_SIZEOF in Hy; lia|].
           destruct (G_ch q k Hin) as ((_ & _ & _ & A & _) & _). lia. }
  split. { apply (D_kit.bytes_at_agree bsegs m m' _ _ CBY). eapply agree_sub; [exact AG|]. intros y Hy. cbv beta.
           destruct (G_live0 C cl G_C) as (_ & _ & _ & A & _). unfold to_bytes in Hy. rewrite length_map in Hy.
           unfold Prelim.zlength in OLEN. lia. }
  split; [exact OLEN|].
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ PLC). eapply agree_sub; [exact AG|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. lia. }
  split; [apply (TDP_agree m m' TDPm); eapply agree_sub; [exact AGK|]; intros y Hy; cbv beta; left; exact Hy|].
  split; [apply (agree_trans _ m0 m m' CPm); eapply agree_sub; [exact AGK|]; intros y Hy; cbv beta; right; exact Hy|].
  split; [exact TIN| exact OB].
Qed.

Lemma to_bytes_app : forall l1 l2, to_bytes (l1 ++ l2) = to_bytes l1 ++ to_bytes l2.
Proof. intros. unfold to_bytes. apply map_app. Qed.
Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.
Lemma to_bytes_skipn : forall k l, to_bytes (skipn k l) = skipn k (to_bytes l).
Proof. intros k. induction k as [|k IH]; intros [|a l]; cbn; try reflexivity. apply IH. Qed.

Lemma c2_call_cps : forall (Σ : rts RT) (m : mem) (x : c2L za) (ao lf ai sl : Z)
    (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (p1 p2 : list byte),
  TDI0 Σ m x -> c2_reach za cl src lv x -> c2_refill za x = (ao, lf, ai, sl) ->
  rw_cells bsegs m SS (zs_pub (NI + (n - Prelim.zlength (c2_rest za x))) ai (c2tin x) (C + c2tout x) ao (c2tout x) p1 p2) ->
  (ra = wz C2_RA_D1 \/ ra = wz C2_RA_D2) -> ZA_DEFL_COSTC <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (TDS (wz e_deflate) ra t0 t1 t2 (wz SS) (wz 4) a2 a3 a4 a5 a6 a7 (wz 0) (wz 0) (wz C2_MAX) t3 t4 t5 t6 F fc m)))
    (fun c => exists (Σ' : rts RT) (m' : mem),
       match c2_stepP za x with
       | inl x' => ASTA RT Σ' PMc (TDSL x' m') c /\ TDI Σ' m' x' /\ c2_reach za cl src lv x'
       | inr (Some (x', err)) => ASTA RT Σ' PMc (TDSX err x' m') c /\ TDI Σ' m' x' /\ err <> Z_OK /\ - 2^31 <= err < 2^31
       | inr None => False
       end /\ rt_credit RT Σ - ZA_DEFL_COSTC <= rt_credit RT Σ').
Proof.
  intros Σ m x ao lf ai sl ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc p1 p2 INV RCH ERF PUB HRA CRED.
  unfold the_zapiC in *.
  pose proof INV as (ART1 & MI & ST & LV & FRS & SP0 & ZR & CBY & OLEN & PLC & TDPm & CPm & TIN & OB).
  pose proof TDPm as (_ & _ & _ & _ & _ & _ & _ & SBY & _).
  pose proof G_clr as CLR. pose proof PL_facts as (B0 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  assert (HN : 0 <= cl <= ZBC_MAX) by (unfold ZBC_MAX, ZC_MAX, ZC_MIN in *; clear - CLR; lia).
  assert (HS : Prelim.zlength src <= ZBC_MAX) by (unfold ZBC_MAX, ZC_MAX, ZC_MIN in *; clear - G_n; lia).
  destruct (c2_reach_CT src cl lv x HN HS G_bytes G_lv RCH) as [CIx CTx].
  pose proof (c2_refill_shape src cl x HN CIx CTx) as RS. pose proof (c2_step cl x HN CIx) as STEP.
  pose proof CIx as (HDC & ZOKx & HB & Hain & Hslen & Hsum & Hrl & Haout & Hleft & Htot & Horev & Htout0).
  rewrite ERF in RS. cbv zeta in RS. destruct RS as (Eai & Esl & Eao & Elf & Einp & Efl & Erest & Hoff & Htout & Hrmax).
  unfold c2_stepP in STEP |- *. rewrite ERF in STEP |- *. cbv beta iota zeta in STEP. cbv beta iota zeta.
  rewrite Einp, Efl in STEP |- *.
  unfold c2tin, c2tout in *. unfold the_zapiC in *.
  set (rest := c2_rest ZApiInstC.zinstC x) in *. set (ds := c2_ds ZApiInstC.zinstC x) in *. set (orev := c2_orev ZApiInstC.zinstC x) in *.
  cbn [dc_deflate ZApiInstC.zinstC] in STEP |- *.
  destruct (zdc_deflate rest ds ao Z_FINISH) as [[[ds' consumed] bs] rc] eqn:EDD.
  destruct (c_step_ok ZApiInstC.zinstC ai ao ds ds' consumed bs) eqn:G; [| exfalso; exact STEP].
  unfold c_step_ok in G. rewrite !andb_true_iff in G. destruct G as (((G1 & G2) & G3) & G4).
  apply Z.leb_le in G1, G2, G3. apply Z.eqb_eq in G4. cbn [dc_total_out ZApiInstC.zinstC] in G4.
  intros T c Hc Hk.
  set (x' := @mkC2L ZApiInstC.zinstC ds' lf sl (zdrop consumed rest) (ai - consumed) (ao - Prelim.zlength bs) (rev_append bs orev)) in *.

  set (tin := zs_total_in (dz_z ds)) in *. set (tout := zs_total_out (dz_z ds)) in *.
  pose proof ZOKx as ((Ti0 & Ti1) & (To0 & To1) & _).
  unfold ZIface.zlength, Prelim.zlength in *. unfold ZC_UMAX, ZBC_MAX, ZC_MAX, ZC_MIN in *.
  destruct (G_live0 C cl G_C) as (AC0 & AC1 & AC2 & AC3 & AC4 & AC5).
  destruct G_NI as (pd & kd & INd & Hd1 & Hd2). pose proof (G_live0 pd kd INd) as (AD0 & AD1 & AD2 & AD3 & AD4 & AD5).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).

  assert (LOD : length oldc = Z.to_nat cl) by (clear - G_oldc; lia).
  assert (LOR : length orev = Z.to_nat tout) by (clear - Horev Htout0; lia).
  set (room := skipn (length orev) oldc) in *.
  assert (LROOM : Z.of_nat (length room) = ao) by (subst room; rewrite length_skipn; clear - LOD LOR Eao Htout; lia).
  assert (CO : bytes_at bsegs m (C + tout) (to_bytes room)).
  { unfold destc in CBY. unfold the_zapiC in CBY. fold orev in CBY. rewrite to_bytes_app in CBY. apply (proj1 (bytes_at_app bsegs m C _ _)) in CBY as [_ CB2].
    rewrite to_bytes_length, length_rev in CB2. replace (C + Z.of_nat (length orev)) with (C + tout) in CB2 by (clear - LOR Htout0; lia). exact CB2. }

  assert (PB : bytes_at bsegs m (NI + (n - Z.of_nat (length rest))) (to_bytes rest)).
  { rewrite Erest at 2. unfold zskipn. rewrite to_bytes_skipn.
    rewrite <- (firstn_skipn (Z.to_nat (Z.of_nat (length src) - Z.of_nat (length rest))) (to_bytes src)) in SBY.
    apply (proj1 (bytes_at_app bsegs m NI _ _)) in SBY as [_ SB2]. rewrite length_firstn, to_bytes_length in SB2.
    replace (NI + Z.of_nat (Nat.min (Z.to_nat (Z.of_nat (length src) - Z.of_nat (length rest))) (length src))) with (NI + (Z.of_nat (length src) - Z.of_nat (length rest))) in SB2
      by (clear - Hoff; lia). exact SB2. }
  rewrite Eai in PUB.
  apply (HDEFL Σ PMc ra (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz SS) (wz 4) a2 a3 a4 a5 a6 a7 (wz Fr) (wz PL) (wz 0) (wz 0) (wz C2_MAX)
           (wz lv) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz (shad PL)) t3 t4 t5 t6 F fc m SS (NI + (n - Z.of_nat (length rest))) (C + tout) ch rest room ds ao Z_FINISH p1 p2 lo
           FDO MST eq_refl eq_refl eq_refl (or_intror eq_refl) PUB ZR) with (T := T) (c := c).
  - intros e He. rewrite LV. apply in_or_app. left. exact He.
  - split; [clear - G_F64; Z.div_mod_to_equations; lia|].
    split; [exists Fr, 2%nat; rewrite FRS; split; [left; reflexivity| change (fs_size 2) with 256; unfold ZS_SIZEOF; lia]|].
    exact (TDP_acc m TDPm).
  - unfold za_env. rewrite EUS, SP0, FRS. split; [exact ART1|]. split; [exact MI|]. split; [exact ST|]. split; [exact G_low|].
    split; [ul|]. split; [ul|]. split; [clear - G_spa32; Z.div_mod_to_equations; lia|]. split; [ul|]. cbn [length]. unfold FRAMES_MAX, ZA_FRAMES. clear - G_fr0n. lia.
  - exact (lib_of_cp m CPm).
  - exact PB.
  - exact HB.
  - zl. clear - G_NI0 Hoff. lia.
  - zl. exists pd, kd. split; [rewrite LV; apply in_or_app; right; exact INd|]. clear - Hd1 Hd2 Hoff. lia.
  - exact CO.
  - zl. exact LROOM.
  - zl. clear - AC0 Htout0. lia.
  - zl. exists C, cl. split; [rewrite LV; apply in_or_app; right; exact G_C|]. clear - Htout Eao. lia.
  - zl. intros [q k] Hin. cbn [fst snd]. destruct (G_ch q k Hin) as (_ & DJ). destruct (DJ C cl G_C); clear - H Htout Eao; lia.
  - zl. intros [q k] Hin. cbn [fst snd]. destruct (G_ch q k Hin) as (_ & DJ). destruct (DJ pd kd INd); clear - H Hd1 Hd2 Hoff; lia.
  - zl. clear - G_NIC Hoff Htout Eao. lia.
  - zl. clear - Hoff G_n. lia.
  - zl. clear - Eao Htout CLR. lia.
  - zl. exact Ti0.
  - zl. clear - Ti0 TIN Hoff G_n. lia.
  - zl. exact To0.
  - zl. clear - To0 Eao Htout CLR. lia.
  - exact CRED.
  - exact Hc.
  - intros c' (Σ' & p1' & p2' & POST). cbn [dc_deflate the_zapiC ZApiInstC.zinstC] in POST. rewrite EDD in POST. destruct POST as (Hc' & SAME).
    destruct (ASTA_unpack RT Σ' _ _ c' Hc') as (ms' & (m' & RS' & AFT & PRES & CONS & LBS & BSB & ETI & ETO & PUB' & ZR' & CBY') & Hc''). clear Hc'.
    rewrite EUS in AFT, PRES.
    destruct RS' as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    destruct SAME as (LV' & FRS' & SP0' & CR'). destruct AFT as (ART' & MI' & WM' & ST').
    unfold dsc_tin, dsc_tout in ETI, ETO, PUB'. fold tin in ETI, PUB'. fold tout in ETO, PUB'. unfold Prelim.zlength in *.
    assert (AGK : agree_on KEEP m m').
    { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta in Hy. split.
      - rewrite LV, FRS. apply keep_client; [intros e He; apply in_or_app; right; exact He| exact Hy].
      - apply keep_outside_defl; [exact Hy| exact Htout0| clear - LBS; lia| clear - LBS G3 Eao Htout; lia]. }
    assert (PLC' : rw_cells bsegs m' PL [C8 (wz 0)]).
    { apply (rw_cells_agree_nw bsegs m m' _ _ PLC). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta in Hy. cbn [cells_size csize Nat.add] in Hy. split.
      - rewrite LV, FRS. apply (proj2 (pl_client (ch ++ live0))). lia.
      - apply pl_outside_defl; [lia| exact Htout0| clear - LBS; lia| clear - LBS G3 Eao Htout; lia]. }

    assert (INV' : TDI Σ' m' x').
    { split.
      - split; [exact ART'|]. split; [exact MI'|]. split; [exact ST'|]. split; [rewrite LV'; exact LV|]. split; [rewrite FRS'; exact FRS|].
        split; [rewrite SP0'; exact SP0|]. split; [exact ZR'|].
        split. {
          unfold destc. subst x'. cbn [c2_orev c2_ds]. rewrite rev_append_rev, rev_app_distr, rev_involutive, length_app, length_rev.
          rewrite <- app_assoc. rewrite to_bytes_app. apply (proj2 (bytes_at_app bsegs m' C _ _)). split.
          - unfold destc in CBY. unfold the_zapiC in CBY. fold orev in CBY. rewrite to_bytes_app in CBY. apply (proj1 (bytes_at_app bsegs m C _ _)) in CBY as [CB1 _].
            apply (D_kit.bytes_at_agree bsegs m m' _ _ CB1). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta in Hy. rewrite to_bytes_length, length_rev in Hy. split.
            + right; right; left. exists C, cl. split; [rewrite LV; apply in_or_app; right; exact G_C| clear - Hy LOR Htout Htout0; lia].
            + cbn [app outside]. split; [unfold ZS_SIZEOF; clear - Hy AC3 LOR Htout Htout0; lia|]. split; [clear - Hy LOR Htout0; lia|].
              apply outside_map_ranges. intros q k' Hin. destruct (G_ch q k' Hin) as (_ & DJ). destruct (DJ C cl G_C); clear - H Hy LOR Htout; lia.
          - rewrite to_bytes_length, length_rev. replace (C + Z.of_nat (length orev)) with (C + tout) by (clear - LOR Htout0; lia).
            rewrite <- skipn_skipn. fold room.
            replace (to_bytes (bs ++ skipn (length bs) room)) with (to_bytes (ZHarness.zstore room 0 bs)); [exact CBY'|].
            rewrite (P.Z_deflate.zstore_at room 0 bs) by (clear - LBS LROOM; lia). cbn [Z.to_nat firstn skipn app]. reflexivity. }
        split. { zl. unfold destc. subst x'. cbn [c2_orev]. rewrite rev_append_rev, length_app, length_rev, length_app, length_rev, length_skipn.
                 unfold destc in OLEN. unfold the_zapiC in OLEN. fold orev in OLEN. rewrite length_app, length_rev, length_skipn in OLEN.
                 clear - OLEN LOD LOR LBS G3 Eao Htout Htout0. lia. }
        split; [exact PLC'|].
        split; [apply (TDP_agree m m' TDPm); eapply agree_sub; [exact AGK|]; intros y Hy; cbv beta; left; exact Hy|].
        split; [apply (agree_trans _ m0 m m' CPm); eapply agree_sub; [exact AGK|]; intros y Hy; cbv beta; right; exact Hy|].
        split; [zl; subst x'; unfold c2tin; cbn [c2_ds c2_rest]; unfold zdrop; rewrite length_skipn; rewrite ETI; clear - TIN CONS Hoff; lia|].
        subst x'. cbn [c2_orev]. rewrite rev_append_rev. apply Forall_app. split; [apply Forall_rev; exact BSB| exact OB].
      - exists p1', p2'. zl. subst x'. unfold c2tin, c2tout. cbn [c2_rest c2_ain c2_aout c2_ds]. unfold zdrop. rewrite length_skipn. rewrite Eai.
        replace (NI + (Z.of_nat (length src) - Z.of_nat (length rest - Z.to_nat consumed))) with (NI + (Z.of_nat (length src) - Z.of_nat (length rest)) + consumed) by (clear - CONS Hoff; lia).
        rewrite ETO. replace (C + (tout + Z.of_nat (length bs))) with (C + tout + Z.of_nat (length bs)) by lia. rewrite <- ETO. exact PUB'. }

    pose proof (zdc_deflate_rc rest ds ao Z_FINISH) as RC4. rewrite EDD in RC4. pose proof (drc4_cint rc RC4) as RCR.
    assert (AO' : 0 <= ao - Z.of_nat (length bs) < 2 ^ 31) by (clear - LBS G3 Eao Htout CLR; lia).
    pose proof INV' as (_ & (q1 & q2 & PUBx)). subst x'. unfold c2tin, c2tout in PUBx. cbn [c2_rest c2_ain c2_aout c2_ds] in PUBx. zl.
    assert (FIN : forall cf, (rc <> 0 /\ ASTA RT Σ' PMc (TDSX rc (@mkC2L ZApiInstC.zinstC ds' lf sl (zdrop consumed rest) (ai - consumed) (ao - Z.of_nat (length bs)) (rev_append bs orev)) m') cf)
                          \/ (rc = 0 /\ ASTA RT Σ' PMc (TDSL (@mkC2L ZApiInstC.zinstC ds' lf sl (zdrop consumed rest) (ai - consumed) (ao - Z.of_nat (length bs)) (rev_append bs orev)) m') cf)
                  -> rz bsegs cf T).
    { intros cf HH. apply Hk. exists Σ', m'. split; [| exact CR'].
      destruct (rc =? ZApi.Z_OK) eqn:RC.
      - apply Z.eqb_eq in RC. destruct HH as [[NE _]|[_ HA]]; [exfalso; exact (NE RC)|]. split; [exact HA|]. split; [exact INV'|].
        apply (c2_reach_step _ cl src lv x _ RCH). unfold c2_stepP. fold rest ds orev. rewrite ERF. cbv beta iota zeta. rewrite Einp, Efl.
        cbn [dc_deflate ZApiInstC.zinstC]. rewrite EDD. unfold c_step_ok. cbn [dc_total_out ZApiInstC.zinstC].
        rewrite (proj2 (Z.leb_le _ _) G1), (proj2 (Z.leb_le _ _) G2). unfold Prelim.zlength. rewrite (proj2 (Z.leb_le _ _) G3), (proj2 (Z.eqb_eq _ _) G4). cbn [andb].
        rewrite (proj2 (Z.eqb_eq _ _) RC). reflexivity.
      - apply Z.eqb_neq in RC. destruct HH as [[_ HA]|[E _]]; [| exfalso; exact (RC E)]. split; [exact HA|]. split; [exact INV'|]. split; [exact RC| exact RCR]. }
    rewrite Esl, Elf in FIN.
    destruct HRA as [-> | ->].
    + pose proof (c2_wR1 usp spa Fr PL lv gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH G_lv rc _ _ _ _ _ _ q1 q2 (wz 0) (wz 0)
                    t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m' RCR AO' PUBx MI') as W.
      walk_cps W c' Hc'' Σ'. intros cf Hcf. apply FIN.
      destruct (ASTA_unpack RT Σ' _ _ cf Hcf) as (msf & [[NE ->]|[E0 (a0' & ->)]] & Hcf'); clear Hcf.
      * left. split; [exact NE|]. apply (ASTA_conseq RT Σ' _ _ _ cf Hcf'). intros ms <-. unfold TDSX, TDS. cbn [c2_slen c2_left]. do 17 eexists. reflexivity.
      * right. split; [exact E0|]. apply (ASTA_conseq RT Σ' _ _ _ cf Hcf'). intros ms <-. unfold TDSL, TDS, c2pc. cbn [c2_slen c2_left c2_aout]. zl. do 18 eexists. reflexivity.
    + pose proof (c2_wR2 usp spa Fr PL lv gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH G_lv rc _ _ _ _ _ _ q1 q2 (wz 0) (wz 0)
                    t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m' RCR AO' PUBx MI') as W.
      walk_cps W c' Hc'' Σ'. intros cf Hcf. apply FIN.
      destruct (ASTA_unpack RT Σ' _ _ cf Hcf) as (msf & [[NE ->]|[E0 (a0' & ->)]] & Hcf'); clear Hcf.
      * left. split; [exact NE|]. apply (ASTA_conseq RT Σ' _ _ _ cf Hcf'). intros ms <-. unfold TDSX, TDS. cbn [c2_slen c2_left]. do 17 eexists. reflexivity.
      * right. split; [exact E0|]. apply (ASTA_conseq RT Σ' _ _ _ cf Hcf'). intros ms <-. unfold TDSL, TDS, c2pc. cbn [c2_slen c2_left c2_aout]. zl. do 18 eexists. reflexivity.
Qed.

Lemma c2_trip_cps : forall (Σ : rts RT) (m : mem) (x : c2L za),
  TDI Σ m x -> c2_reach za cl src lv x -> ZA_DEFL_COSTC <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (TDSL x m))
    (fun c => exists (Σ' : rts RT) (m' : mem),
       match c2_stepP za x with
       | inl x' => ASTA RT Σ' PMc (TDSL x' m') c /\ TDI Σ' m' x' /\ c2_reach za cl src lv x'
       | inr (Some (x', err)) => ASTA RT Σ' PMc (TDSX err x' m') c /\ TDI Σ' m' x' /\ err <> Z_OK /\ - 2^31 <= err < 2^31
       | inr None => False
       end /\ rt_credit RT Σ - ZA_DEFL_COSTC <= rt_credit RT Σ').
Proof.
  intros Σ m x INV RCH CRED T c Hc Hk.
  pose proof INV as (INV0 & (p1 & p2 & PUB)). pose proof INV0 as (ART1 & MI & ST & LV & FRS & SP0 & ZR & CBY & OLEN & PLC & TDPm & CPm & TIN & OB).
  pose proof G_clr as CLR.
  assert (HN : 0 <= cl <= ZBC_MAX) by (unfold ZBC_MAX, ZC_MAX, ZC_MIN in *; clear - CLR; lia).
  assert (HS : Prelim.zlength src <= ZBC_MAX) by (unfold ZBC_MAX, ZC_MAX, ZC_MIN in *; clear - G_n; lia).
  destruct (c2_reach_CT src cl lv x HN HS G_bytes G_lv RCH) as [CIx CTx].
  pose proof (c2_refill_shape src cl x HN CIx CTx) as RS.
  pose proof CIx as (HDC & ZOKx & HB & Hain & Hslen & Hsum & Hrl & Haout & Hleft & Htot & Horev & Htout0).
  pose proof CTx as (CT1 & CT2 & CT3 & CT4).
  unfold c2tin, c2tout in *. unfold the_zapiC in *.
  destruct (c2_refill ZApiInstC.zinstC x) as [[[ao lf] ai] sl] eqn:ERF. try rewrite ERF in RS. cbv zeta in RS.
  destruct RS as (Eai & Esl & Eao & Elf & Einp & Efl & Erest & Hoff & Htout & Hrmax).
  set (rest := c2_rest ZApiInstC.zinstC x) in *. set (ds := c2_ds ZApiInstC.zinstC x) in *.
  set (ain := c2_ain ZApiInstC.zinstC x) in *. set (aout := c2_aout ZApiInstC.zinstC x) in *.
  set (slen := c2_slen ZApiInstC.zinstC x) in *. set (left := c2_left ZApiInstC.zinstC x) in *.
  set (tin := zs_total_in (dz_z ds)) in *. set (tout := zs_total_out (dz_z ds)) in *.
  pose proof ZOKx as ((Ti0 & Ti1) & (To0 & To1) & _). zl.
  destruct G_NI as (pd & kd & INd & Hd1 & Hd2). pose proof (G_live0 pd kd INd) as (AD0 & AD1 & _). destruct (G_live0 C cl G_C) as (AC0 & AC1 & _).
  unfold c2_refill in ERF. fold aout left ain slen in ERF.
  destruct (ASTA_unpack RT Σ _ _ c Hc) as (ms & (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & ->) & Hc0). clear Hc.
  unfold TDS, c2pc in Hc0. unfold the_zapiC in Hc0. fold aout slen left in Hc0.

  assert (CALL : forall (ra : word) (m1 : mem) cf,
            (ra = wz C2_RA_D1 \/ ra = wz C2_RA_D2) -> munch [(SS, Fr + 80)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
            rw_cells bsegs m1 SS (zs_pub (NI + (Z.of_nat (length src) - Z.of_nat (length rest))) ai tin (C + tout) ao tout p1 p2) ->
            ASTA RT Σ PMc (eq (TDS (wz e_deflate) ra t0 t1 t2 (wz SS) (wz 4) a2 a3 a4 a5 a6 a7 (wz 0) (wz 0) (wz C2_MAX) t3 t4 t5 t6 F fc m1)) cf ->
            rz bsegs cf T).
  { intros ra m1 cf HRA MU WM MI1 PUB1 Hcf.
    apply (c2_call_cps Σ m1 x ao lf ai sl ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc p1 p2 (TDI0_pub Σ m m1 x INV0 MU WM MI1) RCH) with (c := cf).
    - unfold c2_refill. unfold the_zapiC. fold aout left ain slen. exact ERF.
    - unfold c2tin, c2tout, the_zapiC. fold ds rest. zl. exact PUB1.
    - exact HRA.
    - exact CRED.
    - exact Hcf.
    - exact Hk. }
  destruct (Z.eqb_spec aout 0) as [A0|A0].
  -
    rewrite A0 in PUB.
    assert (Elo : left = ao) by (clear - A0 Htot Eao; lia).
    pose proof (c2_wLA usp spa Fr PL lv gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH G_lv slen left (NI + (Z.of_nat (length src) - Z.of_nat (length rest))) ain tin (C + tout) tout p1 p2
                  x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m ltac:(unfold C2_MAX; lia) ltac:(unfold C2_MAX; lia) ltac:(lia)
                  ltac:(intros NE; destruct CT3 as [E|E]; [exact E| exfalso; exact (NE E)]) ltac:(ul) ltac:(lia) ltac:(ul) ltac:(lia) PUB MI) as W.
    walk_cps W c Hc0 Σ. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & MU & WM & MI1 & ARMS) & Hc1'). clear Hc1.
    destruct ARMS as [(NE & -> & PUB1)|(E0 & -> & PUB1)].
    + assert (Eai' : ain = ai) by (clear - NE CT3 Hsum Eai; destruct CT3 as [E|E]; [lia| exfalso; exact (NE E)]).
      apply (CALL (wz C2_RA_D1) m1 cf1 (or_introl eq_refl) MU WM MI1); [rewrite <- Eai', <- Elo; exact PUB1| exact Hc1'].
    + assert (Eai' : slen = ai) by (clear - E0 Hsum Eai; lia).
      apply (CALL (wz C2_RA_D2) m1 cf1 (or_intror eq_refl) MU WM MI1); [rewrite <- Eai', <- Elo; exact PUB1| exact Hc1'].
  -
    assert (L0 : left = 0) by (clear - CT4 A0; destruct CT4 as [E|E]; [exact E| exfalso; exact (A0 E)]).
    assert (Eao' : aout = ao) by (clear - L0 Htot Eao; lia).
    pose proof (c2_wLB usp spa Fr PL lv gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH G_lv slen left (NI + (Z.of_nat (length src) - Z.of_nat (length rest))) ain tin (C + tout) aout tout p1 p2
                  x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m ltac:(unfold C2_MAX; lia) ltac:(lia) ltac:(lia)
                  ltac:(intros NE; destruct CT3 as [E|E]; [exact E| exfalso; exact (NE E)]) ltac:(ul) ltac:(lia) ltac:(ul) ltac:(clear - Eao' Eao Htout CLR; lia) ltac:(lia) PUB MI) as W.
    walk_cps W c Hc0 Σ. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & MU & WM & MI1 & ARMS) & Hc1'). clear Hc1.
    destruct ARMS as [(NE & -> & PUB1)|(E0 & -> & PUB1)]; rewrite L0 in Hc1'.
    + assert (Eai' : ain = ai) by (clear - NE CT3 Hsum Eai; destruct CT3 as [E|E]; [lia| exfalso; exact (NE E)]).
      apply (CALL (wz C2_RA_D1) m1 cf1 (or_introl eq_refl) MU WM MI1); [rewrite <- Eai', <- Eao'; exact PUB1| exact Hc1'].
    + assert (Eai' : slen = ai) by (clear - E0 Hsum Eai; lia).
      apply (CALL (wz C2_RA_D2) m1 cf1 (or_intror eq_refl) MU WM MI1); [rewrite <- Eai', <- Eao'; exact PUB1| exact Hc1'].
Qed.

Lemma c2_loop_cps : forall (k : nat) (x xf : c2L za) (err : Z) (Σ : rts RT) (m : mem),
  iterNL k (c2_stepP za) x = inr (Some (xf, err)) ->
  TDI Σ m x -> c2_reach za cl src lv x -> ZA_DEFL_COSTC * Z.of_nat k <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (TDSL x m))
    (fun c => exists (Σ' : rts RT) (m' : mem),
       ASTA RT Σ' PMc (TDSX err xf m') c /\ TDI Σ' m' xf /\ err <> Z_OK /\ - 2^31 <= err < 2^31
       /\ rt_credit RT Σ - ZA_DEFL_COSTC * Z.of_nat k <= rt_credit RT Σ').
Proof.
  induction k as [|k IH]; intros x xf err Σ m IT INV RCH CRED T c Hc Hk; [cbn in IT; discriminate IT|].
  cbn [iterNL] in IT. rewrite Nat2Z.inj_succ in *. unfold ZA_DEFL_COSTC in *.
  eapply (cps_realizes bsegs _ _ T c); [apply (c2_trip_cps Σ m x INV RCH); unfold ZA_DEFL_COSTC; lia| exact Hc|].
  intros cf1 (Σ1 & m1 & POST & CR1). unfold ZA_DEFL_COSTC in CR1.
  destruct (c2_stepP za x) as [x'|[[x' e]|]].
  - destruct POST as (Hc1 & INV1 & RCH1). apply (IH x' xf err Σ1 m1 IT INV1 RCH1) with (c := cf1); [lia| exact Hc1|].
    intros cf2 (Σ2 & m2 & H1 & H2 & H3 & H5 & H4). apply Hk. exists Σ2, m2. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H5|]. lia.
  - injection IT as E1 E2. subst x' e. destruct POST as (Hc1 & INV1 & NE & RCR). apply Hk. exists Σ1, m1.
    split; [exact Hc1|]. split; [exact INV1|]. split; [exact NE|]. split; [exact RCR|]. lia.
  - destruct POST.
Qed.

End Loops.

Hypothesis HDEND : deflateEnd_cpsA2 RT RCA.

Definition SURV (x : Z) : Prop := lo <= x < usp \/ CP x \/ C <= x < C + cl \/ PL <= x < PL + 8.

Lemma surv_not_frame : forall x, SURV x -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32).
Proof.
  intros x [H|[(H & _ & _)|[H|H]]].
  - pose proof SHLO. lia.
  - destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + pose proof SHLO. ul.
    + pose proof (client_static_range x H). unfold shad, SHB, SEGTOP_A in *. lia.
    + destruct (G_live0 p k Hin) as (_ & _ & _ & A3 & A4 & _). lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A3 & A4 & _). pose proof (fs_size_nonneg k). lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A3 & _ & A5). pose proof (fs_size_nonneg k). unfold shad, SHB in *. clear - H H0 A3 A5 G_F64. Z.div_mod_to_equations. lia.
  - destruct (G_live0 C cl G_C) as (_ & _ & _ & A3 & A4 & _). lia.
  - pose proof PL_facts as (_ & _ & _ & _ & B4 & B5 & _). lia.
Qed.

Lemma surv_not_flag : forall x fl, SURV x -> ~ aclient live0 ((Fr, 2%nat) :: fr0) USTACK_TOP fl -> fl + 1 <= sp00 - STACK_WIN -> x <> fl.
Proof.
  intros x fl [H|[(H & _ & _)|[H|H]]] NC FL E; subst x.
  - lia.
  - destruct H as [H|[H|[H|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + ul.
    + apply NC. right; left. exact H.
    + apply NC. right; right; left. exact H.
    + apply NC. right; right; right; left. exists f, k. split; [right; exact Hin| exact H].
    + apply NC. right; right; right; right. exists f, k. split; [right; exact Hin| exact H].
  - apply NC. right; right; left. exists C, cl. split; [exact G_C| exact H].
  - destruct (pl_client live0) as [_ X]. specialize (X fl H). apply NC. destruct X as [X|[X|[X|[X|X]]]]; [ul| right; left; exact X| right; right; left; exact X| right; right; right; left; exact X| right; right; right; right; exact X].
Qed.

Lemma c2_tail_cps : forall (As Aw Ap Ah Ab : Z) (Σ : rts RT) (m : mem) (xf : c2L za) (err : Z),
  TDI (d_chunks As Aw Ap Ah Ab) Σ m xf -> - 2^31 <= err < 2^31 -> c2tout xf <= cl -> ZA_END_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (TDSX err xf m))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st cra (wz usp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wint (if err =? 1 then 0 else err)) m' ms
          /\ rt_after_f RT Σ' usp lo m0 m' /\ agree_on CP m0 m' /\ bytes_at bsegs m' C (to_bytes (destc oldc xf))
          /\ rw_cells bsegs m' PL [C8 (wz (c2tout xf))]) c
       /\ rt_live RT Σ' = live0 /\ rt_frames RT Σ' = fr0 /\ rt_sp0 RT Σ' = sp00 /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').
Proof.
  intros As Aw Ap Ah Ab Σ m xf err INV RCR TOC CRED T c Hc Hk.
  destruct (ASTA_unpack RT Σ _ _ c Hc) as (ms & (x1 & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & ->) & Hc0). clear Hc.
  pose proof INV as ((ART1 & MI & ST & LV & FRS & SP0 & ZR & CBY & OLEN & PLC & TDPm & CPm & TIN & OB) & (p1 & p2 & PUB)).
  pose proof PL_facts as (B0 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).
  unfold TDS in Hc0.

  pose proof G_clr as CLR.
  assert (HN : 0 <= cl <= ZBC_MAX) by (unfold ZBC_MAX, ZC_MAX, ZC_MIN in *; clear - CLR; lia).
  pose proof ZR as (Lz & saz & _ & _ & _ & _ & _ & ZOKf). pose proof ZOKf as ((Ti0 & Ti1) & (To0 & To1) & _).
  unfold c2tin, c2tout in *.

  pose proof (TDP_plsh Σ m ART1 SP0) as PLS.
  set (ds := c2_ds za xf) in *. set (tin := zs_total_in (dz_z ds)) in *. set (tout := zs_total_out (dz_z ds)) in *.
  (* *destLen := next_out - dest, dest from the slot spa+24 *)
  assert (SLOTC : rw_cells bsegs m (spa + 24) [C8 (wz C)]) by (destruct TDPm as (_ & S24 & _); exact S24).
  pose proof (c2_wX usp spa Fr PL lv gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH G_lv err C _ _ tin (C + tout) _ tout p1 p2
                x1 (wz (c2_slen za xf)) (wz (c2_left za xf)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m RCR
                ltac:(destruct (G_live0 C cl G_C) as (AC0 & _); lia)
                ltac:(destruct (G_live0 C cl G_C) as (AC0 & AC1 & _); unfold ZC_UMAX, ZBC_MAX, ZC_MAX, ZC_MIN in *; ul)
                B4 B6 ltac:(right; rewrite G_PLs; ul) PUB SLOTC (ex_intro (fun v => rw_cells bsegs m PL [C8 v]) _ PLC) PLS MI) as W.
  walk_cps W c Hc0 Σ. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1x & -> & MU1 & WM1 & MI1 & PLC1 & PUB1 & SLOT1) & Hc1'). clear Hc1.
  replace (C + tout - C) with tout in PLC1 by lia.
  assert (AG1 : agree_on (fun y => ~ (PL <= y < PL + 8)) m m1) by (apply (agree_of_munch _ _ _ _ MU1); intros y Hy; cbn [outside]; split; [exact Hy| exact I]).
  assert (AGK1 : agree_on KEEP m m1) by (eapply agree_sub; [exact AG1|]; intros y Hy; cbv beta; exact (keep_not_PL y Hy)).
  assert (ART2 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 spa ART1); [rewrite SP0; ul| | exact WM1]. intros a Ha. apply AG1. intros Hin. apply Ha.
    rewrite LV, FRS. exact (proj2 (pl_client (d_chunks As Aw Ap Ah Ab ++ live0)) _ Hin). }
  assert (ST1 : stk bsegs m1 lo spa) by (apply (stk_agree_nw bsegs m m1 _ _ ST); eapply agree_sub; [exact AG1|]; intros y Hy; cbv beta; ul).
  assert (TDP1 : TDP m1) by (apply (TDP_agree m m1 TDPm); eapply agree_sub; [exact AGK1|]; intros y Hy; left; exact Hy).
  assert (CP1 : agree_on CP m0 m1) by (apply (agree_trans _ m0 m m1 CPm); eapply agree_sub; [exact AGK1|]; intros y Hy; right; exact Hy).
  assert (CBY1 : bytes_at bsegs m1 C (to_bytes (destc oldc xf))).
  { apply (D_kit.bytes_at_agree bsegs m m1 _ _ CBY). eapply agree_sub; [exact AG1|]. intros y Hy. cbv beta.
    rewrite to_bytes_length in Hy. unfold Prelim.zlength in OLEN. destruct (B9 C cl (G_live0 C cl G_C)) as [B _]. lia. }
  assert (ZR1 : zr_dCA m1 SS (d_chunks As Aw Ap Ah Ab) ds).
  { apply (zr_dCA_frame m m1 SS _ ds ZR). eapply agree_sub; [exact AG1|]. intros y [Hy|(q & k & Hin & Hy)]; cbv beta; [unfold ZS_PUB, ZS_SIZEOF in Hy; lia|].
    assert (INq : In (q, k) (rt_live RT Σ)) by (rewrite LV; apply in_or_app; left; exact Hin).
    (* PL = usp is a stack cell; every chunk ends below sp0 - STACK_WIN <= lo *)
    pose proof (af_live_range RT AF Σ m q k ART1 INq) as (_ & LR & _). rewrite SP0 in LR. rewrite G_PLs. ul. }

  apply (HDEND Σ PMc (wz C2_RA_DE) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz SS) a1x a2 a3 a4 a5 a6 a7 (wz Fr) (wz PL) (wint err) (wz (c2_left za xf)) (wz C2_MAX)
           (wz lv) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz (shad PL)) t3 t4 t5 t6 F fc m1 SS As Aw Ap Ah Ab live0 ds _ _ _ _ _ _ p1 p2 lo FDO MST eq_refl eq_refl
           PUB1 ZR1 LV) with (T := T) (c := cf1).
  - cbn [d_end the_zapi ZApiInst.zinst]. pose proof (zr_dCA_dend_ne m1 SS _ ds ZR1) as NE. cbn [dc_end ZApiInstC.zinstC] in NE. exact NE.
  - split; [clear - G_F64; Z.div_mod_to_equations; lia|].
    split; [exists Fr, 2%nat; rewrite FRS; split; [left; reflexivity| change (fs_size 2) with 256; unfold ZS_SIZEOF; lia]|].
    exact (TDP_acc m1 TDP1).
  - unfold za_env. rewrite EUS, SP0, FRS. split; [exact ART2|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact G_low|].
    split; [ul|]. split; [ul|]. split; [clear - G_spa32; Z.div_mod_to_equations; lia|]. split; [ul|]. cbn [length]. unfold FRAMES_MAX, ZA_FRAMES. clear - G_fr0n. lia.
  - exact CRED.
  - exact Hc1'.
  - intros cf2 (Σ1 & Hc2 & LV1 & FRS1 & SP1 & CR1).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS & (ART3 & MI2 & ST2) & PRES & _) & Hc2'). clear Hc2.
    rewrite EUS in ST2, PRES. rewrite FRS in PRES, FRS1.
    destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).

    assert (AGK : agree_on KEEP m1 m2).
    { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta. split; [apply keep_client; [auto| exact Hy]|].
      cbn [outside]. split; [unfold ZS_SIZEOF; exact (keep_not_strm y Hy)| exact I]. }
    assert (AGP : agree_on (fun y => PL <= y < PL + 8) m1 m2).
    { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta in Hy. split; [exact (proj2 (pl_client live0) _ Hy)|].
      cbn [outside]. split; [unfold ZS_SIZEOF; lia| exact I]. }
    assert (TDP2 : TDP m2) by (apply (TDP_agree m1 m2 TDP1); eapply agree_sub; [exact AGK|]; intros y Hy; left; exact Hy).
    assert (CP2 : agree_on CP m0 m2) by (apply (agree_trans _ m0 m1 m2 CP1); eapply agree_sub; [exact AGK|]; intros y Hy; right; exact Hy).
    assert (CBY2 : bytes_at bsegs m2 C (to_bytes (destc oldc xf))).
    { apply (D_kit.bytes_at_agree bsegs m1 m2 _ _ CBY1). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbv beta in Hy.
      rewrite to_bytes_length in Hy. unfold Prelim.zlength in OLEN.
      split; [right; right; left; exists C, cl; split; [exact G_C| lia]|]. cbn [outside]. split; [| exact I].
      destruct (G_live0 C cl G_C) as (_ & _ & _ & A & _). unfold ZS_SIZEOF. lia. }
    assert (PLC2 : rw_cells bsegs m2 PL [C8 (wz tout)]) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ PLC1); eapply agree_sub; [exact AGP|]; intros y Hy; cbv beta; cbn [cells_size csize Nat.add] in Hy; lia).
    destruct TDP2 as ((cs0 & LOW0 & LSZ0) & SL & (cs & LOWC & LSZ) & SAV & (h0 & h1 & h2 & HDR) & SH & (js2 & SH2) & _).
    assert (HDR0 : rw_cells bsegs m2 Fr [C8 h0]) by (apply (rw_cells_app m2 Fr [C8 h0] [C8 h1; C8 h2]) in HDR; exact (proj1 HDR)).

    pose proof (c2_wE1a usp spa Fr PL lv gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH G_lv err c2_sh0 js2 h0 (wz (c2_left za xf))
                  t0' t1' t2' (wint (d_end the_zapi ds)) a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m2 RCR eq_refl SH SH2 HDR0 MI2) as W2.
    walk_cps W2 cf2 Hc2' Σ1. intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & a0v & a1v & -> & EA0 & MU3 & WM3 & MI3) & Hc3'). clear Hc3.
    assert (AG3 : agree_on SURV m2 m3).
    { apply (agree_of_munch _ _ _ _ MU3). intros y Hy. destruct (surv_not_frame y Hy) as (N1 & N2). cbn [outside]. split; [exact N2| split; [lia| exact I]]. }
    assert (ART4 : ART RT Σ1 m3).
    { apply (af_frame RT AF Σ1 m2 m3 spa ART3); [rewrite SP1, SP0; ul| | exact WM3]. intros a Ha. apply MU3. cbn [outside].
      split; [| split; [| exact I]]; intros Hin; apply Ha; rewrite FRS1.
      - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
        rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). exact Hin.
      - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia]. }

    destruct (af_frame_release RT AF Σ1 m3 Fr 2%nat fr0 ART4 FRS1) as (Σ2 & fl & FLC & FLN & FL0 & FLB & FLP & REL).
    change (fs_size 2) with 256 in FLP. replace (Fr + 256 - 8) with (Fr + 248) in FLP by lia. rewrite LV1, FRS1 in FLN. rewrite SP1, SP0 in FLB.
    pose proof (c2_wE1b usp spa Fr PL lv gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH G_lv fl (Z_to_bv 8 1) (wint err) (wz (c2_left za xf))
                  t0' t1' t2' a0v a1v a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m3 ltac:(ul) FLP FLC MI3) as W3.
    walk_cps W3 cf3 Hc3' Σ1. intros cf4 Hc4.
    destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & (m4 & -> & MU4 & WM4 & MI4 & FLC4) & Hc4'). clear Hc4.
    destruct (REL m4 MU4 WM4 FLC4) as (ART5 & FRS5 & LV5 & SP5 & CR5 & AL5 & ARTM5).
    assert (AG4 : agree_on SURV m3 m4).
    { apply (agree_of_munch _ _ _ _ MU4). intros y Hy. pose proof (surv_not_flag y fl Hy FLN FLB). cbn [outside]. split; [lia| exact I]. }
    assert (AGS : agree_on SURV m2 m4) by (exact (agree_trans _ m2 m3 m4 AG3 AG4)).

    assert (SAV4 : rw_cells bsegs m4 (usp + -104) (c2_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
    { apply (rw_cells_agree_nw bsegs m2 m4 _ _ SAV). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. unfold c2_saved in Hy.
      cbn [cells_size csize Nat.add] in Hy. left. ul. }
    pose proof (c2_wE2 usp spa Fr PL lv gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH G_lv (wz C2_RA_DE) (wint err) (wz (c2_left za xf))
                  t0' t1' t2' a0v (wz fl) a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra F' fc' m4 SAV4 MI4) as W4.
    walk_cps W4 cf4 Hc4' Σ1. intros cf5 Hc5. apply Hk.
    exists Σ2. split; [| split; [rewrite LV5; exact LV1| split; [exact FRS5| split; [rewrite SP5, SP1; exact SP0| rewrite CR5; exact CR1]]]].
    eapply ASTA_conseq; [exact (ASTA_switch RT Σ1 Σ2 _ _ cf5 Hc5 AL5 ARTM5)|]. intros ms RS. exists m4. rewrite <- EA0. split; [exact RS|].
    split; [split; [exact ART5| split; [exact MI4|]]|].
    {
      assert (ST4 : stk bsegs m4 lo spa) by (apply (stk_agree_nw bsegs m2 m4 _ _ ST2); eapply agree_sub; [exact AGS|]; intros y Hy; cbv beta; left; ul).
      assert (LOW4 : rw_cells bsegs m4 spa (cs0 ++ [C8 (wz C)] ++ cs)).   (* the slot holds dest *)
      { apply rw_cells_app. split.
        - apply (rw_cells_agree_nw bsegs m2 m4 _ _ LOW0). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. left. ul.
        - rewrite LSZ0. apply rw_cells_app. split.
          + apply (rw_cells_agree_nw bsegs m2 m4 _ _ SL). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. left. ul.
          + cbn [cells_size csize Nat.add]. replace (spa + 24 + 8) with (spa + 32) by lia.
            apply (rw_cells_agree_nw bsegs m2 m4 _ _ LOWC). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. left. ul. }
      pose proof (stk_release bsegs m4 lo spa _ ST4 LOW4 ltac:(ul)) as ST5. rewrite !cells_size_app, !Nat2Z.inj_add, LSZ0, LSZ in ST5.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in ST5. replace (spa + (24 + (8 + (usp + -104 - (spa + 32))))) with (usp + -104) in ST5 by lia.
      pose proof (stk_release bsegs m4 lo (usp + -104) _ ST5 SAV4 ltac:(ul)) as ST6. unfold c2_saved in ST6. cbn [cells_size csize Nat.add] in ST6.
      replace (usp + -104 + Z.of_nat 104) with usp in ST6 by lia. exact ST6. }
    split; [apply (agree_trans _ m0 m2 m4 CP2); eapply agree_sub; [exact AGS|]; intros y Hy; cbv beta; right; left; exact Hy|].
    split.
    + apply (D_kit.bytes_at_agree bsegs m2 m4 _ _ CBY2). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. right; right; left.
      rewrite to_bytes_length in Hy. unfold Prelim.zlength in OLEN. lia.
    + apply (rw_cells_agree_nw bsegs m2 m4 _ _ PLC2). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. right; right; right. lia.
Qed.

Definition KEEPC (x : Z) : Prop := KEEP x \/ C <= x < C + cl \/ PL <= x < PL + 8.
Definition TDQ (m : mem) : Prop := TDP m /\ agree_on CP m0 m /\ bytes_at bsegs m C (to_bytes oldc) /\ rw_cells bsegs m PL [C8 (wz 0)].

Lemma TDQ_agree : forall m m', TDQ m -> agree_on KEEPC m m' -> TDQ m'.
Proof.
  intros m m' (TDPm & CPm & CBY & PLC) AG.
  split; [apply (TDP_agree m m' TDPm); eapply agree_sub; [exact AG|]; intros x Hx; left; left; exact Hx|].
  split; [apply (agree_trans _ m0 m m' CPm); eapply agree_sub; [exact AG|]; intros x Hx; left; right; exact Hx|].
  split.
  - apply (D_kit.bytes_at_agree bsegs m m' _ _ CBY). eapply agree_sub; [exact AG|]. intros x Hx. cbv beta in Hx. right; left.
    rewrite to_bytes_length in Hx. unfold Prelim.zlength in G_oldc. lia.
  - apply (rw_cells_agree_nw bsegs m m' _ _ PLC). eapply agree_sub; [exact AG|]. intros x Hx. cbv beta in Hx. cbn [cells_size csize Nat.add] in Hx. right; right. lia.
Qed.

Lemma keepc_client : forall live x, (forall e, In e live0 -> In e live) -> KEEPC x -> aclient live ((Fr, 2%nat) :: fr0) spa x.
Proof.
  intros live x HL [H|[H|H]]; [exact (keep_client live x HL H)| |].
  - right; right; left. exists C, cl. split; [apply HL; exact G_C| exact H].
  - exact (proj2 (pl_client live) x H).
Qed.

Lemma keepc_not_frame : forall x, KEEPC x -> ~ (Fr + 24 <= x < Fr + 256).
Proof.
  pose proof PL_facts as (_ & _ & _ & _ & B4 & _ & B6 & _).
  intros x [[[H|[H|[H|[H|H]]]]|(H & _ & _)]|[H|H]].
  - ul.
  - lia.
  - pose proof SEPH. lia.
  - destruct G_NI as (pd & kd & Hin & H1 & H2). destruct (G_live0 pd kd Hin) as (_ & _ & _ & A & _). lia.
  - lia.
  - destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + ul.
    + pose proof (client_static_range x H). ul.
    + destruct (G_live0 p k Hin) as (_ & _ & _ & A & _). lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A & _). pose proof (fs_size_nonneg k). lia.
    + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & _ & _ & A). lia.
  - destruct (G_live0 C cl G_C) as (_ & _ & _ & A & _). lia.
  - lia.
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
  - split; [exact R0|]. split; [lia|]. split; [exact R2|]. split; [exact (R3 q k INL)|]. split; [exact (R4 q k INL)|].
    intros f j INf. assert (INF' : In (f, j) (rt_frames RT Σ)) by (rewrite FRS; right; exact INf).
    destruct (af_frames_range RT AF Σ m f j ART1 INF') as (_ & _ & _ & R5). destruct (af_fshadow_apart RT AF Σ m f j ART1 INF') as (R6 & _).
    split; [exact (R5 q k INL)| exact (R6 q k INL)].
  - intros p k' Hp. destruct (in_split _ _ Hin) as (l1 & l2 & E). rewrite E, <- app_assoc in LV. cbn [app] in LV.
    apply (af_live_disj RT AF Σ m q k p k' l1 (l2 ++ live0) ART1 LV). apply in_or_app. right. apply in_or_app. right. exact Hp.
Qed.

Lemma ro_C1_of_bytes : forall (m : mem) a b, bytes_at bsegs m a [b] -> ro_cells bsegs m a [C1 b].
Proof.
  intros m a b H. split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact H]. pose proof (proj1 H). lia.
Qed.

Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis HDINIT : deflateInit_cpsG RT lv ZC_VERSION_C.
Hypothesis G_C0 : 0 <= C < 2^64.

Lemma c2_body_cps : forall (Σ1 : rts RT) (m2 : mem) (cs0 : list cell) (jc j2 j3 : list byte) (csr : list cell) (out : list Z) (tout rc : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  ART RT Σ1 m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo spa ->
  rt_live RT Σ1 = live0 -> rt_frames RT Σ1 = (Fr, 2%nat) :: fr0 -> rt_sp0 RT Σ1 = sp00 ->
  ZHC_C2_COST - 1 <= rt_credit RT Σ1 -> Z.of_nat (length live0) + 5 <= LIVE_MAX ->
  wr_at bsegs m2 Fr 248 -> wr_at bsegs m2 (shad Fr) 32 ->
  rw_cells bsegs m2 spa cs0 -> Z.of_nat (cells_size cs0) = 24 -> rw_cells bsegs m2 (spa + 24) [CB 8 jc] ->
  rw_cells bsegs m2 (spa + 32) [CB 16 j2] -> rw_cells bsegs m2 (spa + 48) [CB 8 j3] -> rw_cells bsegs m2 (spa + 56) csr -> Z.of_nat (cells_size csr) = usp + -160 - spa ->
  rw_cells bsegs m2 (usp + -104) (c2_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  bytes_at bsegs m2 NI (to_bytes src) -> bytes_at bsegs m2 C (to_bytes oldc) -> rw_cells bsegs m2 PL [C8 (wz cl)] ->
  agree_on CP m0 m2 ->
  c2_pure za cl src lv = Some (out, tout, rc) ->
  cps bsegs (ASTA RT Σ1 PMc (eq (MS (mkR (wz C2_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
                                         c2 (wz PL) (wz n) c5 (wz NI) (wz lv) (wz C) c9 c10 (wz SHB) t3 t4 t5 t6) F (ret_pc (wz C2_RA_SM)) fc None m2 (seg_rom bsegs))))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st cra (wz usp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wint rc) m' ms
          /\ rt_after_f RT Σ' usp lo m0 m' /\ agree_on CP m0 m' /\ bytes_at bsegs m' C (to_bytes (ZHarness.zstore oldc 0 out))
          /\ Prelim.zlength out = tout /\ 0 <= tout <= cl /\ Forall (fun c => 0 <= c < 256) out /\ rw_cells bsegs m' PL [C8 (wz tout)]) c
       /\ rt_live RT Σ' = live0 /\ rt_frames RT Σ' = fr0 /\ rt_sp0 RT Σ' = sp00 /\ rt_credit RT Σ1 - (ZHC_C2_COST - 1) <= rt_credit RT Σ').
Proof.
  intros Σ1 m2 cs0 jc j2 j3 csr out tout rc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc.
  intros ART2 MI2 ST2 LV1 FRS1 SP1 CRED LIVB WF WS LOW0 LSZ0 SLC LOW2 SLOT LOWR LSZR SAV SBY CZ PLC CP2 PURE T c Hc Hk.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).
  pose proof SEPH as SEPH'. pose proof SHLO as SHLO'. pose proof G_clr as CLR. pose proof PL_facts as (B0 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  assert (HN : 0 <= cl <= ZBC_MAX) by (unfold ZBC_MAX, ZC_MAX, ZC_MIN in *; clear - CLR; lia).
  assert (HS : Prelim.zlength src <= ZBC_MAX) by (unfold ZBC_MAX, ZC_MAX, ZC_MIN in *; clear - G_n; lia).
  destruct (wr_at_rw_CB m2 Fr 24 (wr_at_sub m2 Fr 248 Fr 24 WF ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
  destruct (wr_at_rw_CB m2 (shad Fr) 24 (wr_at_sub m2 (shad Fr) 32 (shad Fr) 24 WS ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (js & SHA).
  destruct (wr_at_rw_CB m2 (shad Fr + 24) 8 (wr_at_sub m2 (shad Fr) 32 (shad Fr + 24) 8 WS ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (js2 & SHA2).
  change (Z.to_nat 24) with 24%nat in HDR, SHA. change (Z.to_nat 8) with 8%nat in SHA2.
  pose proof (TDP_plsh Σ1 m2 ART2 SP1) as PLS.   (* PL's shadow off ART *)

  (* the header, the shadow, the NULL checks, dest into the slot spa+24, *destLen := 0 *)
  pose proof (c2_wB usp spa Fr C PL NI cl n lv jh js jc j3 gp (wz TP_A) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 c2 c5 c9 c10 t3 t4 t5 t6 F fc m2
                W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS B0 B3 G_PL8 ltac:(clear - CLR; unfold ZC_MAX, ZC_MIN in *; lia)
                ltac:(destruct (G_live0 C cl G_C) as (A0 & _); lia)
                ltac:(destruct G_NI as (pd & kd & Hin & H1 & H2); destruct (G_live0 pd kd Hin) as (A0 & A1 & _); unfold ZC_MIN, ZC_MAX in *; ul)
                (or_intror G_NI0) ltac:(unfold ZC_MIN, ZC_MAX in *; lia)
                B4 B5 ltac:(right; rewrite G_PLs; ul) B6 ltac:(left; clear - B7 G_room G_spa; ul)
                ltac:(right; unfold shad; rewrite G_PLs; clear - G_Flo G_room G_F64; unfold ZHC_WRAP_STACK, ZA_STACK in *; Z.div_mod_to_equations; lia) B8
                HDR SHA SLC SLOT PLC PLS MI2) as W.
  walk_cps W c Hc Σ1. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & h0 & h1 & h2 & -> & MU3 & WM3 & MI3 & HDR3 & SH3 & SLC3 & SLOT3 & PLC3) & Hc3'). clear Hc3.
  assert (AG3 : agree_on (fun x => ~ (Fr <= x < Fr + 24) /\ ~ (shad Fr <= x < shad Fr + 24) /\ ~ (spa + 24 <= x < spa + 32 \/ spa + 48 <= x < spa + 56) /\ ~ (PL <= x < PL + 8)) m2 m3).
  { apply (agree_of_munch _ _ _ _ MU3). intros x (H1 & H2 & H3 & H4). cbn [outside].
    split; [exact H1|]. split; [exact H2|]. split; [lia|]. split; [lia|]. split; [exact H4| exact I]. }
  assert (ART3 : ART RT Σ1 m3).
  { apply (af_frame RT AF Σ1 m2 m3 spa ART2); [rewrite SP1; ul| | exact WM3]. intros a Ha. apply AG3. rewrite LV1, FRS1 in Ha.
    split; [| split; [| split]]; intros Hin; apply Ha.
    - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia].
    - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
      rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32. lia.
    - left. ul.
    - exact (proj2 (pl_client live0) _ Hin). }
  assert (TDQ3 : TDQ m3).
  { assert (AGX : agree_on (fun x => ((spa <= x < spa + 24 \/ spa + 32 <= x < spa + 48) \/ spa + 56 <= x < usp \/ CP x \/ C <= x < C + cl \/ NI <= x < NI + n \/ shad Fr + 24 <= x < shad Fr + 32)) m2 m3).
    { clear - AG3 SEPH' SHLO' G_Flo G_room G_spa G_low G_sp0w G_top G_sp0 B1 B4 B5 B6 B7 B8 B9 G_live0 G_C G_NI G_fr0 G_F64 G_PL8 G_PLs G_Fseg.
      eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta.
      assert (SPL : shad PL + 1 <= shad Fr \/ shad Fr + 32 <= shad PL) by (unfold shad; clear - B4 G_F64 G_PL8; Z.div_mod_to_equations; lia).
      destruct Hx as [Hx|[Hx|[(Hx & HxC & HxP)|[Hx|[Hx|Hx]]]]].
      - clear - Hx SEPH' SHLO' G_Flo G_room G_spa B1. ul.
      - clear - Hx SEPH' SHLO' G_Flo G_room G_spa B1. ul.
      - split; [| split; [| split; [| exact HxP]]]; destruct Hx as [Hx|[Hx|[(p & k & Hin & Hx)|[(f & k & Hin & Hx)|(f & k & Hin & Hx)]]]].
        + ul. + pose proof (client_static_range x Hx); ul. + destruct (G_live0 p k Hin) as (_ & A1 & _ & A3 & _); lia.
        + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A & _); pose proof (fs_size_nonneg k); lia. + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & _ & _ & A); lia.
        + ul. + pose proof (client_static_range x Hx); unfold shad, SHB, SEGTOP_A in *; lia. + destruct (G_live0 p k Hin) as (_ & A1 & _ & _ & A4 & _); lia.
        + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & _ & A & _); pose proof (fs_size_nonneg k); lia.
        + destruct (G_fr0 f k Hin) as (_ & _ & _ & _ & A3 & _ & A5); pose proof (fs_size_nonneg k); unfold shad, SHB in *; clear - Hx A3 A5 G_F64; Z.div_mod_to_equations; lia.
        + ul. + pose proof (client_static_range x Hx); ul. + destruct (G_live0 p k Hin) as (_ & A1 & _); ul.
        + destruct (G_fr0 f k Hin) as (_ & A1 & _); pose proof (fs_size_nonneg k); ul.
        + destruct (G_fr0 f k Hin) as (_ & A1 & _); unfold shad, SHB, STACK_WIN, ZHC_WRAP_STACK, ZA_STACK in *; clear - Hx A1 G_room G_spa G_low G_sp0w; Z.div_mod_to_equations; lia.
      - destruct (G_live0 C cl G_C) as (_ & A1 & _ & A3 & A4 & _). destruct (B9 C cl (G_live0 C cl G_C)) as [B _]. split; [lia|]. split; [lia|]. split; [ul| lia].
      - destruct G_NI as (pd & kd & Hin & H1 & H2). destruct (G_live0 pd kd Hin) as (_ & A1 & _ & A3 & A4 & _). destruct (B9 pd kd (G_live0 pd kd Hin)) as [B _]. split; [lia|]. split; [lia|]. split; [ul| lia].
      - split; [lia|]. split; [lia|]. split; [clear - Hx SHLO' G_room G_spa; ul| lia]. }
    split; [| split; [| split]].
    - split. { exists cs0. split; [| exact LSZ0]. apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOW0). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. left. lia. }
      split; [exact SLC3|].   (* the slot, from c2_wB *)
      split. { exists ([CB 16 j2] ++ [C8 (wz Fr)] ++ csr). split.
               - apply rw_cells_app. split; [apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOW2); eapply agree_sub; [exact AGX|]; intros x Hx; cbv beta; cbn [cells_size csize Nat.add] in Hx; left; lia|].
                 cbn [cells_size csize Nat.add]. replace (spa + 32 + 16) with (spa + 48) by lia. apply rw_cells_app. split; [exact SLOT3|].
                 cbn [cells_size csize Nat.add]. replace (spa + 48 + 8) with (spa + 56) by lia.
                 apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOWR). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. right; left. lia.
               - rewrite !cells_size_app, !Nat2Z.inj_add. cbn [cells_size csize Nat.add]. lia. }
      split. { apply (rw_cells_agree_nw bsegs m2 m3 _ _ SAV). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. unfold c2_saved in Hx. cbn [cells_size csize Nat.add] in Hx. right; left. lia. }
      split; [exists h0, h1, h2; exact HDR3|]. split; [exact SH3|].
      split. { exists js2. apply (rw_cells_agree_nw bsegs m2 m3 _ _ SHA2). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. cbn [cells_size csize Nat.add] in Hx. do 5 right. lia. }
      split. { apply (D_kit.bytes_at_agree bsegs m2 m3 _ _ SBY). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. rewrite to_bytes_length in Hx. do 4 right; left. unfold Prelim.zlength. exact Hx. }
      exact I.
    - apply (agree_trans _ m0 m2 m3 CP2). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. right; right; left. exact Hx.
    - apply (D_kit.bytes_at_agree bsegs m2 m3 _ _ CZ). eapply agree_sub; [exact AGX|]. intros x Hx. cbv beta. rewrite to_bytes_length in Hx. unfold Prelim.zlength in G_oldc. right; right; right; left. lia.
    - exact PLC3. }

  assert (ST3 : stk bsegs m3 lo spa) by exact (stk_wmono' m2 m3 _ _ ST2 WM3).
  assert (ZAE : forall (Σ : rts RT) (m : mem), ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo spa -> rt_sp0 RT Σ = sp00 ->
                  rt_frames RT Σ = (Fr, 2%nat) :: fr0 -> za_env RT Σ m (wz spa) lo).
  { intros Σ m A1 A2 A3 A4 A5. unfold za_env. rewrite EUS, A4, A5. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact G_low|].
    split; [ul|]. split; [ul|]. split; [clear - G_spa32; Z.div_mod_to_equations; lia|]. split; [ul|]. cbn [length]. unfold FRAMES_MAX, ZA_FRAMES. clear - G_fr0n. lia. }
  assert (COK3 : call_ok RT Σ1 m3 (wz spa) lo).
  { unfold call_ok. rewrite EUS, SP1. split; [exact ST3|]. split; [exact G_low|]. split; [ul|]. split; [ul|]. clear - G_spa32. Z.div_mod_to_equations. lia. }
  pose proof TDQ3 as (TDP3 & _).
  pose proof (TDP_acc m3 TDP3) as ACC3.
  assert (INF : In (Fr, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  eapply (cps_realizes bsegs _ _ T cf3).
  { apply (MSET Σ1 PMc (wz C2_RA_MS) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 96)) (wz 0) (wz 24) a3 a4 a5 a6 a7
             (wz Fr) (wz PL) (wz n) (wz cl) (wz NI) (wz lv) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz (shad PL)) t3 t4 t5 t6 F fc m3 (Fr + 96) 24 z8 lo FDO MST
             eq_refl eq_refl eq_refl); [ul| lia| | exact ART3| exact MI3| exact COK3].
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
    split; [apply keepc_client; [auto| exact Hx]| pose proof (keepc_not_frame x Hx); lia]. }

  pose proof (c2_wC usp spa Fr PL lv gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH G_lv u0 u1 u2 (wz (Fr + 96)) v1 v2 v3 v4 v5 v6 v7
                (wz n) (wz cl) (wz NI) u3 u4 u5 u6 F4 fc4 m4) as W4.
  walk_cps W4 cf4 Hc4' Σ1. intros cf5 Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms5 & -> & Hc5'). clear Hc5.
  assert (WS4 : wr_at bsegs m4 SS 112).
  { apply (wr_at_wmono' m3 m4 _ _ (wr_at_wmono' m2 m3 _ _ (wr_at_sub m2 Fr 248 SS 112 WF ltac:(lia) ltac:(lia) ltac:(lia)) WM3) WM4). }
  destruct (wr_at_rw_CB m4 SS 112 WS4 ltac:(lia)) as (jst & STRM4). change (Z.to_nat 112) with 112%nat in STRM4.
  replace (Fr + 96) with (SS + 64) in ZB4 by lia. change (Z.to_nat 24) with 24%nat in ZB4.
  destruct (strm_cells_of_junk m4 SS jst STRM4 ZB4) as (ni & ai & ti & no & ao & to & p1 & p2 & jmsg & jstate & jrest & STRM).
  pose proof TDQ4 as (TDP4 & CP4 & CZ4 & PLC4).
  assert (SOK : forall (Σ : rts RT) (m : mem), rt_frames RT Σ = (Fr, 2%nat) :: fr0 -> TDP m -> strm_ok RT Σ m SS).
  { intros Σ m A1 A2. split; [clear - G_F64; Z.div_mod_to_equations; lia|].
    split; [exists Fr, 2%nat; rewrite A1; split; [left; reflexivity| change (fs_size 2) with 256; unfold ZS_SIZEOF; lia]| exact (TDP_acc m A2)]. }
  pose proof (af_acc_lits RT AF Σ1 m4 ART4) as LITS. do 5 (apply Forall_inv_tail in LITS). apply Forall_inv in LITS. cbn [fst snd] in LITS.
  eapply (cps_realizes bsegs _ _ T cf5).
  { apply (HDINIT Σ1 PMc (wz C2_RA_DI) (wz spa) gp (wz TP_A) u0 u1 u2 (wz usp) (wz spa) (wz SS) (wz lv) (wz ZC_VERSION_C) (wz ZS_SIZEOF) v4 v5 v6 v7
             (wz Fr) (wz PL) (wz n) (wz cl) (wz NI) (wz lv) (wz (Fr + 32)) (wz (shad Fr)) (wz Fr) (wz (shad PL)) u3 u4 u5 u6 F4 fc4 m4 SS ni ai ti no ao to p1 p2
             jmsg jstate jrest lo FDO MST eq_refl ltac:(unfold wint; rewrite Z.mod_small by lia; reflexivity) eq_refl eq_refl eq_refl STRM (SOK Σ1 m4 FRS1 TDP4) (ZAE Σ1 m4 ART4 MI4 ST4 SP1 FRS1)
             (lib_of_cp m4 CP4) (ro_C1_of_bytes m4 ZC_VERSION_C _ (zc_version_byte m4 MI4))).
    - apply (acc_sub _ m4 ZC_VERSION_C 4); [exact LITS| lia| lia].   (* ACC_LITS spells the version literal as 4 bytes *)
    - rewrite LV1. exact LIVB.
    - unfold ZHC_C2_COST, ZA_DINITG_COST, ZCA_BLK_COST, mcost in CRED |- *. clear - CRED.
      destruct (5968 <=? 64512); destruct (65536 <=? 64512); unfold ZC_MAX, ZA_DEFL_COSTC, ZA_END_COST in *; lia. }
  { exact Hc5'. }
  clear Hc5'. intros cf6 (Σ2 & As & Aw & Ap & Ah & Ab & G & Hc6 & LV2 & FRS2 & SP2 & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ cf6 Hc6) as (ms6 & (m6 & RS6 & (ART6 & MI6 & WM6 & ST6) & PRES6 & PUB6 & DQ6) & Hc6'). clear Hc6.
  rewrite EUS in ST6, PRES6. rewrite LV1, FRS1 in PRES6. rewrite LV1 in LV2. rewrite FRS1 in FRS2. rewrite SP1 in SP2.
  destruct RS6 as (w0 & w1 & w2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & w3 & w4 & w5 & w6 & F6 & fc6 & ->).
  change (wint Z_OK) with (wz 0) in Hc6'.
  assert (TDQ6 : TDQ m6).
  { apply (TDQ_agree m4 m6 TDQ4). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES6). intros x Hx.
    split; [apply keepc_client; [auto| exact Hx]|]. cbn [outside]. split; [| exact I]. unfold ZS_SIZEOF. pose proof (keepc_not_frame x Hx). lia. }

  pose proof TDQ6 as (TDP6 & CP6 & CZ6 & PLC6). pose proof TDP6 as (_ & SL6 & _).
  pose proof (c2_wD usp spa Fr PL lv gp (wz TP_A) W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_PL0 W_PLH G_lv NI C ni ai 0 no ao 0 p1 p2
                w0 w1 w2 x1 x2 x3 x4 x5 x6 x7 (wz n) (wz cl) w3 w4 w5 w6 F6 fc6 m6 ltac:(clear - G_NI G_live0 G_room G_top G_sp0 G_sp0w G_low G_NI0 G_n; destruct G_NI as (pd & kd & Hin & H1 & H2); destruct (G_live0 pd kd Hin) as (A0 & A1 & _); unfold ZC_MIN, ZC_MAX in *; ul) G_C0 PUB6 SL6 MI6) as W6.
  walk_cps W6 cf6 Hc6' Σ2. intros cf7 Hc7.
  destruct (ASTA_unpack RT Σ2 _ _ cf7 Hc7) as (ms7 & (m7 & a1' & -> & MU7 & WM7 & MI7 & PUB7) & Hc7'). clear Hc7.

  set (ch := d_chunks As Aw Ap Ah Ab) in *.
  pose proof (chunks_apart Σ2 m6 ch ART6 LV2 FRS2 SP2) as GCH.
  pose proof (P.Zc_zrd.dzC_init_scalars lv G_lv) as DZ0.
  set (x0 := c2_x0 za cl src lv).
  assert (ZR6 : zr_dCA m6 SS ch (c2_ds za x0)).
  { subst x0. unfold c2_x0. cbn [c2_ds dc_init the_zapiC ZApiInstC.zinstC].
    exact (zr_dCA_init m6 (Z_drep.mkDL SS As Aw Ap Ah Ab 0 0) G lv G_lv DQ6). }
  assert (INV6 : TDI0 ch Σ2 m6 x0).
  { split; [exact ART6|]. split; [exact MI6|]. split; [exact ST6|]. split; [exact LV2|]. split; [exact FRS2|]. split; [exact SP2|].
    split; [exact ZR6|]. split; [subst x0; unfold destc, c2_x0; cbn [c2_orev rev length skipn app]; exact CZ6|]. split; [subst x0; unfold destc, c2_x0; cbn [c2_orev rev length skipn app]; exact G_oldc|].
    split; [exact PLC6|]. split; [exact TDP6|]. split; [exact CP6|].
    split; [subst x0; unfold c2tin, c2_x0; cbn [c2_ds c2_rest dc_init the_zapiC ZApiInstC.zinstC]; rewrite DZ0; cbn [zs_total_in]; lia|].
    subst x0. unfold c2_x0. cbn [c2_orev]. constructor. }
  assert (INV7 : TDI ch Σ2 m7 x0).
  { split; [exact (TDI0_pub ch GCH Σ2 m6 m7 _ INV6 MU7 WM7 MI7)|]. exists p1, p2. subst x0. unfold c2tin, c2tout, c2_x0.
    cbn [c2_ds c2_rest c2_ain c2_aout dc_init the_zapiC ZApiInstC.zinstC]. rewrite DZ0. cbn [zs_total_in zs_total_out]. rewrite Z.sub_diag, !Z.add_0_r. exact PUB7. }

  unfold c2_pure, c2_loop in PURE. rewrite iterZL_nat in PURE. fold x0 in PURE.
  destruct (iterNL (Z.to_nat (C2_FUEL cl n)) (c2_stepP za) x0) as [xa|[[xf err]|]] eqn:IT; [discriminate PURE| | discriminate PURE].
  cbn [dc_total_out the_zapiC ZApiInstC.zinstC] in PURE.
  destruct ((zs_total_out (dz_z (c2_ds za xf)) =? Prelim.zlength (rev_append (c2_orev za xf) [])) && (zs_total_out (dz_z (c2_ds za xf)) <=? cl)) eqn:GE; [| discriminate PURE].
  apply andb_prop in GE as [GE1 GE2]. apply Z.eqb_eq in GE1. apply Z.leb_le in GE2.
  injection PURE as Eout Etout Erc.

  assert (FUEL : Z.of_nat (Z.to_nat (C2_FUEL cl n)) = cl + n + 2) by (unfold C2_FUEL; rewrite Z2Nat.id; [reflexivity|]; clear - CLR G_n; unfold ZC_MIN, ZC_MAX in *; lia).
  unfold ZHC_C2_COST, ZA_DINITG_COST, ZCA_BLK_COST in CRED, CR2.
  eapply (cps_realizes bsegs _ _ T cf7).
  { apply (c2_loop_cps ch GCH (Z.to_nat (C2_FUEL cl n)) x0 xf err Σ2 m7 IT INV7 (c2_reach_x0 za cl src lv)).
    rewrite FUEL. clear - CRED CR2 CLR G_n. unfold mcost, ZC_MAX, ZC_MIN, ZA_DEFL_COSTC, ZA_END_COST in *.
    destruct (5968 <=? 64512); destruct (65536 <=? 64512); lia. }
  { apply (ASTA_conseq RT Σ2 _ _ _ cf7 Hc7'). intros ms <-. unfold TDSL, TDS, c2pc. subst x0. unfold c2_x0. cbn [c2_aout c2_slen c2_left Z.eqb]. do 18 eexists. reflexivity. }
  clear Hc7'. intros cf8 (Σ3 & m8 & Hc8 & INV8 & NE8 & RCR8 & CR8).
  eapply (cps_realizes bsegs _ _ T cf8).
  { apply (c2_tail_cps As Aw Ap Ah Ab Σ3 m8 xf err INV8 RCR8 GE2).
    rewrite FUEL in CR8. clear - CRED CR2 CR8 CLR G_n. unfold mcost, ZC_MAX, ZC_MIN, ZA_DEFL_COSTC, ZA_END_COST in *.
    destruct (5968 <=? 64512); destruct (65536 <=? 64512); lia. }
  { exact Hc8. }
  clear Hc8. intros cf9 (Σ4 & Hc9 & LV4 & FRS4 & SP4 & CR4). apply Hk. exists Σ4.
  split; [| split; [exact LV4| split; [exact FRS4| split; [exact SP4|]]]].
  2:{ rewrite FUEL in *. clear - CRED CR2 CR8 CR4 CLR G_n. unfold ZHC_C2_COST, ZA_DINITG_COST, ZCA_BLK_COST, mcost, ZC_MAX, ZC_MIN, ZA_DEFL_COSTC, ZA_END_COST in *.
      destruct (5968 <=? 64512); destruct (65536 <=? 64512); lia. }
  pose proof INV8 as ((_ & _ & _ & _ & _ & _ & _ & _ & OLEN8 & _ & _ & _ & _ & OB8) & _).
  apply (ASTA_conseq RT Σ4 _ _ _ cf9 Hc9). intros ms (m' & RS & AFT & CPF & CBY' & PLC'). exists m'.
  split. { rewrite <- Erc. replace (if err =? Z_STREAM_END then Z_OK else err) with (if err =? 1 then 0 else err) by reflexivity. exact RS. }
  split; [exact AFT|]. split; [exact CPF|].
  split. { rewrite <- Eout. unfold destc in CBY'. rewrite rev_append_rev, app_nil_r.
           rewrite (P.Z_deflate.zstore_at oldc 0 (rev (c2_orev za xf))); [cbn [Z.to_nat firstn skipn app]; rewrite length_rev; exact CBY'| lia|].
           cbn [Z.to_nat]. rewrite length_rev. unfold destc in OLEN8. unfold Prelim.zlength in OLEN8, G_oldc. rewrite length_app, length_rev, length_skipn in OLEN8. lia. }
  split; [rewrite <- Eout, <- Etout; symmetry; exact GE1|].
  split. { rewrite <- Etout. split; [| exact GE2]. pose proof INV8 as ((_ & _ & _ & _ & _ & _ & ZRf & _) & _). destruct ZRf as (_ & _ & _ & _ & _ & _ & _ & ((_ & _) & (T0 & _) & _)). exact T0. }
  split; [rewrite <- Eout; rewrite rev_append_rev, app_nil_r; apply Forall_rev; exact OB8|].
  rewrite <- Etout. unfold c2tout in PLC'. exact PLC'.
Qed.

End C2.

Section Main.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM2 : stack_malloc_contract RT 2.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis HDINIT : forall lv, 0 <= lv <= 9 -> deflateInit_cpsG RT lv ZC_VERSION_C.
Hypothesis HDIN : deflate_in_cpsG2 RT.
Hypothesis HDEND : deflateEnd_cpsA2 RT RCA.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZHC_WRAP_STACK, ZA_STACK in *; lia.

(** compress2_z (C2_Z), entered from the wrapper (c2_wW0) with destLen's copy at its entry sp: the
    1.3.1 top, restated at C2_Z with PL = the entry sp (a stack cell) and the wrapper's 32 bytes in the stack budget *)
Lemma rcompress2_z_cps : forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (C cl PL NI n lv : Z) (src oldc out : list Z) (tout rc : Z) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz C -> a1 = wz PL -> a2 = wz NI -> a3 = wz n -> a4 = wz lv -> tp = wz TP_A ->
  c2_pure za cl src lv = Some (out, tout, rc) ->
  bytes_at bsegs m C (to_bytes oldc) -> Prelim.zlength oldc = cl -> 0 < C -> In (C, cl) (rt_live RT Σ) ->
  PL = bv_unsigned sp -> rw_cells bsegs m PL [C8 (wz cl)] ->
  bytes_at bsegs m NI (to_bytes src) -> Forall (fun c => 0 <= c < 256) src -> Prelim.zlength src = n -> 0 < NI -> in_chunk (rt_live RT Σ) NI n ->
  (NI + n <= C \/ C + cl <= NI) ->
  ZC_MIN - 3 <= n <= ZC_MAX - 3 -> cl = zc_bound za n -> 0 <= lv <= 9 ->
  ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo (bv_unsigned sp) ->
  rt_sp0 RT Σ - STACK_WIN <= lo -> lo + ZHC_WRAP_STACK <= bv_unsigned sp + 32 ->
  bv_unsigned sp + 48 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp + 32 <= rt_sp0 RT Σ ->
  (length (rt_frames RT Σ) <= 1)%nat -> LIB_A m ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZHC_C2_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc C2_Z m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(C, C + cl); (PL, PL + 8)] m m'
            /\ bytes_at bsegs m' C (to_bytes (ZHarness.zstore oldc 0 out)) /\ Prelim.zlength out = tout /\ 0 <= tout <= cl
            /\ Forall (fun c => 0 <= c < 256) out
            /\ rw_cells bsegs m' PL [C8 (wz tout)] /\ LIB_A m') c
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZHC_C2_COST <= rt_credit RT Σ').
Proof.
  pose proof (deflate_proofC RT AF HDIN RCA RCA_d) as HDEFL.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C cl PL NI n lv src oldc out tout rc lo.
  intros FDO MST -> -> -> -> -> TP PURE CBY OL C0 INC EPL PLC0 SBY SF SL NI0 INN SEP Gn Gcl Glv ART0 MI0 ST0 LOW LOR SPT SPA SP0 FRN LIB LIVB CRED T c Hc Hk.
  set (usp := bv_unsigned sp) in *. subst n. pose proof Gn as Gn'. unfold ZC_MIN, ZC_MAX in Gn'.
  pose proof (eq_sym Gcl) as CLR. rewrite zc_bound_eqn in CLR by (unfold ZC_MAX; lia).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hc. rewrite TP in Hc.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  assert (PL8 : PL mod 8 = 0) by (rewrite EPL; clear - SPA; Z.div_mod_to_equations; lia).
  destruct INN as (pd & kd & INd & Hd1 & Hd2). pose proof (af_live_range RT AF Σ m pd kd ART0 INd) as (PD0 & PD1 & _).
  pose proof (af_live_range RT AF Σ m C cl ART0 INC) as (PC0 & PC1 & _).
  assert (NIR : 0 <= NI < 2^64) by ul.
  assert (CR : 0 <= C < 2^64) by ul.

  assert (MID : forall (spa : Z) (m1 : mem) (a1' a2' : word) (cs0 csr : list cell) (jc j2 j3 : list byte),
            usp + -176 <= spa <= usp + -160 -> spa mod 32 = 0 -> agree_on (fun y => y < spa \/ usp <= y) m m1 -> wmono bsegs m m1 ->
            mem_inv bsegs m1 -> stk bsegs m1 lo spa ->
            rw_cells bsegs m1 spa cs0 -> Z.of_nat (cells_size cs0) = 24 -> rw_cells bsegs m1 (spa + 24) [CB 8 jc] ->
            rw_cells bsegs m1 (spa + 32) [CB 16 j2] -> rw_cells bsegs m1 (spa + 48) [CB 8 j3] -> rw_cells bsegs m1 (spa + 56) csr -> Z.of_nat (cells_size csr) = usp + -160 - spa ->
            rw_cells bsegs m1 (usp + -104) (c2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
            forall cf, ASTA RT Σ PMc (eq (entry_st (wz C2_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz 192) a1' a2' (wz (Prelim.zlength src)) (wz lv) a5 a6 a7
                                            s2 (wz PL) (wz (Prelim.zlength src)) s5 (wz NI) (wz lv) (wz C) s9 s10 (wz SHB) t3 t4 t5 t6 F fc (e_stack_malloc 2) m1)) cf ->
            rz bsegs cf T).
  { intros spa m1 a1' a2' cs0 csr jc j2 j3 SPA1 SPA2 AG1 WM1 MI1 ST1 LOW0 LSZ0 SL1 LOW2 SLOT LOWR LSZR SAV cf Hcf.
    assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 spa ART0 ltac:(ul)); [| exact WM1].
      intros a Ha. apply AG1. destruct (Z_lt_le_dec (bv_unsigned a) spa) as [H|H]; [left; exact H|].
      destruct (Z_lt_le_dec (bv_unsigned a) usp) as [H'|H']; [exfalso; apply Ha; left; ul| right; exact H']. }
    eapply (cps_realizes bsegs _ _ T cf).
    { eapply (SM2 Σ PMc (wz C2_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz 192) a1' a2' (wz (Prelim.zlength src)) (wz lv) a5 a6 a7
                s2 (wz PL) (wz (Prelim.zlength src)) s5 (wz NI) (wz lv) (wz C) s9 s10 (wz SHB) t3 t4 t5 t6 F fc m1 lo FDO MST); try reflexivity.
      - right; left; reflexivity.
      - clear - FRN. unfold FRAMES_MAX. lia.
      - unfold ZHC_C2_COST, ZCA_BLK_COST in CRED. clear - CRED. unfold ZC_MAX, ZA_DEFL_COSTC, ZA_END_COST in *. lia.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUS. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|]. clear - SPA2. Z.div_mod_to_equations. lia. }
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
      split; [exact X0|]. split; [lia|]. split; [exact X2|]. split; [exact X3|]. split; [lia|]. split; [exact (FSB f k Hin1)| lia]. }

    assert (GLV0 : forall q k, In (q, k) (rt_live RT Σ) -> apart lo Fr (rt_frames RT Σ) q k).
    { intros q k Hin. rewrite <- LV1 in Hin. destruct (af_live_range RT AF Σ1 m2 q k ART2 Hin) as (R0 & R1 & R2). rewrite SP1 in R1.
      split; [exact R0|]. split; [lia|]. split; [exact R2|]. split; [exact (FRA q k Hin)|]. split; [exact (FSA q k Hin)|].
      intros f j INf. assert (Hin1 : In (f, j) (rt_frames RT Σ1)) by (rewrite FRS1; right; exact INf).
      pose proof (af_frames_range RT AF Σ1 m2 f j ART2 Hin1) as (_ & _ & _ & X5). pose proof (af_fshadow_apart RT AF Σ1 m2 f j ART2 Hin1) as (X6 & _).
      split; [exact (X5 q k Hin)| exact (X6 q k Hin)]. }

    assert (AGC2 : forall (P : Z -> Prop), (forall y, P y -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa y) -> agree_on P m1 m2).
    { intros P H. exact (agree_of_pres _ _ _ _ _ _ PR2 H). }
    assert (AG02 : forall (P : Z -> Prop), (forall y, P y -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa y /\ (y < spa \/ usp <= y)) -> agree_on P m m2).
    { intros P H. apply (agree_trans _ m m1 m2); [eapply agree_sub; [exact AG1|]; intros y Hy; exact (proj2 (H y Hy))| apply AGC2; intros y Hy; exact (proj1 (H y Hy))]. }
    assert (LOW0' : rw_cells bsegs m2 spa cs0) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ LOW0); apply AGC2; intros y Hy; left; ul).
    assert (SL2 : rw_cells bsegs m2 (spa + 24) [CB 8 jc]) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ SL1); apply AGC2; intros y Hy; cbn [cells_size csize Nat.add] in Hy; left; ul).
    assert (LOW2' : rw_cells bsegs m2 (spa + 32) [CB 16 j2]) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ LOW2); apply AGC2; intros y Hy; cbn [cells_size csize Nat.add] in Hy; left; ul).
    assert (SLOT2 : rw_cells bsegs m2 (spa + 48) [CB 8 j3]) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ SLOT); apply AGC2; intros y Hy; cbn [cells_size csize Nat.add] in Hy; left; ul).
    assert (LOWR2 : rw_cells bsegs m2 (spa + 56) csr) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ LOWR); apply AGC2; intros y Hy; left; ul).
    assert (SAV2 : rw_cells bsegs m2 (usp + -104) (c2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAV). apply AGC2. intros y Hy. unfold c2_saved in Hy. cbn [cells_size csize Nat.add] in Hy. left. ul. }
    assert (SBY2 : bytes_at bsegs m2 NI (to_bytes src)).
    { apply (D_kit.bytes_at_agree bsegs m m2 _ _ SBY). apply AG02. intros y Hy. rewrite to_bytes_length in Hy. unfold Prelim.zlength in *.
      split; [right; right; left; exists pd, kd; split; [exact INd| lia]| left; ul]. }
    assert (CZ2 : bytes_at bsegs m2 C (to_bytes oldc)).
    { apply (D_kit.bytes_at_agree bsegs m m2 _ _ CBY). apply AG02. intros y Hy. rewrite to_bytes_length in Hy. unfold Prelim.zlength in *.
      split; [right; right; left; exists C, cl; split; [exact INC| lia]| left; ul]. }
    assert (PLC2 : rw_cells bsegs m2 PL [C8 (wz cl)]).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ PLC0). apply AG02. intros y Hy. cbn [cells_size csize Nat.add] in Hy.
      split; [left; rewrite EPL in Hy; ul| right; rewrite EPL in Hy; lia]. }   (* PL = usp, a stack cell *)
    assert (CP2 : agree_on (CP usp C cl PL (rt_live RT Σ) (rt_frames RT Σ)) m m2).
    { apply AG02. intros y (Hy & _ & _). split; [apply (aclient_mono _ _ _ _ _ _ _ Hy); [auto| auto| lia]|].
      destruct Hy as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]]; [right; lia| left; pose proof (client_static_range y H); ul| | |].
      - destruct (af_live_range RT AF Σ m p k ART0 Hin) as (_ & R1 & _). left. ul.
      - destruct (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & R1 & _). pose proof (fs_size_nonneg k). left. ul.
      - destruct (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & R1 & _). pose proof (fs_size_nonneg k). left. unfold shad, SHB in *.
        clear - H R1 H0 SP0R SP0W LOW SPA1 LOR. unfold STACK_WIN, SEGTOP_A, ZHC_WRAP_STACK, ZA_STACK in *. Z.div_mod_to_equations. lia. }

    eapply (cps_realizes bsegs _ _ T cf2).
    { apply (c2_body_cps RT AF PMc gp usp spa lo Fr C cl PL NI lv (rt_sp0 RT Σ) src oldc (rt_live RT Σ) (rt_frames RT Σ) m s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra
               LOW LOR ltac:(lia) ltac:(lia) (conj SP0W (proj2 SP0R)) SPA1 SPA2 F64 FSEG FPL ltac:(lia) GFR0 FRN GLV0 INC (ex_intro _ pd (ex_intro _ kd (conj INd (conj Hd1 Hd2)))) SEP
               EPL PL8 FDO MST HDEFL Gn Gcl SF NI0 Glv OL LIB HDEND MSET (HDINIT lv Glv) CR
               Σ1 m2 cs0 jc j2 j3 csr out tout rc w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 F2 fc2); try assumption.
      - rewrite CR1. unfold ZHC_C2_COST in *. lia. }
    { exact Hc2'. }
    intros cf3 (Σ' & Hc3 & LV' & FRS' & SP' & CR'). apply Hk. exists Σ'. split; [| split; [exact LV'| split; [exact FRS'| split; [exact SP'| rewrite CR1 in CR'; lia]]]].
    apply (ASTA_conseq RT Σ' _ _ _ cf3 Hc3). intros ms (m' & RS & AFT & CPF & CBY' & OLEN' & TOUT & OB & PLC'). exists m'. rewrite ESP, TP.
    split; [exact RS|]. split; [exact AFT|]. split.
    { intros a Ha Ho. apply CPF. split; [exact Ha|]. cbn [outside] in Ho. exact (conj (proj1 Ho) (proj1 (proj2 Ho))). }
    split; [exact CBY'|]. split; [exact OLEN'|]. split; [exact TOUT|]. split; [exact OB|]. split; [exact PLC'|].
    apply (LIB_A_loc m m' LIB). intros a Ha. apply CPF. pose proof (proj1 (LIB_img _ Ha)) as CS. pose proof (client_static_range _ CS).
    split; [right; left; exact CS|]. destruct (af_live_range RT AF Σ m C cl ART0 INC) as (_ & _ & RC2).
    rewrite EPL. clear - H RC2 LOW LOR SP0R SP0W. unfold SEGTOP_A, STACK_WIN, ZHC_WRAP_STACK, ZA_STACK in *. split; lia. }

  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - SPA; Z.div_mod_to_equations; lia).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m ART0).
  destruct A32 as [A32|A32].
  - pose proof (c2_wA0 usp lo C PL NI (Prelim.zlength src) lv ra gp (wz TP_A) t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  ST0 ltac:(ul) ltac:(ul) ltac:(ul) A32 CC MI0) as W.
    to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & j1 & j2 & j3 & j4 & j5 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
    change ([C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3; CB 16 j4; CB 8 j5] ++ c2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      with ([C8 (wz 0); CB 8 j1; CB 8 j2] ++ [CB 8 j3] ++ [CB 16 j4] ++ [CB 8 j5] ++ [] ++ c2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). apply rw_cells_app in FR1 as (FRb & FR1). apply rw_cells_app in FR1 as (FRc & FR1).
    apply rw_cells_app in FR1 as (FRd & FR1). apply rw_cells_app in FR1 as (FRe & FR1). cbn [cells_size csize Nat.add app] in FRb, FRc, FRd, FRe, FR1.
    replace (usp + -160 + 24 + 8) with (usp + -160 + 32) in FRc by lia. replace (usp + -160 + 24 + 8 + 16) with (usp + -160 + 48) in FRd by lia.
    replace (usp + -160 + 24 + 8 + 16 + 8) with (usp + -160 + 56) in FRe by lia. replace (usp + -160 + 24 + 8 + 16 + 8 + 0) with (usp + -104) in FR1 by lia.
    apply (MID (usp + -160) m1 a1' (wz 1) [C8 (wz 0); CB 8 j1; CB 8 j2] [] j3 j4 j5 ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)); try assumption.
    + apply (agree_of_munch _ _ _ _ MU1). intros y Hy. cbn [outside]. split; [lia| exact I].
    + cbn. lia.
    + cbn. lia.
  - pose proof (c2_wA16 usp lo C PL NI (Prelim.zlength src) lv ra gp (wz TP_A) t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  ST0 ltac:(ul) ltac:(ul) ltac:(ul) A32 CC MI0) as W.
    to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & j0 & j1 & j3 & j4 & j5 & j6 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
    change ([CB 8 j0; CB 8 j1; C8 (wz 0); CB 8 j3; CB 16 j4; CB 8 j5; CB 16 j6] ++ c2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      with ([CB 8 j0; CB 8 j1; C8 (wz 0)] ++ [CB 8 j3] ++ [CB 16 j4] ++ [CB 8 j5] ++ [CB 16 j6] ++ c2_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). apply rw_cells_app in FR1 as (FRb & FR1). apply rw_cells_app in FR1 as (FRc & FR1).
    apply rw_cells_app in FR1 as (FRd & FR1). apply rw_cells_app in FR1 as (FRe & FR1). cbn [cells_size csize Nat.add app] in FRb, FRc, FRd, FRe, FR1.
    replace (usp + -176 + 24 + 8) with (usp + -176 + 32) in FRc by lia. replace (usp + -176 + 24 + 8 + 16) with (usp + -176 + 48) in FRd by lia.
    replace (usp + -176 + 24 + 8 + 16 + 8) with (usp + -176 + 56) in FRe by lia. replace (usp + -176 + 24 + 8 + 16 + 8 + 16) with (usp + -104) in FR1 by lia.
    apply (MID (usp + -176) m1 a1' (wz 1) [CB 8 j0; CB 8 j1; C8 (wz 0)] [CB 16 j6] j3 j4 j5 ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)); try assumption.
    + apply (agree_of_munch _ _ _ _ MU1). intros y Hy. cbn [outside]. split; [lia| exact I].
    + cbn. lia.
    + cbn. lia.
Qed.

(** c2_wW0 (frame 32, destLen's copy at wsp - 32),
    compress2_z on the copy (rcompress2_z_cps), c2_wW1 (the copy written back to *destLen, return) *)
Theorem rcompress2_proofA : rcompress2_cpsA RT.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C cl PL NI n lv src oldc out tout rc lo.
  intros FDO MST E0 E1 E2 E3 E4 TP PURE CBY OL C0 INC ZL SBY SF SL NI0 INN SEP Gn Gcl Glv ENV LIB LIVB CRED T c Hc Hk.
  subst a0 a1 a2 a3 a4.
  destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRN).
  set (wsp := bv_unsigned sp) in *.
  assert (ESP : sp = wz wsp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hc.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct ZL as (PLC0 & PL8 & PLACC & (fP & kP & INfP & HfP1 & HfP2)).
  pose proof (acc_granule0 m PL PL8 PLACC) as PSH0.
  pose proof (af_frames_range RT AF Σ m fP kP ART0 INfP) as (FP0 & FP1 & FP2 & FL). pose proof (fs_size_nonneg kP) as FPS.
  pose proof (af_frames_hi RT AF Σ m fP kP ART0 INfP) as FHI.
  pose proof (af_fshadow_apart RT AF Σ m fP kP ART0 INfP) as (FSA & _).
  pose proof (af_live_range RT AF Σ m C cl ART0 INC) as (PC0 & PC1 & PC2).
  pose proof INN as INN'. destruct INN' as (pd & kd & INd & Hd1 & Hd2). pose proof (af_live_range RT AF Σ m pd kd ART0 INd) as (PD0 & PD1 & _).
  pose proof (eq_sym Gcl) as CLR. rewrite zc_bound_eqn in CLR by (unfold ZC_MIN, ZC_MAX in *; lia).
  pose proof (shad_mono fP PL HfP1) as S1. pose proof (shad_mono (PL + 1) (fP + fs_size kP) ltac:(lia)) as S2.
  assert (S3 : shad PL + 1 <= shad (fP + fs_size kP)) by (unfold shad in *; clear - S2 HfP2 PL8; Z.div_mod_to_equations; lia).
  assert (PLS0 : ro_cells bsegs m (shad PL) [C1 z8]).
  { split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact PSH0]. pose proof (proj1 PSH0). lia. }
  assert (SPL : shad PL + 1 <= wsp - 32).
  { unfold shad, SHB in *. clear - FP1 HfP2 FPS SP0R SP0W LOW LOR. unfold STACK_WIN, USTACK_TOP, ZHC_WRAP_STACK, ZA_STACK in *. Z.div_mod_to_equations. lia. }

  (* the wrapper's prologue: destLen's copy at wsp - 32 *)
  pose proof (c2_wW0 wsp lo C PL NI n lv cl ra gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST0 ltac:(ul) ltac:(ul) ltac:(ul) SPA (af_client_consts RT AF Σ m ART0) MI0 ltac:(lia) ltac:(ul) PL8
                ltac:(left; ul) (or_introl SPL) ltac:(clear - CLR Gn; unfold ZC_MIN, ZC_MAX in *; Z.div_mod_to_equations; lia) PLC0 PLS0) as W.
  to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a5' & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
  assert (EUS : bv_unsigned (wz (wsp + -32)) = wsp + -32) by (apply unsigned_lit; ul).
  assert (AG1 : agree_on (fun y => ~ (wsp - 32 <= y < wsp)) m m1) by (apply (agree_of_munch _ _ _ _ MU1); intros y Hy; cbn [outside]; split; [exact Hy| exact I]).
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (wsp - 32) ART0 ltac:(ul)); [| exact WM1]. intros a Ha. apply AG1. intros Hin. apply Ha. left. ul. }
  pose proof FR1 as FR1'.
  change [C8 (wz cl); C8 s1; C8 s0; C8 ra] with ([C8 (wz cl)] ++ [C8 s1; C8 s0; C8 ra]) in FR1'.
  apply rw_cells_app in FR1' as (PLC1 & SAVW). cbn [cells_size csize Nat.add] in SAVW.
  assert (LIB1 : LIB_A m1).
  { apply (LIB_A_loc m m1 LIB). intros a Ha. apply AG1. pose proof (proj1 (LIB_img _ Ha)) as CS. pose proof (client_static_range _ CS). ul. }
  assert (CBY1 : bytes_at bsegs m1 C (to_bytes oldc)).
  { apply (D_kit.bytes_at_agree bsegs m m1 _ _ CBY). eapply agree_sub; [exact AG1|]. intros y Hy. cbv beta.
    rewrite to_bytes_length in Hy. unfold Prelim.zlength in *. ul. }
  assert (SBY1 : bytes_at bsegs m1 NI (to_bytes src)).
  { apply (D_kit.bytes_at_agree bsegs m m1 _ _ SBY). eapply agree_sub; [exact AG1|]. intros y Hy. cbv beta.
    rewrite to_bytes_length in Hy. unfold Prelim.zlength in *. ul. }

  (* compress2_z on the copy *)
  eapply (cps_realizes bsegs _ _ T cf1).
  { apply (rcompress2_z_cps Σ PMc (wz C2W_RA) (wz (wsp + -32)) gp tp t0 t1 t2 (wz PL) (wz (shad PL)) (wz C) (wz (wsp + -32)) (wz NI) (wz n) (wz lv) a5' a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 C cl (wsp + -32) NI n lv src oldc out tout rc lo
             FDO MST eq_refl eq_refl eq_refl eq_refl eq_refl TP PURE CBY1 OL C0 INC (eq_sym EUS) PLC1 SBY1 SF SL NI0 INN SEP Gn Gcl Glv ART1 MI1
             ltac:(rewrite EUS; exact ST1) LOW ltac:(rewrite EUS; ul) ltac:(rewrite EUS; ul)
             ltac:(rewrite EUS; clear - SPA; Z.div_mod_to_equations; lia) ltac:(rewrite EUS; ul) FRN LIB1 LIVB CRED). }
  { exact Hc1'. }
  intros cf2 (Σ' & Hc2 & LV' & FRS' & SP' & CR').
  destruct (ASTA_unpack RT Σ' _ _ cf2 Hc2) as (ms2 & (m2 & RS & (ART2 & MI2 & ST2) & PRES & CBY2 & OLEN2 & TOUT & OB & PLC2 & LIB2) & Hc2'). clear Hc2.
  rewrite EUS in ST2, PRES.
  destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5'' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
  replace (ret_pc (wz C2W_RA)) with (wz C2W_RA) in Hc2' by (symmetry; apply ret_pc_even; [unfold C2W_RA; lia | reflexivity]).

  assert (NOTW : forall y, aclient (rt_live RT Σ) (rt_frames RT Σ) wsp y -> ~ (wsp - 32 <= y < wsp)).
  { intros y Hy. destruct Hy as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    - lia.
    - pose proof (client_static_range y H). ul.
    - destruct (af_live_range RT AF Σ m p k ART0 Hin) as (_ & R1 & _). ul.
    - destruct (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & R1 & _). pose proof (fs_size_nonneg k). ul.
    - destruct (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & R1 & _). pose proof (fs_size_nonneg k). unfold shad, SHB in *.
      clear - H R1 H0 SP0R SP0W LOW LOR. unfold STACK_WIN, SEGTOP_A, ZHC_WRAP_STACK, ZA_STACK in *. Z.div_mod_to_equations. lia. }
  assert (PLC0m1 : rw_cells bsegs m1 PL [C8 (wz cl)]).
  { apply (rw_cells_agree_nw bsegs m m1 _ _ PLC0). eapply agree_sub; [exact AG1|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. ul. }
  assert (PLC0m2 : rw_cells bsegs m2 PL [C8 (wz cl)]).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ PLC0m1). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbn [cells_size csize Nat.add] in Hy.
    split; [right; right; right; left; exists fP, kP; split; [exact INfP| lia]|]. cbn [outside].
    split; [destruct (FL C cl INC); lia|]. split; [ul| exact I]. }
  assert (PSHm2 : bytes_at bsegs m2 (shad PL) [z8]).
  { apply (D_kit.bytes_at_agree bsegs m1 m2 _ _ (D_kit.bytes_at_agree bsegs m m1 _ _ PSH0 ltac:(eapply agree_sub; [exact AG1|]; intros y Hy; cbv beta; cbn [length] in Hy; lia))).
    apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbn [length] in Hy.
    split; [right; right; right; right; exists fP, kP; split; [exact INfP| lia]|]. cbn [outside].
    split; [destruct (FSA C cl INC); lia|]. split; [lia| exact I]. }
  assert (PLS2 : ro_cells bsegs m2 (shad PL) [C1 z8]).
  { split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact PSHm2]. pose proof (proj1 PSHm2). lia. }
  assert (SAVW2 : rw_cells bsegs m2 (wsp + -32 + 8) [C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAVW). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. cbn [cells_size csize Nat.add] in Hy.
    split; [left; ul|]. cbn [outside]. split; [ul|]. split; [lia| exact I]. }
  assert (FRM2 : rw_cells bsegs m2 (wsp + -32) [C8 (wz tout); C8 s1; C8 s0; C8 ra]).
  { change [C8 (wz tout); C8 s1; C8 s0; C8 ra] with ([C8 (wz tout)] ++ [C8 s1; C8 s0; C8 ra]). apply rw_cells_app. split; [exact PLC2|].
    cbn [cells_size csize Nat.add]. exact SAVW2. }

  (* the wrapper's epilogue: the copy back to *destLen *)
  pose proof (c2_wW1 wsp PL (wz tout) (wz C2W_RA) gp tp t0' t1' t2' (wint rc) a1' a2' a3' a4' a5'' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
                s1 s0 ra F' fc' m2 ltac:(ul) ltac:(lia) ltac:(ul) ltac:(left; ul)
                ltac:(unfold shad, SHB in *; clear - FHI HfP1 HfP2 FPS FP0 FP2; unfold SEGTOP_A in *; Z.div_mod_to_equations; lia)
                FRM2 (ex_intro (fun v => rw_cells bsegs m2 PL [C8 v]) _ PLC0m2) PLS2 MI2) as W2.
  to_cps RT AF W2 cf2 Hc2' Σ' MST. intros cf3 Hc3.
  apply Hk. exists Σ'. split; [| split; [exact LV'| split; [exact FRS'| split; [exact SP'| exact CR']]]].
  apply (ASTA_conseq RT Σ' _ _ _ cf3 Hc3). intros ms (m3 & RS3 & MU3 & WM3 & MI3 & PLC3). exists m3. rewrite ESP.
  assert (AG3 : agree_on (fun y => ~ (PL <= y < PL + 8)) m2 m3) by (apply (agree_of_munch _ _ _ _ MU3); intros y Hy; cbn [outside]; split; [exact Hy| exact I]).
  split; [exact RS3|].
  split.
  { split.
    - apply (af_frame RT AF Σ' m2 m3 wsp ART2); [rewrite SP'; ul| | exact WM3]. intros a Ha. apply AG3. intros Hin. apply Ha.
      rewrite FRS'. right; right; right; left. exists fP, kP. split; [exact INfP| lia].
    - split; [exact MI3|].
      pose proof (stk_release bsegs m2 lo (wsp + -32) _ ST2 FRM2 ltac:(ul)) as ST3. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in ST3.
      replace (wsp + -32 + 32) with wsp in ST3 by lia.
      apply (stk_agree_nw bsegs m2 m3 _ _ ST3). eapply agree_sub; [exact AG3|]. intros y Hy. cbv beta. ul. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (HoC & HoP & _).
    transitivity (m2 a); [apply AG3; exact HoP|].
    transitivity (m1 a).
    - apply PRES; [apply (aclient_mono _ _ _ _ _ _ _ Ha); [auto| auto| lia]|]. cbn [outside]. split; [exact HoC|]. split; [| exact I].
      pose proof (NOTW _ Ha). lia.
    - apply AG1. exact (NOTW _ Ha). }
  split.
  { apply (D_kit.bytes_at_agree bsegs m2 m3 _ _ CBY2). eapply agree_sub; [exact AG3|]. intros y Hy. cbv beta.
    pose proof (ZHarness.zstore_length out oldc 0) as ZSL. rewrite to_bytes_length in Hy. unfold Prelim.zlength, ZIface.zlength in *.
    destruct (FL C cl INC); lia. }
  split; [exact OLEN2|]. split; [exact TOUT|]. split; [exact OB|]. split; [exact PLC3|].
  apply (LIB_A_loc m2 m3 LIB2). intros a Ha. apply AG3. pose proof (proj1 (LIB_img _ Ha)) as CS. pose proof (client_static_range _ CS).
  unfold SEGTOP_A in *. lia.
Qed.

End Main.
