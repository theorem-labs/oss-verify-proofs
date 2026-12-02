(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZApiC ZApiF ZHarnessF ZInstF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate ZApiInst HarnessSmall ZInflF InflateSync ZSyncInst ZSyncRel ZApiInstF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZApiOk.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require BoundArith.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_unwind_chain RT_iface D_iface D_defs D_kit D_clx D_libiface L_libA I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_zriAF Zf_iface Zf_needs Zg_infl_ifaceA Zg_infl_ifaceF Zg_isync_ifaceA Zg_iinit_ifaceF Zf_iend_ifaceF Zf_zriAF_frame.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zf_h_smodel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zf_h_skit Zf_h_swalk1 Zf_h_swalk2 Zf_h_swalk3.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZSyncPreF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma ts_to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

(* the z_stream before inflateInit_: 64 junk bytes, the 24 bytes memset zeroed (zalloc / zfree / opaque), 24 junk *)
Lemma ts_strm_cells : forall (m : mem) S (j64 jz jr : list byte),
  rw_cells bsegs m S [CB 64 j64] -> rw_cells bsegs m (S + 64) [CB 24 jz] -> bytes_at bsegs m (S + 64) (repeat z8 24) ->
  rw_cells bsegs m (S + 88) [CB 24 jr] ->
  exists ni ai ti no ao to p1 p2 jmsg jstate,
    rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 jr]).
Proof.
  intros m S j64 jz jr H1 H3 ZB H4.
  assert (H : rw_cells bsegs m S ([CB 64 j64] ++ [CB 24 jz] ++ [CB 24 jr])).
  { apply rw_cells_app. split; [exact H1|]. apply rw_cells_app. split; [exact H3|].
    cbn [cells_size csize Nat.add]. replace (S + Z.of_nat 64 + Z.of_nat 24) with (S + 88) by lia. exact H4. }
  cbn [app] in H. clear H1 H3 H4.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (L1 & L2 & L3 & _).
  assert (E3 : jz = repeat z8 24).
  { change [CB 64 j64; CB 24 jz; CB 24 jr] with ([CB 64 j64] ++ [CB 24 jz] ++ [CB 24 jr]) in H.
    pose proof H as H'. apply rw_cells_app in H' as (_ & H3). apply rw_cells_app in H3 as (H3 & _). cbn [cells_size csize Nat.add] in H3.
    apply rw_cells_bytes in H3. cbn [cells_bytes cbytes app] in H3. rewrite app_nil_r in H3.
    apply (bytes_at_inj m (S + 64) jz (repeat z8 24)); [exact H3| exact ZB| rewrite L2, repeat_length; reflexivity]. }
  pose proof (mk_CB_cells_bytes [48; 8; 8]%nat j64 L1) as EB.
  pose proof (mk_CB_cells_wf [48; 8; 8]%nat j64 L1) as WFj.
  cbn [mk_CB_cells] in EB, WFj. cbn [cells_wf cell_wf] in WFj.
  destruct WFj as (K0 & K1 & K2 & _).
  set (q0 := firstn 48 j64) in *. set (r0 := skipn 48 j64) in *.
  set (q1 := firstn 8 r0) in *. set (r1 := skipn 8 r0) in *.
  set (q2 := firstn 8 r1) in *.
  destruct (zs_pub_of_bytes q0 K0) as (ni & ai & ti & no & ao & to & p1 & p2 & BZ & WZ).
  destruct (le8_of_bytes q1 K1) as (z1 & _ & E1). destruct (le8_of_bytes q2 K2) as (z2 & _ & E2).
  exists ni, ai, ti, no, ao, to, p1, p2, (Z_to_bv 64 z1), (Z_to_bv 64 z2).
  apply (rw_cells_recast m S _ _ H).
  - apply cells_wf_app. split; [exact WZ|]. cbn [cells_wf cell_wf]. repeat split; try exact I; exact L3.
  - rewrite cells_bytes_app, BZ. cbn [cells_bytes cbytes app] in EB |- *. rewrite E3. rewrite E1, E2. rewrite <- EB.
    rewrite <- !app_assoc. reflexivity.
Qed.

(* the API state of a zr_iAF stream: INV (ICALLF's), and wbits = reqbits = 15 (IEQ + PATIqF), so no window free is
   reachable in inflateSync *)
Lemma ts_zr_inv : forall (m : mem) S ch x, zr_iAF m S ch x ->
  RefInflateSafeD.INV (iz_s x) /\ is_wbits (iz_s x) = is_reqbits (iz_s x) /\ is_wbits (iz_s x) <> 0.
Proof.
  intros m S ch x (L & sa & _ & _ & _ & IR & _ & PT & _). (* B: zr_iAF has one more conjunct than A's, Z_zriA.bk_ok sa, last *) unfold IRELF, ICALLF in IR. unfold PATIqF in PT.
  destruct IR as (IE & _ & _ & I2 & _ & RB). unfold RefInflateEqD.IEQ in IE. cbv zeta in IE.
  destruct PT as (_ & WB & _ & _ & _ & _ & _ & _ & _ & RB15).
  assert (EW : is_wbits (iz_s x) = is_wbits sa) by (decompose [and] IE; assumption).
  split; [exact I2|]. lia.
Qed.

Section TS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep : mem -> Prop) (IO_FP : list (Z * Z)).
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.

Variables (F0 : list (word * FdEntry)) (fs0 : Fs) (gp s11 : word).
Variables (usp spa lo Fr C U cl n sp00 : Z) (comp : list Z) (live0 : list (Z * Z)) (m0 : mem).
Variables (c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word).
Local Notation PM := (PMfd F0 fs0).
Local Notation SS := (Fr + 32).

Hypothesis G_low : sp00 - STACK_WIN <= lo.
Hypothesis G_room : lo + ZHF_TEST_STACK <= usp.
Hypothesis G_top : usp + 16 <= USTACK_TOP.
Hypothesis G_sp0 : usp <= sp00.
Hypothesis G_sp0w : 0x7fff80000000 <= sp00 <= USTACK_TOP.
Hypothesis G_spa : usp + -144 <= spa <= usp + -128.
Hypothesis G_spa32 : spa mod 32 = 0.
Hypothesis G_usp : usp mod 16 = 0.
Hypothesis G_F64 : Fr mod 64 = 0.
Hypothesis G_Fseg : SEGTOP_A <= Fr.
Hypothesis G_Fhi : Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr.
Hypothesis G_Flo : Fr + 256 <= lo.

Definition apart (q k : Z) : Prop :=
  0 < q /\ q + k <= lo /\ (q + k <= 0x10000 \/ SEGTOP_A <= q) /\ (Fr + 256 <= q \/ q + k <= Fr) /\ (q + k <= shad Fr \/ shad Fr + 32 <= q).
Hypothesis G_live0 : forall q k, In (q, k) live0 -> apart q k.
Hypothesis G_C : In (C, cl) live0.
Hypothesis G_U : In (U, n) live0.
Hypothesis G_UC : U + n <= C \/ C + cl <= U.
Hypothesis G_n : ZF_MIN <= n <= ZF_MAX.
Hypothesis G_cl : 0 < cl <= ZF_MAXN.
Hypothesis G_comp : zlength comp = cl.
Hypothesis G_bytes : Forall (fun b => 0 <= b < 256) comp.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZHF_TEST_STACK, ZA_STACK in *; lia.

Lemma SEPH : Fr + 256 <= shad Fr \/ shad Fr + 32 <= Fr.
Proof. unfold shad, SHB, SEGTOP_A in *. clear - G_Fseg G_Fhi. Z.div_mod_to_equations. lia. Qed.
Lemma SHLO : shad Fr + 32 <= lo.
Proof. unfold shad, SHB, SEGTOP_A, STACK_WIN, ZHF_TEST_STACK, ZA_STACK in *. clear - G_Fseg G_Fhi G_Flo G_low G_sp0w G_room G_sp0. Z.div_mod_to_equations. lia. Qed.

Definition TSPF (x : Z) : Prop := spa <= x < usp \/ Fr <= x < Fr + 24 \/ shad Fr <= x < shad Fr + 32 \/ C <= x < C + cl.
Definition CP (x : Z) : Prop := aclient live0 [] usp x /\ ~ (U <= x < U + n) /\ outside IO_FP x.
Definition KEEPQ (x : Z) : Prop := TSPF x \/ CP x.
Definition KEEP (x : Z) : Prop := KEEPQ x \/ in_ranges IO_FP x.

Lemma keep_client : forall live x, (forall e, In e live0 -> In e live) -> KEEP x -> aclient live [(Fr, 2%nat)] spa x.
Proof.
  intros live x HL [[[H|[H|[H|H]]]|(H & _ & _)]|H].
  - left. ul.
  - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256. lia.
  - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
    rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32. exact H.
  - right; right; left. exists C, cl. split; [apply HL; exact G_C| lia].
  - destruct H as [H|[H|[(p & k & Hin & H')|[(f & k & Hin & H')|(f & k & Hin & H')]]]].
    + left. ul.
    + right; left. exact H.
    + right; right; left. exists p, k. split; [apply HL; exact Hin| exact H'].
    + destruct Hin.
    + destruct Hin.
  - right; left. exact (proj1 (IO_img x H)).
Qed.

Lemma keep_not_strm : forall x, KEEP x -> ~ (SS <= x < SS + 112).
Proof.
  intros x [[[H|[H|[H|H]]]|(H & _ & _)]|H].
  - clear - H G_Flo G_room G_spa. ul.
  - clear - H. lia.
  - pose proof SEPH. clear - H H0. lia.
  - destruct (G_live0 C cl G_C) as (_ & _ & _ & A & _). clear - H A. lia.
  - destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + clear - H G_Flo G_room. ul.
    + pose proof (client_static_range x H). clear - H0 G_Fseg. ul.
    + destruct (G_live0 p k Hin) as (_ & _ & _ & A & _). clear - H A. lia.
    + destruct Hin.
    + destruct Hin.
  - pose proof (client_static_range x (proj1 (IO_img x H))). clear - H0 G_Fseg. ul.
Qed.

Lemma keep_not_U : forall x, KEEPQ x -> ~ (U <= x < U + n).
Proof.
  intros x [[H|[H|[H|H]]]|(_ & H & _)]; [| | | | exact H]; destruct (G_live0 U n G_U) as (_ & A1 & _ & A3 & A4).
  - clear - H A1 G_room G_spa. ul.
  - clear - H A3. lia.
  - clear - H A4. lia.
  - clear - H G_UC. lia.
Qed.

Lemma keep_not_chunk : forall q k x, apart q k -> (forall p k', In (p, k') live0 -> q + k <= p \/ p + k' <= q) -> KEEP x -> ~ (q <= x < q + k).
Proof.
  intros q k x (A0 & A1 & A2 & A3 & A4) DJ [[[H|[H|[H|H]]]|(H & _ & _)]|H].
  - clear - H A1 G_room G_spa. ul.
  - clear - H A3. lia.
  - clear - H A4. lia.
  - pose proof (DJ C cl G_C). clear - H H0. lia.
  - destruct H as [H|[H|[(p & k' & Hin & H)|[(f & k' & Hin & H)|(f & k' & Hin & H)]]]].
    + clear - H A1 G_room. ul.
    + pose proof (client_static_range x H). clear - H0 A2. ul.
    + pose proof (DJ p k' Hin). clear - H H0. lia.
    + destruct Hin.
    + destruct Hin.
  - pose proof (client_static_range x (proj1 (IO_img x H))). clear - H0 A2. ul.
Qed.

Lemma ts_outside_of : forall (W : list (Z * Z)) x, ~ in_ranges W x -> outside W x.
Proof.
  induction W as [|[a b] W IH]; intros x H; [exact I|]. cbn [outside]. split.
  - intros Hx. apply H. exists a, b. split; [left; reflexivity| exact Hx].
  - apply IH. intros (a' & b' & Hin & Hx). apply H. exists a', b'. split; [right; exact Hin| exact Hx].
Qed.

Lemma keepq_not_io : forall x, KEEPQ x -> outside IO_FP x.
Proof.
  intros x [[H|[H|[H|H]]]|(_ & _ & H)]; [| | | | exact H]; apply ts_outside_of; intros HI;
    pose proof (client_static_range x (proj1 (IO_img x HI))) as CR.
  - clear - H CR G_room G_spa G_low G_sp0w G_sp0. ul.
  - clear - H CR G_Fseg. ul.
  - pose proof SHLO. unfold shad, SHB, SEGTOP_A in *. clear - H CR G_Fseg. Z.div_mod_to_equations. lia.
  - destruct (G_live0 C cl G_C) as (A0 & _ & A2 & _). clear - H CR A0 A2. ul.
Qed.

Definition TSP (m : mem) : Prop :=
  (exists cs, rw_cells bsegs m spa cs /\ Z.of_nat (cells_size cs) = 24)
  /\ rw_cells bsegs m (spa + 24) [C8 (wz Fr)]
  /\ (exists cs2, rw_cells bsegs m (spa + 32) cs2 /\ Z.of_nat (cells_size cs2) = usp + -96 - (spa + 32))
  /\ rw_cells bsegs m (usp + -96) (tsy_saved c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)
  /\ (exists h0 h1 h2, rw_cells bsegs m Fr [C8 h0; C8 h1; C8 h2])
  /\ rw_cells bsegs m (shad Fr) tsy_sh0 /\ (exists js2, rw_cells bsegs m (shad Fr + 24) [CB 8 js2])
  /\ bytes_at bsegs m C (to_bytes comp).

Lemma TSP_agree : forall m m', TSP m -> agree_on TSPF m m' -> TSP m'.
Proof.
  intros m m' ((cs & LOW & LSZ) & SL & (cs2 & LOW2 & LSZ2) & SAV & (h0 & h1 & h2 & HDR) & SH & (js2 & SH2) & DB) AG.
  split. { exists cs. split; [| exact LSZ]. apply (rw_cells_agree_nw bsegs m m' _ _ LOW). eapply agree_sub; [exact AG|]. intros x Hx. left. ul. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SL). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. ul. }
  split. { exists cs2. split; [| exact LSZ2]. apply (rw_cells_agree_nw bsegs m m' _ _ LOW2). eapply agree_sub; [exact AG|]. intros x Hx. left. ul. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SAV). eapply agree_sub; [exact AG|]. intros x Hx. unfold tsy_saved in Hx. cbn [cells_size csize Nat.add] in Hx. left. ul. }
  split. { exists h0, h1, h2. apply (rw_cells_agree_nw bsegs m m' _ _ HDR). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. right; left. lia. }
  split. { apply (rw_cells_agree_nw bsegs m m' _ _ SH). eapply agree_sub; [exact AG|]. intros x Hx. unfold tsy_sh0 in Hx. cbn [cells_size csize Nat.add] in Hx. right; right; left. lia. }
  split. { exists js2. apply (rw_cells_agree_nw bsegs m m' _ _ SH2). eapply agree_sub; [exact AG|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx. right; right; left. lia. }
  apply (D_kit.bytes_at_agree bsegs m m' _ _ DB). eapply agree_sub; [exact AG|]. intros x Hx. right; right; right.
  rewrite ts_to_bytes_length in Hx. unfold zlength in G_comp. rewrite <- G_comp. exact Hx.
Qed.

Lemma TSP_acc : forall m, TSP m -> acc bsegs m SS ZS_SIZEOF.
Proof.
  intros m (_ & _ & _ & _ & _ & SH & _). unfold tsy_sh0 in SH.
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

Definition TSQ (m : mem) : Prop := TSP m /\ agree_on CP m0 m /\ ERR_rep m /\ (forall so, OUT_rep so m0 -> OUT_rep so m).

Lemma TSQ_agree : forall m m', TSQ m -> agree_on KEEP m m' -> TSQ m'.
Proof.
  intros m m' (TP & CPm & E & O) AG.
  split; [apply (TSP_agree m m' TP); eapply agree_sub; [exact AG|]; intros x Hx; left; left; exact Hx|].
  split; [apply (agree_trans _ m0 m m' CPm); eapply agree_sub; [exact AG|]; intros x Hx; left; right; exact Hx|].
  split; [apply (ERR_loc m m' E); intros a Ha; apply AG; right; exact Ha|].
  intros so H0. apply (OUT_loc so m m' (O so H0)). intros a Ha. apply AG. right. exact Ha.
Qed.

Lemma TSQ_print : forall m m', TSQ m -> agree_on KEEPQ m m' -> ERR_rep m' -> (forall so, OUT_rep so m -> OUT_rep so m') -> TSQ m'.
Proof.
  intros m m' (TP & CPm & E & O) AG E' O'.
  split; [apply (TSP_agree m m' TP); eapply agree_sub; [exact AG|]; intros x Hx; left; exact Hx|].
  split; [apply (agree_trans _ m0 m m' CPm); eapply agree_sub; [exact AG|]; intros x Hx; right; exact Hx|].
  split; [exact E'|]. intros so H0. exact (O' so (O so H0)).
Qed.

Lemma SOKs : forall (Σ : rts RT) (m : mem), rt_frames RT Σ = [(Fr, 2%nat)] -> TSP m -> strm_ok RT Σ m SS.
Proof.
  intros Σ m A1 A2. split; [clear - G_F64; Z.div_mod_to_equations; lia|].
  split; [exists Fr, 2%nat; rewrite A1; split; [left; reflexivity| change (fs_size 2) with 256; unfold ZS_SIZEOF; lia]| exact (TSP_acc m A2)].
Qed.

Lemma ZAEs : forall (Σ : rts RT) (m : mem), ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo spa -> rt_sp0 RT Σ = sp00 ->
  rt_frames RT Σ = [(Fr, 2%nat)] -> za_env RT Σ m (wz spa) lo.
Proof.
  intros Σ m A1 A2 A3 A4 A5. unfold za_env. rewrite unsigned_lit by ul. rewrite A4, A5. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact G_low|]. split; [ul|]. split; [ul|]. split; [clear - G_spa32; Z.div_mod_to_equations; lia|]. split; [ul|].
  cbn [length]. unfold FRAMES_MAX, ZA_FRAMES. lia.
Qed.

Lemma COKs : forall (Σ : rts RT) (m : mem), stk bsegs m lo spa -> rt_sp0 RT Σ = sp00 -> call_ok RT Σ m (wz spa) lo.
Proof.
  intros Σ m A1 A2. unfold call_ok. rewrite unsigned_lit by ul. rewrite A2. split; [exact A1|]. split; [exact G_low|].
  split; [ul|]. split; [ul|]. clear - G_spa32. Z.div_mod_to_equations. lia.
Qed.

Hypothesis G_c0 : bv_unsigned c0 <= usp.

Lemma UWs : forall (m : mem) (pre : list Z), TSP m -> In (pre ++ [bv_unsigned cra]) SITE_TRACES ->
  exists ras, In (pre ++ ras) SITE_TRACES /\ za_chain m (wz spa) (wz usp) ras.
Proof.
  intros m pre (_ & _ & _ & SAV & _) IN. exists [bv_unsigned cra]. split; [exact IN|]. split; [discriminate|].
  unfold tsy_saved in SAV.
  change [C8 c10; C8 c9; C8 c8; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1; C8 c0; C8 cra]
    with ([C8 c10; C8 c9; C8 c8; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1] ++ [C8 c0; C8 cra]) in SAV.
  apply rw_cells_app in SAV as (_ & REC). cbn [cells_size csize Nat.add] in REC. replace (usp + -96 + Z.of_nat 80) with (usp + -16) in REC by lia.
  assert (R0 : 0 <= bv_unsigned c0 < 2^64) by apply bv_unsigned_in_range.
  rewrite !unsigned_lit by ul. cbn [uw_chain]. split; [lia|]. split; [clear - G_usp; Z.div_mod_to_equations; lia|]. split; [ul|].
  exists (bv_unsigned c0). split; [exact R0|]. split; [rewrite !Z_to_bv_bv_unsigned; exact REC|].
  unfold fp_stop. left. exact G_c0.
Qed.

Lemma chunks_apart_s : forall (Σ : rts RT) (m : mem) (ch : list (Z * Z)), ART RT Σ m -> rt_live RT Σ = ch ++ live0 -> rt_frames RT Σ = [(Fr, 2%nat)] ->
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
  - split; [exact R0|]. split; [clear - R1 G_low; lia|]. split; [exact R2|]. split; [exact (R3 q k INL)| exact (R4 q k INL)].
  - intros p k' Hp. destruct (in_split _ _ Hin) as (l1 & l2 & E). rewrite E, <- app_assoc in LV. cbn [app] in LV.
    apply (af_live_disj RT AF Σ m q k p k' l1 (l2 ++ live0) ART1 LV). apply in_or_app. right. apply in_or_app. right. exact Hp.
Qed.

Lemma W_F0 : 0x61c000 <= Fr. Proof. unfold SEGTOP_A in *. clear - G_Fseg. lia. Qed.
Lemma W_FH : Fr + 256 < 2^47. Proof. clear - G_Flo G_room G_top. ul. Qed.
Lemma W_SPA : 0x7fff7f800000 <= spa < 2^63. Proof. clear - G_spa G_room G_low G_sp0w G_top. ul. Qed.
Lemma W_USP : 0 <= usp < 2^63. Proof. clear - G_room G_low G_sp0w G_top. ul. Qed.
Lemma W_SEPS : Fr + 256 <= spa. Proof. clear - G_Flo G_room G_spa. ul. Qed.
Lemma W_C0 : 0 <= C < 2^64. Proof. destruct (G_live0 C cl G_C) as (A0 & A1 & _). clear - A0 A1 G_cl G_room G_top. ul. Qed.
Lemma W_U0 : 0 <= U < 2^64. Proof. destruct (G_live0 U n G_U) as (A0 & A1 & _). clear - A0 A1 G_n G_room G_top. unfold ZF_MIN in *. ul. Qed.
Lemma W_UL0 : 0 <= n < 2^32. Proof. clear - G_n. unfold ZF_MIN, ZF_MAX in *. lia. Qed.

(* the composition's view of test_sync's registers (the walks' TSY notation at tp = TP_A, uncomprLen = n) *)
Definition TSS (pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR x1 (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) a0 a1 a2 a3 a4 a5 a6 a7
          (wz Fr) s3v (wz n) (wz U) (wz SS) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6) F pc fc None m (seg_rom bsegs).

Local Ltac walk_cps W c Hc Σ := to_cps RT AF W c Hc Σ (PMfd_mat_stable F0 fs0).

Definition SURV (x : Z) : Prop := lo <= x < usp \/ CP x \/ in_ranges IO_FP x.

Lemma surv_not_frame : forall x, SURV x -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32).
Proof.
  pose proof SHLO as SL.
  intros x [H|[(H & _ & _)|H]].
  - clear - H SL G_Flo. lia.
  - destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + clear - H SL G_Flo G_room. ul.
    + pose proof (client_static_range x H). unfold shad, SHB, SEGTOP_A in *. clear - H H0 G_Fseg. lia.
    + destruct (G_live0 p k Hin) as (_ & _ & _ & A3 & A4). clear - H A3 A4. lia.
    + destruct Hin.
    + destruct Hin.
  - pose proof (client_static_range x (proj1 (IO_img x H))). unfold shad, SHB, SEGTOP_A in *. clear - H0 G_Fseg. lia.
Qed.

Lemma surv_not_flag : forall lk x fl, SURV x -> ~ aclient (lk ++ live0) [(Fr, 2%nat)] USTACK_TOP fl -> fl + 1 <= sp00 - STACK_WIN -> x <> fl.
Proof.
  intros lk x fl [H|[(H & _ & _)|H]] NC FL E; subst x.
  - clear - H FL G_low. lia.
  - destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
    + clear - H FL G_low G_room. ul.
    + apply NC. right; left. exact H.
    + apply NC. right; right; left. exists p, k. split; [apply in_or_app; right; exact Hin| exact H].
    + destruct Hin.
    + destruct Hin.
  - apply NC. right; left. exact (proj1 (IO_img fl H)).
Qed.

Definition EPIQ (lk : list (Z * Z)) (cred : Z) : config -> Prop :=
  fun c => exists (Σ' : rts RT),
    ASTA RT Σ' PM (fun ms => exists m', ret_st cra (wz usp) gp (wz TP_A) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 s11 (wz 0) m' ms
       /\ rt_after_f RT Σ' usp lo m0 m' /\ agree_on CP m0 m' /\ ERR_rep m' /\ (forall so, OUT_rep so m0 -> OUT_rep so m')) c
    /\ rt_live RT Σ' = lk ++ live0 /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = sp00 /\ cred <= rt_credit RT Σ'.

Lemma EPIQ_mono : forall lk cred cred' cf, EPIQ lk cred cf -> cred' <= cred -> EPIQ lk cred' cf.
Proof.
  intros lk cred cred' cf (Σ' & H1 & H2 & H3 & H4 & H5) LE. exists Σ'. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [exact H4| lia].
Qed.

(* the cleanup at 0x851e0 to the return: tsy_wE1a, the frame release, tsy_wE1b, tsy_wE2 *)
Lemma ts_epi_cps : forall (Σ : rts RT) (m : mem) (lk : list (Z * Z))
    (x1 s3v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo spa ->
  rt_live RT Σ = lk ++ live0 -> rt_frames RT Σ = [(Fr, 2%nat)] -> rt_sp0 RT Σ = sp00 -> TSQ m ->
  cps bsegs (ASTA RT Σ PM (eq (TSS (wz F_PC_CL) x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)))
    (EPIQ lk (rt_credit RT Σ)).
Proof.
  intros Σ m lk x1 s3v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc ART1 MI1 ST1 LV FRS SP0 TQ T c Hc Hk.
  pose proof TQ as (TP & CPm & ERm & OUm).
  pose proof TP as ((cs0 & LOW0 & LSZ0) & SL24 & (csr & LOWC & LSZ) & SAV & (h0 & h1 & h2 & HDR) & SH & (js2 & SH2) & CBY).
  assert (HDR0 : rw_cells bsegs m Fr [C8 h0]) by (apply (rw_cells_app m Fr [C8 h0] [C8 h1; C8 h2]) in HDR; exact (proj1 HDR)).
  unfold TSS in Hc.
  pose proof (tsy_wE1a usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                tsy_sh0 js2 h0 x1 s3v t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m eq_refl SH SH2 HDR0 MI1) as W1.
  walk_cps W1 c Hc Σ. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a0' & -> & MU1 & WM1 & MI2) & Hc1'). clear Hc1.
  assert (AG1 : agree_on SURV m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros y Hy. destruct (surv_not_frame y Hy) as (N1 & N2). cbn [outside]. split; [exact N2| split; [clear - N1; lia| exact I]]. }
  assert (ART2 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 spa ART1); [rewrite SP0; clear - G_low G_room G_spa; ul| | exact WM1]. intros a Ha. apply MU1. cbn [outside].
    split; [| split; [| exact I]]; intros Hin; apply Ha; rewrite FRS.
    - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
      rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). exact Hin.
    - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; clear - Hin; lia]. }
  destruct (af_frame_release RT AF Σ m1 Fr 2%nat [] ART2 FRS) as (Σ2 & fl & FLC & FLN & FL0 & FLB & FLP & REL).
  change (fs_size 2) with 256 in FLP. replace (Fr + 256 - 8) with (Fr + 248) in FLP by lia. rewrite LV, FRS in FLN. rewrite SP0 in FLB.
  pose proof (tsy_wE1b usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0 fl (Z_to_bv 8 1)
                x1 s3v t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m1 ltac:(clear - FL0 FLB G_low G_room G_top G_sp0w; ul) FLP FLC MI2) as W2.
  walk_cps W2 cf1 Hc1' Σ. intros cf2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (m2 & -> & MU2 & WM2 & MI3 & FLC2) & Hc2'). clear Hc2.
  destruct (REL m2 MU2 WM2 FLC2) as (ART3 & FRS3 & LV3 & SP3 & CR3 & AL3 & ARTM3).
  assert (AG2 : agree_on SURV m1 m2).
  { apply (agree_of_munch _ _ _ _ MU2). intros y Hy. pose proof (surv_not_flag lk y fl Hy FLN FLB). cbn [outside]. split; [clear - H; lia| exact I]. }
  assert (AGS : agree_on SURV m m2) by (exact (agree_trans _ m m1 m2 AG1 AG2)).
  assert (SAV2 : rw_cells bsegs m2 (usp + -96) (tsy_saved c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ SAV). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. unfold tsy_saved in Hy.
    cbn [cells_size csize Nat.add] in Hy. left. clear - Hy G_room G_spa; ul. }
  pose proof (tsy_wE2 usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                x1 s3v t0 t1 t2 (wz fl) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra F fc m2 SAV2 MI3) as W4.
  walk_cps W4 cf2 Hc2' Σ. intros cf3 Hc3. apply Hk.
  exists Σ2. split; [| split; [rewrite LV3; exact LV| split; [exact FRS3| split; [rewrite SP3; exact SP0| rewrite CR3; lia]]]].
  eapply ASTA_conseq; [exact (ASTA_switch RT Σ Σ2 _ _ cf3 Hc3 AL3 ARTM3)|]. intros ms RS. exists m2.
  split; [unfold ret_stF in RS; unfold ret_st; exact RS|].
  split; [split; [exact ART3| split; [exact MI3|]]|].
  { assert (ST4 : stk bsegs m2 lo spa) by (apply (stk_agree_nw bsegs m m2 _ _ ST1); eapply agree_sub; [exact AGS|]; intros y Hy; cbv beta; left; clear - Hy G_room G_spa; ul).
    assert (LOWX : rw_cells bsegs m2 spa (cs0 ++ [C8 (wz Fr)] ++ csr)).
    { apply rw_cells_app. split.
      - apply (rw_cells_agree_nw bsegs m m2 _ _ LOW0). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. left. clear - Hy LSZ0 G_room G_spa; ul.
      - rewrite LSZ0. apply rw_cells_app. split.
        + apply (rw_cells_agree_nw bsegs m m2 _ _ SL24). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. cbn [cells_size csize Nat.add] in Hy. left. clear - Hy G_room G_spa; ul.
        + cbn [cells_size csize Nat.add]. replace (spa + 24 + Z.of_nat 8) with (spa + 32) by lia.
          apply (rw_cells_agree_nw bsegs m m2 _ _ LOWC). eapply agree_sub; [exact AGS|]. intros y Hy. cbv beta. left. clear - Hy LSZ G_room G_spa; ul. }
    pose proof (stk_release bsegs m2 lo spa _ ST4 LOWX ltac:(clear - G_Flo G_room G_spa; ul)) as ST5. rewrite !cells_size_app, !Nat2Z.inj_add, LSZ0, LSZ in ST5.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in ST5. replace (spa + (24 + (8 + (usp + -96 - (spa + 32))))) with (usp + -96) in ST5 by lia.
    pose proof (stk_release bsegs m2 lo (usp + -96) _ ST5 SAV2 ltac:(clear - G_room G_spa G_Flo; ul)) as ST6. unfold tsy_saved in ST6. cbn [cells_size csize Nat.add] in ST6.
    replace (usp + -96 + Z.of_nat 96) with usp in ST6 by lia. exact ST6. }
  split; [apply (agree_trans _ m0 m m2 CPm); eapply agree_sub; [exact AGS|]; intros y Hy; cbv beta; right; left; exact Hy|].
  split; [apply (ERR_loc m m2 ERm); intros a Ha; apply AGS; right; right; exact Ha|].
  intros so H0. apply (OUT_loc so m m2 (OUm so H0)). intros a Ha. apply AGS. right. right. exact Ha.
Qed.

Hypothesis FD2 : fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)).
Hypothesis NEEDS : zf_needs RT OUT_rep ERR_rep IO_FP.
Hypothesis IOSSP : forall (Σ : rts RT) m, ART RT Σ m -> agree_on CP m0 m -> io_ssp m.
Hypothesis G_SF : STDERR_FILE = F_STDERR_FILE.

Lemma ts_wint_wz : forall rc, wz (rc mod 2^64) = wz rc.
Proof. intros rc. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z.mod_mod. lia. Qed.

Lemma keepq_pres : forall (Σ : rts RT) (m m' : mem) lk, rt_live RT Σ = lk ++ live0 -> rt_frames RT Σ = [(Fr, 2%nat)] ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) spa IO_FP m m' -> agree_on KEEPQ m m'.
Proof.
  intros Σ m m' lk LV FRS PRES. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros x Hx.
  split; [rewrite LV, FRS; apply keep_client; [intros e He; apply in_or_app; right; exact He| left; exact Hx]| exact (keepq_not_io x Hx)].
Qed.

(* fprintf (stderr, "%s error: %d\n", what, rc), then the cleanup and the return *)
Lemma ts_print_cpsE : forall (Σ : rts RT) (m : mem) (lk : list (Z * Z)) (wa : Z) (what : list Z) (rc : Z)
    (s3v t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo spa ->
  rt_live RT Σ = lk ++ live0 -> rt_frames RT Σ = [(Fr, 2%nat)] -> rt_sp0 RT Σ = sp00 -> TSQ m ->
  In (wa, what) zhf_whats -> - 2^31 <= rc < 2^31 ->
  cpsE bsegs (ASTA RT Σ PM (eq (TSS (wz e_fprintf) (wz F_PC_CL) t0 t1 t2 (wz STDERR_FILE) (wz ZHF_FMT_ERR) (wz wa) (wz rc)
                                    a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)))
    (evw 2 (msg_err what rc))
    (EPIQ lk (rt_credit RT Σ)).
Proof.
  intros Σ m lk wa what rc s3v t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc ART1 MI1 ST1 LV FRS SP0 TQ INW RC T c Hc Hk.
  pose proof TQ as (TP & CPm & ERm & OUm).
  unfold TSS in Hc. rewrite <- (ts_wint_wz rc) in Hc.
  pose proof (zfn_fprintf _ _ _ _ NEEDS) as PR.
  apply (PR Σ F0 fs0 (wz F_PC_CL) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz STDERR_FILE) (wz ZHF_FMT_ERR) (wz wa) (wz (rc mod 2^64))
           a4 a5 a6 a7 (wz Fr) s3v (wz n) (wz U) (wz SS) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6 F fc m wa what rc lo
           eq_refl eq_refl eq_refl eq_refl INW RC FD2 ERm (IOSSP Σ m ART1 CPm) ART1 MI1 (COKs Σ m ST1 SP0) T c Hc).
  intros c' Hc'.
  destruct (ASTA_unpack RT Σ _ _ c' Hc') as (ms1 & (v & m1 & RS1 & (ART2 & MI2 & WM2 & ST2) & PRES & ER1 & OU1) & Hc1). clear Hc'.
  destruct RS1 as (w0 & w1 & w2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & F1 & fc1 & ->).
  rewrite unsigned_lit in ST2, PRES by (pose proof W_SPA; lia).
  assert (TQ1 : TSQ m1) by (apply (TSQ_print m m1 TQ (keepq_pres Σ m m1 lk LV FRS PRES) ER1 OU1)).
  pose proof (tsy_wJ1 usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                s3v w0 w1 w2 v b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 m1) as W1.
  walk_cps W1 c' Hc1 Σ. intros cq Hcq.
  eapply (cps_realizes bsegs _ _ T cq).
  { exact (ts_epi_cps Σ m1 lk (wz F_PC_CL) s3v w0 w1 w2 v b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 ART2 MI2 ST2 LV FRS SP0 TQ1). }
  { apply (ASTA_conseq RT Σ _ _ _ cq Hcq). intros ms ->. unfold TSS. reflexivity. }
  exact Hk.
Qed.

(* fwrite ("inflate should report DATA_ERROR or Z_STREAM_END\n", 49, 1, stderr), then j 0x851e0, the cleanup, the return *)
Lemma ts_fwrite_cpsE : forall (Σ : rts RT) (m : mem) (lk : list (Z * Z)) (s3v t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo spa ->
  rt_live RT Σ = lk ++ live0 -> rt_frames RT Σ = [(Fr, 2%nat)] -> rt_sp0 RT Σ = sp00 -> TSQ m ->
  cpsE bsegs (ASTA RT Σ PM (eq (TSS (wz e_fwrite) (wz F_RA_FW) t0 t1 t2 (wz ZHF_LIT_SHOULD) (wz 49) (wz 1) (wz STDERR_FILE)
                                    a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)))
    (evw 2 MSGF_SHOULD)
    (EPIQ lk (rt_credit RT Σ)).
Proof.
  intros Σ m lk s3v t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc ART1 MI1 ST1 LV FRS SP0 TQ T c Hc Hk.
  pose proof TQ as (TP & CPm & ERm & OUm).
  unfold TSS in Hc.
  pose proof (zfn_fwrite _ _ _ _ NEEDS) as PR.
  apply (PR Σ F0 fs0 (wz F_RA_FW) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz ZHF_LIT_SHOULD) (wz 49) (wz 1) (wz STDERR_FILE)
           a4 a5 a6 a7 (wz Fr) s3v (wz n) (wz U) (wz SS) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6 F fc m ZHF_LIT_SHOULD 49 MSGF_SHOULD lo
           eq_refl eq_refl eq_refl eq_refl ltac:(left; reflexivity) FD2 ERm (IOSSP Σ m ART1 CPm) ART1 MI1 (COKs Σ m ST1 SP0) T c Hc).
  intros c' Hc'.
  destruct (ASTA_unpack RT Σ _ _ c' Hc') as (ms1 & (v & m1 & RS1 & (ART2 & MI2 & WM2 & ST2) & PRES & ER1 & OU1) & Hc1). clear Hc'.
  destruct RS1 as (w0 & w1 & w2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & F1 & fc1 & ->).
  rewrite unsigned_lit in ST2, PRES by (pose proof W_SPA; lia).
  assert (TQ1 : TSQ m1) by (apply (TSQ_print m m1 TQ (keepq_pres Σ m m1 lk LV FRS PRES) ER1 OU1)).
  pose proof (tsy_wJ2 usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                s3v w0 w1 w2 v b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 m1) as W1.
  walk_cps W1 c' Hc1 Σ. intros cq Hcq.
  eapply (cps_realizes bsegs _ _ T cq).
  { exact (ts_epi_cps Σ m1 lk (wz F_RA_FW) s3v w0 w1 w2 v b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 ART2 MI2 ST2 LV FRS SP0 TQ1). }
  { apply (ASTA_conseq RT Σ _ _ _ cq Hcq). intros ms ->. unfold TSS. reflexivity. }
  exact Hk.
Qed.

(* ---- the inflate phase ---- *)
Definition TSI (Σ : rts RT) (m : mem) (is : istream) (w : option Z) (As : Z) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo spa
  /\ rt_live RT Σ = i_chunks w As ++ live0 /\ rt_frames RT Σ = [(Fr, 2%nat)] /\ rt_sp0 RT Σ = sp00
  /\ (forall q k, In (q, k) (i_chunks w As) -> apart q k /\ (forall p k', In (p, k') live0 -> q + k <= p \/ p + k' <= q))
  /\ zr_iAF m SS (i_chunks w As) is
  /\ (exists uc, bytes_at bsegs m U (to_bytes uc) /\ zlength uc = n)
  /\ TSQ m.

Lemma ts_outside_map : forall (ch : list (Z * Z)) x, (forall q k, In (q, k) ch -> ~ (q <= x < q + k)) ->
  outside (map (fun c => (fst c, fst c + snd c)) ch) x.
Proof.
  induction ch as [|[q k] ch IH]; intros x H; [exact I|]. cbn [map outside fst snd]. split; [exact (H q k (or_introl eq_refl))|].
  apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
Qed.

Lemma ts_outside_app : forall (l1 l2 : list (Z * Z)) x, outside l1 x -> outside l2 x -> outside (l1 ++ l2) x.
Proof. induction l1 as [|[a b] l1 IH]; intros l2 x H1 H2; [exact H2|]. cbn [app outside] in *. destruct H1 as [H1a H1b]. split; [exact H1a| exact (IH l2 x H1b H2)]. Qed.

Lemma keep_not_U_all : forall x, KEEP x -> ~ (U <= x < U + n).
Proof.
  intros x [H|H]; [exact (keep_not_U x H)|]. pose proof (client_static_range x (proj1 (IO_img x H))) as CR.
  destruct (G_live0 U n G_U) as (A0 & _ & A2 & _). clear - CR A0 A2. ul.
Qed.

Lemma keep_outside_infl : forall (ch : list (Z * Z)) no aout x,
  (forall q k, In (q, k) ch -> apart q k /\ (forall p k', In (p, k') live0 -> q + k <= p \/ p + k' <= q)) ->
  0 <= no -> no + aout <= n -> KEEP x ->
  outside ([(SS, SS + ZS_SIZEOF); (U + no, U + no + aout)] ++ map (fun c => (fst c, fst c + snd c)) ch) x.
Proof.
  intros ch no aout x GCH N0 NA HK. apply ts_outside_app.
  - cbn [outside]. split; [unfold ZS_SIZEOF; exact (keep_not_strm x HK)|].
    split; [| exact I]. pose proof (keep_not_U_all x HK). clear - H N0 NA. lia.
  - apply ts_outside_map. intros q k Hin. destruct (GCH q k Hin) as (A & DJ). exact (keep_not_chunk q k x A DJ HK).
Qed.

Lemma ts_in_chunk_C : in_chunk live0 C cl.
Proof. exists C, cl. split; [exact G_C| lia]. Qed.
Lemma ts_in_chunk_U : in_chunk live0 U n.
Proof. exists U, n. split; [exact G_U| lia]. Qed.
Lemma W_Cpos : 0 < C. Proof. exact (proj1 (G_live0 C cl G_C)). Qed.
Lemma W_Upos : 0 < U. Proof. exact (proj1 (G_live0 U n G_U)). Qed.

Lemma ts_i_chunks_len : forall w As, (length (i_chunks w As) <= 2)%nat.
Proof. intros [Aw|] As; cbn; lia. Qed.

Hypothesis HIEND : inflateEnd_cpsF RT.
(* zr_iAF's ICALLF carries INV of the API state, so inflateEnd's state check passes (Z/ZApiOk iend_rc_INV) *)
Lemma HM_iend : forall (m : mem) S ch x, zr_iAF m S ch x -> iend_rc (iz_s x) = Z_OK.
Proof. intros m S ch x ZR. exact (iend_rc_INV _ (proj1 (ts_zr_inv m S ch x ZR))). Qed.

(* inflateEnd(&stream) to the return *)
Lemma ts_iend_cps : forall (Σ : rts RT) (m : mem) (is : istream) (w : option Z) (As : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte)
    (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  TSI Σ m is w As -> rw_cells bsegs m SS (zs_pub ni ai ti no ao to p1 p2) -> ZA_END_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PM (eq (TSS (wz e_inflateEnd) (wz F_RA_IE) t0 t1 t2 (wz SS) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)))
    (EPIQ [] (rt_credit RT Σ - ZA_END_COST)).
Proof.
  intros Σ m is w As ni ai ti no ao to p1 p2 s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV PUB CRED T c Hc Hk.
  pose proof INV as (ART1 & MI1 & ST1 & LV & FRS & SP0 & GCH & ZR & UB & TQ).
  pose proof TQ as (TP & _).
  unfold TSS in Hc.
  apply (HIEND Σ PM (wz F_RA_IE) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz SS) a1 a2 a3 a4 a5 a6 a7
           (wz Fr) s3v (wz n) (wz U) (wz SS) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6 F fc m SS As w live0 is ni ai ti no ao to p1 p2 lo
           (PMfd_fdfs_only F0 fs0) (PMfd_mat_stable F0 fs0) eq_refl eq_refl PUB ZR LV (SOKs Σ m FRS TP) (ZAEs Σ m ART1 MI1 ST1 SP0 FRS) CRED T c Hc).
  intros cf1 (Σ1 & Hc1 & LV1 & FRS1 & SP1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m1 & RS & (ART2 & MI2 & ST2) & PRES & (j & STR2)) & Hc1'). clear Hc1.
  rewrite unsigned_lit in ST2, PRES by (pose proof W_SPA; lia). rewrite FRS in PRES, FRS1.
  destruct RS as (w0 & w1 & w2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & F1 & fc1 & ->).
  assert (AGK : agree_on KEEP m m1).
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy. split; [apply keep_client; [auto| exact Hy]|].
    cbn [outside]. split; [unfold ZS_SIZEOF; exact (keep_not_strm y Hy)| exact I]. }
  assert (TQ1 : TSQ m1) by (exact (TSQ_agree m m1 TQ AGK)).
  change (wint Z_OK) with (wz 0) in Hc1'.
  pose proof (tsy_wEr_ok usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                s3v w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 m1) as W1.
  walk_cps W1 cf1 Hc1' Σ1. intros cf2 Hc2.
  eapply (cps_realizes bsegs _ _ T cf2).
  { exact (ts_epi_cps Σ1 m1 [] (wz F_RA_IE) s3v w0 w1 w2 (wz 0) b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 ART2 MI2 ST2
             ltac:(rewrite LV1; reflexivity) FRS1 ltac:(rewrite SP1; exact SP0) TQ1). }
  { apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms ->. unfold TSS. reflexivity. }
  intros cf3 HE. apply Hk. apply (EPIQ_mono [] _ _ cf3 HE). lia.
Qed.

Hypothesis TSE : forall (Σ : rts RT) m, ART RT Σ m -> tsy_errenv m.
Hypothesis HINFL4 : inflate_cpsF RT Z_FINISH.

Definition fin_msg (is3 : istream) (rc3 : Z) : list Z :=
  if negb (rc3 =? Z_DATA_ERROR) && negb (rc3 =? Z_STREAM_END) then MSGF_SHOULD
  else if iend_rc (iz_s is3) =? Z_OK then [] else msg_err NF_inflateEnd (iend_rc (iz_s is3)).

Lemma ts_chunks_pos : forall w As p k, In (p, k) (i_chunks w As) -> 0 < k.
Proof.
  intros w As p k Hin. unfold i_chunks in Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - destruct w as [Aw|]; [destruct Hin as [E|[]]; injection E as _ <-; vm_compute; reflexivity| destruct Hin].
  - destruct Hin as [E|[]]. injection E as _ <-. vm_compute. reflexivity.
Qed.

Local Ltac wants_le H := lazymatch type of H with context [if ?b then _ else _] => destruct b end.

(* inflate(&stream, Z_FINISH) to the return: Z_DATA_ERROR / Z_STREAM_END -> inflateEnd; else the fwrite *)
Lemma ts_fin_cpsE : forall (Σ : rts RT) (m : mem) (is : istream) (w : option Z) (As : Z) (ain no aout : Z) (p1 p2 : list byte)
    (s3v t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc is3 ai3 ao3 bs rc3,
  zi_inflateF comp is ain aout true Z_FINISH = (is3, ai3, ao3, bs, rc3) ->
  TSI Σ m is w As ->
  rw_cells bsegs m SS (zs_pub (C + zs_total_in (iz_z is)) ain (zs_total_in (iz_z is)) (U + no) aout (zs_total_out (iz_z is)) p1 p2) ->
  0 <= zs_total_in (iz_z is) -> 0 <= ain -> zs_total_in (iz_z is) + ain <= cl -> ain < 2^31 ->
  0 <= no -> 0 <= aout -> no + aout <= n -> aout < 2^31 -> 0 <= zs_total_out (iz_z is) -> zs_total_out (iz_z is) + aout < 2^63 ->
  In [ZA_UPDW_RA; ZHF_TS_INFL2_RA; bv_unsigned cra] SITE_TRACES ->
  Z.of_nat (length live0) + 3 <= LIVE_MAX ->
  mcost 32768 + ZA_INFLATE_COSTG ain aout + ZA_END_COST <= rt_credit RT Σ ->
  cpsE bsegs (ASTA RT Σ PM (eq (TSS (wz e_inflate) (wz F_RA_I2) t0 t1 t2 (wz SS) (wz Z_FINISH) a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)))
    (evw 2 (fin_msg is3 rc3))
    (fun c => exists lk, Z.of_nat (length lk) <= 2 /\ (forall p k, In (p, k) lk -> 0 < k)
              /\ EPIQ lk (rt_credit RT Σ - (mcost 32768 + ZA_INFLATE_COSTG ain aout + ZA_END_COST)) c).
Proof.
  intros Σ m is w As ain no aout p1 p2 s3v t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc is3 ai3 ao3 bs rc3
    EI INV PUB TI0 AI0 TIA AIH NO0 AO0 NOA AOH TO0 TOH TR LIVB CRED T c Hc Hk.
  pose proof INV as (ART1 & MI1 & ST1 & LV & FRS & SP0 & GCH & ZR & (uc & UB & UL) & TQ).
  pose proof TQ as (TP & CPm & ERm & OUm). pose proof TP as (_ & _ & _ & _ & _ & _ & _ & CBY).
  pose proof (ts_infl_acct comp is ain aout Z_FINISH is3 ai3 ao3 bs rc3 EI (proj1 (ts_zr_inv m SS _ is ZR)) G_bytes TI0 AI0
                ltac:(rewrite G_comp; exact TIA) ltac:(lia) ltac:(lia) TO0 ltac:(lia)
                ltac:(clear - TIA G_cl; unfold ZF_MAXN in *; unfold ZF_MAX in *; lia)) as (AO3 & BSL & RCR & _).
  unfold TSS in Hc.
  assert (TRU : exists ras, In (ZA_UPDW_RA :: bv_unsigned (wz F_RA_I2) :: ras) SITE_TRACES /\ za_chain m (wz spa) (wz usp) ras).
  { rewrite unsigned_lit by (unfold F_RA_I2; lia). exact (UWs m [ZA_UPDW_RA; F_RA_I2] TP TR). }
  assert (LIV1 : Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX).
  { rewrite LV, length_app. pose proof (ts_i_chunks_len w As). lia. }
  assert (CR0 : mcost 32768 + ZA_INFLATE_COSTG ain aout <= rt_credit RT Σ)
    by (clear - CRED; unfold ZA_END_COST in CRED; lia).
  apply (HINFL4 Σ PM (wz F_RA_I2) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz SS) (wz Z_FINISH) a2 a3 a4 a5 a6 a7
           (wz Fr) s3v (wz n) (wz U) (wz SS) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6 F fc m SS C cl U n As w live0 comp uc is ain no aout p1 p2 lo
           (PMfd_fdfs_only F0 fs0) (PMfd_mat_stable F0 fs0) eq_refl eq_refl eq_refl PUB ZR LV (SOKs Σ m FRS TP) (ZAEs Σ m ART1 MI1 ST1 SP0 FRS)
           TRU CBY G_bytes G_comp W_Cpos ts_in_chunk_C UB UL W_Upos ts_in_chunk_U G_UC
           TI0 AI0 TIA AIH NO0 AO0 NOA AOH TO0 TOH LIV1 CR0 _ c Hc).
  intros cf1 (Σ1 & w' & p1' & p2' & ni' & Hpost). rewrite EI in Hpost.
  destruct Hpost as (Hc1 & WC & LV1 & FRS1 & SP1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m1 & RS & (ART2 & MI2 & WM2 & ST2) & PRES & PUB1 & NI & ZR1 & UB1) & Hc1'). clear Hc1.
  destruct RS as (w0 & w1 & w2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & F1 & fc1 & ->).
  rewrite unsigned_lit in ST2, PRES by (pose proof W_SPA; lia).
  assert (AGK : agree_on KEEP m m1).
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy.
    split; [rewrite LV, FRS; apply keep_client; [intros e He; apply in_or_app; right; exact He| exact Hy]|].
    exact (keep_outside_infl (i_chunks w As) no aout y GCH NO0 NOA Hy). }
  assert (TQ1 : TSQ m1) by (exact (TSQ_agree m m1 TQ AGK)).
  rewrite FRS in FRS1. rewrite SP0 in SP1.
  unfold wint in Hc1'. rewrite ts_wint_wz in Hc1'.
  assert (CR1' : rt_credit RT Σ - mcost 32768 - ZA_INFLATE_COSTG ain aout <= rt_credit RT Σ1)
    by (clear - CR1; wants_le CR1; change (mcost 32768) with 134217728 in *; lia).
  assert (UB1' : exists uc', bytes_at bsegs m1 U (to_bytes uc') /\ zlength uc' = n)
    by (exists (zstore uc no bs); split; [exact UB1|]; pose proof (zstore_length bs uc no) as ZS;
        unfold Prelim.zlength in ZS; unfold zlength in *; clear - ZS UL; lia).
  assert (INV1 : TSI Σ1 m1 is3 w' As).
  { split; [exact ART2|]. split; [exact MI2|]. split; [exact ST2|]. split; [exact LV1|]. split; [exact FRS1|]. split; [exact SP1|].
    split; [exact (chunks_apart_s Σ1 m1 (i_chunks w' As) ART2 LV1 FRS1 SP1)|]. split; [exact ZR1|]. split; [exact UB1'| exact TQ1]. }
  destruct (Z.eq_dec rc3 (-3)) as [R3|R3]; [| destruct (Z.eq_dec rc3 1) as [R1|R1]].
  1,2: assert (OKr : rc3 = -3 \/ rc3 = 1) by (first [left; assumption| right; assumption]);
       assert (EM : evw 2 (fin_msg is3 rc3) = []) by (unfold fin_msg; rewrite (HM_iend m1 SS _ is3 ZR1); destruct OKr as [-> | ->]; reflexivity);
       rewrite EM;
       refine (cpsE_nil bsegs _ (fun c => exists lk, Z.of_nat (length lk) <= 2 /\ (forall p k, In (p, k) lk -> 0 < k)
              /\ EPIQ lk (rt_credit RT Σ - (mcost 32768 + ZA_INFLATE_COSTG ain aout + ZA_END_COST)) c) _ T cf1 Hc1' Hk);
       intros T' c' Hc' Hk';
       pose proof (tsy_wFr_ok usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                     rc3 s3v w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 m1 OKr) as W1;
       walk_cps W1 c' Hc' Σ1; intros cf2 Hc2;
       destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (a1' & ->) & Hc2'); clear Hc2;
       eapply (cps_realizes bsegs _ _ T' cf2);
       [ exact (ts_iend_cps Σ1 m1 is3 w' As ni' ai3 (zs_total_in (iz_z is3)) (U + no + zlength bs) ao3 (zs_total_out (iz_z is3)) p1' p2'
                  s3v w0 w1 w2 a1' b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 INV1 PUB1 ltac:(clear - CR1' CRED; unfold ZA_END_COST in *; lia))
       | unfold TSS; exact Hc2'
       | intros cf3 HE; apply Hk'; exists []; split; [cbn; unfold LIVE_MAX in *; lia|]; split; [intros p k []|];
         apply (EPIQ_mono [] _ _ cf3 HE); clear - CR1' CRED; lia ].
  assert (EM : fin_msg is3 rc3 = MSGF_SHOULD).
  { unfold fin_msg. destruct (Z.eqb_spec rc3 Z_DATA_ERROR) as [E|_]; [exfalso; apply R3; rewrite E; reflexivity|].
    destruct (Z.eqb_spec rc3 Z_STREAM_END) as [E|_]; [exfalso; apply R1; rewrite E; reflexivity|]. reflexivity. }
  rewrite EM.
  pose proof (tsy_wFr_bad usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                rc3 s3v w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 m1 RCR R3 R1 (TSE Σ1 m1 ART2) MI2) as W1.
  walk_cps W1 cf1 Hc1' Σ1. intros cf2 Hc2.
  apply (ts_fwrite_cpsE Σ1 m1 (i_chunks w' As) s3v w0 w1 w2 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 ART2 MI2 ST2 LV1 FRS1 SP1 TQ1 T cf2).
  - apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms ->. unfold TSS. rewrite G_SF. reflexivity.
  - intros cf3 HE. apply Hk. exists (i_chunks w' As). split; [pose proof (ts_i_chunks_len w' As); lia|].
    split; [exact (ts_chunks_pos w' As)|]. apply (EPIQ_mono _ _ _ cf3 HE). clear - CR1' CRED. unfold ZA_END_COST in *. lia.
Qed.

Hypothesis HISYNC : inflateSync_cpsF RT.

Definition sync_msg (is1 : istream) (ain ao1 : Z) : list Z :=
  let '(is2, ai2, rc2) := zi_sync comp is1 ain in
  if negb (rc2 =? Z_OK) then msg_err NF_inflateSync rc2
  else let '(is3, _, _, _, rc3) := zi_inflateF comp is2 ai2 ao1 true Z_FINISH in fin_msg is3 rc3.

Lemma keep_outside_sync : forall (ch : list (Z * Z)) x,
  (forall q k, In (q, k) ch -> apart q k /\ (forall p k', In (p, k') live0 -> q + k <= p \/ p + k' <= q)) -> KEEP x ->
  outside ([(SS, SS + ZS_SIZEOF)] ++ map (fun c => (fst c, fst c + snd c)) ch) x.
Proof.
  intros ch x GCH HK. apply ts_outside_app.
  - cbn [outside]. split; [unfold ZS_SIZEOF; exact (keep_not_strm x HK)| exact I].
  - apply ts_outside_map. intros q k Hin. destruct (GCH q k Hin) as (A & DJ). exact (keep_not_chunk q k x A DJ HK).
Qed.

Local Ltac whats := unfold zhf_whats; cbn [In]; repeat (first [left; reflexivity | right]).

(* inflateSync(&stream): Z_OK -> inflate(Z_FINISH); else the CHECK_ERR print *)
Lemma ts_sync_cpsE : forall (Σ : rts RT) (m : mem) (is : istream) (w : option Z) (As : Z) (ain no ao : Z) (p1 p2 : list byte)
    (s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  TSI Σ m is w As ->
  rw_cells bsegs m SS (zs_pub (C + zs_total_in (iz_z is)) ain (zs_total_in (iz_z is)) (U + no) ao (zs_total_out (iz_z is)) p1 p2) ->
  0 <= zs_total_in (iz_z is) -> 0 <= ain -> zs_total_in (iz_z is) + ain <= cl -> ain < 2^31 ->
  0 <= no -> 0 <= ao -> no + ao <= n -> ao < 2^31 -> 0 <= zs_total_out (iz_z is) -> zs_total_out (iz_z is) + ao < 2^63 ->
  is_flags (iz_s is) = 0 -> is_mode (iz_s is) <> DICT -> is_mode (iz_s is) <> MEM -> is_bits (iz_s is) < 40 ->
  In [ZA_UPDW_RA; ZHF_TS_INFL2_RA; bv_unsigned cra] SITE_TRACES ->
  Z.of_nat (length live0) + 3 <= LIVE_MAX ->
  1 + mcost 32768 + ZA_INFLATE_COSTG ain ao + ZA_END_COST <= rt_credit RT Σ ->
  cpsE bsegs (ASTA RT Σ PM (eq (TSS (wz e_inflateSync) (wz F_RA_IS) t0 t1 t2 (wz SS) a1 a2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 F fc m)))
    (evw 2 (sync_msg is ain ao))
    (fun c => exists lk, Z.of_nat (length lk) <= 2 /\ (forall p k, In (p, k) lk -> 0 < k)
              /\ EPIQ lk (rt_credit RT Σ - (1 + mcost 32768 + ZA_INFLATE_COSTG ain ao + ZA_END_COST)) c).
Proof.
  intros Σ m is w As ain no ao p1 p2 s3v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    INV PUB TI0 AI0 TIA AIH NO0 AO0 NOA AOH TO0 TOH FL MD MM BT TR LIVB CRED T c Hc Hk.
  pose proof INV as (ART1 & MI1 & ST1 & LV & FRS & SP0 & GCH & ZR & UBx & TQ).
  pose proof TQ as (TP & _ & _ & _). pose proof TP as (_ & _ & _ & _ & _ & _ & _ & CBY).
  unfold sync_msg. destruct (zi_sync comp is ain) as [[is2 ai2] rc2] eqn:ES.
  pose proof (ts_zr_inv m SS _ is ZR) as (IVs & WQ1 & WQ2).
  pose proof (ts_sync_acct comp is ain is2 ai2 rc2 ES IVs WQ1 WQ2 TI0 AI0 ltac:(rewrite G_comp; exact TIA)
                ltac:(clear - TIA G_cl; unfold ZF_MAXN in *; unfold ZF_MAX in *; lia)) as (RCR & OKS).
  unfold TSS in Hc.
  assert (FRN : (length (rt_frames RT Σ) < FRAMES_MAX)%nat) by (rewrite FRS; cbn; unfold FRAMES_MAX; lia).
  assert (CR0 : 1 <= rt_credit RT Σ) by (clear - CRED AI0 AO0; change (mcost 32768) with 134217728 in *; unfold ZA_INFLATE_COSTG, ZA_END_COST in *; lia).
  apply (HISYNC Σ PM (wz F_RA_IS) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz SS) a1 a2 a3 a4 a5 a6 a7
           (wz Fr) s3v (wz n) (wz U) (wz SS) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6 F fc m SS C cl As w live0 comp is ain (U + no) ao p1 p2 lo
           (PMfd_fdfs_only F0 fs0) (PMfd_mat_stable F0 fs0) eq_refl eq_refl PUB ZR LV (SOKs Σ m FRS TP) (ZAEs Σ m ART1 MI1 ST1 SP0 FRS)
           CBY G_bytes G_comp W_Cpos ts_in_chunk_C TI0 AI0 TIA AIH FL MD MM BT FRN CR0 _ c Hc).
  intros cf1 (Σ1 & p1' & p2' & Hpost). rewrite ES in Hpost.
  destruct Hpost as (Hc1 & LV1 & FRS1 & SP1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m1 & RS & (ART2 & MI2 & WM2 & ST2) & PRES & PUB1 & ZR1) & Hc1'). clear Hc1.
  destruct RS as (w0 & w1 & w2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & F1 & fc1 & ->).
  rewrite unsigned_lit in ST2, PRES by (pose proof W_SPA; lia).
  assert (AGK : agree_on KEEP m m1).
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy.
    split; [rewrite LV, FRS; apply keep_client; [intros e He; apply in_or_app; right; exact He| exact Hy]|].
    exact (keep_outside_sync (i_chunks w As) y GCH Hy). }
  assert (TQ1 : TSQ m1) by (exact (TSQ_agree m m1 TQ AGK)).
  rewrite LV in LV1. rewrite FRS in FRS1. rewrite SP0 in SP1.
  unfold wint in Hc1'. rewrite ts_wint_wz in Hc1'.
  destruct (Z.eq_dec rc2 0) as [R0|R0].
  - subst rc2. specialize (ZR1 eq_refl). cbn [negb Z.eqb]. destruct (OKS eq_refl) as (TIN2 & AI2 & TOUT2).
    assert (UB1 : exists uc', bytes_at bsegs m1 U (to_bytes uc') /\ zlength uc' = n).
    { destruct UBx as (uc & UB & UL). exists uc. split; [| exact UL].
      apply (D_kit.bytes_at_agree bsegs m m1 _ _ UB). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES).
      intros y Hy. rewrite ts_to_bytes_length in Hy. unfold zlength in UL. rewrite UL in Hy.
      split; [rewrite LV, FRS; right; right; left; exists U, n; split; [apply in_or_app; right; exact G_U| exact Hy]|].
      apply ts_outside_app; [cbn [outside]; split; [| exact I]; unfold ZS_SIZEOF; destruct (G_live0 U n G_U) as (_ & _ & _ & A3 & _); clear - Hy A3; lia|].
      apply ts_outside_map. intros q k Hin. destruct (GCH q k Hin) as (_ & DJ). pose proof (DJ U n G_U). clear - Hy H. lia. }
    assert (INV1 : TSI Σ1 m1 is2 w As).
    { split; [exact ART2|]. split; [exact MI2|]. split; [exact ST2|]. split; [exact LV1|]. split; [exact FRS1|]. split; [exact SP1|].
      split; [exact GCH|]. split; [exact ZR1|]. split; [exact UB1| exact TQ1]. }
    pose proof (tsy_wSr_ok usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                  s3v w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 m1) as W1.
    walk_cps W1 cf1 Hc1' Σ1. intros cf2 Hc2.
    destruct (zi_inflateF comp is2 ai2 ao true Z_FINISH) as [[[[is3 ai3] ao3] bs3] rc3] eqn:EI.
    apply (ts_fin_cpsE Σ1 m1 is2 w As ai2 no ao p1' p2' s3v w0 w1 w2 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 is3 ai3 ao3 bs3 rc3 EI INV1 PUB1
             ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) NO0 AO0 NOA AOH ltac:(lia) ltac:(lia) TR LIVB
             ltac:(clear - CRED CR1 AI2; unfold ZA_INFLATE_COSTG in *; lia) T cf2).
    + apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms ->. unfold TSS. reflexivity.
    + intros cf3 (lk & L1 & L2 & HE). apply Hk. exists lk. split; [exact L1|]. split; [exact L2|]. apply (EPIQ_mono _ _ _ cf3 HE).
      clear - CRED CR1 AI2. unfold ZA_INFLATE_COSTG in *. lia.
  - replace (negb (rc2 =? Z_OK)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact R0).
    pose proof (tsy_wSr_err usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                  rc2 s3v w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 m1 RCR R0 (TSE Σ1 m1 ART2) MI2) as W1.
    walk_cps W1 cf1 Hc1' Σ1. intros cf2 Hc2.
    apply (ts_print_cpsE Σ1 m1 (i_chunks w As) F_N_ISYNC NF_inflateSync rc2 s3v w0 w1 w2 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1
             ART2 MI2 ST2 LV1 FRS1 SP1 TQ1 ltac:(whats) RCR T cf2).
    + apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms ->. unfold TSS. rewrite G_SF. reflexivity.
    + intros cf3 HE. apply Hk. exists (i_chunks w As). split; [pose proof (ts_i_chunks_len w As); lia|].
      split; [exact (ts_chunks_pos w As)|]. apply (EPIQ_mono _ _ _ cf3 HE).
      clear - CR1 CRED AI0 AO0. change (mcost 32768) with 134217728 in *. unfold ZA_INFLATE_COSTG, ZA_END_COST in *. lia.
Qed.

Hypothesis HINFL0 : inflate_cpsF RT Z_NO_FLUSH.
Variable clen : Z.
Hypothesis G_clen : 2 <= clen <= cl.

Lemma ts_init_tot : zs_total_in (iz_z zi_init) = 0 /\ zs_total_out (iz_z zi_init) = 0.
Proof. split; vm_compute; reflexivity. Qed.

Definition infl1_msg : list Z :=
  let '(is1, _, ao1, _, rc1) := zi_inflateF comp zi_init 2 n true Z_NO_FLUSH in
  if negb (rc1 =? Z_OK) then msg_err NF_inflate rc1 else sync_msg is1 (clen - 2) ao1.

(* the pure harness at the_zapiF is infl1_msg (the instance's fields are zi_inflateF / zi_init / zi_sync / iend_rc) *)
Lemma ts_msg_eq : test_sync_pure the_zapiF comp clen n = infl1_msg.
Proof.
  unfold test_sync_pure, the_zapiF, zinstF. cbn [if_inflate if_init if_sync if_end].
  unfold infl1_msg, sync_msg, fin_msg. reflexivity.
Qed.

Definition TS_CALLS_COST : Z := 2 * mcost 32768 + ZA_INFLATE_COSTG 2 n + 1 + ZA_INFLATE_COSTG cl n + ZA_END_COST.

Local Ltac nb := try (unfold ZF_MAXN in *); try (unfold ZF_MAX in *); try (unfold ZF_MIN in *); lia.

(* the public stream cells changed by a walk (munch [(SS, SS + 48)]): TSI's memory facts carry over *)
Lemma TSI_pub : forall Σ m m' is w As, TSI Σ m is w As -> munch [(SS, Fr + 80)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  TSI Σ m' is w As.
Proof.
  intros Σ m m' is w As (ART1 & MI & ST & LV & FRS & SP0 & GCH & ZR & (uc & UB & UL) & TQ) MU WM MI'.
  assert (AG : agree_on (fun y => ~ (SS <= y < SS + 48)) m m')
    by (apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn [outside]; split; [clear - Hy; lia| exact I]).
  split. { apply (af_frame RT AF Σ m m' spa ART1); [rewrite SP0; clear - G_low G_room G_spa; ul| | exact WM]. intros a Ha. apply AG. intros Hin. apply Ha.
           rewrite FRS. right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia]. }
  split; [exact MI'|].
  split. { apply (stk_agree_nw bsegs m m' _ _ ST). eapply agree_sub; [exact AG|]. intros y Hy. cbv beta. clear - Hy G_Flo G_room. ul. }
  split; [exact LV|]. split; [exact FRS|]. split; [exact SP0|]. split; [exact GCH|].
  split. { apply (zr_iAF_frame m m' SS _ _ ZR). eapply agree_sub; [exact AG|]. intros y [Hy|(q & k & Hin & Hy)]; cbv beta; [unfold ZS_PUB, ZS_SIZEOF in Hy; lia|].
           destruct (GCH q k Hin) as ((_ & _ & _ & A & _) & _). clear - Hy A. lia. }
  split. { exists uc. split; [| exact UL]. apply (D_kit.bytes_at_agree bsegs m m' _ _ UB). eapply agree_sub; [exact AG|]. intros y Hy. cbv beta.
           rewrite ts_to_bytes_length in Hy. unfold zlength in UL. rewrite UL in Hy. destruct (G_live0 U n G_U) as (_ & _ & _ & A & _). clear - Hy A. lia. }
  apply (TSQ_agree m m' TQ). eapply agree_sub; [exact AG|]. intros y Hy. cbv beta. pose proof (keep_not_strm y Hy). lia.
Qed.

(* inflate(&stream, Z_NO_FLUSH): Z_OK -> avail_in := comprLen - 2, inflateSync; else the CHECK_ERR print *)
Lemma ts_infl1_cpsE : forall (Σ : rts RT) (m : mem) (As : Z) (p1 p2 : list byte)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  TSI Σ m zi_init None As ->
  rw_cells bsegs m SS (zs_pub C 2 0 U n 0 p1 p2) ->
  In [ZA_UPDW_RA; ZHF_TS_INFL1_RA; bv_unsigned cra] SITE_TRACES -> In [ZA_UPDW_RA; ZHF_TS_INFL2_RA; bv_unsigned cra] SITE_TRACES ->
  Z.of_nat (length live0) + 3 <= LIVE_MAX ->
  TS_CALLS_COST <= rt_credit RT Σ ->
  cpsE bsegs (ASTA RT Σ PM (eq (TSS (wz e_inflate) (wz F_RA_I1) t0 t1 t2 (wz SS) (wz Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz clen) t3 t4 t5 t6 F fc m)))
    (evw 2 infl1_msg)
    (fun c => exists lk, Z.of_nat (length lk) <= 2 /\ (forall p k, In (p, k) lk -> 0 < k) /\ EPIQ lk (rt_credit RT Σ - TS_CALLS_COST) c).
Proof.
  intros Σ m As p1 p2 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV PUB TR1 TR2 LIVB CRED T c Hc Hk.
  pose proof INV as (ART1 & MI1 & ST1 & LV & FRS & SP0 & GCH & ZR & (uc & UB & UL) & TQ).
  pose proof TQ as (TP & CPm & ERm & OUm). pose proof TP as (_ & _ & _ & _ & _ & _ & _ & CBY).
  destruct ts_init_tot as (TI0 & TO0).
  unfold infl1_msg. destruct (zi_inflateF comp zi_init 2 n true Z_NO_FLUSH) as [[[[is1 ai1] ao1] bs1] rc1] eqn:E1.
  pose proof (ts_infl_acct comp zi_init 2 n Z_NO_FLUSH is1 ai1 ao1 bs1 rc1 E1 INV_is0 G_bytes ltac:(lia) ltac:(lia)
                ltac:(rewrite TI0, G_comp; lia) ltac:(lia) ltac:(clear - G_n; nb) ltac:(lia) ltac:(rewrite TO0; clear - G_n; nb)
                ltac:(rewrite TI0; lia)) as (AO1 & BSL & RCR & OKF).
  unfold TSS in Hc.
  assert (PUB' : rw_cells bsegs m SS (zs_pub (C + zs_total_in (iz_z zi_init)) 2 (zs_total_in (iz_z zi_init)) (U + 0) n (zs_total_out (iz_z zi_init)) p1 p2))
    by (rewrite TI0, TO0, !Z.add_0_r; exact PUB).
  assert (TRU : exists ras, In (ZA_UPDW_RA :: bv_unsigned (wz F_RA_I1) :: ras) SITE_TRACES /\ za_chain m (wz spa) (wz usp) ras).
  { rewrite unsigned_lit by (unfold F_RA_I1; lia). exact (UWs m [ZA_UPDW_RA; F_RA_I1] TP TR1). }
  assert (LIV1 : Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX) by (rewrite LV, length_app; pose proof (ts_i_chunks_len None As); lia).
  assert (CR0 : mcost 32768 + ZA_INFLATE_COSTG 2 n <= rt_credit RT Σ)
    by (clear - CRED G_n G_cl; unfold TS_CALLS_COST in CRED; change (mcost 32768) with 134217728 in *; unfold ZA_INFLATE_COSTG, ZA_END_COST in *; nb).
  apply (HINFL0 Σ PM (wz F_RA_I1) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz SS) (wz Z_NO_FLUSH) a2 a3 a4 a5 a6 a7
           (wz Fr) (wz clen) (wz n) (wz U) (wz SS) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6 F fc m SS C cl U n As None live0 comp uc zi_init 2 0 n p1 p2 lo
           (PMfd_fdfs_only F0 fs0) (PMfd_mat_stable F0 fs0) eq_refl eq_refl eq_refl PUB' ZR LV (SOKs Σ m FRS TP) (ZAEs Σ m ART1 MI1 ST1 SP0 FRS)
           TRU CBY G_bytes G_comp W_Cpos ts_in_chunk_C UB UL W_Upos ts_in_chunk_U G_UC
           ltac:(lia) ltac:(lia) ltac:(rewrite TI0; clear - G_clen; lia) ltac:(lia) ltac:(lia) ltac:(clear - G_n; nb) ltac:(lia) ltac:(clear - G_n; nb)
           ltac:(lia) ltac:(rewrite TO0; clear - G_n; nb) LIV1 CR0 _ c Hc).
  intros cf1 (Σ1 & w' & p1' & p2' & ni' & Hpost). rewrite E1 in Hpost.
  destruct Hpost as (Hc1 & WC & LV1 & FRS1 & SP1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m1 & RS & (ART2 & MI2 & WM2 & ST2) & PRES & PUB1 & NI & ZR1 & UB1) & Hc1'). clear Hc1.
  destruct RS as (w0 & w1 & w2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & F1 & fc1 & ->).
  rewrite unsigned_lit in ST2, PRES by (pose proof W_SPA; lia).
  assert (AGK : agree_on KEEP m m1).
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES). intros y Hy.
    split; [rewrite LV, FRS; apply keep_client; [intros e He; apply in_or_app; right; exact He| exact Hy]|].
    exact (keep_outside_infl (i_chunks None As) 0 n y GCH ltac:(lia) ltac:(lia) Hy). }
  assert (TQ1 : TSQ m1) by (exact (TSQ_agree m m1 TQ AGK)).
  rewrite FRS in FRS1. rewrite SP0 in SP1.
  unfold wint in Hc1'. rewrite ts_wint_wz in Hc1'.
  assert (CR1' : rt_credit RT Σ - mcost 32768 - ZA_INFLATE_COSTG 2 n <= rt_credit RT Σ1)
    by (clear - CR1; wants_le CR1; change (mcost 32768) with 134217728 in *; lia).
  assert (UB1' : exists uc', bytes_at bsegs m1 U (to_bytes uc') /\ zlength uc' = n)
    by (exists (zstore uc 0 bs1); split; [exact UB1|]; pose proof (zstore_length bs1 uc 0) as ZS;
        unfold Prelim.zlength in ZS; unfold zlength in *; clear - ZS UL; lia).
  assert (INV1 : TSI Σ1 m1 is1 w' As).
  { split; [exact ART2|]. split; [exact MI2|]. split; [exact ST2|]. split; [exact LV1|]. split; [exact FRS1|]. split; [exact SP1|].
    split; [exact (chunks_apart_s Σ1 m1 (i_chunks w' As) ART2 LV1 FRS1 SP1)|]. split; [exact ZR1|]. split; [exact UB1'| exact TQ1]. }
  destruct (Z.eq_dec rc1 0) as [R0|R0].
  - subst rc1. cbn [negb Z.eqb]. specialize (NI eq_refl).
    destruct (OKF eq_refl) as (TIN1 & AI1 & TOUT1). rewrite TI0 in TIN1. rewrite TO0 in TOUT1.
    pose proof (zi_first_call_pre comp n true is1 ai1 ao1 bs1 E1 ltac:(rewrite G_comp; clear - G_clen; lia) ltac:(clear - G_n; nb))
      as (FL & MD & MM & BT & _).
    pose proof (tsy_wLr_ok usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                  clen ni' ai1 (zs_total_in (iz_z is1)) (U + 0 + zlength bs1) ao1 (zs_total_out (iz_z is1)) p1' p2'
                  w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 m1 PUB1 MI2) as W1.
    walk_cps W1 cf1 Hc1' Σ1. intros cf2 Hc2.
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & -> & MU2 & WM3 & MI3 & PUB2) & Hc2'). clear Hc2.
    assert (INV2 : TSI Σ1 m2 is1 w' As) by (exact (TSI_pub Σ1 m1 m2 is1 w' As INV1 MU2 WM3 MI3)).
    rewrite NI in PUB2. replace (U + 0 + zlength bs1) with (U + zlength bs1) in PUB2 by lia.
    replace (clen + -2) with (clen - 2) in PUB2, Hc2' by lia.
    apply (ts_sync_cpsE Σ1 m2 is1 w' As (clen - 2) (zlength bs1) ao1 p1' p2' (wz (clen - 2)) w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1
             INV2 PUB2 ltac:(lia) ltac:(lia) ltac:(clear - TIN1 AI1 G_clen; lia) ltac:(clear - G_clen G_cl; nb) ltac:(lia) ltac:(lia) ltac:(lia)
             ltac:(clear - AO1 BSL G_n; nb) ltac:(lia) ltac:(clear - TOUT1 AO1 BSL G_n; nb) FL MD MM BT TR2 LIVB
             ltac:(clear - CR1' CRED AO1 BSL G_clen G_n G_cl; unfold TS_CALLS_COST in CRED; change (mcost 32768) with 134217728 in *; unfold ZA_INFLATE_COSTG, ZA_END_COST in *; nb)
             T cf2).
    + apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2'). intros ms <-. unfold TSS. reflexivity.
    + intros cf3 (lk & L1 & L2 & HE). apply Hk. exists lk. split; [exact L1|]. split; [exact L2|]. apply (EPIQ_mono _ _ _ cf3 HE).
      clear - CR1' CRED AO1 BSL G_clen G_n G_cl. unfold TS_CALLS_COST in *. change (mcost 32768) with 134217728 in *. unfold ZA_INFLATE_COSTG, ZA_END_COST in *. nb.
  - replace (negb (rc1 =? Z_OK)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact R0).
    pose proof (tsy_wLr_err usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                  rc1 (wz clen) w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1 m1 RCR R0 (TSE Σ1 m1 ART2) MI2) as W1.
    walk_cps W1 cf1 Hc1' Σ1. intros cf2 Hc2.
    apply (ts_print_cpsE Σ1 m1 (i_chunks w' As) F_N_INFLATE NF_inflate rc1 (wz clen) w0 w1 w2 b4 b5 b6 b7 w3 w4 w5 w6 F1 fc1
             ART2 MI2 ST2 LV1 FRS1 SP1 TQ1 ltac:(whats) RCR T cf2).
    + apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms ->. unfold TSS. rewrite G_SF. reflexivity.
    + intros cf3 HE. apply Hk. exists (i_chunks w' As). split; [pose proof (ts_i_chunks_len w' As); lia|].
      split; [exact (ts_chunks_pos w' As)|]. apply (EPIQ_mono _ _ _ cf3 HE).
      clear - CR1' CRED G_n G_cl. unfold TS_CALLS_COST in *. change (mcost 32768) with 134217728 in *. unfold ZA_INFLATE_COSTG, ZA_END_COST in *. nb.
Qed.

Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis HIINIT : inflateInit_cpsF RT.
Hypothesis G_ZV : A_ZVERSION = F_ZVERSION.

Lemma ts_iinit_cost : ZA_IINIT_COST = 134217744.
Proof. vm_compute. reflexivity. Qed.

Lemma frame_cell_client : forall live x, (spa <= x < usp \/ Fr <= x < Fr + 248 \/ shad Fr <= x < shad Fr + 32) ->
  aclient live [(Fr, 2%nat)] spa x.
Proof.
  intros live x [H|[H|H]].
  - left. ul.
  - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia].
  - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
    rewrite (shad_add Fr 256) by (clear - G_F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32. exact H.
Qed.

(* from __asan_stack_malloc_2's return (the fake frame Fr pushed) to the return of test_sync *)
Lemma ts_body_cpsE : forall (Σ1 : rts RT) (m2 : mem) (uc0 : list Z) (jsl : list byte) (csl csr : list cell)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s8 s9 t3 t4 t5 t6 : word) F fc,
  ART RT Σ1 m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo spa ->
  rt_live RT Σ1 = live0 -> rt_frames RT Σ1 = [(Fr, 2%nat)] -> rt_sp0 RT Σ1 = sp00 ->
  ZA_IINIT_COST + TS_CALLS_COST <= rt_credit RT Σ1 -> Z.of_nat (length live0) + 3 <= LIVE_MAX ->
  wr_at bsegs m2 Fr 248 -> wr_at bsegs m2 (shad Fr) 32 ->
  rw_cells bsegs m2 spa csl -> Z.of_nat (cells_size csl) = 24 -> rw_cells bsegs m2 (spa + 24) [CB 8 jsl] ->
  rw_cells bsegs m2 (spa + 32) csr -> Z.of_nat (cells_size csr) = usp + -96 - (spa + 32) ->
  rw_cells bsegs m2 (usp + -96) (tsy_saved c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  bytes_at bsegs m2 U (to_bytes uc0) -> zlength uc0 = n -> bytes_at bsegs m2 C (to_bytes comp) -> agree_on CP m0 m2 ->
  ERR_rep m2 -> (forall so, OUT_rep so m0 -> OUT_rep so m2) ->
  In [ZA_IINIT_RA; bv_unsigned cra] SITE_TRACES ->
  In [ZA_UPDW_RA; ZHF_TS_INFL1_RA; bv_unsigned cra] SITE_TRACES -> In [ZA_UPDW_RA; ZHF_TS_INFL2_RA; bv_unsigned cra] SITE_TRACES ->
  cpsE bsegs (ASTA RT Σ1 PM (eq (MS (mkR (wz F_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
                                          s2 (wz clen) (wz n) (wz U) s6 (wz C) s8 s9 (wz SHB) s11 t3 t4 t5 t6) F (ret_pc (wz F_RA_SM)) fc None m2 (seg_rom bsegs))))
    (evw 2 infl1_msg)
    (fun c => exists lk, Z.of_nat (length lk) <= 2 /\ (forall p k, In (p, k) lk -> 0 < k)
              /\ EPIQ lk (rt_credit RT Σ1 - (ZA_IINIT_COST + TS_CALLS_COST)) c).
Proof.
  intros Σ1 m2 uc0 jsl csl csr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s8 s9 t3 t4 t5 t6 F fc
    ART2 MI2 ST2 LV1 FRS1 SP1 CRED LIVB WF WS LOW0 LSZ0 SLOT LOWR LSZR SAV UBY UL CBY CP2 ER2 OU2 TRI TR1 TR2 T c Hc Hk.
  pose proof SEPH as SEPH'. pose proof SHLO as SHLO'.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; pose proof W_SPA; lia).
  destruct (wr_at_rw_CB m2 Fr 24 (wr_at_sub m2 Fr 248 Fr 24 WF ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
  destruct (wr_at_rw_CB m2 (shad Fr) 24 (wr_at_sub m2 (shad Fr) 32 (shad Fr) 24 WS ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (js & SHA).
  destruct (wr_at_rw_CB m2 (shad Fr + 24) 8 (wr_at_sub m2 (shad Fr) 32 (shad Fr + 24) 8 WS ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (js2 & SHA2).
  change (Z.to_nat 24) with 24%nat in HDR, SHA. change (Z.to_nat 8) with 8%nat in SHA2.
  (* the frame header, the shadow, the slot: tsy_wB *)
  pose proof (tsy_wB usp spa Fr C clen U n jh js jsl gp (wz TP_A) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s8 s9 s11 t3 t4 t5 t6 F fc m2
                W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS HDR SHA SLOT MI2) as W.
  walk_cps W c Hc Σ1. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & h0 & h1 & h2 & -> & MU3 & WM3 & MI3 & HDR3 & SH3 & SL33) & Hc3'). clear Hc3.
  assert (AG3 : agree_on (fun x => ~ (Fr <= x < Fr + 24) /\ ~ (shad Fr <= x < shad Fr + 24) /\ ~ (spa + 24 <= x < spa + 32)) m2 m3).
  { apply (agree_of_munch _ _ _ _ MU3). intros x (H1 & H2 & H3). cbn [outside]. exact (conj H1 (conj H2 (conj H3 I))). }
  assert (ART3 : ART RT Σ1 m3).
  { apply (af_frame RT AF Σ1 m2 m3 spa ART2); [rewrite SP1; clear - G_low G_room G_spa; ul| | exact WM3]. intros a Ha. apply AG3.
    split; [| split]; intros Hin; apply Ha; rewrite LV1, FRS1; apply frame_cell_client; [right; left| right; right| left]; clear - Hin G_spa; lia. }
  assert (CPN : forall x, CP x -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32) /\ ~ (spa <= x < usp)).
  { intros x Hx. destruct (surv_not_frame x (or_intror (or_introl Hx))) as (N1 & N2). split; [exact N1| split; [exact N2|]].
    destruct Hx as ([H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]] & _ & _).
    - clear - H. lia.
    - pose proof (client_static_range x H). clear - H0 G_spa G_room G_low G_sp0w G_sp0. ul.
    - destruct (G_live0 p k Hin) as (_ & A1 & _). clear - H A1 G_room G_spa. ul.
    - destruct Hin.
    - destruct Hin. }
  assert (ION : forall x, in_ranges IO_FP x -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32) /\ ~ (spa <= x < usp)).
  { intros x Hx. pose proof (client_static_range x (proj1 (IO_img x Hx))) as CR. unfold shad, SHB, SEGTOP_A in *.
    clear - CR G_Fseg G_spa G_room G_low G_sp0w G_sp0. unfold STACK_WIN, ZHF_TEST_STACK, ZA_STACK in *. Z.div_mod_to_equations. lia. }
  assert (UNF : forall x, U <= x < U + n -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32) /\ ~ (spa <= x < usp)).
  { intros x Hx. destruct (G_live0 U n G_U) as (_ & A1 & _ & A3 & A4). split; [clear - Hx A3; lia|]. split; [clear - Hx A4; lia| clear - Hx A1 G_room G_spa; ul]. }
  assert (CNF : forall x, C <= x < C + cl -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32) /\ ~ (spa <= x < usp)).
  { intros x Hx. destruct (G_live0 C cl G_C) as (_ & A1 & _ & A3 & A4). split; [clear - Hx A3; lia|]. split; [clear - Hx A4; lia| clear - Hx A1 G_room G_spa; ul]. }
  assert (TQ3 : TSQ m3).
  { split; [| split; [| split]].
    - split. { exists csl. split; [| exact LSZ0]. apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOW0). eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta.
               split; [clear - Hx SEPH' G_spa G_Flo G_room; ul|]. split; [clear - Hx SHLO' G_room G_spa; ul| clear - Hx LSZ0; lia]. }
      split; [exact SL33|].
      split. { exists csr. split; [| exact LSZR]. apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOWR). eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta.
               split; [clear - Hx SEPH' G_spa G_Flo G_room; ul|]. split; [clear - Hx SHLO' G_room G_spa; ul| clear - Hx LSZR; lia]. }
      split. { apply (rw_cells_agree_nw bsegs m2 m3 _ _ SAV). eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta. unfold tsy_saved in Hx.
               cbn [cells_size csize Nat.add] in Hx. split; [clear - Hx G_spa G_Flo G_room; ul|]. split; [clear - Hx SHLO' G_room G_spa; ul| clear - Hx G_spa; lia]. }
      split; [exists h0, h1, h2; exact HDR3|]. split; [exact SH3|].
      split. { exists js2. apply (rw_cells_agree_nw bsegs m2 m3 _ _ SHA2). eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta.
               cbn [cells_size csize Nat.add] in Hx. split; [clear - Hx SEPH'; lia|]. split; [clear - Hx; lia| clear - Hx SHLO' G_room G_spa; ul]. }
      apply (D_kit.bytes_at_agree bsegs m2 m3 _ _ CBY). eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta.
      rewrite ts_to_bytes_length in Hx. unfold zlength in G_comp. rewrite G_comp in Hx. destruct (CNF x Hx) as (N1 & N2 & N3).
      split; [clear - N1; lia|]. split; [clear - N2; lia| clear - N3 G_spa; lia].
    - apply (agree_trans _ m0 m2 m3 CP2). eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta. destruct (CPN x Hx) as (N1 & N2 & N3).
      split; [clear - N1; lia|]. split; [clear - N2; lia| clear - N3 G_spa; lia].
    - apply (ERR_loc m2 m3 ER2). intros a Ha. apply AG3. destruct (ION _ Ha) as (N1 & N2 & N3).
      split; [clear - N1; lia|]. split; [clear - N2; lia| clear - N3 G_spa; lia].
    - intros so H0. apply (OUT_loc so m2 m3 (OU2 so H0)). intros a Ha. apply AG3. destruct (ION _ Ha) as (N1 & N2 & N3).
      split; [clear - N1; lia|]. split; [clear - N2; lia| clear - N3 G_spa; lia]. }
  assert (UB3 : bytes_at bsegs m3 U (to_bytes uc0)).
  { apply (D_kit.bytes_at_agree bsegs m2 m3 _ _ UBY). eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta.
    rewrite ts_to_bytes_length in Hx. unfold zlength in UL. rewrite UL in Hx. destruct (UNF x Hx) as (N1 & N2 & N3).
    split; [clear - N1; lia|]. split; [clear - N2; lia| clear - N3 G_spa; lia]. }
  assert (ST3 : stk bsegs m3 lo spa) by exact (stk_wmono' m2 m3 _ _ ST2 WM3).
  pose proof TQ3 as (TP3 & _).
  pose proof (TSP_acc m3 TP3) as ACC3.
  assert (INF : In (Fr, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  (* memset(Fr + 96, 0, 24) *)
  apply (MSET Σ1 PM (wz F_RA_MS) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 96)) (wz 0) (wz 24) a3 a4 a5 a6 a7
           (wz Fr) (wz clen) (wz n) (wz U) (wz SS) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6 F fc m3 (Fr + 96) 24 z8 lo
           (PMfd_fdfs_only F0 fs0) (PMfd_mat_stable F0 fs0) eq_refl eq_refl eq_refl ltac:(clear - G_Fseg G_Flo G_room G_top; ul) ltac:(lia)
           ltac:(split; [intros _; split|split];
                 [ apply (acc_sub _ m3 SS ZS_SIZEOF); [exact ACC3| lia| unfold ZS_SIZEOF; lia]
                 | right; left; exists Fr, 2%nat; split; [exact INF| change (fs_size 2) with 256; lia]
                 | intros i Hi; rewrite FRS1; right; right; right; left; exists Fr, 2%nat; split; [left; reflexivity| change (fs_size 2) with 256; lia]
                 | apply (wr_at_wmono' m2 m3 _ _ (wr_at_sub m2 Fr 248 (Fr + 96) 24 WF ltac:(lia) ltac:(lia) ltac:(lia)) WM3) ])
           ART3 MI3 (COKs Σ1 m3 ST3 SP1) _ cf3 Hc3').
  intros cf4 Hc4. unfold icpt_post in Hc4.
  destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & ZB4) & Hc4'). clear Hc4.
  rewrite EUS in ST4, PRES4. rewrite LV1, FRS1 in PRES4.
  destruct RS4 as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F4 & fc4 & ->).
  assert (AG4 : agree_on KEEP m3 m4).
  { apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES4). intros x Hx.
    split; [apply keep_client; [auto| exact Hx]| pose proof (keep_not_strm x Hx); clear - H; lia]. }
  assert (TQ4 : TSQ m4) by (exact (TSQ_agree m3 m4 TQ3 AG4)).
  assert (UB4 : bytes_at bsegs m4 U (to_bytes uc0)).
  { apply (D_kit.bytes_at_agree bsegs m3 m4 _ _ UB3). apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES4). intros x Hx.
    rewrite ts_to_bytes_length in Hx. unfold zlength in UL. rewrite UL in Hx.
    split; [right; right; left; exists U, n; split; [exact G_U| exact Hx]|]. destruct (UNF x Hx) as (N1 & _). clear - Hx N1. lia. }
  (* the stream cells, then memset's return to inflateInit_: tsy_wC *)
  assert (WS4 : wr_at bsegs m4 Fr 248) by (apply (wr_at_wmono' m3 m4 _ _ (wr_at_wmono' m2 m3 _ _ WF WM3) WM4)).
  destruct (wr_at_rw_CB m4 SS 64 (wr_at_sub m4 Fr 248 SS 64 WS4 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (j64 & J64).
  destruct (wr_at_rw_CB m4 (SS + 64) 24 (wr_at_sub m4 Fr 248 (SS + 64) 24 WS4 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jz & JZ).
  destruct (wr_at_rw_CB m4 (SS + 88) 24 (wr_at_sub m4 Fr 248 (SS + 88) 24 WS4 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jr & JR).
  change (Z.to_nat 64) with 64%nat in J64. change (Z.to_nat 24) with 24%nat in JZ, JR, ZB4. replace (Fr + 96) with (SS + 64) in ZB4 by lia.
  destruct (ts_strm_cells m4 SS j64 jz jr J64 JZ ZB4 JR) as (ni & ai & ti & no & ao & to & p1 & p2 & jmsg & jstate & STRM).
  pose proof (tsy_wC usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                ni ai ti no ao to p1 p2 [C8 jmsg; C8 jstate; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 jr]
                (wz clen) u0 u1 u2 (wz (Fr + 96)) v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 F4 fc4 m4 STRM MI4) as W5.
  walk_cps W5 cf4 Hc4' Σ1. intros cf5 Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & STRM5) & Hc5'). clear Hc5.
  assert (AG5 : agree_on (fun y => ~ (SS <= y < SS + 48)) m4 m5)
    by (apply (agree_of_munch _ _ _ _ MU5); intros y Hy; cbn [outside]; split; [clear - Hy; lia| exact I]).
  assert (ART5 : ART RT Σ1 m5).
  { apply (af_frame RT AF Σ1 m4 m5 spa ART4); [rewrite SP1; clear - G_low G_room G_spa; ul| | exact WM5]. intros a Ha. apply AG5. intros Hin. apply Ha.
    rewrite LV1, FRS1. apply frame_cell_client. right; left. clear - Hin; lia. }
  assert (TQ5 : TSQ m5) by (apply (TSQ_agree m4 m5 TQ4); eapply agree_sub; [exact AG5|]; intros y Hy; cbv beta; pose proof (keep_not_strm y Hy); lia).
  assert (ST5 : stk bsegs m5 lo spa) by (apply (stk_agree_nw bsegs m4 m5 _ _ ST4); eapply agree_sub; [exact AG5|]; intros y Hy; cbv beta; clear - Hy G_Flo G_room; ul).
  assert (UB5 : bytes_at bsegs m5 U (to_bytes uc0)).
  { apply (D_kit.bytes_at_agree bsegs m4 m5 _ _ UB4). eapply agree_sub; [exact AG5|]. intros x Hx. cbv beta.
    rewrite ts_to_bytes_length in Hx. unfold zlength in UL. rewrite UL in Hx. destruct (UNF x Hx) as (N1 & _). clear - Hx N1. lia. }
  pose proof TQ5 as (TP5 & _).
  (* inflateInit_(&stream, "1.4", 112) *)
  rewrite <- G_ZV in Hc5'.
  apply (HIINIT Σ1 PM (wz F_RA_II) (wz spa) gp (wz TP_A) u0 u1 u2 (wz usp) (wz spa) (wz SS) (wz A_ZVERSION) (wz ZS_SIZEOF) v3 v4 v5 v6 v7
           (wz Fr) (wz clen) (wz n) (wz U) (wz SS) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 u3 u4 u5 u6 F4 fc4 m5 SS C 2 ti no ao to p1 p2
           jmsg jstate jr lo (PMfd_fdfs_only F0 fs0) (PMfd_mat_stable F0 fs0) eq_refl eq_refl eq_refl eq_refl STRM5 (SOKs Σ1 m5 FRS1 TP5)
           (ZAEs Σ1 m5 ART5 MI5 ST5 SP1 FRS1) (UWs m5 [ZA_IINIT_RA] TP5 TRI) ltac:(rewrite LV1; lia)
           ltac:(clear - CRED G_n G_cl; unfold TS_CALLS_COST in CRED; change (mcost 32768) with 134217728 in CRED; unfold ZA_INFLATE_COSTG, ZA_END_COST in CRED;
                 rewrite ts_iinit_cost in *; nb) _ cf5 Hc5').
  intros cf6 (Σ2 & As & Hc6 & LV2 & FRS2 & SP2 & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ cf6 Hc6) as (ms6 & (m6 & RS6 & (ART6 & MI6 & WM6 & ST6) & PRES6 & PUB6 & ZR6) & Hc6'). clear Hc6.
  rewrite EUS in ST6, PRES6. rewrite LV1, FRS1 in PRES6. rewrite LV1 in LV2. rewrite FRS1 in FRS2. rewrite SP1 in SP2.
  destruct RS6 as (w0 & w1 & w2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & w3 & w4 & w5 & w6 & F6 & fc6 & ->).
  assert (AG6 : agree_on KEEP m5 m6).
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES6). intros x Hx. split; [apply keep_client; [auto| exact Hx]|].
    cbn [outside]. split; [unfold ZS_SIZEOF; exact (keep_not_strm x Hx)| exact I]. }
  assert (TQ6 : TSQ m6) by (exact (TSQ_agree m5 m6 TQ5 AG6)).
  assert (UB6 : bytes_at bsegs m6 U (to_bytes uc0)).
  { apply (D_kit.bytes_at_agree bsegs m5 m6 _ _ UB5). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES6). intros x Hx.
    rewrite ts_to_bytes_length in Hx. unfold zlength in UL. rewrite UL in Hx.
    split; [right; right; left; exists U, n; split; [exact G_U| exact Hx]|]. cbn [outside]. split; [| exact I].
    unfold ZS_SIZEOF. destruct (UNF x Hx) as (N1 & _). clear - Hx N1. lia. }
  assert (INV6 : TSI Σ2 m6 zi_init None As).
  { split; [exact ART6|]. split; [exact MI6|]. split; [exact ST6|]. split; [exact LV2|]. split; [exact FRS2|]. split; [exact SP2|].
    split; [exact (chunks_apart_s Σ2 m6 (i_chunks None As) ART6 LV2 FRS2 SP2)|]. split; [exact ZR6|].
    split; [exists uc0; split; [exact UB6| exact UL]| exact TQ6]. }
  (* inflateInit_ returned Z_OK: tsy_wD, then the first inflate's setup: tsy_wL *)
  change (wint Z_OK) with (wz 0) in Hc6'.
  pose proof (tsy_wD usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                (wz clen) w0 w1 w2 x1 x2 x3 x4 x5 x6 x7 w3 w4 w5 w6 F6 fc6 m6) as W6.
  walk_cps W6 cf6 Hc6' Σ2. intros cf7 Hc7.
  destruct (ASTA_unpack RT Σ2 _ _ cf7 Hc7) as (ms7 & -> & Hc7'). clear Hc7.
  pose proof (tsy_wL usp spa Fr C U n gp (wz TP_A) s11 W_F0 G_F64 G_Fhi W_FH W_SPA W_USP W_SEPS W_C0 W_U0 W_UL0
                C 2 0 no ao 0 p1 p2 (wz F_RA_II) (wz clen) w0 w1 w2 (wz 0) x1 x2 x3 x4 x5 x6 x7 w3 w4 w5 w6 F6 fc6 m6 PUB6 MI6) as W7.
  walk_cps W7 cf7 Hc7' Σ2. intros cf8 Hc8.
  destruct (ASTA_unpack RT Σ2 _ _ cf8 Hc8) as (ms8 & (m8 & -> & MU8 & WM8 & MI8 & PUB8) & Hc8'). clear Hc8.
  assert (INV8 : TSI Σ2 m8 zi_init None As) by (exact (TSI_pub Σ2 m6 m8 zi_init None As INV6 MU8 WM8 MI8)).
  apply (ts_infl1_cpsE Σ2 m8 As p1 p2 w0 w1 w2 x2 x3 x4 x5 x6 x7 w3 w4 w5 w6 F6 fc6 INV8 PUB8 TR1 TR2 LIVB
           ltac:(clear - CRED CR2; lia) T cf8).
  - apply (ASTA_conseq RT Σ2 _ _ _ cf8 Hc8'). intros ms <-. unfold TSS. reflexivity.
  - intros cf9 (lk & L1 & L2 & HE). apply Hk. exists lk. split; [exact L1|]. split; [exact L2|]. apply (EPIQ_mono _ _ _ cf9 HE).
    clear - CRED CR2. lia.
Qed.

End TS.

Lemma ts_ro_C1 : forall (m : mem) x b, bytes_at bsegs m x [b] -> ro_cells bsegs m x [C1 b].
Proof. intros m x b H. split; [cbn; tauto|]. cbn [cells_bytes cbytes app]. exact H. Qed.

Lemma ts_rw_at : forall (m : mem) a b cs, rw_cells bsegs m a cs -> a = b -> rw_cells bsegs m b cs.
Proof. intros m a b cs H <-. exact H. Qed.

Definition tsy_kconsts : Prop :=
  g_GOT_shadow_offset_cell = F_GOT_SHOFF /\ g_shadow_memory_dynamic_address = F_SHOFF
  /\ g_GOT_detect_uar = F_GOT_UAR /\ g_detect_stack_use_after_return = F_UAR
  /\ GOT_STDERR = F_GOT_STDERR /\ STDERR_VAR = F_STDERR_VAR /\ STDERR_FILE = F_STDERR_FILE /\ A_ZVERSION = F_ZVERSION.

Lemma tsy_kconsts_ok : tsy_kconsts.
Proof. unfold tsy_kconsts. repeat split; reflexivity. Qed.

Lemma ts_clenf : forall n, ZF_MIN <= n <= ZF_MAX -> 0 < CLENF the_zapiF n <= ZF_MAXN.
Proof.
  intros n Hn. unfold CLENF, the_zapiF, zinstF. cbn [zf_bound].
  rewrite cbound_eq by (unfold ZF_MIN, ZF_MAX in Hn; lia). unfold BoundArith.cbound.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 12) with 4096. change (2 ^ 14) with 16384. change (2 ^ 25) with 33554432.
  unfold ZF_MAXN, ZF_MAX, ZF_MIN in *. Z.div_mod_to_equations. lia.
Qed.

Section Main.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep : mem -> Prop) (IO_FP : list (Z * Z)).
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis NEEDS : zf_needs RT OUT_rep ERR_rep IO_FP.
Hypothesis SM2 : stack_malloc_contract RT 2.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis HIINIT : inflateInit_cpsF RT.
Hypothesis HINFL0 : inflate_cpsF RT Z_NO_FLUSH.
Hypothesis HINFL4 : inflate_cpsF RT Z_FINISH.
Hypothesis HISYNC : inflateSync_cpsF RT.
Hypothesis HIEND : inflateEnd_cpsF RT.
(* no model hypothesis: the accounting is A/Zf_h_smodel's, the first call's state is Z/ZSyncPreF.zi_first_call_pre *)

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZHF_TEST_STACK, ZA_STACK in *; lia.

Theorem rtest_sync_proofF : rtest_sync_cpsA the_zapiF RT OUT_rep ERR_rep IO_FP.
Proof.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C U cl clen n comp uc lo.
  intros FD2 -> -> -> -> -> GN ECL GCLN CBY CL CBYT C0 INC UBY UL U0 INU UC ZSO ER0 ENV TRI TR1 TR2 FPS LIVB CRED T c Hc Hk.
  destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRN & IOS0).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hc.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_live_range RT AF Σ m C cl ART0 INC) as (PC0 & PC1 & PC2).
  pose proof (af_live_range RT AF Σ m U n ART0 INU) as (PU0 & PU1 & PU2).
  pose proof (ts_clenf n GN) as CLB. rewrite <- ECL in CLB.
  pose proof tsy_kconsts_ok as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
  assert (CC : tsy_consts m).
  { pose proof (af_client_consts RT AF Σ m ART0) as CC0. unfold client_consts in CC0. rewrite K1, K2, K3, K4 in CC0. exact CC0. }
  (* the stderr cells at every ART state: zhf_stderr_ok, and the variable's shadow byte from zf_needs' stderr_var_acc *)
  assert (TSE' : forall (Σ' : rts RT) (m' : mem), ART RT Σ' m' -> tsy_errenv m').
  { intros Σ' m' A'. destruct (ZSO Σ' m' A') as (S1 & S2). pose proof (zfn_stderr_acc _ _ _ _ NEEDS Σ' m' A') as AC.
    unfold tsy_errenv. rewrite <- K5, <- K6, <- K7. split; [exact S1|]. split; [exact S2|].
    destruct (AC 7 ltac:(lia)) as (b & Hb & SOK). rewrite K6 in Hb, SOK. unfold sh_ok in SOK.
    change ((F_STDERR_VAR + 7) mod 8) with 7 in SOK.
    assert (EB : b = Z_to_bv 8 0) by (apply bv_eq; destruct SOK as [E|(E1 & E2)]; [rewrite E; reflexivity| lia]).
    rewrite EB in Hb. change (shad (F_STDERR_VAR + 7)) with F_STDERR_SH in Hb. exact (ts_ro_C1 m' _ _ Hb). }
  (* io_ssp at every ART state that agrees with m on the caller's cells (D_clx.io_ssp_pres_fp) *)
  assert (IOSSP' : forall (Σ' : rts RT) (m' : mem), ART RT Σ' m' ->
                     agree_on (fun x => aclient (rt_live RT Σ) [] usp x /\ ~ (U <= x < U + n) /\ outside IO_FP x) m m' -> io_ssp m').
  { intros Σ' m' A' AG'. apply (io_ssp_pres_fp ([(U, U + n)] ++ IO_FP) (rt_live RT Σ) [] usp m m'); [| exact IOS0| exact (AF_DRV Σ' m' A')|].
    - intros x Hx. cbn [app outside]. split.
      + clear - Hx PU2 PU1 SP0R. unfold SSP_GUARD, SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
      + apply ts_outside_of. intros Hio. destruct (IO_img x Hio) as (_ & ND & _). apply ND. right; left. exact Hx.
    - intros a Ha Ho. apply AG'. cbn [app outside] in Ho. split; [exact Ha|]. exact Ho. }
  assert (LO0 : 0x7fff7f800000 <= lo) by (clear - LOW SP0W; ul).
  (* from the stack malloc call to the return *)
  assert (MID : forall (spa : Z) (m1 : mem) (a1' a2' : word) (csl csr : list cell) (jsl : list byte),
            usp + -144 <= spa <= usp + -128 -> spa mod 32 = 0 -> agree_on (fun y => y < spa \/ usp <= y) m m1 -> wmono bsegs m m1 ->
            mem_inv bsegs m1 -> stk bsegs m1 lo spa ->
            rw_cells bsegs m1 spa csl -> Z.of_nat (cells_size csl) = 24 -> rw_cells bsegs m1 (spa + 24) [CB 8 jsl] ->
            rw_cells bsegs m1 (spa + 32) csr -> Z.of_nat (cells_size csr) = usp + -96 - (spa + 32) ->
            rw_cells bsegs m1 (usp + -96) (tsy_saved s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
            forall cf, ASTA RT Σ (PMfd F0 fs0) (eq (entry_st (wz F_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa)
                                            (wz 192) a1' a2' (wz n) a4 a5 a6 a7 s2 (wz clen) (wz n) (wz U) s6 (wz C) s8 s9 (wz SHB) s11 t3 t4 t5 t6
                                            F fc (e_stack_malloc 2) m1)) cf ->
            rz bsegs cf (t_emit (evw 2 (test_sync_pure the_zapiF comp clen n)) T)).
  { intros spa m1 a1' a2' csl csr jsl SPA1 SPA2 AG1 WM1 MI1 ST1 LOW0 LSZ0 SLOT LOWR LSZR SAV cf Hcf.
    assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; clear - SPA1 LOR LOW SP0W SP0R SPT; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 spa ART0 ltac:(clear - SPA1 LOR LOW; ul)); [| exact WM1].
      intros a Ha. apply AG1. destruct (Z_lt_le_dec (bv_unsigned a) spa) as [H|H]; [left; exact H|].
      destruct (Z_lt_le_dec (bv_unsigned a) usp) as [H'|H']; [exfalso; apply Ha; left; clear - H H' SPT; ul| right; exact H']. }
    eapply (cps_realizes bsegs _ _ _ cf).
    { eapply (SM2 Σ (PMfd F0 fs0) (wz F_RA_SM) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz 192) a1' a2' (wz n) a4 a5 a6 a7
                s2 (wz clen) (wz n) (wz U) s6 (wz C) s8 s9 (wz SHB) s11 t3 t4 t5 t6 F fc m1 lo (PMfd_fdfs_only F0 fs0) (PMfd_mat_stable F0 fs0)); try reflexivity.
      - right; left; reflexivity.
      - rewrite FRN. cbn. unfold FRAMES_MAX. lia.
      - clear - CRED. unfold ZHF_TS_COST, ZF_IINIT_COST, ZF_BLK_COST, ZF_ISYNC_COST, ZF_INFLATE_COST, ZF_MAXN, ZF_MAX, ZA_END_COST in *. lia.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUS. split; [exact ST1|]. split; [exact LOW|]. split; [clear - SPA1 LOR; ul|]. split; [clear - SPA1 SPT; ul|]. clear - SPA2. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & Fr & Hc2 & FRS1 & LV1 & SP1 & CR1 & FP0 & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2'). clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & fc2 & ->).
    rewrite EUS in ST2, PR2. rewrite FRN in FRS1.
    change (fs_size 2) with 256 in WF2, WS2. change (256 - 8) with 248 in WF2. change (256 / 8) with 32 in WS2.
    assert (INF : In (Fr, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 Fr 2 ART2 INF) as (_ & FR1' & _ & FRA). change (fs_size 2) with 256 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_align RT AF Σ1 m2 Fr 2 ART2 INF) as (_ & FSEG).
    pose proof (af_frames_hi RT AF Σ1 m2 Fr 2 ART2 INF) as FPL. change (fs_size 2) with 256 in FPL.
    pose proof (af_fshadow_apart RT AF Σ1 m2 Fr 2 ART2 INF) as (FSA & _). change (fs_size 2) with 256 in FSA.
    rewrite (shad_add Fr 256) in FSA by (clear - F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32 in FSA.
    assert (GLV0 : forall q k, In (q, k) (rt_live RT Σ) ->
              0 < q /\ q + k <= lo /\ (q + k <= 0x10000 \/ SEGTOP_A <= q) /\ (Fr + 256 <= q \/ q + k <= Fr) /\ (q + k <= shad Fr \/ shad Fr + 32 <= q)).
    { intros q k Hin. rewrite <- LV1 in Hin. destruct (af_live_range RT AF Σ1 m2 q k ART2 Hin) as (R0 & R1 & R2). rewrite SP1 in R1.
      split; [exact R0|]. split; [clear - R1 LOW; lia|]. split; [exact R2|]. split; [exact (FRA q k Hin)| exact (FSA q k Hin)]. }
    assert (AGC2 : forall (P : Z -> Prop), (forall y, P y -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa y) -> agree_on P m1 m2).
    { intros P H. exact (agree_of_pres _ _ _ _ _ _ PR2 H). }
    assert (AG02 : forall (P : Z -> Prop), (forall y, P y -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa y /\ (y < spa \/ usp <= y)) -> agree_on P m m2).
    { intros P H. apply (agree_trans _ m m1 m2); [eapply agree_sub; [exact AG1|]; intros y Hy; exact (proj2 (H y Hy))| apply AGC2; intros y Hy; exact (proj1 (H y Hy))]. }
    assert (LOW2 : rw_cells bsegs m2 spa csl) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ LOW0); apply AGC2; intros y Hy; left; clear - Hy SPA1 SPT LSZ0; ul).
    assert (SLOT2 : rw_cells bsegs m2 (spa + 24) [CB 8 jsl]) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ SLOT); apply AGC2; intros y Hy; cbn [cells_size csize Nat.add] in Hy; left; clear - Hy SPA1 SPT; ul).
    assert (LOWR2 : rw_cells bsegs m2 (spa + 32) csr) by (apply (rw_cells_agree_nw bsegs m1 m2 _ _ LOWR); apply AGC2; intros y Hy; left; clear - Hy SPA1 SPT LSZR; ul).
    assert (SAV2 : rw_cells bsegs m2 (usp + -96) (tsy_saved s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAV). apply AGC2. intros y Hy. unfold tsy_saved in Hy. cbn [cells_size csize Nat.add] in Hy. left. clear - Hy SPA1 SPT; ul. }
    assert (CBY2 : bytes_at bsegs m2 C (to_bytes comp)).
    { apply (D_kit.bytes_at_agree bsegs m m2 _ _ CBY). apply AG02. intros y Hy. rewrite ts_to_bytes_length in Hy. unfold Prelim.zlength, zlength in *.
      split; [right; right; left; exists C, cl; split; [exact INC| clear - Hy CL; lia]| left; clear - Hy CL PC1 SPA1 LOW LOR; ul]. }
    assert (UBY2 : bytes_at bsegs m2 U (to_bytes uc)).
    { apply (D_kit.bytes_at_agree bsegs m m2 _ _ UBY). apply AG02. intros y Hy. rewrite ts_to_bytes_length in Hy. unfold Prelim.zlength, zlength in *.
      split; [right; right; left; exists U, n; split; [exact INU| clear - Hy UL; lia]| left; clear - Hy UL PU1 SPA1 LOW LOR; ul]. }
    assert (CP2 : agree_on (fun x => aclient (rt_live RT Σ) [] usp x /\ ~ (U <= x < U + n) /\ outside IO_FP x) m m2).
    { apply AG02. intros y (Hy & _ & _). rewrite FRN. split; [apply (aclient_mono _ _ _ _ _ _ _ Hy); [auto| auto| clear - SPA1; lia]|].
      destruct Hy as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
      - right; clear - H; lia.
      - left. pose proof (client_static_range y H). clear - H0 SPA1 LOR LOW SP0R; ul.
      - destruct (af_live_range RT AF Σ m p k ART0 Hin) as (_ & R1 & _). left. clear - H R1 SPA1 LOW LOR; ul.
      - destruct Hin.
      - destruct Hin. }
    assert (ER2 : ERR_rep m2).
    { apply (ERR_loc m m2 ER0). intros a Ha. apply (AG02 (in_ranges IO_FP)); [| exact Ha]. intros y Hy. pose proof (IO_img y Hy) as (CS & _).
      split; [right; left; exact CS| left; pose proof (client_static_range y CS); clear - H SPA1 LOR LOW SP0R; ul]. }
    assert (OU2 : forall so, OUT_rep so m -> OUT_rep so m2).
    { intros so H0. apply (OUT_loc so m m2 H0). intros a Ha. apply (AG02 (in_ranges IO_FP)); [| exact Ha]. intros y Hy. pose proof (IO_img y Hy) as (CS & _).
      split; [right; left; exact CS| left; pose proof (client_static_range y CS); clear - H SPA1 LOR LOW SP0R; ul]. }
    rewrite ts_msg_eq.
    assert (SP0W' : 0x7fff80000000 <= rt_sp0 RT Σ <= USTACK_TOP) by (split; [exact SP0W| exact (proj2 SP0R)]).
    assert (FLO : Fr + 256 <= lo) by (clear - FR1' LOW; lia).
    eapply ts_body_cpsE with (RT := RT) (OUT_rep := OUT_rep) (ERR_rep := ERR_rep) (IO_FP := IO_FP) (F0 := F0) (fs0 := fs0) (gp := gp) (s11 := s11)
      (usp := usp) (spa := spa) (lo := lo) (Fr := Fr) (C := C) (U := U) (cl := cl) (n := n) (sp00 := rt_sp0 RT Σ) (comp := comp)
      (live0 := rt_live RT Σ) (m0 := m) (c10 := s10) (c9 := s9) (c8 := s8) (c7 := s7) (c6 := s6) (c5 := s5) (c4 := s4) (c3 := s3)
      (c2 := s2) (c1 := s1) (c0 := s0) (cra := ra) (clen := clen) (Σ1 := Σ1) (m2 := m2) (uc0 := uc) (jsl := jsl) (csl := csl) (csr := csr).
    all: try eassumption.
    all: lazymatch goal with
         | |- ZA_IINIT_COST + _ <= _ =>
             rewrite CR1; unfold TS_CALLS_COST; rewrite ts_iinit_cost; change (mcost 32768) with 134217728; clear - CRED CLB GN;
             unfold ZA_INFLATE_COSTG, ZHF_TS_COST, ZA_END_COST, ZF_IINIT_COST, ZF_BLK_COST, ZF_ISYNC_COST, ZF_INFLATE_COST, ZF_MAXN, ZF_MAX, ZF_MIN in *; lia
         | |- forall _, _ -> rz _ _ _ => idtac
         end.
    intros cf3 (lk & L1 & L2 & (Σ' & HA & LVq & FRq & SPq & CRq)). apply Hk. exists Σ', lk, (wz 0).
    split.
    { apply (ASTA_conseq RT Σ' _ _ _ cf3 HA). intros ms (m' & RS & AFT & CPF & ER' & OU'). exists m'. rewrite ESP.
      split; [exact RS|]. split; [exact AFT|]. split.
      - intros a Ha Ho. apply CPF. rewrite FRN in Ha. split; [exact Ha|]. cbn [app outside] in Ho. exact Ho.
      - split; [exact ER'| exact OU']. }
    split; [exact LVq|]. split; [exact L1|]. split; [exact L2|]. split; [exact FRq|]. split; [exact SPq|].
    rewrite CR1 in CRq. clear - CRq CLB GN. unfold TS_CALLS_COST in CRq. rewrite ts_iinit_cost in CRq. change (mcost 32768) with 134217728 in CRq.
    unfold ZA_INFLATE_COSTG, ZHF_TS_COST, ZA_END_COST, ZF_IINIT_COST, ZF_BLK_COST, ZF_ISYNC_COST, ZF_INFLATE_COST, ZF_MAXN, ZF_MAX, ZF_MIN in *. lia. }
  (* the prologue: tsy_wA0 / tsy_wA16 by the stack alignment *)
  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - SPA; Z.div_mod_to_equations; lia).
  destruct A32 as [A32|A32].
  - pose proof (tsy_wA0 usp lo C clen U n ra gp (wz TP_A) t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  ST0 ltac:(clear - LOR; ul) LO0 ltac:(clear - SPT; ul) A32 CC MI0) as W.
    to_cps RT AF W c Hc Σ (PMfd_mat_stable F0 fs0). intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & a2' & j1 & j2 & j3 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
    change ([C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3] ++ tsy_saved s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      with ([C8 (wz 0); CB 8 j1; CB 8 j2] ++ [CB 8 j3] ++ [] ++ tsy_saved s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). apply rw_cells_app in FR1 as (FRb & FR1). apply rw_cells_app in FR1 as (FRc & FR1).
    assert (FRb' : rw_cells bsegs m1 (usp + -128 + 24) [CB 8 j3]) by (apply (ts_rw_at m1 _ _ _ FRb); cbn; lia).
    assert (FRc' : rw_cells bsegs m1 (usp + -128 + 32) []) by (apply (ts_rw_at m1 _ _ _ FRc); cbn; lia).
    assert (FR1' : rw_cells bsegs m1 (usp + -96) (tsy_saved s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) by (apply (ts_rw_at m1 _ _ _ FR1); cbn; lia).
    exact (MID (usp + -128) m1 a1' a2' [C8 (wz 0); CB 8 j1; CB 8 j2] [] j3 ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)
             ltac:(apply (agree_of_munch _ _ _ _ MU1); intros y Hy; cbn [outside]; split; [clear - Hy; lia| exact I])
             WM1 MI1 ST1 FRa ltac:(reflexivity) FRb' FRc' ltac:(cbn; lia) FR1' cf1 Hc1').
  - pose proof (tsy_wA16 usp lo C clen U n ra gp (wz TP_A) t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  ST0 ltac:(clear - LOR; ul) LO0 ltac:(clear - SPT; ul) A32 CC MI0) as W.
    to_cps RT AF W c Hc Σ (PMfd_mat_stable F0 fs0). intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & a2' & jg0 & jg1 & j1 & j2 & j3 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
    change ([CB 8 jg0; CB 8 jg1; C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3] ++ tsy_saved s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      with ([CB 8 jg0; CB 8 jg1; C8 (wz 0)] ++ [CB 8 j1] ++ [CB 8 j2; CB 8 j3] ++ tsy_saved s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). apply rw_cells_app in FR1 as (FRb & FR1). apply rw_cells_app in FR1 as (FRc & FR1).
    assert (FRb' : rw_cells bsegs m1 (usp + -144 + 24) [CB 8 j1]) by (apply (ts_rw_at m1 _ _ _ FRb); cbn; lia).
    assert (FRc' : rw_cells bsegs m1 (usp + -144 + 32) [CB 8 j2; CB 8 j3]) by (apply (ts_rw_at m1 _ _ _ FRc); cbn; lia).
    assert (FR1' : rw_cells bsegs m1 (usp + -96) (tsy_saved s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) by (apply (ts_rw_at m1 _ _ _ FR1); cbn; lia).
    exact (MID (usp + -144) m1 a1' a2' [CB 8 jg0; CB 8 jg1; C8 (wz 0)] [CB 8 j2; CB 8 j3] j1 ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)
             ltac:(apply (agree_of_munch _ _ _ _ MU1); intros y Hy; cbn [outside]; split; [clear - Hy; lia| exact I])
             WM1 MI1 ST1 FRa ltac:(reflexivity) FRb' FRc' ltac:(cbn; lia) FR1' cf1 Hc1').
Qed.

End Main.
