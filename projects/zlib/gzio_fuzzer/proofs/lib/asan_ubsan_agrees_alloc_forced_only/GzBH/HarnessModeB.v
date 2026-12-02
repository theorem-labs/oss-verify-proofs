(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit ZA_kit R_glue_defs RT_malart.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB I_alloca R_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessPreP HarnessLoopP HarnessAfterP HarnessKitB HarnessVlaK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The decoded mode cell                                                     *)
(* ------------------------------------------------------------------------- *)

(** The cell's size, the input after the mode byte, and where that input starts. *)
Definition msz_of (d : list Z) : Z := v_size (fst (dec_mode d)).
Definition rest_of (d : list Z) : list Z := snd (dec_mode d).
Definition dp_of (Data : Z) (d : list Z) : Z := Data + (zlen d - zlen (rest_of d)).
(** How many input bytes the cell copies ([memcpy(cell, data, dataLen >= sz ? sz - 1 : dataLen)]). *)
Definition kcp (r5 msz : Z) : Z := if r5 <? msz then r5 else msz - 1.

Lemma msz_land : forall c0, 0 <= c0 < 256 -> Z.land (Z.lor c0 2) 15 = Z.land c0 13 + 2.
Proof.
  intros c0 Hc.
  assert (Hall : forallb (fun k => Z.eqb (Z.land (Z.lor k 2) 15) (Z.land k 13 + 2)) (map Z.of_nat (seq 0 256)) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In c0 (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat c0). split; [lia|]. apply in_seq. lia. }
  specialize (Hall c0 Hk). apply Z.eqb_eq in Hall. exact Hall.
Qed.

Lemma p_mode_dec_plan : forall d, p_mode (dec_plan d) = fst (dec_mode d).
Proof.
  intros d. unfold dec_plan. destruct (dec_mode d) as [mv d1].
  destruct (dec_op d1) as [[o1 d2]|]; [destruct (dec_op d2) as [[o2 ?]|]|]; reflexivity.
Qed.

(** The cell is [vla_peek msz rest] in both cases (an empty input gives [mkVla 8 []] = [vla_peek 8 []]). *)
Lemma mode_cell_of : forall d, fst (dec_mode d) = vla_peek (msz_of d) (rest_of d).
Proof. intros [|b d']; reflexivity. Qed.

Lemma msz_range : forall d, Forall (fun x => 0 <= x < 256) d -> 2 <= msz_of d <= 15.
Proof.
  intros [|b d'] H; [unfold msz_of; cbn; lia|].
  pose proof (Forall_inv H) as Hb. cbv beta in Hb. unfold msz_of. cbn [dec_mode fst vla_peek v_size].
  rewrite (msz_land b Hb). pose proof (msz_cases b Hb) as HM. cbn in HM. lia.
Qed.

Lemma dp_rest : forall Data d, dp_of Data d + zlen (rest_of d) = Data + zlen d /\ Data <= dp_of Data d.
Proof.
  intros Data [|b d']; unfold dp_of, rest_of, zlen; cbn [dec_mode snd length]; [lia|]. rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma md_firstn_repeat : forall (A : Type) (x : A) a n, firstn a (repeat x n) = repeat x (Nat.min a n).
Proof.
  intros A x. induction a as [|a IH]; intros n; [reflexivity|].
  destruct n as [|n]; [reflexivity|]. cbn [repeat firstn Nat.min]. rewrite IH. reflexivity.
Qed.

(** The cell's bytes: the copied prefix, zeros, the NUL. *)
Lemma vla_bytes_zero : forall msz (rest : list Z), 2 <= msz ->
  vla_bytes (vla_peek msz rest) [] =
    firstn (Z.to_nat (kcp (zlen rest) msz)) rest ++ repeat 0 (Z.to_nat (msz - 1 - kcp (zlen rest) msz)) ++ [0].
Proof.
  intros msz rest Hm. unfold vla_bytes, vla_peek, kcp. cbn [v_size v_copy].
  replace (if msz <=? zlen rest then msz - 1 else zlen rest) with (if zlen rest <? msz then zlen rest else msz - 1)
    by (destruct (Z.leb_spec msz (zlen rest)), (Z.ltb_spec (zlen rest) msz); lia).
  set (k := if zlen rest <? msz then zlen rest else msz - 1).
  assert (Hk : 0 <= k <= msz - 1 /\ k <= zlen rest) by (subst k; unfold zlen in *; destruct (Z.ltb_spec (Z.of_nat (length rest)) msz); lia).
  replace (1 <=? msz) with true by (symmetry; apply Z.leb_le; lia).
  rewrite app_nil_l, firstn_app, length_firstn.
  replace (Nat.min (Z.to_nat k) (length rest)) with (Z.to_nat k) by (unfold zlen in Hk; lia).
  rewrite firstn_all2 by (rewrite length_firstn; lia).
  rewrite md_firstn_repeat, <- app_assoc. f_equal. f_equal. f_equal. lia.
Qed.

(** The input after the mode byte, at its start. *)
Lemma bytes_rest : forall (m : mem) Data d, bytes_at bsegs m Data (gz_bytes d) ->
  bytes_at bsegs m (dp_of Data d) (gz_bytes (rest_of d)).
Proof.
  intros m Data [|b d'] H; unfold dp_of, rest_of; cbn [dec_mode snd].
  - replace (Data + (zlen [] - zlen [])) with Data by (unfold zlen; cbn; lia). exact H.
  - change (gz_bytes (b :: d')) with ([Z_to_bv 8 b] ++ gz_bytes d') in H. apply bytes_at_app in H as [_ H].
    cbn [length] in H. replace (Data + (zlen (b :: d') - zlen d')) with (Data + Z.of_nat 1) by (unfold zlen; cbn [length]; lia).
    exact H.
Qed.

Lemma bytes_firstn : forall (m : mem) a (l : list Z) n, bytes_at bsegs m a (gz_bytes l) ->
  bytes_at bsegs m a (gz_bytes (firstn n l)).
Proof.
  intros m a l n H. rewrite <- (firstn_skipn n l) in H. unfold gz_bytes in H. rewrite map_app in H.
  apply bytes_at_app in H as [H _]. exact H.
Qed.

Lemma rw_C1_of : forall (m : mem) a b, bytes_at bsegs m a [b] -> wr_at bsegs m a 1 -> rw_cells bsegs m a [C1 b].
Proof.
  intros m a b B W. split; [split|].
  - cbn [cells_wf cell_wf]. split; exact I.
  - cbn [cells_bytes cbytes app]. exact B.
  - cbn [cells_size csize Nat.add]. exact W.
Qed.


Lemma bytes_at_addr : forall (m : mem) a a' bs, a = a' -> bytes_at bsegs m a bs -> bytes_at bsegs m a' bs.
Proof. intros m a a' bs E H. subst a'. exact H. Qed.

Lemma stk_eq : forall (m : mem) lo hi lo' hi', stk bsegs m lo hi -> lo = lo' -> hi = hi' -> stk bsegs m lo' hi'.
Proof. intros m lo hi lo' hi' H E1 E2. subst lo' hi'. exact H. Qed.

Lemma Forall_rest : forall (P : Z -> Prop) d, Forall P d -> Forall P (rest_of d).
Proof. intros P [|b d'] H; [exact H | exact (Forall_inv_tail H)]. Qed.

(** The mode cell's 12 shadow bytes (I_alloca's [apois_vsh] for a cell of at most 32 bytes at a 32-aligned [A]): its
    left redzone, the usable granules, the partial one, its right redzone; then zeros up to the old ceiling. *)
Definition mvsh (A S : Z) : list byte :=
  repeat (Z_to_bv 8 0xca) 4 ++ zrun ((apois_P A S - A) / 8) ++ pbytes ((A + S) mod 8) (apois_n A S)
  ++ repeat (Z_to_bv 8 0xcb) 4.

Lemma apois_vsh_split : forall A S c, A mod 32 = 0 -> 1 <= S <= 32 ->
  apois_vsh A S c = mvsh A S ++ zrun ((c - (A + 64)) / 8) /\ vsh_okP (mvsh A S).
Proof.
  intros A S c HA HS.
  assert (R : apois_R A S = A + 32) by (unfold apois_R; Z.div_mod_to_equations; lia).
  split.
  - unfold apois_vsh, mvsh. rewrite R, <- !app_assoc. replace (A + 32 + 32) with (A + 64) by lia. reflexivity.
  - split.
    + unfold mvsh, zrun. rewrite !length_app, !repeat_length, pbytes_len. unfold apois_n. rewrite R.
      unfold apois_P. Z.div_mod_to_equations. lia.
    + unfold mvsh. cbn [List.hd repeat app]. rewrite Z_to_bv_small by (unfold bv_modulus; cbn; lia). discriminate.
Qed.

(* ------------------------------------------------------------------------- *)
(* The frame at close's return, in pieces                                    *)
(* ------------------------------------------------------------------------- *)

Lemma rwc_cons : forall (m : mem) A c cs,
  rw_cells bsegs m A (c :: cs) -> rw_cells bsegs m A [c] /\ rw_cells bsegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply (proj1 (rw_cells_app m A [c] cs)) in H.
  cbn [cells_size] in H. rewrite Nat.add_0_r in H. exact H.
Qed.

Lemma rwc_join : forall (m : mem) A c cs,
  rw_cells bsegs m A [c] -> rw_cells bsegs m (A + Z.of_nat (csize c)) cs -> rw_cells bsegs m A (c :: cs).
Proof.
  intros m A c cs H1 H2. change (c :: cs) with ([c] ++ cs). apply (proj2 (rw_cells_app m A [c] cs)).
  cbn [cells_size]. rewrite Nat.add_0_r. split; assumption.
Qed.

Lemma rwc_addr : forall (m : mem) A A' cs, A = A' -> rw_cells bsegs m A cs -> rw_cells bsegs m A' cs.
Proof. intros m A A' cs E H. subst A'. exact H. Qed.

(** The frame's first 48 bytes at close's return (all junk on the both image: the prologue has stored f at +48,
    the name at +64, the shadow base at +80 and f at +120 only), in the six 8-byte pieces the mode cell's stores
    (+24, +32, +40) and the loop's cell (+8) need. *)
Lemma hcl_split48 : forall (m : mem) sp1 ja,
  rw_cells bsegs m sp1 [CB 48 ja] ->
  exists j0 j8 j16 j24 j32 j40,
    rw_cells bsegs m sp1 [CB 8 j0] /\ rw_cells bsegs m (sp1 + 8) [CB 8 j8] /\ rw_cells bsegs m (sp1 + 16) [CB 8 j16]
    /\ rw_cells bsegs m (sp1 + 24) [CB 8 j24] /\ rw_cells bsegs m (sp1 + 32) [CB 8 j32]
    /\ rw_cells bsegs m (sp1 + 40) [CB 8 j40].
Proof.
  intros m sp1 ja H.
  pose proof (rw_cells_split_CB bsegs m sp1 [] 48 ja [] [8; 8; 8; 8; 8; 8]%nat H eq_refl) as S.
  cbn [app mk_CB_cells] in S.
  do 6 eexists.
  apply rwc_cons in S as [C0 S]. apply rwc_cons in S as [C1 S]. apply rwc_cons in S as [C2 S].
  apply rwc_cons in S as [C3 S]. apply rwc_cons in S as [C4 S]. apply rwc_cons in S as [C5 _].
  cbn [csize] in *.
  split; [exact C0|].
  split; [eapply rwc_addr; [| exact C1]; lia|]. split; [eapply rwc_addr; [| exact C2]; lia|].
  split; [eapply rwc_addr; [| exact C3]; lia|]. split; [eapply rwc_addr; [| exact C4]; lia|].
  eapply rwc_addr; [| exact C5]; lia.
Qed.

(** hcellsP_j's frame run (HarnessAfterP's [hframeP_j]) from its thirteen pieces. *)
Lemma hj_frame_join : forall (m : mem) sp1 f j0 j16 j1 (c8 c72 : cell),
  csize c8 = 8%nat -> csize c72 = 8%nat ->
  rw_cells bsegs m sp1 [CB 8 j0] -> rw_cells bsegs m (sp1 + 8) [c8] -> rw_cells bsegs m (sp1 + 16) [CB 8 j16] ->
  rw_cells bsegs m (sp1 + 24) [C8 (wz (f + 128))] -> rw_cells bsegs m (sp1 + 32) [C8 (wz sp1)] ->
  rw_cells bsegs m (sp1 + 40) [C8 (wz f)] -> rw_cells bsegs m (sp1 + 48) [C8 (wz f)] ->
  rw_cells bsegs m (sp1 + 56) [C8 (wz (f + 64))] -> rw_cells bsegs m (sp1 + 64) [C8 (wz (f + 32))] ->
  rw_cells bsegs m (sp1 + 72) [c72] -> rw_cells bsegs m (sp1 + 80) [C8 (wz 2147450880)] ->
  rw_cells bsegs m (sp1 + 88) [CB 32 j1] -> rw_cells bsegs m (sp1 + 120) [C8 (wz f)] ->
  rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 c8 c72).
Proof.
  intros m sp1 f j0 j16 j1 c8 c72 S8 S72 H0 H8 H16 H24 H32 H40 H48 H56 H64 H72 H80 H88 H120.
  unfold hframeP_j.
  apply rwc_join; [exact H0|]. cbn [csize].
  apply rwc_join; [eapply rwc_addr; [| exact H8]; lia|]. rewrite S8.
  apply rwc_join; [eapply rwc_addr; [| exact H16]; lia|]. cbn [csize].
  apply rwc_join; [eapply rwc_addr; [| exact H24]; lia|]. cbn [csize].
  apply rwc_join; [eapply rwc_addr; [| exact H32]; lia|]. cbn [csize].
  apply rwc_join; [eapply rwc_addr; [| exact H40]; lia|]. cbn [csize].
  apply rwc_join; [eapply rwc_addr; [| exact H48]; lia|]. cbn [csize].
  apply rwc_join; [eapply rwc_addr; [| exact H56]; lia|]. cbn [csize].
  apply rwc_join; [eapply rwc_addr; [| exact H64]; lia|]. cbn [csize].
  apply rwc_join; [eapply rwc_addr; [| exact H72]; lia|]. rewrite S72.
  apply rwc_join; [eapply rwc_addr; [| exact H80]; lia|]. cbn [csize].
  apply rwc_join; [eapply rwc_addr; [| exact H88]; lia|]. cbn [csize].
  eapply rwc_addr; [| exact H120]; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The machine from close's return to __asan_alloca_poison                   *)
(* ------------------------------------------------------------------------- *)

(** [hwp_mode0] / [hwp_mode1] in one statement: the cell's size, the input after the mode byte and its start. *)
Lemma hwp_modeU : forall (sp1 usp f lo Data : Z) (d : list Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem)
    (j24 j32 j40 j56 : list byte),
  0 < f -> f + 256 <= sp1 -> sp1 mod 32 = 0 -> sp1 + 128 <= usp -> usp < 2 ^ 47 -> 0x7fff7f800000 <= lo ->
  lo + 4096 <= sp1 -> stk bsegs m lo sp1 ->
  bytes_at bsegs m Data (gz_bytes d) -> Forall (fun x => 0 <= x < 256) d -> (0 < zlen d -> acc bsegs m Data (zlen d)) ->
  zlen d < 2 ^ 31 -> 0 < Data -> Data + zlen d <= lo ->
  rw_cells bsegs m (sp1 + 80) [C8 (wz 2147450880)] ->
  rw_cells bsegs m (sp1 + 24) [CB 8 j24] -> rw_cells bsegs m (sp1 + 32) [CB 8 j32] ->
  rw_cells bsegs m (sp1 + 40) [CB 8 j40] -> rw_cells bsegs m (sp1 + 56) [CB 8 j56] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz HW_RA_AP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 + -64)) (wz (msz_of d))
             a2 a3 a4 a5 a6 a7 (wz (sp1 + -96)) s3 (wz Data) (wz (zlen (rest_of d)))
             (wz (sp1 + -64)) (wz (msz_of d)) s8 (wz (dp_of Data d)) s10 s11 t3 t4 t5 t6 F fc
             HW_ALLOCA_POISON m'
      /\ munch [(sp1 + -4096, sp1); (sp1 + 24, sp1 + 48); (sp1 + 56, sp1 + 64)] m m' /\ wmono bsegs m m'
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp1 + -4096)
      /\ rw_cells bsegs m' (sp1 + -4096) [C8 (wz 0); CB 4088 jp]
      /\ rw_cells bsegs m' (sp1 + 24) [C8 (wz (f + 128))] /\ rw_cells bsegs m' (sp1 + 32) [C8 (wz sp1)]
      /\ rw_cells bsegs m' (sp1 + 40) [C8 (wz f)] /\ rw_cells bsegs m' (sp1 + 56) [C8 (wz (f + 64))])
    (MS (mkR (wz HW_RA_CL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz f)
             s3 (wz Data) (wz (zlen d)) (wz f) s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz HW_RA_CL) fc
        None m (seg_rom bsegs)).
Proof.
  intros until j56. intros Hf0 Hfs Hs32 Hsu Hu47 LOS LO ST DATA DRNG ACC DLEN DPOS DLO H80 H24 H32 H40 H56 MI.
  destruct d as [|c0 d'].
  - unfold msz_of, rest_of, dp_of. cbn [dec_mode fst snd v_size zlen length Z.of_nat].
    replace (Data + (0 - 0)) with Data by lia.
    exact (hwp_mode0 sp1 usp f lo gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 (wz Data) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             j24 j32 j40 j56 Hf0 Hfs Hs32 Hsu Hu47 LOS LO ST H24 H32 H40 H56 MI).
  - pose proof (Forall_inv DRNG) as Hc0. cbv beta in Hc0.
    destruct (first_byte m Data c0 d' DATA ACC) as (BY & bsh & SHB0 & SHOK).
    unfold msz_of, rest_of, dp_of. cbn [dec_mode fst snd v_size vla_peek].
    rewrite (msz_land c0 Hc0).
    replace (Data + (zlen (c0 :: d') - zlen d')) with (Data + 1) by (unfold zlen; cbn [length]; lia).
    replace (zlen d') with (zlen (c0 :: d') - 1) by (unfold zlen; cbn [length]; lia).
    exact (hwp_mode1 sp1 usp f lo Data (zlen (c0 :: d')) c0 (Z.land c0 13 + 2) bsh gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6
             a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m j24 j32 j40 j56 Hf0 Hfs Hs32 Hsu Hu47 LOS LO ST
             ltac:(unfold zlen in *; cbn [length] in *; lia) DPOS DLO Hc0 BY eq_refl SHB0 SHOK H80 H24 H32 H40 H56 MI).
Qed.

(* ------------------------------------------------------------------------- *)
(* From close's return to gzopen's entry                                     *)
(* ------------------------------------------------------------------------- *)

Section ModeA.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable cr_of : gz_fn -> Z.
(** The open handle's potential (HarnessDefsP's [hpot]): none before gzopen, none for its fresh handle
    ([pot_fresh], GzAW/GzPotA; at the instance [cr_potw_none] / [pot_fresh_0]). *)
Variable hpot : option (gzst ptr DS IS) -> Z.
Hypothesis HPOTN : hpot None = 0.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis CLSP : law_client_sp client.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis APOIS : alloca_poison_contract RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis MCP : memcpy_icontract RT e_asan_memcpy.
(** The model's zero-initialized cell (GzInst/GzSt's [g_vla_open] at [VZero]): its bytes, no node. *)
Hypothesis VLA_Z : forall v, h_vla_open hops (VZero v) = gret gops (vla_bytes v []).

Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation hworldA_cl := (hworldA_cl addr env frame client cl_live cl_frames cl_push RT).
Local Notation hworldA_j :=
  (hworldA_j addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).

(** gzopen's entry: the world at gzopen's return but for the handle (none yet, no gz call made), the cell's bytes the
    model's [mc] and addressable, the machine at gzopen(f + 32, sp1 - 64) returning to 0x86534 (s10 still the
    caller's: harness patch 05 keeps the handle there after gzopen). *)
Definition hgoA (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word) (rsav : list word)
    (sp1 f Data : Z) (d : list Z) (mc : list Z) (s : St) (cf : config) : Prop :=
  mc = vla_bytes (fst (dec_mode d)) [] /\ Forall (fun x => 0 <= x < 256) d
  /\ exists (vsh : list byte) (m : mem) (Σ : rts RT) (j8 j72 : list byte)
            (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    hworldA_j (CB 8 j8) (CB 8 j72) 0 [] c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ None 0 (dp_of Data d) (rest_of d)
    /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat
    /\ bytes_at bsegs m (sp1 - 64) (gz_bytes mc) /\ acc bsegs m (sp1 - 64) (msz_of d)
    /\ (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) /\ frm0 fc
    /\ ASTA RT Σ (fun _ => True)
         (eq (entry_st (wz HW_RA_GO) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) (wz (sp1 + -64))
                a2 a3 a4 a5 a6 a7 (wz (msz_of d - 1)) (wz (f ≫ 3 + 2147450880)) (wz Data) (wz (zlen (rest_of d)))
                (wz (sp1 + -64)) (wz (msz_of d)) s8 (wz (dp_of Data d)) s10 s11 t3 t4 t5 t6
                F fc HW_GZOPEN m)) cf.

Lemma mode_go : forall (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (tp : word) (rsav : list word)
    (sp1 f : Z) (s : St) (m : mem) (Σ : rts RT) (Data : Z) (d : list Z)
    (gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  hworldA_cl c s0st m00 Σ0 lo usp tp rsav sp1 f (C8 (wz f)) s m Σ Data d ->
  (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) -> frm0 fc ->
  ASTA RT Σ (fun _ => True)
    (eq (MS (mkR (wz HW_RA_CL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz f) (wz (f ≫ 3 + 2147450880)) (wz Data) (wz (zlen d)) (wz f) s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            F (ret_pc (wz HW_RA_CL)) fc None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (h_vla_open hops (VZero (p_mode (dec_plan d)))) s
    (hgoA c s0st m00 Σ0 lo usp gp tp rsav sp1 f Data d) cf.
Proof.
  intros until cf. intros HW (gg & SSP0) FRM HA.
  destruct HW as (E0 & A0 & FR0 & EN & HC & DATA & DRNG & ACC & CLI & DPOS & DLO & DLEN & HSP & S32 & U16 & LOU & UT
                  & F0 & F64 & FLO & FHI & AR & MI & STK & FRS & SP0 & CR & LV & LOW & BFK & BCR & BLV & INC & NFA
                  & VSH0 & CEIL0).
  destruct HC as ((ja & jb' & jc & jd & jb & FRC) & S48 & SAV & LEN & HD & NM & SH & (jw & WH) & (je & ERR) & (ve & ENO)).
  pose proof FRC as FRC0.
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (msz_range d DRNG) as MSZ. pose proof (dp_rest Data d) as (DPR & DPL).
  set (msz := msz_of d) in *. set (rest := rest_of d) in *. set (dp := dp_of Data d) in *.
  unfold FUZZ_STACK_GZ, USTACK_TOP, STACK_WIN in LOU, UT, LOW, FLO, W0.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOB : 0x7fff7f800000 <= lo) by lia.
  assert (FLO' : f + 256 <= lo) by lia.
  assert (EUS : bv_unsigned (wz (sp1 + -96)) = sp1 + -96) by (apply unsigned_lit; lia).
  (* the frame at close's return, in pieces: 48 junk bytes, f at +48, junk at +56, the name at +64, junk at +72,
     the shadow base at +80, junk, f at +120, 0 at +128, the junk up to the saved registers *)
  apply rwc_cons in FRC as [F48 FRC]. apply rwc_cons in FRC as [K48 FRC]. apply rwc_cons in FRC as [K56 FRC].
  apply rwc_cons in FRC as [K64 FRC]. apply rwc_cons in FRC as [K72 FRC]. apply rwc_cons in FRC as [K80 FRC].
  apply rwc_cons in FRC as [K88 FRC]. apply rwc_cons in FRC as [C120 FRC]. apply rwc_cons in FRC as [C128 CJB].
  cbn [csize] in K48, K56, K64, K72, K80, K88, C120, C128, CJB.
  apply (rwc_addr m _ (sp1 + 48)) in K48; [| lia]. apply (rwc_addr m _ (sp1 + 56)) in K56; [| lia].
  apply (rwc_addr m _ (sp1 + 64)) in K64; [| lia]. apply (rwc_addr m _ (sp1 + 72)) in K72; [| lia].
  apply (rwc_addr m _ (sp1 + 80)) in K80; [| lia]. apply (rwc_addr m _ (sp1 + 88)) in K88; [| lia].
  change (wz SHB) with (wz 2147450880) in K80.
  destruct (hcl_split48 m sp1 ja F48) as (j0 & j8 & j16 & j24 & j32 & j40 & K0 & K8 & K16 & K24 & K32 & K40).
  (* the model's step: a pure return *)
  rewrite VLA_Z, GRET.
  (* close's return to __asan_alloca_poison *)
  replace (ret_pc (wz HW_RA_CL)) with (wz HW_RA_CL) in HA by (symmetry; apply ret_pc_even; unfold HW_RA_CL; lia).
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ (fun _ => True) (cfg_model cf));
    [exact mat_stable_true | exact (asta_pin RT Σ _ _ cf HA) | |].
  { intros ms <-. apply (hwp_modeU sp1 usp f lo Data d gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (f ≫ 3 + 2147450880))
                           s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m j24 j32 j40 jb'); try assumption; lia. }
  intros c1 HA1.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & (m1 & jp & -> & MU1 & WM1 & MI1 & ST1 & FR1 & C24 & C32 & C40 & C56) & HA1').
  clear HA1.
  (* the poison's premises *)
  assert (ST96 : stk bsegs m1 lo (sp1 + -96)).
  { pose proof (stk_of_rw_cells bsegs m1 _ _ FR1) as SF. cbn [cells_size csize Nat.add] in SF.
    pose proof (stk_merge bsegs m1 _ (sp1 + -4096) _ ST1 SF ltac:(lia)) as SM.
    destruct (stk_split bsegs m1 lo (sp1 + -96) (sp1 + -4096 + Z.of_nat 4096) SM ltac:(lia)) as [SA _]. exact SA. }
  assert (AR1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(sp1 + -4096, sp1); (sp1 + 24, sp1 + 48); (sp1 + 56, sp1 + 64)] lo AR);
      [rewrite SP0; unfold STACK_WIN; lia | exact MU1 | exact WM1 |].
    apply wclient_cons; [| apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]];
      intros x Hx; left; unfold USTACK_TOP; lia. }
  assert (CE : rt_ceil RT Σ = rt_ceil RT Σ0) by exact (rt_ceil_vsh RT Σ0 Σ VSH0).
  assert (AP : apois_R (sp1 + -64) msz = sp1 + -32) by (unfold apois_R; Z.div_mod_to_equations; lia).
  assert (COK1 : call_ok RT Σ m1 (wz (sp1 + -96)) lo).
  { unfold call_ok. rewrite EUS, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact ST96 |]. split; [lia |]. split; [lia |]. split; [lia |]. Z.div_mod_to_equations. lia. }
  (* the poison *)
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ (fun _ => True) (cfg_model cf) c1 HA1').
  2: { destruct (asta_unpin RT Σ (fun _ => True) (cfg_model cf) _ c1 HA1') as [_ Ho]. exact Ho. }
  eapply cps_conseq; [| intros c0 E; exact E |].
  { eapply (APOIS Σ (pin (fun _ => True) (cfg_model cf))) with (A := sp1 + -64) (S := msz) (lo := lo).
    all: first [ exact (pin_mat_stable _ _ mat_stable_true) | reflexivity | exact AR1 | exact MI1 | exact COK1
               | (rewrite EUS; lia) | (rewrite AP, CE; lia) | (rewrite AP; lia) | (Z.div_mod_to_equations; lia) | lia ]. }
  intros c2 (Σ1 & VS1 & LV1 & FRS1 & SP1 & CR1 & AL1 & HA2).
  eexists Σ1, _. split; [exact HA2 |].
  (* the poison's return: the VLA's base into the last-VLA cell, then __asan_memset of the cell *)
  assert (C128_1 : rw_cells bsegs m1 (sp1 + 128) [C8 (wz 0)]).
  { assert (C128' : rw_cells bsegs m (sp1 + 128) [C8 (wz 0)]) by (eapply rwc_addr; [| exact C128]; lia).
    apply (rw_cells_agree_nw bsegs m m1 _ _ C128'). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. apply MU1. cbn [outside]. split; [lia | split; [lia | split; [lia | exact I]]]. }
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf) _
            (fun ms => exists m2 m3 : mem,
                 rt_after RT Σ1 (bv_unsigned (wz (sp1 + -96))) lo m1 m2
                 /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 + -96))) m1 m2
                 /\ (exists (u0 u1 u2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F2 : bvmap 5 word),
                       ms = entry_st (wz HW_RA_MS) (wz (sp1 + -96)) gp tp u0 u1 u2 (wz usp) (wz sp1) (wz (sp1 + -64))
                              (wz 0) (wz msz) b3 b4 b5 b6 b7 (wz (sp1 + -96)) (wz (f ≫ 3 + 2147450880)) (wz Data)
                              (wz (zlen rest)) (wz (sp1 + -64)) (wz msz) s8 (wz dp) s10 s11
                              u3 u4 u5 u6 F2 fc e_asan_memset m3)
                 /\ munch [(sp1 + 128, sp1 + 136)] m2 m3 /\ wmono bsegs m2 m3 /\ mem_inv bsegs m3
                 /\ rw_cells bsegs m3 (sp1 + 128) [C8 (wz (sp1 + -96))])); [exact mat_stable_true | exact HA2 | |].
  { intros ms (v & m2 & RET & RAF2 & RP2).
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite (ret_pc_even HW_RA_AP) by (unfold HW_RA_AP; lia).
    pose proof RAF2 as (_ & MI2 & _ & _).
    assert (C128_2 : rw_cells bsegs m2 (sp1 + 128) [C8 (wz 0)]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ C128_1). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply RP2. rewrite EUS. left. unfold USTACK_TOP. lia. }
    eapply evt_mono; [apply (hwp_apret sp1 usp msz (zlen rest) gp tp u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7
                               (wz (f ≫ 3 + 2147450880)) (wz Data) s8 (wz dp) s10 s11 u3 u4
                               u5 u6 F2 fc m2); try assumption; unfold zlen in *; lia |].
    intros ms' (m3 & -> & MU3 & WM3 & MI3 & CELL3). exists m2, m3.
    split; [exact RAF2 |]. split; [exact RP2 |].
    split; [exists u0, u1, u2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2; reflexivity |].
    split; [exact MU3 |]. split; [exact WM3 |]. split; [exact MI3 | exact CELL3]. }
  intros c3 HA3.
  destruct (ASTA_unpack RT Σ1 _ _ c3 HA3) as (ms3 & (m2 & m3 & RAF2 & RP2 & (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7
              & u3 & u4 & u5 & u6 & F2 & ->) & MU3 & WM3 & MI3 & CELL3) & HA3'). clear HA3.
  pose proof RAF2 as (AR2 & MI2' & WM2 & ST2). rewrite EUS in ST2, RP2.
  assert (AR3 : ART RT Σ1 m3).
  { apply (ART_of_munch RT AF Σ1 m2 m3 [(sp1 + 128, sp1 + 136)] lo AR2);
      [rewrite SP1, SP0; unfold STACK_WIN; lia | exact MU3 | exact WM3 |].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (CM8 : rt_ceil RT Σ mod 8 = 0) by (unfold rt_ceil; Z.div_mod_to_equations; lia).
  assert (CE1 : rt_ceil RT Σ1 = sp1 + -96).
  { rewrite (apois_ceil RT Σ Σ1 (sp1 + -64) msz VS1); [lia | Z.div_mod_to_equations; lia | lia | rewrite AP, CE; lia
      | exact CM8]. }
  assert (ACC3 : acc bsegs m3 (sp1 + -64) msz).
  { apply (apois_acc RT AF Σ1 m3 (sp1 + -64) msz (rt_ceil RT Σ) (rt_vsh RT Σ) AR3 VS1);
      [rewrite CE1; lia | Z.div_mod_to_equations; lia | lia | lia | rewrite AP, CE; lia]. }
  (* memset's premises *)
  assert (STV3 : stk bsegs m3 lo (sp1 + -96)).
  { apply (stk_transport_disjoint bsegs _ m2 m3 lo (sp1 + -96) ST2 MU3 WM3). cbn [disjoint_from].
    split; [lia | exact I]. }
  assert (WR1 : wr_at bsegs m1 (sp1 + -4096) 4096) by exact (proj2 FR1).
  assert (WRC : wr_at bsegs m3 (sp1 + -64) msz).
  { apply (wr_at_transport bsegs m2 m3 _ _ (wr_at_transport bsegs m1 m2 _ _
             (wr_at_sub m1 (sp1 + -4096) 4096 (sp1 + -64) msz WR1 ltac:(lia) ltac:(lia) ltac:(lia)) WM2) WM3). }
  assert (COK3 : call_ok RT Σ1 m3 (wz (sp1 + -96)) lo).
  { unfold call_ok. rewrite EUS, SP1, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact STV3 |]. split; [lia |]. split; [lia |]. split; [lia |]. Z.div_mod_to_equations. lia. }
  assert (CDST : checked_dst RT Σ1 m3 (wz (sp1 + -96)) (sp1 + -64) msz).
  { split; [intros _; split; [exact ACC3 | right; right; left; rewrite SP1, SP0; unfold STACK_WIN, USTACK_TOP; lia] |].
    split; [intros i Hi; left; rewrite EUS; unfold USTACK_TOP; lia | exact WRC]. }
  (* memset *)
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ (fun _ => True) (cfg_model cf) c3 HA3').
  2: { destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model cf) _ c3 HA3') as [_ Ho]. exact Ho. }
  eapply cps_conseq; [| intros c0 E; exact E |].
  { eapply (MSET Σ1 (pin (fun _ => True) (cfg_model cf))) with (d := sp1 + -64) (n := msz) (c := Z_to_bv 8 0) (lo := lo).
    all: first [ exact (pin_fdfs_only _ _ fdfs_only_true) | exact (pin_mat_stable _ _ mat_stable_true) | reflexivity
               | exact CDST | exact AR3 | exact MI3 | exact COK3 | lia ]. }
  intros c4 HA4.
  eexists Σ1, _. split; [exact HA4 |].
  set (k := kcp (zlen rest) msz).
  (* memset's return to __asan_memcpy of the input's next [k] bytes *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf) _
            (fun ms => exists m4 : mem,
                 rt_after RT Σ1 (bv_unsigned (wz (sp1 + -96))) lo m3 m4
                 /\ rt_pres_ex (rt_live RT Σ1) (rt_frames RT Σ1) (bv_unsigned (wz (sp1 + -96))) (sp1 + -64) msz m3 m4
                 /\ bytes_at bsegs m4 (sp1 + -64) (repeat (Z_to_bv 8 0) (Z.to_nat msz))
                 /\ (exists (w0 w1 w2 e3 e4 e5 e6 e7 w3 w4 w5 w6 : word) (F4 : bvmap 5 word),
                       ms = entry_st (wz HW_RA_CP) (wz (sp1 + -96)) gp tp w0 w1 w2 (wz usp) (wz sp1) (wz (sp1 + -64))
                              (wz dp) (wz k) e3 e4 e5 e6 e7 (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz Data)
                              (wz (zlen rest)) (wz (sp1 + -64)) (wz msz) s8 (wz dp) s10 s11
                              w3 w4 w5 w6 F4 fc e_asan_memcpy m4))); [exact mat_stable_true | exact HA4 | |].
  { intros ms (m4 & RET & RAF4 & RP4 & Z4).
    destruct RET as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F4 & ->).
    rewrite (ret_pc_even HW_RA_MS) by (unfold HW_RA_MS; lia).
    eapply evt_mono; [apply (hwp_msret sp1 usp msz (zlen rest) gp tp w0 w1 w2 (Z_to_bv 64 (sp1 + -64)) e1 e2 e3 e4 e5
                               e6 e7 (wz (sp1 + -96)) (wz (f ≫ 3 + 2147450880)) (wz Data) s8 (wz dp) s10 s11
                               w3 w4 w5 w6 F4 fc m4); unfold zlen in *; lia |].
    intros ms' <-. exists m4. split; [exact RAF4 |]. split; [exact RP4 |]. split; [exact Z4 |].
    exists w0, w1, w2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F4. reflexivity. }
  intros c5 HA5.
  destruct (ASTA_unpack RT Σ1 _ _ c5 HA5) as (ms5 & (m4 & RAF4 & RP4 & Z4 & (w0 & w1 & w2 & e3 & e4 & e5 & e6 & e7
              & w3 & w4 & w5 & w6 & F4 & ->)) & HA5'). clear HA5.
  pose proof RAF4 as (AR4 & MI4 & WM4 & ST4). rewrite EUS in ST4, RP4.
  assert (KR : 0 <= k <= msz - 1 /\ k <= zlen rest)
    by (unfold k, kcp; destruct (Z.ltb_spec (zlen rest) msz); unfold zlen in *; lia).
  (* the input: a client chunk at the close's return, untouched since *)
  assert (EN' := EN). destruct EN' as (_ & _ & _ & ICL & _).
  pose proof Hpush as (P_live & P_frames & _).
  assert (INL : 0 < zlen d -> exists p n, In (p, n) (rt_live RT Σ) /\ p <= Data /\ Data + zlen d <= p + n).
  { intros Z1. destruct (INC Z1) as (p & n & IN & Q1 & Q2). exists p, n. split; [apply ICL; rewrite P_live; exact IN | lia]. }
  assert (KD4 : forall x : word, Data <= bv_unsigned x < Data + zlen d -> m4 x = m x).
  { intros x Hx. destruct (INL ltac:(lia)) as (p & n & IN & Q1 & Q2).
    assert (AC : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 + -96) (bv_unsigned x))
      by (right; right; left; exists p, n; split; [exact IN | lia]).
    rewrite RP4 by (first [rewrite LV1, FRS1; exact AC | lia]).
    rewrite MU3 by (cbn [outside]; split; [lia | exact I]).
    rewrite RP2 by exact AC.
    apply MU1. cbn [outside]. split; [lia | split; [lia | split; [lia | exact I]]]. }
  assert (DATA4 : bytes_at bsegs m4 Data (gz_bytes d)).
  { apply (bytes_at_agree bsegs m m4 Data _ DATA). intros x Hx. apply KD4.
    unfold gz_bytes, zlen in *. rewrite length_map in Hx. lia. }
  set (bs := gz_bytes (firstn (Z.to_nat k) rest)).
  assert (LBS : Z.of_nat (length bs) = k).
  { unfold bs, gz_bytes. rewrite length_map, length_firstn. unfold zlen in KR. lia. }
  assert (BYS : bytes_at bsegs m4 dp bs) by exact (bytes_firstn m4 dp rest _ (bytes_rest m4 Data d DATA4)).
  assert (ACC4 : acc bsegs m4 (sp1 + -64) msz).
  { apply (apois_acc RT AF Σ1 m4 (sp1 + -64) msz (rt_ceil RT Σ) (rt_vsh RT Σ) AR4 VS1);
      [rewrite CE1; lia | Z.div_mod_to_equations; lia | lia | lia | rewrite AP, CE; lia]. }
  assert (WRC4 : wr_at bsegs m4 (sp1 + -64) msz) by exact (wr_at_transport bsegs m3 m4 _ _ WRC WM4).
  assert (CSRC : checked_src RT Σ1 m4 (wz (sp1 + -96)) lo dp k).
  { split; [| left; unfold zlen in *; lia].
    intros Hk. destruct (INL ltac:(unfold zlen in *; lia)) as (p & n & IN & Q1 & Q2).
    assert (IN1 : In (p, n) (rt_live RT Σ1)) by (rewrite LV1; exact IN).
    destruct (af_acc_live RT AF Σ1 m4 p n AR4 IN1) as [_ ACCP].
    split; [apply (acc_sub bsegs m4 p n dp k ACCP); unfold zlen in *; lia|].
    left. exists p, n. split; [exact IN1 | unfold zlen in *; lia]. }
  assert (CDST4 : checked_dst RT Σ1 m4 (wz (sp1 + -96)) (sp1 + -64) k).
  { split; [intros _; split; [apply (acc_sub bsegs m4 _ _ _ _ ACC4); lia
                             | right; right; left; rewrite SP1, SP0; unfold STACK_WIN, USTACK_TOP; lia] |].
    split; [intros i Hi; left; rewrite EUS; unfold USTACK_TOP; lia
           | exact (wr_at_sub m4 (sp1 + -64) msz (sp1 + -64) k WRC4 ltac:(lia) ltac:(lia) ltac:(lia))]. }
  assert (COK4 : call_ok RT Σ1 m4 (wz (sp1 + -96)) lo).
  { unfold call_ok. rewrite EUS, SP1, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact ST4 |]. split; [lia |]. split; [lia |]. split; [lia |]. Z.div_mod_to_equations. lia. }
  (* memcpy *)
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ (fun _ => True) (cfg_model cf) c5 HA5').
  2: { destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model cf) _ c5 HA5') as [_ Ho]. exact Ho. }
  eapply cps_conseq; [| intros c0 E; exact E |].
  { eapply (MCP Σ1 (pin (fun _ => True) (cfg_model cf))) with (d := sp1 + -64) (s := dp) (bs := bs) (lo := lo).
    all: first [ exact (pin_fdfs_only _ _ fdfs_only_true) | exact (pin_mat_stable _ _ mat_stable_true) | reflexivity
               | (rewrite LBS; reflexivity) | exact BYS | (rewrite LBS; exact CSRC) | (rewrite LBS; exact CDST4)
               | exact AR4 | exact MI4 | exact COK4 | (rewrite LBS; unfold zlen in *; lia) | (unfold zlen in *; lia) ]. }
  intros c6 HA6.
  eexists Σ1, _. split; [exact HA6 |].
  set (p := sp1 + -64 + (msz - 1)).
  (* memcpy's return: the cell's last byte's shadow check, the slots +40 / +48, the NUL, gzopen's call *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf) _
            (fun ms => exists (m5 m6 : mem) (a2' : word),
                 rt_after RT Σ1 (bv_unsigned (wz (sp1 + -96))) lo m4 m5
                 /\ rt_pres_ex (rt_live RT Σ1) (rt_frames RT Σ1) (bv_unsigned (wz (sp1 + -96))) (sp1 + -64)
                      (Z.of_nat (length bs)) m4 m5
                 /\ bytes_at bsegs m5 (sp1 + -64) bs
                 /\ (exists (x0 x1 x2 g3 g4 g5 g6 g7 x3 x4 x5 x6 : word) (F6 : bvmap 5 word),
                       ms = entry_st (wz HW_RA_GO) (wz (sp1 + -96)) gp tp x0 x1 x2 (wz usp) (wz sp1) (wz (f + 32))
                              (wz (sp1 + -64)) a2' g3 g4 g5 g6 g7 (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz Data)
                              (wz (zlen rest)) (wz (sp1 + -64)) (wz msz) s8 (wz dp) s10 s11
                              x3 x4 x5 x6 F6 fc HW_GZOPEN m6)
                 /\ munch [(p, p + 1)] m5 m6 /\ wmono bsegs m5 m6 /\ mem_inv bsegs m6
                 /\ rw_cells bsegs m6 p [C1 (Z_to_bv 8 0)])); [exact mat_stable_true | exact HA6 | |].
  { intros ms (m5 & RET & RAF5 & RP5 & BY5).
    destruct RET as (x0 & x1 & x2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & x3 & x4 & x5 & x6 & F6 & ->).
    rewrite (ret_pc_even HW_RA_CP) by (unfold HW_RA_CP; lia).
    pose proof RAF5 as (AR5 & MI5 & WM5 & ST5).
    pose proof RP5 as RP5'. rewrite EUS in RP5'.
    assert (ACC5 : acc bsegs m5 (sp1 + -64) msz).
    { apply (apois_acc RT AF Σ1 m5 (sp1 + -64) msz (rt_ceil RT Σ) (rt_vsh RT Σ) AR5 VS1);
        [rewrite CE1; lia | Z.div_mod_to_equations; lia | lia | lia | rewrite AP, CE; lia]. }
    destruct (ACC5 (msz - 1) ltac:(lia)) as (kb & KB & KBOK).
    (* the frame above sp1, but the stores so far *)
    assert (KF5 : forall x : word, sp1 <= bv_unsigned x < 2 ^ 47 -> ~ (sp1 + 24 <= bv_unsigned x < sp1 + 48) ->
                    ~ (sp1 + 56 <= bv_unsigned x < sp1 + 64) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m5 x = m x).
    { intros x H1 H2 H3 H4.
      rewrite RP5' by (first [left; unfold USTACK_TOP; lia | lia]).
      rewrite RP4 by (first [left; unfold USTACK_TOP; lia | lia]).
      rewrite MU3 by (cbn [outside]; split; [lia | exact I]).
      rewrite RP2 by (left; unfold USTACK_TOP; lia).
      apply MU1. cbn [outside]. split; [lia | split; [lia | split; [lia | exact I]]]. }
    (* the both image reads the shadow base (+80) and the name (+64) back from the frame here *)
    assert (K80_5 : rw_cells bsegs m5 (sp1 + 80) [C8 (wz 2147450880)]).
    { apply (rw_cells_agree_nw bsegs m m5 _ _ K80). intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply KF5; lia. }
    assert (K64_5 : rw_cells bsegs m5 (sp1 + 64) [C8 (wz (f + 32))]).
    { apply (rw_cells_agree_nw bsegs m m5 _ _ K64). intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply KF5; lia. }
    (* the zero memset left at the cell's last byte, past the copy *)
    assert (BYP : bytes_at bsegs m5 p [Z_to_bv 8 0]).
    { pose proof (bytes_at_nth1 bsegs m4 (sp1 + -64) _ (Z.to_nat (msz - 1)) (Z_to_bv 8 0) Z4
                    ltac:(apply nth_error_repeat; lia)) as B4.
      replace (sp1 + -64 + Z.of_nat (Z.to_nat (msz - 1))) with p in B4 by (unfold p; lia).
      apply (bytes_at_agree bsegs m4 m5 p _ B4). intros x Hx. cbn [length] in Hx.
      apply RP5'; [left; unfold USTACK_TOP; lia | unfold p in Hx; lia]. }
    assert (WRP : wr_at bsegs m5 p 1).
    { exact (wr_at_sub m5 (sp1 + -64) msz p 1 (wr_at_transport bsegs m4 m5 _ _ WRC4 WM5) ltac:(unfold p; lia)
               ltac:(unfold p; lia) ltac:(lia)). }
    eapply evt_mono; [apply (hwp_cpret sp1 usp f msz (zlen rest) p kb (Z_to_bv 8 0) gp tp x0 x1 x2 (Z_to_bv 64 (sp1 + -64))
                               g1 g2 g3 g4 g5 g6 g7 (wz (f ≫ 3 + 2147450880)) (wz Data) s8 (wz dp) s10 s11
                               x3 x4 x5 x6 F6 fc m5);
                      first [ exact KB | exact KBOK | exact K80_5 | exact K64_5 | exact (rw_C1_of m5 p _ BYP WRP)
                            | exact MI5 | reflexivity | lia ] |].
    intros ms' (m6 & a2' & -> & MU6 & WM6 & MI6 & CP). exists m5, m6, a2'.
    split; [exact RAF5 |]. split; [exact RP5 |]. split; [exact BY5 |].
    split; [exists x0, x1, x2, g3, g4, g5, g6, g7, x3, x4, x5, x6, F6; reflexivity |].
    split; [exact MU6 |]. split; [exact WM6 |]. split; [exact MI6 | exact CP]. }
  intros c7 HA7.
  destruct (ASTA_unpack RT Σ1 _ _ c7 HA7) as (ms7 & (m5 & m6 & a2' & RAF5 & RP5 & BY5 & (x0 & x1 & x2 & g3 & g4 & g5
              & g6 & g7 & x3 & x4 & x5 & x6 & F6 & ->) & MU6 & WM6 & MI6 & CP) & HA7'). clear HA7.
  destruct (asta_unpin RT Σ1 _ _ _ c7 HA7') as [HA7'' _].
  pose proof RAF5 as (AR5 & MI5 & WM5 & ST5). rewrite EUS in ST5. pose proof RP5 as RP5'. rewrite EUS in RP5'.
  (* client memory at the close's return, outside the stretch's writes, is unchanged *)
  assert (AG6 : forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 + -96) (bv_unsigned x) ->
                  ~ (sp1 + -4096 <= bv_unsigned x < sp1) -> ~ (sp1 + 24 <= bv_unsigned x < sp1 + 48) ->
                  ~ (sp1 + 56 <= bv_unsigned x < sp1 + 64) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m6 x = m x).
  { intros x Hc H1 H2 H3 H4.
    assert (Hc1 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp1 + -96) (bv_unsigned x)) by (rewrite LV1, FRS1; exact Hc).
    rewrite MU6 by (cbn [outside]; split; [unfold p; lia | exact I]).
    rewrite RP5' by (first [exact Hc1 | lia]).
    rewrite RP4 by (first [exact Hc1 | lia]).
    rewrite MU3 by (cbn [outside]; split; [lia | exact I]).
    rewrite RP2 by exact Hc.
    apply MU1. cbn [outside]. split; [lia | split; [lia | split; [lia | exact I]]]. }
  (* the stores since m1 and m3 *)
  assert (KS1 : forall x : word, sp1 <= bv_unsigned x < 2 ^ 47 ->
                  ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m6 x = m1 x).
  { intros x H1 H3.
    assert (Hc1 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp1 + -96) (bv_unsigned x)) by (left; unfold USTACK_TOP; lia).
    rewrite MU6 by (cbn [outside]; split; [unfold p; lia | exact I]).
    rewrite RP5' by (first [exact Hc1 | lia]). rewrite RP4 by (first [exact Hc1 | lia]).
    rewrite MU3 by (cbn [outside]; split; [lia | exact I]).
    apply RP2. left. unfold USTACK_TOP. lia. }
  assert (KS3 : forall x : word, sp1 <= bv_unsigned x < 2 ^ 47 -> m6 x = m3 x).
  { intros x H1.
    assert (Hc1 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp1 + -96) (bv_unsigned x)) by (left; unfold USTACK_TOP; lia).
    rewrite MU6 by (cbn [outside]; split; [unfold p; lia | exact I]).
    rewrite RP5' by (first [exact Hc1 | lia]). apply RP4; [exact Hc1 | lia]. }
  assert (FFR : forall x, f <= x < f + 248 -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 + -96) x).
  { intros x Hx. right; right; right; left. exists f, 2%nat. split; [rewrite FRS; left; reflexivity|].
    change (fs_size 2) with 256. lia. }
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SHL : f / 8 + 2147450880 + 32 <= lo) by (Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  (* hcellsP_j's frame run: the cells +8 and +72 are still the junk of close's return *)
  assert (C120' : rw_cells bsegs m (sp1 + 120) [C8 (wz f)]) by (eapply rwc_addr; [| exact C120]; lia).
  assert (FRJ : rw_cells bsegs m6 sp1 (hframeP_j sp1 f j0 j16 jd (CB 8 j8) (CB 8 jc))).
  { apply hj_frame_join; [reflexivity | reflexivity | | | | | | | | | | | | | ].
    - apply (rw_cells_agree_nw bsegs m m6 _ _ K0). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m m6 _ _ K8). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m m6 _ _ K16). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m1 m6 _ _ C24). intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply KS1; lia.
    - apply (rw_cells_agree_nw bsegs m1 m6 _ _ C32). intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply KS1; lia.
    - apply (rw_cells_agree_nw bsegs m1 m6 _ _ C40). intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply KS1; lia.
    - apply (rw_cells_agree_nw bsegs m m6 _ _ K48). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m1 m6 _ _ C56). intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply KS1; lia.
    - apply (rw_cells_agree_nw bsegs m m6 _ _ K64). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m m6 _ _ K72). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m m6 _ _ K80). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m m6 _ _ K88). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m m6 _ _ C120'). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia]. }
  (* the stack from the VLA's base to sp1, writable since the probe *)
  assert (WV6 : wr_at bsegs m6 (sp1 - 96) 96).
  { pose proof (wr_at_sub m1 (sp1 + -4096) 4096 (sp1 - 96) 96 WR1 ltac:(lia) ltac:(lia) ltac:(lia)) as W.
    exact (wr_at_transport bsegs m5 m6 _ _ (wr_at_transport bsegs m4 m5 _ _ (wr_at_transport bsegs m3 m4 _ _
             (wr_at_transport bsegs m2 m3 _ _ (wr_at_transport bsegs m1 m2 _ _ W WM2) WM3) WM4) WM5) WM6). }
  assert (VLA6 : exists jv, rw_cells bsegs m6 (sp1 - 96) [CB 96 jv]).
  { pose proof (wr_at_stk m6 (sp1 - 96) 96 WV6) as SV.
    destruct (stk_carve bsegs m6 (sp1 - 96) (sp1 - 96 + 96) 96 SV ltac:(lia)) as [_ (jv & JV)].
    exists jv. eapply rwc_addr; [| exact JV]. lia. }
  (* hcellsP_rest *)
  assert (HREST : hcellsP_rest m6 usp sp1 f rsav).
  { refine (conj _ (conj _ (conj _ (conj LEN (conj _ (conj _ (conj _ (conj VLA6 (conj _ (conj _ _)))))))))).
    - exists (sp1 + -96). split.
      + apply (rw_cells_agree_nw bsegs m3 m6 _ _ CELL3). intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply KS3; lia.
      + unfold vb_okP, FUZZ_STACK_GZ. split; [Z.div_mod_to_equations; lia | lia].
    - exists jb. assert (CJB' : rw_cells bsegs m (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb]).
      { replace (usp - 104 - (sp1 + 136)) with (usp + -104 - (sp1 + 136)) by lia. eapply rwc_addr; [| exact CJB]; lia. }
      apply (rw_cells_agree_nw bsegs m m6 _ _ CJB'). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia].
    - assert (SAV' : rw_cells bsegs m (usp - 104) (map C8 rsav)) by (eapply rwc_addr; [| exact SAV]; lia).
      apply (rw_cells_agree_nw bsegs m m6 _ _ SAV'). intros x Hx. rewrite hwa_size_map_C8, LEN in Hx.
      apply AG6; [left; unfold USTACK_TOP; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m m6 _ _ HD). intros x Hx. unfold hw_hd in Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [apply FFR; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m m6 _ _ NM). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [apply FFR; lia | lia | lia | lia | lia].
    - apply (rw_cells_agree_nw bsegs m m6 _ _ SH). intros x Hx. unfold hw_sh in Hx. cbn [cells_size csize Nat.add] in Hx.
      rewrite E3 in Hx. apply AG6; [| lia | lia | lia | lia].
      right; right; right; right. exists f, 2%nat. split; [rewrite FRS; left; reflexivity|].
      change (fs_size 2) with 256. rewrite (shad_add f 256) by (Z.div_mod_to_equations; lia). unfold shad, SHB.
      change (256 / 8) with 32. lia.
    - exists jw. apply (rw_cells_agree_nw bsegs m m6 _ _ WH). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [apply FFR; lia | lia | lia | lia | lia].
    - exists je. apply (rw_cells_agree_nw bsegs m m6 _ _ ERR). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [apply FFR; lia | lia | lia | lia | lia].
    - exists ve. apply (rw_cells_agree_nw bsegs m m6 _ _ ENO). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AG6; [right; left; apply client_static_intro; unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia | | | |];
        unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia. }
  (* the input after the mode byte *)
  assert (KD6 : forall x : word, Data <= bv_unsigned x < Data + zlen d -> m6 x = m x).
  { intros x Hx. destruct (INL ltac:(lia)) as (p0 & n0 & IN & Q1 & Q2).
    apply AG6; [right; right; left; exists p0, n0; split; [exact IN | lia] | lia | lia | lia | lia]. }
  assert (DATA6 : bytes_at bsegs m6 Data (gz_bytes d)).
  { apply (bytes_at_agree bsegs m m6 Data _ DATA). intros x Hx. apply KD6. unfold gz_bytes, zlen in *.
    rewrite length_map in Hx. lia. }
  assert (AR6 : ART RT Σ1 m6).
  { apply (ART_of_munch RT AF Σ1 m5 m6 [(p, p + 1)] lo AR5);
      [rewrite SP1, SP0; unfold STACK_WIN; lia | exact MU6 | exact WM6 |].
    apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP, p in *; lia. }
  assert (ST6 : stk bsegs m6 lo (sp1 - 96)).
  { replace (sp1 - 96) with (sp1 + -96) by lia.
    apply (stk_transport_disjoint bsegs _ m5 m6 lo (sp1 + -96) ST5 MU6 WM6). cbn [disjoint_from].
    split; [unfold p; lia | exact I]. }
  (* env and the frame at the entry's sp, across the stretch (law_A_keep at the close's return) *)
  pose proof Hlaws as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & _ & _ & _).
  pose proof Hpush as (Q_live & Q_frames & Q_envin & Q_envout & _).
  pose proof EN as (ENV & TP & OWN & ICL' & IFR & LENO).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (EUSP : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  assert (EUV : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (STKu : stk bsegs m sp1 usp).
  { pose proof (stk_of_rw_cells bsegs m _ _ FRC0) as S1. pose proof (stk_of_rw_cells bsegs m _ _ SAV) as S5.
    cbn [cells_size csize] in S1. rewrite hwa_size_map_C8, LEN in S5.
    apply (stk_merge bsegs m _ (usp - 104) _); [eapply stk_eq; [exact S1 | lia | lia] | eapply stk_eq; [exact S5 | lia | lia]
      | lia]. }
  assert (ENu : env c s m [] (wz usp) tp lo).
  { apply (L_pop c s m [] (wz usp) (wz sp1) tp lo s0st m00 [] (Q_envout c (f, 2%nat) s m [] (wz sp1) tp lo ENV) (proj1 E0));
      rewrite ?EUSP, ?EUU; [lia | exact STKu]. }
  assert (EAu : envA Σ c s m [] (wz usp) tp lo).
  { refine (conj ENu (conj TP (conj (Forall_nil _) (conj _ (conj _ _))))).
    - rewrite Q_live in ICL'. exact ICL'.
    - intros e He. apply IFR. rewrite Q_frames. right. exact He.
    - rewrite Q_live in LENO. exact LENO. }
  assert (KEEP : forall a : word, aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                   aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                   outside (fp_of addr []) (bv_unsigned a) -> m6 a = m a).
  { intros a H0 H1 _. rewrite EUU in H0, H1.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo (bv_unsigned a) A0 LOW (fun e H => H) (fun e H => H) H0) as [Ha|Ha];
      (apply AG6; [apply (aclient_sp_le _ _ usp (sp1 + -96)); [exact H1 | lia] | lia | lia | lia | lia]). }
  assert (WM06 : wmono bsegs m m6)
    by exact (wmono_trans bsegs _ _ _ (wmono_trans bsegs _ _ _ (wmono_trans bsegs _ _ _ (wmono_trans bsegs _ _ _
                (wmono_trans bsegs _ _ _ WM1 WM2) WM3) WM4) WM5) WM6).
  assert (STU6 : stk bsegs m6 lo usp).
  { pose proof (stk_of_rw_cells bsegs m6 _ _ FRJ) as SF. unfold hframeP_j in SF. cbn [cells_size csize Nat.add] in SF.
    pose proof (hwa_rest_stk m6 usp sp1 f rsav HREST ltac:(eapply stk_eq; [exact SF | lia | lia]) ltac:(lia) ltac:(lia))
      as SR.
    exact (stk_merge bsegs m6 _ (sp1 - 96) _ ST6 SR ltac:(lia)). }
  destruct (LAWK Σ0 Σ c s0st m00 [] (wz usp) tp lo s m m6 [] (wz usp) E0 A0 (Z.le_refl _) EAu AR KEEP WM06 MI6
              ltac:(rewrite EUU; exact STU6)) as [ENu6 FRu6].
  assert (FR' : frame c s0st s m00 m6 (wz usp) ERRNO_IV)
    by exact (L_trans c s0st s s m00 m m6 (wz usp) ERRNO_IV FR0
                (L_mono c s s m m6 (wz usp) (wz usp) [] ERRNO_IV FRu6 (Z.le_refl _) (fun _ _ => I))).
  assert (ENp6 : env (cl_push c (f, 2%nat)) s m6 [] (wz (sp1 - 96)) tp lo).
  { apply (Q_envin c (f, 2%nat) s m6 [] (wz (sp1 - 96)) tp lo); [| cbn [fst snd]; change (fs_size 2) with 256; lia
      | constructor | exact (proj2 (af_frames_align RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)))].
    apply (L_push c s m6 m6 [] (wz usp) (wz (sp1 - 96)) tp lo ENu6);
      [rewrite EUV, EUU; lia | apply munch_refl | apply wmono_refl | exact MI6]. }
  assert (EN6 : envA Σ1 (cl_push c (f, 2%nat)) s m6 (GzContracts.owned dblocks iblocks None) (wz (sp1 - 96)) tp lo).
  { refine (conj ENp6 (conj TP (conj (Forall_nil _) (conj _ (conj _ _))))).
    - rewrite LV1. exact ICL'.
    - rewrite FRS1. exact IFR.
    - rewrite LV1. exact LENO. }
  (* the runtime's stack shadow: the mode cell's 12 bytes over the zeros down to sp1 *)
  destruct (apois_vsh_split (sp1 + -64) msz (rt_ceil RT Σ) ltac:(Z.div_mod_to_equations; lia) ltac:(lia)) as (AVS & VOK).
  assert (VSH6 : rt_vsh RT Σ1 = mvsh (sp1 + -64) msz ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0).
  { rewrite VS1, AVS, CE, VSH0, <- app_assoc. replace (sp1 + -64 + 64) with sp1 by lia. reflexivity. }
  (* the cell's bytes: the copy, the zeros after it, the NUL *)
  assert (MCE : vla_bytes (p_mode (dec_plan d)) [] =
                  firstn (Z.to_nat k) rest ++ repeat 0 (Z.to_nat (msz - 1 - k)) ++ [0]).
  { rewrite p_mode_dec_plan, mode_cell_of. exact (vla_bytes_zero msz rest ltac:(lia)). }
  assert (CELL6 : bytes_at bsegs m6 (sp1 - 64) (gz_bytes (vla_bytes (p_mode (dec_plan d)) []))).
  { rewrite MCE. unfold gz_bytes. rewrite !map_app, map_repeat. fold (gz_bytes (firstn (Z.to_nat k) rest)). fold bs.
    apply (bytes_at_addr m6 (sp1 + -64)); [lia|].
    apply bytes_at_app. split.
    - apply (bytes_at_agree bsegs m5 m6 _ _ BY5). intros x Hx. apply MU6. cbn [outside].
      split; [unfold p; lia | exact I].
    - apply bytes_at_app. split.
      + pose proof Z4 as Z4'.
        replace (Z.to_nat msz) with (Z.to_nat k + (Z.to_nat (msz - 1 - k) + 1))%nat in Z4' by lia.
        rewrite !repeat_app in Z4'. apply bytes_at_app in Z4' as [_ Z4']. apply bytes_at_app in Z4' as [Z4' _].
        rewrite repeat_length in Z4'.
        apply (bytes_at_addr m6 (sp1 + -64 + Z.of_nat (Z.to_nat k))); [lia|].
        apply (bytes_at_agree bsegs m4 m6 _ _ Z4'). intros x Hx. rewrite repeat_length in Hx.
        rewrite MU6 by (cbn [outside]; split; [unfold p in *; lia | exact I]).
        apply RP5'; [left; unfold USTACK_TOP; lia | lia].
      + pose proof (rw_cells_bytes m6 _ _ CP) as BP. cbn [cells_bytes cbytes app] in BP.
        apply (bytes_at_addr m6 p); [rewrite repeat_length; unfold p; lia | exact BP]. }
  assert (ACC6 : acc bsegs m6 (sp1 - 64) msz).
  { replace (sp1 - 64) with (sp1 + -64) by lia.
    apply (apois_acc RT AF Σ1 m6 (sp1 + -64) msz (rt_ceil RT Σ) (rt_vsh RT Σ) AR6 VS1);
      [rewrite CE1; lia | Z.div_mod_to_equations; lia | lia | lia | rewrite AP, CE; lia]. }
  (* the stack guard's cell: a client static, which the runtime calls keep *)
  assert (SSP6 : ro_cells bsegs m6 D_iface.SSP_GUARD [C8 gg]).
  { apply (ro_cells_agree bsegs m m6 _ _ SSP0). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AG6; [right; left; apply client_static_intro; unfold D_iface.SSP_GUARD in *; lia | | | |];
      unfold D_iface.SSP_GUARD in *; lia. }
  (* gzopen's entry *)
  split; [rewrite p_mode_dec_plan; reflexivity |].
  split; [exact DRNG |].
  change (rest_of d) with rest. change (dp_of Data d) with dp. change (msz_of d) with msz.
  exists (mvsh (sp1 + -64) msz), m6, Σ1, j8, jc, x0, x1, x2, a2', g3, g4, g5, g6, g7, s8, s10, s11, x3, x4, x5, x6, F6, fc.
  split; [| split; [rewrite LV1; exact LV | split; [exact CELL6 | split; [exact ACC6
    | split; [exists gg; exact SSP6 | split; [exact FRM | exact HA7'']]]]]].
  unfold hworldA_j, hworldA_c.
  split; [exact E0 |]. split; [exact A0 |]. split; [exact FR' |]. split; [exact EN6 |].
  split; [split; [reflexivity | intros g Hg; discriminate Hg] |].
  split; [intros g Hg; discriminate Hg |]. split; [intros g Hg; discriminate Hg |].
  split; [split; [exists j0, j16, jd; exact FRJ | exact HREST] |].
  split; [exact (bytes_rest m6 Data d DATA6) |].
  split; [exact (Forall_rest _ d DRNG) |].
  split.
  { intros Z1. destruct (INL ltac:(lia)) as (p0 & n0 & IN & Q1 & Q2).
    destruct (af_acc_live RT AF Σ1 m6 p0 n0 AR6 ltac:(rewrite LV1; exact IN)) as [_ AC].
    exact (acc_sub bsegs m6 p0 n0 dp (zlen rest) AC ltac:(lia) ltac:(lia)). }
  split.
  { apply (L_csub _ s (wz (sp1 - 96)) Data (zlen d)); [| lia | lia | lia].
    apply (CLSP _ s (wz sp1) (wz (sp1 - 96)) Data (zlen d) CLI). rewrite EUSP, EUV. lia. }
  split; [lia |]. split; [lia |]. split; [lia |].
  split; [exact HSP |]. split; [exact S32 |]. split; [exact U16 |].
  split; [unfold FUZZ_STACK_GZ; lia |]. split; [unfold USTACK_TOP; lia |].
  split; [exact F0 |]. split; [exact F64 |]. split; [unfold STACK_WIN; lia |]. split; [exact FHI |].
  split; [exact AR6 |]. split; [exact MI6 |]. split; [exact ST6 |].
  split; [rewrite FRS1; exact FRS |]. split; [rewrite SP1; exact SP0 |].
  split; [cbn [length]; lia |].
  split; [cbn [map fold_right]; rewrite CR1, HPOTN; lia |].
  split; [rewrite LV1; unfold live_used; lia |].
  split; [unfold STACK_WIN; lia |]. split; [exact BFK |]. split; [exact BCR |]. split; [exact BLV |].
  split.
  { intros Z1. destruct (INC ltac:(lia)) as (p0 & n0 & IN & Q1 & Q2). exists p0, n0. split; [exact IN | lia]. }
  split; [exact NFA |]. split; [exact VSH6 |]. split; [exact VOK |]. split; [lia | exact sz_ok_none].
Qed.

(* ------------------------------------------------------------------------- *)
(* gzopen's return                                                           *)
(* ------------------------------------------------------------------------- *)

(** HarnessKitB's [hcells_afterA] for [hcellsP_j]: a call from sp1 - 96 keeps the harness's cells (errno's cell
    after the call is the call's own: it may write errno). *)
Lemma hcellsj_afterA : forall (m m' : mem) (usp sp1 f : Z) (rsav : list word) (c8 c72 : cell),
  hcellsP_j m usp sp1 f rsav c8 c72 ->
  (forall x : word, sp1 - 96 <= bv_unsigned x -> m' x = m x) ->
  (forall x : word, f <= bv_unsigned x < f + 248 -> m' x = m x) ->
  (forall x : word, shad f <= bv_unsigned x < shad (f + 256) -> m' x = m x) ->
  (exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) ->
  0 <= f -> sp1 + 136 <= usp - 104 ->
  hcellsP_j m' usp sp1 f rsav c8 c72.
Proof.
  intros m m' usp sp1 f rsav c8 c72 HC AB FK SH (ve' & KE) F0 SU.
  destruct HC as ((j0 & j16 & j1 & H1) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (jw & H9)
                  & (je & H10) & (ve & H11)).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 _)))
            (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _) (conj _
            (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _) (conj (ex_intro _ je _)
            (ex_intro _ ve' KE)))))))))))).
  - apply (rw_cells_agree_nw bsegs m m' sp1 _ H1). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (sp1 + 128) _ HV). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (sp1 + 136) _ H2). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (usp - 104) _ H3). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' f _ H5). intros x Hx. apply FK. cbn in Hx. lia.
  - apply (rw_cells_agree_nw bsegs m m' (f + 32) _ H6). intros x Hx. apply FK. cbn in Hx. lia.
  - rewrite FS in H7 |- *. apply (rw_cells_agree_nw bsegs m m' (shad f) _ H7). intros x Hx. apply SH.
    rewrite FS1. cbn in Hx. lia.
  - apply (rw_cells_agree_nw bsegs m m' (sp1 - 96) _ H8). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (f + 64) _ H9). intros x Hx. apply FK. cbn in Hx. lia.
  - apply (rw_cells_agree_nw bsegs m m' (f + 128) _ H10). intros x Hx. apply FK. cbn in Hx. lia.
Qed.

Variable lv_of : gz_fn -> nat.
(** gzopen adds at most two live chunks (GzBInst/GzFkA's lv_pd; HarnessB's FUZZ_LIVE_GZ). *)
Hypothesis LV_OPEN : (lv_of FGzopen <= 2)%nat.

(** The world at gzopen's return (afterA's premise), from the world at its entry ([hgoA]'s) and its post: a call
    that writes no client memory but errno (its open's failure path; HarnessKitEB's footprint), with errno's cell
    after it and gzopen's handle [r'] at [file] (HarnessKitB's [hw_afterA] at no operation done and nothing
    consumed).  A statement that writes nothing gives both premises by [L_mono] and errno's keep. *)
Lemma go_afterA : forall (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (tp : word) (rsav : list word)
    (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (j8 j72 : list byte) (dp : Z) (rest : list Z)
    (s' : St) (m' : mem) (Σ' : rts RT) (r' : option G) (file : Z),
  hworldA_j (CB 8 j8) (CB 8 j72) 0 [] c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ None 0 dp rest ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  envA Σ' (cl_push c (f, 2%nat)) s' m' (GzContracts.owned dblocks iblocks r') (wz (sp1 - 96)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m m' (wz (sp1 - 96)) ERRNO_IV ->
  (exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) ->
  rt_after_f RT Σ' (bv_unsigned (wz (sp1 - 96))) lo m m' ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - cr_of FGzopen <= rt_credit RT Σ' -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  rt_vsh RT Σ' = rt_vsh RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzopen)%nat ->
  GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s' m' file r' -> mode_ok r' -> api_ok r' ->
  hpot r' = 0 -> sz_ok r' ->
  hworldA_j (CB 8 j8) (CB 8 j72) 0 [FGzopen] c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m' Σ' r' file dp rest.
Proof.
  intros until file. intros HW LV0 EN' FRM' ENO' RAF FRS' CR' SP0' VS' LV' GZF' MOK' API' HP' SZ'.
  unfold hworldA_j, hworldA_c in HW |- *.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & VOK & C0 & SZ0).
  pose proof Hpush as (P1 & P2 & _ & _ & P5 & _ & P7 & P8 & P9).
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  destruct RAF as (AR' & MI' & STK').
  pose proof STK as (LO0 & _ & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EUS in STK'.
  (* errno lies in the image's statics: below the stack, apart from the fake frame and the live chunks *)
  pose proof errno_below as EB. pose proof errno_above as EA.
  pose proof (af_sp0_range RT AF Σ m AR) as (SPR & _).
  pose proof (af_frames_range RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)) as (_ & _ & FRG & _).
  change (fs_size 2) with 256 in FRG.
  (* the frame since the entry, at c *)
  pose proof (P5 c (f, 2%nat) s s' m m' (wz (sp1 - 96)) ERRNO_IV FRM') as FRc.
  assert (FRu : frame c s s' m m' (wz usp) ERRNO_IV).
  { apply (L_mono c s s' m m' (wz usp) (wz (sp1 - 96)) ERRNO_IV ERRNO_IV);
      [exact FRc | rewrite EUS, EUU; lia | intros x H; exact H]. }
  pose proof (L_trans c s0st s s' m00 m m' (wz usp) ERRNO_IV FR FRu) as FR'.
  (* what the call keeps: above sp, the pushed frame and its shadow, the input *)
  assert (INF : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (AB : forall x : word, sp1 - 96 <= bv_unsigned x -> m' x = m x).
  { intros x Hx. apply (L_above _ s s' m m' (wz (sp1 - 96)) ERRNO_IV x FRM'); [rewrite EUS; lia|].
    apply errno_out. right. lia. }
  assert (FK : forall x : word, f <= bv_unsigned x < f + 248 -> m' x = m x).
  { intros x Hx. apply (P8 _ s s' m m' (wz (sp1 - 96)) ERRNO_IV f 2%nat x FRM' INF ltac:(lia));
      [left; change (fs_size 2) with 256; lia | apply errno_out; lia]. }
  assert (SF : 2147450880 <= shad f)
    by (unfold shad, SHB; pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)); lia).
  assert (SH : forall x : word, shad f <= bv_unsigned x < shad (f + 256) -> m' x = m x).
  { intros x Hx. apply (P8 _ s s' m m' (wz (sp1 - 96)) ERRNO_IV f 2%nat x FRM' INF ltac:(lia));
      [right; change (fs_size 2) with 256; lia | apply errno_out; right; unfold D_defs.ERRNO_A, D_defs.TP_A; lia]. }
  assert (HC' : hcellsP_j m' usp sp1 f rsav (CB 8 j8) (CB 8 j72)) by (apply (hcellsj_afterA m m'); try assumption; lia).
  (* the input left *)
  assert (KP : forall x : word, dp <= bv_unsigned x < dp + zlen rest -> m' x = m x).
  { intros x Hx. destruct (INC ltac:(lia)) as (p & n & IN & P1' & P2').
    pose proof EN as (_ & _ & _ & ICL0 & _).
    assert (IN0 : In (p, n) (rt_live RT Σ)) by (apply ICL0; rewrite P1; exact IN).
    pose proof (af_live_range RT AF Σ m p n AR IN0) as (_ & _ & LR).
    apply (L_ckeep _ s s' m m' (wz (sp1 - 96)) ERRNO_IV dp (zlen rest) x FRM' CL); [lia|].
    apply errno_out. lia. }
  pose proof (L_cfr _ s s' m m' (wz (sp1 - 96)) ERRNO_IV dp (zlen rest) FRM' CL) as CL'.
  assert (DA' : bytes_at bsegs m' dp (gz_bytes rest) /\ (0 < zlen rest -> acc bsegs m' dp (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC Z1) as (p & n & IN & Q1 & Q2).
      pose proof EN' as (_ & _ & _ & ICL & _).
      assert (IN' : In (p, n) (rt_live RT Σ')) by (apply ICL; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ' m m' dp rest p n DATA KP AR' IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree bsegs m m' dp _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  split; [exact E0 |]. split; [exact A0 |]. split; [exact FR' |]. split; [exact EN' |]. split; [exact GZF' |].
  split; [exact MOK' |]. split; [exact API' |]. split; [exact HC' |]. split; [exact DATA' |]. split; [exact DRNG |].
  split; [exact ACC' |]. split; [exact CL' |]. split; [exact DPOS |]. split; [exact DLO |]. split; [exact DLEN |].
  split; [exact S1 |]. split; [exact S2 |]. split; [exact S3 |].
  split; [unfold FUZZ_STACK_GZ; lia |]. split; [unfold USTACK_TOP; lia |].
  split; [exact F1 |]. split; [exact F2 |]. split; [exact F3 |]. split; [exact F4 |].
  split; [exact AR' |]. split; [exact MI' |]. split; [exact STK' |].
  split; [rewrite FRS', FRS; reflexivity |]. split; [rewrite SP0', SP0; reflexivity |].
  split; [cbn [length]; lia |]. split; [cbn [map fold_right] in CR |- *; rewrite HPOTN in CR; rewrite HP'; lia |].
  split; [unfold live_used in *; lia |].
  split; [exact LOW |]. split; [exact B2 |]. split; [exact B3 |]. split; [exact B4 |].
  split; [exact INC |]. split; [exact NFA |]. split; [rewrite VS'; exact VSH |]. split; [exact VOK |].
  split; [exact C0 | exact SZ'].
Qed.

End ModeA.
