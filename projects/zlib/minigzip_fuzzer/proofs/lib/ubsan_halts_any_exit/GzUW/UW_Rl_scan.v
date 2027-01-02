
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_Rl_scan — deflate_rle's run scan on gzio_fuzzer's patched UBSan link (0x218bc .. 0x219c4)
    (U-B2 row 15,               , 2026-10-22)

    The U twin of the plain lineage's GzDA.Rl_scan, entered with a0 = lookahead and a1 = strstart ([RKSU]): prev =
    window[strstart - 1], three bytes against it (a mismatch goes to the literal 0x21af8), then [rleU_inner], rounds
    of eight compares (a4 = 8 * round) up to strend = window + strstart + 258; each exit computes match_length = scan
    - strend + 258 (subw, addw, 0x219ac), clamps it to the lookahead and stores it (0x219bc); 2 >= it goes to the
    literal, else to the match (0x219c8, a1 = match_length).  Every pointer step carries UBSan's wrap check (to the
    trap 0x21e00: the -1 / -3 / -259 / 1 comparisons, the null checks), which [uwalk] discharges.  The model is
    GzDA.Rl_scanm's, unchanged. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model
  Z_slow_kit Z_ukit Z_lmatch_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model Rl_scanm.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_Rl_defs UW_Rl_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma clamp_geU : forall la len, la <= len -> rl_clamp la len = la.
Proof. intros la len H. unfold rl_clamp. destruct (Z.ltb_spec la len); lia. Qed.
Lemma clamp_ltU : forall la len, len < la -> rl_clamp la len = len.
Proof. intros la len H. unfold rl_clamp. destruct (Z.ltb_spec la len); lia. Qed.

Definition UR_SCAN_LOOP : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x124)%Z).
Definition UR_SCAN_EXIT : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x1bc)%Z).
Definition UR_SCAN_END : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x1cc)%Z).

Section RSCAN.
Variables (L : dlay) (flush : Z) (rest0 : list byte) (r : sregs) (F : bvmap 5 word) (fc : bv 32).

(** the scan's end (0x219bc): a0 = lookahead, a1 = the clamped length *)
Definition SENDU (X : deflate_state) (Q : machine_state -> Prop) (y1 y5 y6 y7 y28 y29 y30 y31 : word) (m : mem) (v : Z)
    : Prop :=
  forall (v12 v13 v14 v15 v16 v17 : word),
    evt usegs Q (MS (rleRU L flush r y1 y5 y6 y7 (wz (ds_lookahead X)) (wz v) v12 v13 v14 v15 v16 v17 y28 y29 y30 y31)
                    F (wz UR_SCAN_END) fc None m (seg_rom usegs)).

Variables (X : deflate_state) (Q : machine_state -> Prop) (y1 y5 y6 y7 y28 y29 y30 y31 : word) (m : mem).
Hypothesis Hwb : forall j, 0 <= j < 65536 -> 0 <= arr_get (ds_window X) j < 256.
Hypothesis Hss : 1 <= ds_strstart X /\ ds_strstart X + 258 < 65536.
Hypothesis Hla : 3 <= ds_lookahead X <= 65536.
Hypothesis RAw : 0 < dl_Aw L /\ dl_Aw L + 65536 < 2^62.
Hypothesis Gwin : u8arr usegs m (dl_Aw L) (av8 (ds_window X) 65536).

Local Notation prev := (arr_get (ds_window X) (ds_strstart X - 1)).
Local Notation LEN := (rl_len (ds_window X) (ds_strstart X) (arr_get (ds_window X) (ds_strstart X - 1))).

Ltac rl_cmpU i k :=
  pose proof (Hwb (ds_strstart X + i + k) ltac:(lia));
  ld8 Gwin (ds_window X) 65536 (dl_Aw L) (ds_strstart X + i + k) ltac:(assumption).

(** a mismatch's exit (0x219ac, a6 = window + strstart + lenv): a1 = lenv by subw / addw, then the clamp (bltu a1, a0:
    taken = lenv < lookahead) *)
Ltac rl_end_ltU HE lenv := rewrite (clamp_ltU (ds_lookahead X) lenv ltac:(lia)) in HE; (apply HE).
Ltac rl_end_geU HE lenv := zs; rewrite (clamp_geU (ds_lookahead X) lenv ltac:(lia)) in HE; (apply HE).
Ltac rl_misU HE HL lenv :=
  rewrite HL in HE;
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x1c4)%Z) UR_TRAP; at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x1c4)%Z);
  rewrite ?swrap32_mod64 by lia;
  lazymatch goal with |- context [wz (?p - (dl_Aw L + ds_strstart X + 258) + 258)] =>
    replace (wz (p - (dl_Aw L + ds_strstart X + 258) + 258)) with (wz lenv) by (f_equal; lia) end;
  zstep;
  let KB := fresh "KB" in
  if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; [rl_end_ltU HE lenv | rl_end_geU HE lenv].

Lemma rleU_inner :
  SENDU X Q y1 y5 y6 y7 y28 y29 y30 y31 m (rl_clamp (ds_lookahead X) LEN) ->
  forall (n : nat) (i : Z) (v15 v16 v17 : word), (1 <= n <= 32)%nat -> i = 8 * (32 - Z.of_nat n) ->
  rle_cmp_loop (S n) (ds_window X) prev (ds_strstart X + 2 + i) (ds_strstart X + 258) = LEN + ds_strstart X ->
  evt usegs Q (MS (rleRU L flush r y1 y5 y6 y7 (wz (ds_lookahead X)) (wz (dl_Aw L + ds_strstart X))
                         (wz (dl_Aw L + ds_strstart X + 258)) (wz prev) (wz i) v15 v16 v17 y28 y29 y30 y31)
                  F (wz UR_SCAN_LOOP) fc None m (seg_rom usegs)).
Proof using Hwb Hss Hla RAw Gwin.
  intros HE. unfold SENDU, rleRU in HE.
  pose proof (Hwb (ds_strstart X - 1) ltac:(lia)) as PV.
  pose proof (rl_len_bound (ds_window X) (ds_strstart X) prev) as LB.
  induction n as [|n IH]; intros i v15 v16 v17 Hn Hi RES; [lia|].
  unfold rleRU, UR_SCAN_LOOP.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x130)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x130)%Z).
  rl_cmpU i 3. zs. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { assert (HL : LEN = i + 3).
    { rewrite (rcmp_round_mis _ _ _ _ _ 1%nat) in RES; [change (Z.of_nat 1) with 1 in RES; lia| lia| change (Z.of_nat 1) with 1; intros t Ht; lia|].
      change (Z.of_nat 1) with 1. replace (ds_strstart X + 2 + i + 1) with (ds_strstart X + i + 3) by lia. lia. }
    rl_misU HE HL (i + 3). }
  assert (E1 : arr_get (ds_window X) (ds_strstart X + 2 + i + 1) = prev)
    by (replace (ds_strstart X + 2 + i + 1) with (ds_strstart X + i + 3) by lia; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x140)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x140)%Z).
  rl_cmpU i 4. zs. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { assert (HL : LEN = i + 4).
    { rewrite (rcmp_round_mis _ _ _ _ _ 2%nat) in RES; [change (Z.of_nat 2) with 2 in RES; lia| lia| change (Z.of_nat 2) with 2; intros t Ht; assert (C : t = 1) by lia; subst t; assumption|].
      change (Z.of_nat 2) with 2. replace (ds_strstart X + 2 + i + 2) with (ds_strstart X + i + 4) by lia. lia. }
    rl_misU HE HL (i + 4). }
  assert (E2 : arr_get (ds_window X) (ds_strstart X + 2 + i + 2) = prev)
    by (replace (ds_strstart X + 2 + i + 2) with (ds_strstart X + i + 4) by lia; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x150)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x150)%Z).
  rl_cmpU i 5. zs. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { assert (HL : LEN = i + 5).
    { rewrite (rcmp_round_mis _ _ _ _ _ 3%nat) in RES; [change (Z.of_nat 3) with 3 in RES; lia| lia| change (Z.of_nat 3) with 3; intros t Ht; assert (C : t = 1 \/ t = 2) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 3) with 3. replace (ds_strstart X + 2 + i + 3) with (ds_strstart X + i + 5) by lia. lia. }
    rl_misU HE HL (i + 5). }
  assert (E3 : arr_get (ds_window X) (ds_strstart X + 2 + i + 3) = prev)
    by (replace (ds_strstart X + 2 + i + 3) with (ds_strstart X + i + 5) by lia; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x160)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x160)%Z).
  rl_cmpU i 6. zs. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { assert (HL : LEN = i + 6).
    { rewrite (rcmp_round_mis _ _ _ _ _ 4%nat) in RES; [change (Z.of_nat 4) with 4 in RES; lia| lia| change (Z.of_nat 4) with 4; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 4) with 4. replace (ds_strstart X + 2 + i + 4) with (ds_strstart X + i + 6) by lia. lia. }
    rl_misU HE HL (i + 6). }
  assert (E4 : arr_get (ds_window X) (ds_strstart X + 2 + i + 4) = prev)
    by (replace (ds_strstart X + 2 + i + 4) with (ds_strstart X + i + 6) by lia; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x170)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x170)%Z).
  rl_cmpU i 7. zs. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  { assert (HL : LEN = i + 7).
    { rewrite (rcmp_round_mis _ _ _ _ _ 5%nat) in RES; [change (Z.of_nat 5) with 5 in RES; lia| lia| change (Z.of_nat 5) with 5; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 5) with 5. replace (ds_strstart X + 2 + i + 5) with (ds_strstart X + i + 7) by lia. lia. }
    rl_misU HE HL (i + 7). }
  assert (E5 : arr_get (ds_window X) (ds_strstart X + 2 + i + 5) = prev)
    by (replace (ds_strstart X + 2 + i + 5) with (ds_strstart X + i + 7) by lia; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x180)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x180)%Z).
  rl_cmpU i 8. zs. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { assert (HL : LEN = i + 8).
    { rewrite (rcmp_round_mis _ _ _ _ _ 6%nat) in RES; [change (Z.of_nat 6) with 6 in RES; lia| lia| change (Z.of_nat 6) with 6; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 6) with 6. replace (ds_strstart X + 2 + i + 6) with (ds_strstart X + i + 8) by lia. lia. }
    rl_misU HE HL (i + 8). }
  assert (E6 : arr_get (ds_window X) (ds_strstart X + 2 + i + 6) = prev)
    by (replace (ds_strstart X + 2 + i + 6) with (ds_strstart X + i + 8) by lia; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x190)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x190)%Z).
  rl_cmpU i 9. zs. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia.
  { assert (HL : LEN = i + 9).
    { rewrite (rcmp_round_mis _ _ _ _ _ 7%nat) in RES; [change (Z.of_nat 7) with 7 in RES; lia| lia| change (Z.of_nat 7) with 7; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 7) with 7. replace (ds_strstart X + 2 + i + 7) with (ds_strstart X + i + 9) by lia. lia. }
    rl_misU HE HL (i + 9). }
  assert (E7 : arr_get (ds_window X) (ds_strstart X + 2 + i + 7) = prev)
    by (replace (ds_strstart X + 2 + i + 7) with (ds_strstart X + i + 9) by lia; lia).
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x19c)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x19c)%Z).
  rl_cmpU i 10. zs. zs. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  { assert (HL : LEN = i + 10).
    { rewrite (rcmp_round_mis _ _ _ _ _ 8%nat) in RES; [change (Z.of_nat 8) with 8 in RES; lia| lia| change (Z.of_nat 8) with 8; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 8) with 8. replace (ds_strstart X + 2 + i + 8) with (ds_strstart X + i + 10) by lia. lia. }
    zs. zs. rl_misU HE HL (i + 10). }
  assert (E8 : arr_get (ds_window X) (ds_strstart X + 2 + i + 8) = prev)
    by (replace (ds_strstart X + 2 + i + 8) with (ds_strstart X + i + 10) by lia; lia).
  rewrite rcmp_round_all in RES
    by (intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7 \/ t = 8) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption).
  zs. zs. zstep. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  -
    replace (i + 10 <? 258) with true in RES by (symmetry; apply Z.ltb_lt; lia).
    replace (wz (i + 8)) with (wz (8 * (32 - Z.of_nat n))) by (f_equal; lia).
    apply (IH (8 * (32 - Z.of_nat n))); [lia| lia| replace (8 * (32 - Z.of_nat n)) with (i + 8) by lia; exact RES].
  -
    replace (i + 10 <? 258) with false in RES by (symmetry; apply Z.ltb_ge; lia).
    assert (HL : LEN = i + 10) by lia.
    zs. zs. rl_misU HE HL (i + 10).
Qed.

End RSCAN.

Section RSCAN2.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

(** the scan from its entry (match_length already 0) to the literal or the match, the state [rl_scan Y] *)
Lemma rleU_scan : forall (Q : machine_state -> Prop) (Y : deflate_state),
  trip_inv Y -> ds_w_size Y = 32768 -> ds_lit_bufsize Y = 16384 ->
  MIN_MATCH <= ds_lookahead Y <= 65536 -> 0 < ds_strstart Y -> ds_strstart Y + MAX_MATCH < 65536 ->
  (ds_match_length (rl_scan Y) < MIN_MATCH -> RKU L flush rest0 lo r fj F fc me Q UR_LIT (rl_scan Y)) ->
  (MIN_MATCH <= ds_match_length (rl_scan Y) -> RKMU L flush rest0 lo r fj F fc me Q (rl_scan Y)) ->
  RKSU L flush rest0 lo r fj F fc me Q (set_match_length Y 0).
Proof using CTX inp.
  intros Q Y TI WS LBS LA SS0 SS1 KL KM. unfold RKSU. intros until m'. intros SI0.
  pose proof SI0 as (DR & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  pose proof (ti_wb _ TI) as Hwb. pose proof (ti_sn _ TI) as Rsn. pose proof (ti_se _ TI) as Rse. pose proof (ti_ml _ TI) as Rml.
  rewrite WS in Hwb. rewrite LBS in Rsn. unfold MIN_MATCH, MAX_MATCH in *.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  pose proof Gwin as Gwin0.
  open_A GA. open_D GD. open_win Gwin.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  rewrite ml_win in Gwin.
  unfold rleRU. unfold rleU_frame in FR. unfold slow_W in MU. unfold UR_SCAN.
  rewrite ml_ss, ml_la.
  pose proof (Hwb (ds_strstart Y - 1) ltac:(lia)) as PV.
  assert (RAw : 0 < dl_Aw L /\ dl_Aw L + 65536 < 2^62) by lia.
  assert (Rsn0 : 0 <= ds_sym_next (set_match_length Y 0) /\ ds_sym_next (set_match_length Y 0) + 3 <= 3 * 16384) by exact Rsn.
  assert (Rse0 : 0 <= ds_sym_end (set_match_length Y 0) < 2 ^ 18) by exact Rse.
  (* the scan's end: the length stored as match_length, then the literal or the match *)
  assert (SE : forall (EQ : rl_scan Y = set_match_length Y (rl_clamp (ds_lookahead Y) (rl_len (ds_window Y) (ds_strstart Y) (arr_get (ds_window Y) (ds_strstart Y - 1))))),
            SENDU L flush r F fc Y Q y1 y5 y6 y7 y28 y29 y30 y31 m
              (rl_clamp (ds_lookahead Y) (rl_len (ds_window Y) (ds_strstart Y) (arr_get (ds_window Y) (ds_strstart Y - 1))))).
  { intros EQ. unfold SENDU. intros v12 v13 v14 v15 v16 v17. unfold rleRU, UR_SCAN_END.
    remember (rl_clamp (ds_lookahead Y) (rl_len (ds_window Y) (ds_strstart Y) (arr_get (ds_window Y) (ds_strstart Y - 1)))) as v eqn:Ev.
    assert (Rv : 3 <= v <= 258).
    { pose proof (rl_len_bound (ds_window Y) (ds_strstart Y) (arr_get (ds_window Y) (ds_strstart Y - 1))). subst v. unfold rl_clamp.
      destruct (Z.ltb_spec (ds_lookahead Y) (rl_len (ds_window Y) (ds_strstart Y) (arr_get (ds_window Y) (ds_strstart Y - 1)))); lia. }
    rewrite EQ in KL, KM. rewrite ml_ml in KL, KM.
    unfold RKU, RKMU, rleRU, UR_LIT, UR_MATCH in KL, KM.
    name_mem mA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    zs. zs. name_mem mB.
    assert (SI : RINVU L rest0 lo r fj me (set_match_length Y v) mB).
    { tr_groups MUf WMf.
      split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin0| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1].
      - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
    - exfalso. lia.
    - eapply (KM ltac:(lia)). exact SI. }
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0xec)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0xec)%Z).
  ld8 Gwin (ds_window Y) 65536 (dl_Aw L) (ds_strstart Y - 1) ltac:(exact PV).
  pose proof (Hwb (ds_strstart Y) ltac:(lia)) as P0.
  ld8 Gwin (ds_window Y) 65536 (dl_Aw L) (ds_strstart Y) ltac:(exact P0).
  zstep. if_cases KP0; zify_cond KP0; rewrite ?unsigned_lit in KP0 by lia.
  { assert (ES : rl_scan Y = set_match_length Y 0).
    { apply rl_scan_short. right; right.
      rewrite (rcmpk_mis 3 _ _ _ 1%nat); [reflexivity| lia| |].
      - intros t Ht. change (Z.of_nat 1) with 1 in Ht. lia.
      - change (Z.of_nat 1) with 1. replace (ds_strstart Y - 1 + 1) with (ds_strstart Y) by lia. lia. }
    rewrite ES in KL. rewrite ml_ml in KL. unfold RKU, rleRU, UR_LIT in KL.
    eapply (KL ltac:(lia)). exact SI0. }
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x100)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x100)%Z).
  pose proof (Hwb (ds_strstart Y + 1) ltac:(lia)) as P1.
  ld8 Gwin (ds_window Y) 65536 (dl_Aw L) (ds_strstart Y + 1) ltac:(exact P1).
  zstep. if_cases KP1; zify_cond KP1; rewrite ?unsigned_lit in KP1 by lia.
  { assert (ES : rl_scan Y = set_match_length Y 0).
    { apply rl_scan_short. right; right.
      rewrite (rcmpk_mis 3 _ _ _ 2%nat); [reflexivity| lia| |].
      - intros t Ht. change (Z.of_nat 2) with 2 in Ht. assert (C : t = 1) by lia. subst t.
        replace (ds_strstart Y - 1 + 1) with (ds_strstart Y) by lia. lia.
      - change (Z.of_nat 2) with 2. replace (ds_strstart Y - 1 + 2) with (ds_strstart Y + 1) by lia. lia. }
    rewrite ES in KL. rewrite ml_ml in KL. unfold RKU, rleRU, UR_LIT in KL.
    eapply (KL ltac:(lia)). exact SI0. }
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x10c)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x10c)%Z).
  pose proof (Hwb (ds_strstart Y + 2) ltac:(lia)) as P2.
  ld8 Gwin (ds_window Y) 65536 (dl_Aw L) (ds_strstart Y + 2) ltac:(exact P2).
  zstep. if_cases KP2; zify_cond KP2; rewrite ?unsigned_lit in KP2 by lia.
  { assert (ES : rl_scan Y = set_match_length Y 0).
    { apply rl_scan_short. right; right.
      rewrite (rcmpk_mis 3 _ _ _ 3%nat); [reflexivity| lia| |].
      - intros t Ht. change (Z.of_nat 3) with 3 in Ht. assert (C : t = 1 \/ t = 2) by lia.
        destruct C as [C|C]; subst t; [replace (ds_strstart Y - 1 + 1) with (ds_strstart Y) by lia| replace (ds_strstart Y - 1 + 2) with (ds_strstart Y + 1) by lia]; lia.
      - change (Z.of_nat 3) with 3. replace (ds_strstart Y - 1 + 3) with (ds_strstart Y + 2) by lia. lia. }
    rewrite ES in KL. rewrite ml_ml in KL. unfold RKU, rleRU, UR_LIT in KL.
    eapply (KL ltac:(lia)). exact SI0. }
  (* three matched: the scan's state, then the rounds *)
  assert (EOK : rle_cmpk 3 (ds_window Y) (arr_get (ds_window Y) (ds_strstart Y - 1)) (ds_strstart Y - 1) = (ds_strstart Y + 2, true)).
  { rewrite rcmpk_all; [f_equal; lia|]. intros t Ht. change (Z.of_nat 3) with 3 in Ht.
    assert (C : t = 1 \/ t = 2 \/ t = 3) by lia.
    destruct C as [C|[C|C]]; subst t;
      [replace (ds_strstart Y - 1 + 1) with (ds_strstart Y) by lia
      | replace (ds_strstart Y - 1 + 2) with (ds_strstart Y + 1) by lia
      | replace (ds_strstart Y - 1 + 3) with (ds_strstart Y + 2) by lia]; lia. }
  pose proof (rl_scan_ok Y ltac:(unfold MIN_MATCH; lia) SS0 EOK) as EQ.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x124)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x124)%Z).
  eapply (rleU_inner L flush r F fc Y Q y1 y5 y6 y7 y28 y29 y30 y31 m Hwb ltac:(lia) ltac:(lia) RAw Gwin (SE EQ) 32 0).
  - lia.
  - reflexivity.
  - unfold rl_len. replace (ds_strstart Y + 2 + 0) with (ds_strstart Y + 2) by lia. lia.
Qed.
End RSCAN2.
