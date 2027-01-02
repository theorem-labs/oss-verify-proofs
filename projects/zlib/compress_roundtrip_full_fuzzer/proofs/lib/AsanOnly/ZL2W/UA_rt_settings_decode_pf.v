(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_rt_settings_decode_pf — the proof of UA_rt_settings_decodeF's and UA_rt_settings_decode's statements
      (ASan image)

      rt_settings_decode reads up to six bytes, one after the other, and fills a record of seven integers; the
      compiler put rt_u8 into its code six times.  The proof walks each stretch of its code once, between these
      joins (offsets from the function's start):

        0x000 sd_all   nothing read; level; byte 1
        0x15c sd_j1    bytes 0 and 1 read; strategy, from the table; format, byte 3
        0x248 sd_j2e   the input ends before the format's byte: format 0
        0x264 sd_j3z   byte 3 read, zlib format: window
        0x448 sd_j3w   byte 3 read, raw or gzip format: window
        0x294 sd_j4    window and window bits known; memory level and the last byte
        0x398 sd_j5    all six read; the least window that inflate may use
        0x3b0 sd_iw_raw, sd_iw_nr: inflate's window
        0x418 sd_epi   the last store and the return

      The state at a join is [sd_mem]: only the stack frame, the cursor and the record are written, the cursor
      stands after [min n k] of the n bytes, and the record holds the fields so far as functions of the bytes read,
      which are variables.  A byte past the end counts as 0 ([bb], hypothesis [Zer]), so the paths on which the
      input ends meet the others at the next join.  Each lemma goes from its join to the return and uses the lemmas
      of the later joins.  [rd] crosses one byte's read.

      ASan's tests: the shadow byte of an input byte, or of a word of the record or of the table, is a variable that
      lets the access pass ([okb1], [okb]; [shP], [shS], [shT]); [chk1] and [chk] cross the test and its slow path
      once.  Where the record stands (stack below the frame, or ASan's fake stack) enters only in [sd_dsh]: the
      shadow is not written.  The compiler's multiplications for [b % k] are checked by computation over the 256
      values of one byte ([fb]), the last step over window and remainder ([enumxy]).
      What the walks of this function in all four programs need stands in RtSettingsKit.v. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA2
  AsanOnly.ZL2W.UA_rt_settings_decode AsanOnly.ZL2W.UA_rt_settings_decodeF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_settings_decode
  Asan.ZL2W.UA_run_end AsanOnly.ZL2W.RtM2ShA Core.ZL2W.U_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtSettingsKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Notation psegs := RtImageA.rta_psegs.

Lemma byte_rng : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. change (2 ^ Z.of_N 8) with 256 in *.
lia. Qed.
Lemma cons_eq : forall (A : Type) (a b : A) l1 l2, a = b -> l1 = l2 -> a :: l1 = b :: l2.
Proof. intros; subst; reflexivity. Qed.

Lemma C4_eq : forall x y, x = y -> C4 x = C4 y.
Proof. intros; subst; reflexivity. Qed.
Lemma C8_eq : forall x y, x = y -> C8 x = C8 y.
Proof. intros; subst; reflexivity. Qed.

(** a cell list of the memory, given up to equal cell values *)
Ltac ceq := first [ reflexivity | f_equal; f_equal; lia ].
Ltac cells_done tac :=
  lazymatch goal with |- rw_cells ?sg ?m ?A _ => lazymatch goal with H : rw_cells _ _ A ?x |- _ =>
    refine (@eq_ind _ x (fun c => rw_cells sg m A c) H _ _);
    repeat (apply cons_eq; [first [ reflexivity | apply C8_eq; ceq | apply C4_eq; first [ ceq | tac ] ]|]);
        reflexivity end end.

(** a branch whose untaken arms go by lia; the condition stays as a fact between integers *)
Ltac brkz := let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; lia).

(** a 32-bit result within the bounds is itself *)
Lemma sw32 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x H. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32 / 2) with (2 ^ 31). lia.
Qed.

(** one step; a 32-bit wrap that lia decides goes, a branch that lia decides is taken *)
Ltac sw := match goal with |- context [bv_swrap 32 ?x] => rewrite (sw32 x) by lia; rewrite ?Z.add_0_r end.
Local Ltac zs := zstep; repeat sw;
  lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => brkz | _ => idtac end.

(** steps up to pc *)
Ltac to pc := repeat (lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
  | |- _ => zs end).

(** ASan's test of four bytes at a: the shadow byte is 0, or the slow path compares it with (a & 7) + 3 *)
Definition okb (b : byte) (a : Z) : Prop := bv_unsigned b = 0 \/ a mod 8 + 3 < bv_unsigned b < 8.
Lemma sxb_small : forall b : byte, bv_unsigned b < 8 -> sxb b = wz (bv_unsigned b).
Proof.
  intros b H. pose proof (byte_rng b) as Hb. unfold sxb, sext. f_equal. unfold bv_signed.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 8 / 2) with 128. lia.
Qed.
Lemma chk_ok : forall a b, 0 <= a -> okb b a -> negb (bv_eqb (sxb b) (wz 0)) = true ->
  bv_lts (wz (Z.land a 7 + 3)) (sxb b) = true.
Proof.
  intros a b Ha OK K. pose proof (byte_rng b) as Hb. pose proof (Z.mod_pos_bound a 8 ltac:(lia)) as Hm.
  rewrite sxb_small in * by (destruct OK; lia). change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
  change (2 ^ 3) with 8.
  destruct OK as [E|OK]; [rewrite E in K; vm_compute in K; discriminate|].
  clear K. revert OK Hm. generalize (a mod 8) (bv_unsigned b). clear. intros x y H1 H2.
  assert (H : 0 <= x < 8) by lia. assert (Hy : 0 <= y < 8) by lia. clear H2. destruct H1 as [H1 _].
  apply Z.ltb_lt in H1. revert H1. enumxy x H y Hy.
Qed.

(** the test, from the branch on the shadow byte to its end at pc; the register with key j is lost *)
Ltac chk j pc :=
  lazymatch goal with
  | OK : dfact (okb ?b ?a) |- evt ?sg ?Q (MS ?R ?F _ ?fc ?o ?m ?rom) =>
      apply (evt_cut sg (fun ms => exists x : word, ms = MS (tset j x R) F (wz pc) fc o m rom) Q);
      [ let K := fresh "K" in let K2 := fresh "K" in zstep; if_cases K;
        [ do 3 zstep; if_cases K2;
          [ apply evt_done; eexists; reflexivity
          | exfalso; rewrite (chk_ok a b ltac:(lia) OK K) in K2; discriminate K2 ]
        | apply evt_done; eexists; reflexivity ]
      | let x := fresh "x" in intros ? (x & ->); cbn [tset]; clear OK;
        try match goal with RB : ro_cells _ _ _ [C1 b] |- _ => clear RB end ]
  end.

(** ASan's test of one byte at a: the shadow byte is 0, or the slow path compares it with a & 7 *)
Definition okb1 (b : byte) (a : Z) : Prop := bv_unsigned b = 0 \/ a mod 8 < bv_unsigned b < 8.
Lemma chk1_ok : forall a b, 0 <= a -> okb1 b a -> negb (bv_eqb (sxb b) (wz 0)) = true ->
  bv_lts (wz (Z.land a 7)) (sxb b) = true.
Proof.
  intros a b Ha OK K. pose proof (byte_rng b) as Hb. pose proof (Z.mod_pos_bound a 8 ltac:(lia)) as Hm.
  rewrite sxb_small in * by (destruct OK; lia). change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
  change (2 ^ 3) with 8.
  destruct OK as [E|OK]; [rewrite E in K; vm_compute in K; discriminate|].
  clear K. revert OK Hm. generalize (a mod 8) (bv_unsigned b). clear. intros x y H1 H2.
  assert (H : 0 <= x < 8) by lia. assert (Hy : 0 <= y < 8) by lia. clear H2. destruct H1 as [H1 _].
  apply Z.ltb_lt in H1. revert H1. enumxy x H y Hy.
Qed.
Ltac chk1 j pc :=
  lazymatch goal with
  | OK : dfact (okb1 ?b ?a) |- evt ?sg ?Q (MS ?R ?F _ ?fc ?o ?m ?rom) =>
      apply (evt_cut sg (fun ms => exists x : word, ms = MS (tset j x R) F (wz pc) fc o m rom) Q);
      [ let K := fresh "K" in let K2 := fresh "K" in zstep; if_cases K;
        [ do 2 zstep; if_cases K2;
          [ apply evt_done; eexists; reflexivity
          | exfalso; rewrite (chk1_ok a b ltac:(lia) OK K) in K2; discriminate K2 ]
        | apply evt_done; eexists; reflexivity ]
      | let x := fresh "x" in intros ? (x & ->); cbn [tset]; clear OK;
        try match goal with RB : ro_cells _ _ _ [C1 b] |- _ => clear RB end ]
  end.

(** a load of the shadow byte b, kept as a variable *)
Ltac load_sh :=
  match goal with
  | |- context [ov_read_bytes psegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      match goal with
      | H : ro_cells psegs m (Z.shiftr E 3 + SHB) [C1 ?b] |- _ =>
          rewrite (sh_rd1 psegs m E b (Z_to_bv 64 (Z.shiftr E 3 + SHB)) H eq_refl)
      end
  end; load_post.
Local Ltac solve_load ::= first [ load_sh | solve_load_base | solve_load_image ].

(** the strategy table's entries *)
Lemma tbl_ro : forall m k, mem_inv psegs m -> 0 <= k < 5 ->
  ro_cells psegs m (rta_strategy_table + Z.shiftl k 2) [C4 (wz k)].
Proof.
  intros m k HI Hk. assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4) as KK by lia.
  destruct KK as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ];
  (let A := match goal with |- ro_cells _ _ ?A _ => A end in
   let k := match goal with |- ro_cells _ _ _ [C4 (wz ?k)] => k end in
   pose proof (ro_cells_image psegs m A (le4 (wz k)) HI ltac:(vm_compute; reflexivity) ltac:(vm_compute; intro;
       discriminate) ltac:(vm_compute; intro; discriminate)) as R;
   destruct R as [_ Hb]; split; [cbn; tauto | exact Hb]).
Qed.

Lemma shad8 : forall a, shad (a + 8) = shad a + 1.
Proof. intros a. unfold shad. replace (a + 8) with (a + 1 * 8) by lia. rewrite Z.div_add by lia. lia. Qed.
Lemma shad_near : forall a k, 0 <= k < 6 -> shad (a + k) <= shad a + 1.
Proof. intros a k Hk. rewrite <- shad8. unfold shad. pose proof (Z.div_le_mono (a + k) (a + 8) 8). lia. Qed.
(** the bytes of one granule have the same shadow byte *)
Lemma divi : forall a i, 0 <= i -> a mod 8 + i < 8 -> (a + i) / 8 = a / 8 /\ (a + i) mod 8 = a mod 8 + i.
Proof. intros a i H1 H2. Z.div_mod_to_equations; lia. Qed.

Section SD.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m0 : word -> option byte) (lo C S p n : Z) (bb : Z -> byte).
Notation SP := (bv_unsigned sp).

(** the memory that the function writes *)
Definition fp : list (Z * Z) := [(SP - 16, SP); (C, C + 16); (S, S + 28)].

(** the memory part of every join: what is written, the unused stack, the saved registers, the cursor, the record *)
Definition sd_mem (pC nC : Z) (cs : list cell) (m : word -> option byte) : Prop :=
  munch fp m0 m /\ wmono psegs m0 m /\ mem_inv psegs m /\ stk psegs m lo (SP + -16)
  /\ rw_cells psegs m (SP + -16) [C8 s0; C8 ra]
  /\ rw_cells psegs m C [C8 (wz pC); C8 (wz nC)] /\ rw_cells psegs m S cs /\ cells_size cs = 28%nat.

(** the state in the function's body: a1 the record, a5 the shadow's base *)
Notation bsg pc sx t0 t1 t2 a0 a2 a3 a4 a6 a7 t3 t4 t5 t6 m :=
  (MS (mkR ra (wz (SP + -16)) gp tp t0 t1 t2 sx s1 a0 (wz S) a2 a3 a4 (wz SHB) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F pc fc None m (seg_rom psegs)) (only parsing).
(** while bytes are read: a2 the cursor, a0 its second field, a6 that field's shadow *)
Notation bst pc t0 t1 t2 a3 a4 a7 t3 t4 t5 t6 m :=
  (bsg pc s0 t0 t1 t2 (wz (C + 8)) (wz C) a3 a4 (wz (Z.shiftr (C + 8) 3 + SHB)) a7 t3 t4 t5 t6 m) (only parsing).

Definition sd_post (pC nC : Z) (cs : list cell) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch fp m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m' /\ stk psegs m' lo SP
    /\ rw_cells psegs m' C [C8 (wz pC); C8 (wz nC)] /\ rw_cells psegs m' S cs.

(** arithmetic facts about the addresses; those that the steps do not need stay folded *)
Hypothesis Lsp : lo <= SP - 16.
Hypothesis HC : 0 <= C.
Hypothesis HC2 : C + 16 <= 2 ^ 64.
Hypothesis HSPC : SP <= C.
Hypothesis HS : 0 <= S.
Hypothesis HS2 : S + 28 <= 2 ^ 64.
Hypothesis HSPS : SP <= S \/ S + 28 <= lo.
Hypothesis HCS : C + 16 <= S \/ S + 28 <= C.
Hypothesis Hn : 0 <= n < 2 ^ 64.
Hypothesis Hp : 0 <= p.
Hypothesis Hp6 : p + 6 < 2 ^ 64.
(** the places that the function only reads lie outside what it writes *)
Hypothesis Dsh : dfact (forall a, C <= a < C + 16 \/ p <= a < p + Z.min n 6 \/ S <= a < S + 28
     \/ rta_strategy_table <= a < rta_strategy_table + 20 -> disjoint_from fp (shad a) 1).
Hypothesis Ddat : dfact (forall k, 0 <= k < Z.min n 6 -> disjoint_from fp (p + k) 1).
Hypothesis LG : rta_shadow_dyn + 8 <= lo.
Hypothesis Gsh : UA_run_end.rta_shadow_cells m0.
Hypothesis Zsh : zshR psegs m0 C 2.
Hypothesis Ap : acc psegs m0 p (Z.min n 6).
Hypothesis As : acc psegs m0 S 28.
Hypothesis At : acc psegs m0 rta_strategy_table 20.
Hypothesis Dat : forall k, 0 <= k < Z.min n 6 -> ro_cells psegs m0 (p + k) [C1 (bb k)].
Hypothesis Zer : forall k, Z.min n 6 <= k -> bv_unsigned (bb k) = 0.

(** a shadow byte that lets four bytes pass, as the code reads it; no alignment is asked: the byte that decides is the
    last of the four, or the last of the granule if that comes first *)
Lemma sh4 : forall m X N a, munch fp m0 m -> acc psegs m0 X N -> 0 <= X -> X <= a -> a + 4 <= X + N ->
  disjoint_from fp (shad a) 1 ->
  exists b, ro_cells psegs m (Z.shiftr a 3 + SHB) [C1 b] /\ dfact (okb b a).
Proof.
  intros m X N a MU AC HX H1 H2 HD. pose proof (Z.mod_pos_bound a 8 ltac:(lia)) as HM.
  assert (I : exists i, 0 <= i <= 3 /\ a mod 8 + i < 8 /\ (i = 3 \/ a mod 8 + i = 7)).
  { exists (Z.min 3 (7 - a mod 8)). lia. }
  destruct I as (i & I1 & I2 & I3). destruct (divi a i ltac:(lia) I2) as [E1 E2].
  destruct (AC (a + i - X) ltac:(lia)) as (b & Hb & Hok).
  replace (X + (a + i - X)) with (a + i) in Hb, Hok by lia. exists b. split.
  - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold shad in Hb. rewrite E1 in Hb.
    eapply ro_cells_transport; [split; [cbn; tauto|exact Hb]|exact MU|exact HD].
  - destruct Hok as [H|[H H3]]; [left; exact H|]. rewrite E2 in H3. destruct I3 as [I3|I3]; [right|exfalso]; lia.
Qed.

Lemma shS : forall m i, munch fp m0 m -> 0 <= i < 7 ->
  exists b, ro_cells psegs m (Z.shiftr (S + 4 * i) 3 + SHB) [C1 b] /\ dfact (okb b (S + 4 * i)).
Proof.
  intros m i MU Hi. eapply (sh4 m S 28 (S + 4 * i) MU As); try lia. apply (Dsh (S + 4 * i)); lia.
Qed.

Lemma shT : forall m i, munch fp m0 m -> 0 <= i < 5 ->
  exists b, ro_cells psegs m (Z.shiftr (rta_strategy_table + Z.shiftl i 2) 3 + SHB) [C1 b]
    /\ dfact (okb b (rta_strategy_table + Z.shiftl i 2)).
Proof.
  intros m i MU Hi. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
  eapply (sh4 m rta_strategy_table 20 _ MU At); try (unfold rta_strategy_table; lia). apply Dsh; lia.
Qed.

(** the shadow byte of the next input byte, and the byte *)
Lemma shP : forall m k, munch fp m0 m -> 0 <= k < Z.min n 6 ->
  exists b, ro_cells psegs m (Z.shiftr (p + k) 3 + SHB) [C1 b] /\ dfact (okb1 b (p + k)).
Proof.
  intros m k MU Hk. destruct (Ap k Hk) as (b & Hb & Hok). exists b.
  split; [|destruct Hok as [H|[H H3]]; [left; exact H|right; lia]].
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold shad in Hb.
  eapply ro_cells_transport; [split; [cbn; tauto|exact Hb]|exact MU|]. apply (Dsh (p + k)); lia.
Qed.
Lemma sd_rd : forall m k, munch fp m0 m -> 0 <= k < Z.min n 6 -> ro_cells psegs m (p + k) [C1 (bb k)].
Proof. intros m k MU Hk. eapply ro_cells_transport; [exact (Dat k Hk)|exact MU|exact (Ddat k Hk)]. Qed.

(** the shadow bytes of the cursor's two fields are 0 *)
Lemma shC : forall m, munch fp m0 m -> (exists z, ro_cells psegs m (Z.shiftr C 3 + SHB) [C1 z] /\ bv_unsigned z = 0)
  /\ exists z, ro_cells psegs m (Z.shiftr (C + 8) 3 + SHB) [C1 z] /\ bv_unsigned z = 0.
Proof.
  intros m MU. pose proof Zsh as Z2. unfold zshR in Z2.
  change (repeat z8 2) with ([z8] ++ [z8]) in Z2. apply bytes_at_app in Z2. destruct Z2 as [ZA ZB].
  change (Z.of_nat (length [z8])) with 1 in ZB. rewrite <- shad8 in ZB.
  split; exists z8; (split; [|reflexivity]); rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
    (eapply ro_cells_transport; [split; [cbn; tauto|first [exact ZA|exact ZB]]|exact MU|]).
  - apply (Dsh C); lia.
  - apply (Dsh (C + 8)); lia.
Qed.

(** the facts of a join, opened; the shadow byte of record word i at the current memory; memory part of a join *)
Ltac opn := lazymatch goal with H : sd_mem _ _ _ _ |- _ =>
  destruct H as (MU & WM & MI & ST & FR & CUR & SC & SZ); unfold fp in MU end.
Ltac shs i a := lazymatch goal with MU : munch _ _ ?m |- _ =>
  let b := fresh "b" in let RB := fresh "RB" in let OK := fresh "OK" in
  destruct (shS m i MU ltac:(lia)) as (b & RB & OK); change (S + 4 * i) with (S + a) in RB, OK end.
Ltac memb tac :=
  split; [assumption|split; [assumption|split; [assumption|split; [assumption|split; [assumption|
    split; [cells_done tac|split; [cells_done tac|reflexivity]]]]]]].

(** the load and test of the shadow byte of the cursor's first or second field *)
Ltac cz0 := lazymatch goal with MU : munch _ _ ?m |- _ =>
  let z := fresh "z" in let RZ := fresh "RZ" in let Z0 := fresh "Z0" in
  destruct (proj1 (shC m MU)) as (z & RZ & Z0); zstep; zs; clear RZ; try clear z Z0 end.
Ltac cz8 := lazymatch goal with MU : munch _ _ ?m |- _ =>
  let z := fresh "z" in let RZ := fresh "RZ" in let Z0 := fresh "Z0" in
  destruct (proj2 (shC m MU)) as (z & RZ & Z0); zstep; zs; clear RZ; try clear z Z0 end.
(** the inlined rt_u8 for byte k of the input, from the test of the cursor's first field to that of the second, both
    crossed; the slow path of the byte's own test uses the register with key j and comes back to pc *)
Ltac rd k j pc := cz0;
  lazymatch goal with MU : munch _ _ ?m |- _ =>
    let b := fresh "b" in let RB := fresh "RB" in let OK := fresh "OK" in let RD := fresh "RD" in
    destruct (shP m k MU ltac:(lia)) as (b & RB & OK); pose proof (sd_rd m k MU ltac:(lia)) as RD;
    rewrite ?Z.add_0_r in RB; rewrite ?Z.add_0_r in OK; rewrite ?Z.add_0_r in RD;
    do 4 zstep; chk1 j pc; zstep; cbv beta; clear RD end;
  do 2 zstep; cz8.

(** from 0x418: inflate's window is known; the last store and the return *)
Lemma sd_epi : forall sx t0 t1 t2 a0 a2 a3 a6 a7 t3 t4 t5 t6 m pC nC c0 c1 c2 c3 c4 c5 junk v,
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz v)])
    (bsg (wz (symaddr (Symbols.Asan.s_rt_settings_decode + 0x418))) sx t0 t1 t2 a0 a2 a3 (wz v) a6 a7 t3 t4 t5 t6 m).
Proof.
  intros until v. intros SM. opn. shs 6 24.
  do 4 zstep. chk 13%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x42c)).
  do 5 zstep. release_frame FR ST (bv_unsigned sp).
  apply evt_done. do 16 eexists. split; [reflexivity|]. unfold fp. repeat (split; [assumption|]). exact SC.
Qed.

(** the value in a4 is the model's V *)
Ltac a4v V tac := lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
  let x := eval cbv beta iota delta [tget mkR] in (tget 15%positive R) in
  lazymatch x with Some (Z_to_bv 64 ?v) => let E := fresh "E" in
    assert (E : wz v = wz V) by tac; rewrite E; clear E end end.

(** raw format, from 0x3b0 *)
Lemma sd_iw_raw : forall sx t2 a2 a3 a4 a6 t3 t4 t5 t6 m pC nC c0 c1 c2 c3 c4 c5 junk w b5,
  9 <= w < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz (iwbits_of 1 w b5))])
    (bsg (wz (symaddr (Symbols.Asan.s_rt_settings_decode + 0x3b0))) sx (wz w) (wz 1) t2 (wz w) a2 a3 a4 a6 (wz b5)
       t3 t4 t5 t6 m).
Proof.
  intros until b5. intros Hw Hb SM.
  do 3 zs. zstep. replace (Z.land (16 - w) 255) with (16 - w) by (enum w Hw).
  zstep. rewrite sd_remuw_z by lia.
  pose proof (Z.mod_pos_bound b5 (16 - w) ltac:(lia)) as HB.
  remember (b5 mod (16 - w)) as r1 eqn:Er.
  do 3 zstep.
  a4v (iwbits_of 1 w b5) ltac:(change (iwbits_of 1 w b5) with (- (w + b5 mod (16 - w))); rewrite <- Er;
    apply wz_eq_of; apply Z.eqb_eq; clear - HB Hw; Z.div_mod_to_equations; lia).
  eapply sd_epi. exact SM.
Qed.

(** zlib or gzip, from 0x3b0 *)
Lemma sd_iw_nr : forall sx t2 a2 a3 a6 t3 t4 t5 t6 m pC nC c0 c1 c2 c3 c4 c5 junk fmt W w b5,
  fmt = 0 \/ fmt = 2 -> w = (if (fmt =? 0) && (W <? 9) then 9 else W) -> 9 <= w < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz (iwbits_of fmt W b5))])
    (bsg (wz (symaddr (Symbols.Asan.s_rt_settings_decode + 0x3b0))) sx (wz W) (wz 0) t2 (wz w) a2 a3
       (wz (if fmt =? 2 then 16 else 0)) a6 (wz b5) t3 t4 t5 t6 m).
Proof.
  intros until b5. intros Hf Ew Hw Hb SM.
  remember (if fmt =? 2 then 16 else 0) as B eqn:EB.
  do 3 zs. do 4 zstep. fb w Hw (2 * (17 - w)).
  zstep. rewrite sd_remuw_z by lia.
  pose proof (Z.mod_pos_bound b5 (2 * (17 - w)) ltac:(lia)) as Hk.
  remember (b5 mod (2 * (17 - w))) as k eqn:Ek.
  assert (Hk' : 0 <= k < 16) by lia.
  pose proof (sd_iw_eq fmt W w b5 k Hf Ew Ek) as V. rewrite <- EB in V.
  zstep.
  destruct (Z.ltb_spec (16 - w) k) as [Lk|Lk].
  - assert (KL : (16 - w <? k) = true) by (apply Z.ltb_lt; lia).
    zstep. zstep. fb w Hw (17 - w). zs. do 9 zstep.
    a4v (iwbits_of fmt W b5) ltac:(rewrite V; revert KL; enumxy w Hw k Hk'). eapply sd_epi. exact SM.
  - assert (KL : (16 - w <? k) = false) by (apply Z.ltb_ge; lia).
    do 2 zstep. zs. do 8 zstep.
    a4v (iwbits_of fmt W b5) ltac:(rewrite V; revert KL; assert (HB : B = 0 \/ B = 16)
      by (rewrite EB; destruct (fmt =? 2); lia); clear EB V; destruct HB; subst B; enumxy w Hw k Hk').
    eapply sd_epi. exact SM.
Qed.

(** from 0x398: every choice is made but inflate's window *)
Lemma sd_j5 : forall sx a0 a2 a3 a6 t3 t4 t5 t6 m pC nC c0 c1 c2 c3 c4 c5 junk fmt W b5,
  0 <= fmt < 3 -> (if fmt =? 0 then 8 else 9) <= W < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz (iwbits_of fmt W b5))])
    (bsg (wz (symaddr (Symbols.Asan.s_rt_settings_decode + 0x398))) sx (wz W) (wz (if fmt =? 1 then 1 else 0))
       (wz (if fmt =? 0 then 1 else 0)) a0 a2 a3 (wz (if fmt =? 2 then 16 else 0)) a6 (wz b5) t3 t4 t5 t6 m).
Proof.
  intros until b5. intros Hf HW Hb SM.
  assert (FF : fmt = 0 \/ fmt = 1 \/ fmt = 2) by lia.
  destruct FF as [ -> |[ -> | -> ]]; cbn [Z.eqb Pos.eqb] in *; do 3 zs;
    to (symaddr (Symbols.Asan.s_rt_settings_decode + 0x3b0)).
  1-2: eapply (sd_iw_nr) with (fmt := 0) (W := W); [lia| |lia|exact Hb|exact SM]; cbn [Z.eqb andb];
    destruct (Z.ltb_spec W 9); lia.
  1-2: eapply sd_iw_raw; [lia|exact Hb|exact SM].
  1-2: eapply (sd_iw_nr) with (fmt := 2) (W := W); [lia|reflexivity|lia|exact Hb|exact SM].
Qed.

Notation B1 := (bv_unsigned (bb 1)).
Notation B2 := (bv_unsigned (bb 2)).
Notation B3 := (bv_unsigned (bb 3)).
Notation B4 := (bv_unsigned (bb 4)).
Notation B5 := (bv_unsigned (bb 5)).
(** the record at the end, from the first two fields, the format and the window *)
Definition sd_fin (c0 c1 : word) (fmt W : Z) : list cell :=
  [C4 c0; C4 c1; C4 (wz fmt); C4 (wz W); C4 (wz (wbits_of fmt W)); C4 (wz (1 + B4 mod 9)); C4 (wz (iwbits_of fmt W
      B5))].
(** a field read back from the record *)
Ltac sx32 := rewrite U_run_init.ri_sx32_small by lia.

(** from 0x294: window and format are known, four bytes are read *)
Lemma sd_j4 : forall t4 t5 t6 a3 m c0 c1 junk fmt W,
  0 <= fmt < 3 -> (if fmt =? 0 then 8 else 9) <= W < 16 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; C4 (wz fmt); C4 (wz W); CB 12 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 fmt W))
    (bst (wz (symaddr (Symbols.Asan.s_rt_settings_decode + 0x294))) (wz W) (wz (if fmt =? 1 then 1 else 0))
       (wz (if fmt =? 0 then 1 else 0)) a3 (wz (if fmt =? 2 then 16 else 0)) (wz (Z.shiftr C 3)) (wz (wbits_of fmt W))
       t4 t5 t6 m).
Proof.
  intros until W. intros Hf HW SM. unfold sd_fin. opn.
  remember (wz (if fmt =? 2 then 16 else 0)) as f2 eqn:E2. remember (wz (if fmt =? 1 then 1 else 0)) as f1 eqn:E1.
  remember (wz (if fmt =? 0 then 1 else 0)) as f0 eqn:E0. remember (wz (wbits_of fmt W)) as wb eqn:Ewb.
  pose proof (byte_rng (bb 4)) as Hb4. pose proof (byte_rng (bb 5)) as Hb5.
  shs 4 16. do 4 zstep. chk 31%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x2a8)).
  zstep. cz8. zstep. zs.
  - (* no byte left *)
    shs 5 20. do 4 zstep. chk 14%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x384)).
    do 4 zstep. rewrite (Zer 4) by lia. rewrite (Zer 5) by lia. subst f0 f1 f2 wb.
    eapply sd_j5; [exact Hf|exact HW|lia|]. memb idtac.
  - assert (N4 : 4 < n) by lia. replace (Z.min n 4) with 4 in * by lia. zstep.
    rd 4 31%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x2dc)).
    revert Hb4. generalize (bv_unsigned (bb 4)). intros y Hb4.
    do 4 zstep. shs 5 20. do 2 zstep. chk 9%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x30c)).
    do 3 zs. fb y Hb4 (y / 9). do 3 zs. fb y Hb4 (y mod 9). do 2 zs. fb y Hb4 (1 + y mod 9). zstep. zs.
    + (* five bytes *)
      zstep. rewrite (Zer 5) by lia. subst f0 f1 f2 wb. eapply sd_j5; [exact Hf|exact HW|lia|]. memb idtac.
    + replace (p + 4 + 1) with (p + 5) in * by lia.
      rd 5 30%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x350)).
      do 3 zstep. subst f0 f1 f2 wb. eapply sd_j5; [exact Hf|exact HW|exact Hb5|]. memb idtac.
Qed.

(** from 0x264: zlib format *)
Lemma sd_j3z : forall t1 t2 t3 t4 t5 t6 a3 a4 m c0 c1 junk b3,
  0 <= b3 < 256 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; C4 (wz 0); CB 16 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 0 (window_of 0 b3)))
    (bst (wz (symaddr (Symbols.Asan.s_rt_settings_decode + 0x264))) (wz b3) t1 t2 a3 a4 (wz (Z.shiftr C 3)) t3 t4 t5
        t6 m).
Proof.
  intros until b3. intros Hb SM. opn. change (window_of 0 b3) with (8 + b3 mod 8).
  pose proof (Z.mod_pos_bound b3 8 ltac:(lia)) as HW.
  shs 3 12. do 4 zstep. chk 7%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x278)).
  do 4 zstep. fb b3 Hb (8 + b3 mod 8). do 3 zstep.
  eapply sd_j4 with (fmt := 0); [lia|cbn [Z.eqb]; lia|]. memb idtac.
Qed.

(** from 0x448: raw or gzip *)
Lemma sd_j3w : forall t1 t2 t3 t4 t5 t6 a3 m c0 c1 junk fmt b3,
  fmt = 1 \/ fmt = 2 -> 0 <= b3 < 256 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; C4 (wz fmt); CB 16 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 fmt (window_of fmt b3)))
    (bst (wz (symaddr (Symbols.Asan.s_rt_settings_decode + 0x448))) (wz b3) t1 t2 a3 (wz fmt) (wz (Z.shiftr C 3))
       t3 t4 t5 t6 m).
Proof.
  intros until b3. intros Hf Hb SM. opn.
  replace (window_of fmt b3) with (9 + b3 mod 7) by (destruct Hf; subst fmt; reflexivity).
  pose proof (Z.mod_pos_bound b3 7 ltac:(lia)) as HW.
  shs 3 12. do 4 zstep. chk 8%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x45c)).
  do 3 zs. fb b3 Hb (b3 * 37 / 256). do 3 zs. fb b3 Hb ((b3 - b3 * 37 / 256) / 2). do 2 zs. fb b3 Hb (b3 / 7).
  do 3 zs. fb b3 Hb (b3 mod 7). do 2 zs. fb b3 Hb (9 + b3 mod 7). do 2 zstep.
  destruct Hf; subst fmt; zs; do 4 zstep; [|zstep].
  - fb b3 Hb (wbits_of 1 (9 + b3 mod 7)). eapply sd_j4 with (fmt := 1); [lia|cbn [Z.eqb Pos.eqb]; lia|]. memb idtac.
  - fb b3 Hb (wbits_of 2 (9 + b3 mod 7)). eapply sd_j4 with (fmt := 2); [lia|cbn [Z.eqb Pos.eqb]; lia|]. memb idtac.
Qed.

(** from 0x248: the input ends before the format byte *)
Lemma sd_j2e : forall t0 t1 t2 t3 t4 t5 t6 a3 a4 m c0 c1 junk,
  n <= 2 ->
  sd_mem (p + Z.min n 2) (n - Z.min n 2) [C4 c0; C4 c1; CB 20 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 (B2 mod 3) (window_of (B2 mod 3) B3)))
    (bst (wz (symaddr (Symbols.Asan.s_rt_settings_decode + 0x248))) t0 t1 t2 a3 a4 (wz (Z.shiftr C 3)) t3 t4 t5 t6 m).
Proof.
  intros until junk. intros N2 SM. opn. rewrite (Zer 2), (Zer 3) by lia. change (0 mod 3) with 0.
  shs 2 8. do 4 zstep. chk 6%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x25c)).
  do 2 zstep. eapply sd_j3z; [lia|]. memb idtac.
Qed.

(** from 0x15c: the strategy's index is in a3; the format's byte and the window's *)
Lemma sd_j1 : forall t1 t2 t3 t4 t5 t6 a3 a4 m c0 junk,
  1 <= n -> t1 = wz (n - Z.min n 2) -> a3 = wz (B1 mod 5) ->
  sd_mem (p + Z.min n 2) (n - Z.min n 2) [C4 c0; CB 24 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin c0 (wz (strategy_of B1)) (B2 mod 3) (window_of (B2 mod 3) B3)))
    (bst (wz (symaddr (Symbols.Asan.s_rt_settings_decode + 0x15c))) (wz (Z.shiftr C 3 + SHB)) t1 t2
       a3 a4 (wz (Z.shiftr C 3)) t3 t4 t5 t6 m).
Proof.
  intros until junk. intros N1 -> -> SM. opn. change (strategy_of B1) with (B1 mod 5).
  pose proof (Z.mod_pos_bound B1 5 ltac:(lia)) as Hx. revert Hx. generalize (B1 mod 5). intros x Hx.
  destruct (shT _ x MU Hx) as (sb & RB & OK). pose proof (tbl_ro _ x MI Hx) as TB.
  assert (HL : Z.shiftl x 2 = 4 * x) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  do 4 zstep.
  let T := eval cbv delta [rta_strategy_table] in rta_strategy_table in change rta_strategy_table with T in *;
    assert (HQ : 0 < T + Z.shiftl x 2 < 2 ^ 20) by lia; clear HL;
    revert RB OK TB HQ; generalize (T + Z.shiftl x 2). intros Q RB OK TB HQ.
  do 3 zstep. chk 8%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x17c)).
  shs 1 4. do 5 zstep. sx32. clear TB. chk 29%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x194)).
  zstep. zs.
  - (* the input ends *)
    eapply sd_j2e; [lia|]. memb idtac.
  - assert (N3 : 3 <= n) by lia. clear N1. replace (Z.min n 2) with 2 in * by lia.
    rd 2 8%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x1b8)).
    pose proof (byte_rng (bb 2)) as Hb. revert Hb. generalize B2. intros y Hb.
    do 5 zstep. shs 2 8. zstep. chk 30%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x1e8)).
    do 3 zstep. fb y Hb (y / 3). do 3 zstep. fb y Hb (y mod 3).
    pose proof (Z.mod_pos_bound y 3 ltac:(lia)) as Hf. revert Hf. generalize (y mod 3). intros fmt Hf.
    zstep. zs.
    + rewrite (Zer 3) by lia. zstep. zs.
      * assert (fmt = 0) by lia. subst fmt. eapply sd_j3z; [lia|]. memb idtac.
      * eapply sd_j3w; [lia|lia|]. memb idtac.
    + replace (p + 2 + 1) with (p + 3) in * by lia.
      rd 3 8%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x224)).
      do 2 zstep. zs.
      * assert (fmt = 0) by lia. subst fmt. eapply sd_j3z; [apply byte_rng|]. memb idtac.
      * zstep. eapply sd_j3w; [lia|apply byte_rng|]. memb idtac.
Qed.

(** the whole function *)
Lemma sd_all : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 junk,
  mem_inv psegs m0 -> stk psegs m0 lo SP -> rw_cells psegs m0 C [C8 (wz p); C8 (wz n)] -> rw_cells psegs m0 S [CB 28
      junk] ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin (wz (level_of (bv_unsigned (bb 0)))) (wz (strategy_of B1)) (B2 mod 3) (window_of (B2 mod 3) B3)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz C) (wz S) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       F (wz (symaddr Symbols.Asan.s_rt_settings_decode)) fc None m0 (seg_rom psegs)).
Proof.
  intros until junk. intros MI ST CUR SC.
  pose proof (munch_refl fp m0) as MU. unfold fp in MU. pose proof (wmono_refl psegs m0) as WM.
  destruct Gsh as [G1 G2]. unfold rta_got_shadow, rta_shadow_dyn in G1, G2, LG.
  assert (SZ : cells_size [CB 28 junk] = 28%nat) by reflexivity.
  carve_frame 16%nat ST.
  do 10 zstep. clear G1 G2. cz8. do 2 zstep. zs.
  - (* no byte *)
    rewrite (Zer 0), (Zer 1) by lia. destruct (shS _ 0 MU ltac:(lia)) as (sb & RB & OK).
    change (4 * 0) with 0 in RB, OK. rewrite Z.add_0_r in RB, OK.
    do 3 zstep. chk 15%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x12c)).
    do 4 zstep. shs 1 4. do 2 zstep. chk 6%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x148)).
    do 2 zstep. eapply sd_j2e; [lia|]. memb idtac.
  - assert (N1 : 1 <= n) by lia. zstep.
    rd 0 8%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x5c)).
    pose proof (byte_rng (bb 0)) as Hb. revert Hb. generalize (bv_unsigned (bb 0)). intros y Hb.
    do 4 zstep. destruct (shS _ 0 MU ltac:(lia)) as (sb & RB & OK).
    change (4 * 0) with 0 in RB, OK. rewrite Z.add_0_r in RB, OK.
    zstep. chk 29%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0x88)).
    do 3 zs. fb y Hb (y * 117 / 256). do 3 zs. fb y Hb ((y - y * 117 / 256) / 2). do 2 zs. fb y Hb (y / 11).
    do 3 zs. fb y Hb (y mod 11). zs. fb y Hb (y mod 11). zs. fb y Hb (level_of y). zstep. zs.
    + (* one byte *)
      cz8. zstep. eapply sd_j1; [lia|f_equal; lia|f_equal; rewrite (Zer 1) by lia; rewrite Z.mod_0_l by lia; lia|].
      memb idtac.
    + rd 1 8%positive (symaddr (Symbols.Asan.s_rt_settings_decode + 0xe0)).
      pose proof (byte_rng (bb 1)) as Hb1. change (strategy_of B1) with (B1 mod 5). remember B1 as y1 eqn:Ey.
      do 5 zstep. fb y1 Hb1 (y1 / 5). do 4 zstep. fb y1 Hb1 (y1 mod 5). zstep. subst y1.
      eapply sd_j1; [lia|f_equal; lia|reflexivity|]. memb idtac.
Qed.
End SD.

Lemma shad_le : forall a b, a <= b -> shad a <= shad b.
Proof. intros a b H. unfold shad. pose proof (Z.div_le_mono a b 8 ltac:(lia) H). lia. Qed.

(** the shadow of the objects lies outside the memory that the function writes, wherever the record is *)
Lemma sd_dsh : forall sp lo C S p k a,
  lo <= sp - 16 -> 0 <= C -> C mod 8 = 0 -> 0 <= S -> 0 <= p -> k <= 6 -> sp <= C ->
  (sp <= S \/ (S + 28 <= shad 0 \/ (shad Mem.UTOP <= S /\ C + 16 <= Mem.UTOP /\ p + 6 <= Mem.UTOP))) ->
  shad C + 2 <= lo -> shad p + 2 <= lo -> shad S + 5 <= lo -> shad rta_strategy_table + 4 <= lo ->
  C <= a < C + 16 \/ p <= a < p + k \/ S <= a < S + 28 \/ rta_strategy_table <= a < rta_strategy_table + 20 ->
  disjoint_from [(sp - 16, sp); (C, C + 16); (S, S + 28)] (shad a) 1.
Proof.
  intros sp lo C S p k a L HC HC8 HS Hp Hk HSP SPS H1 H2 H3 H4 R.
  let T := eval cbv delta [rta_strategy_table] in rta_strategy_table in
    assert (TT : rta_strategy_table = T) by reflexivity.
  assert (TU : Mem.UTOP = 140737488355328) by reflexivity.
  assert (S4 : S <= a < S + 28 -> shad a <= shad S + 4).
  { intros X. pose proof (shad_le a (S + 27) ltac:(lia)) as Y. unfold shad in *.
    assert (E : (S + 27) / 8 <= S / 8 + 4) by (clear; Z.div_mod_to_equations; lia). lia. }
  assert (LL : shad a + 1 <= lo).
  { destruct R as [R|[R|[R|R]]].
    - pose proof (shad_le a (C + 8 + 7) ltac:(lia)) as X. unfold shad in *.
      assert (E : (C + 8 + 7) / 8 = C / 8 + 1) by (clear - HC8; Z.div_mod_to_equations; lia). lia.
    - pose proof (shad_le a (p + 5) ltac:(lia)) as X. pose proof (shad_near p 5 ltac:(lia)). lia.
    - specialize (S4 R). lia.
    - pose proof (shad_le a (rta_strategy_table + 19) ltac:(lia)) as X.
      change (shad (rta_strategy_table + 19)) with (shad rta_strategy_table + 2) in X. lia. }
  assert (LS : shad a + 1 <= S \/ S + 28 <= shad a).
  { destruct SPS as [X|[X|(X & XC & XP)]].
    - left. lia.
    - right. pose proof (shad_le 0 a ltac:(lia)). lia.
    - left. assert (EU : shad (Mem.UTOP - 1) = shad Mem.UTOP - 1) by reflexivity.
      destruct (Z_lt_le_dec a Mem.UTOP) as [LU|LU]; [pose proof (shad_le a (Mem.UTOP - 1) ltac:(lia)); lia|].
      specialize (S4 ltac:(lia)). change (shad Mem.UTOP) with 17594333495296 in X. unfold shad, SHB in *.
      pose proof (Z.mul_div_le S 8 ltac:(lia)). lia. }
  cbn [disjoint_from]. lia.
Qed.

(** the model's record from the six bytes *)
Lemma sd_fin_eq : forall bs : list byte, let bb := fun k => nth (Z.to_nat k) bs (Z_to_bv 8 0) in
  U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs))) =
  sd_fin bb (wz (level_of (bv_unsigned (bb 0)))) (wz (strategy_of (bv_unsigned (bb 1)))) (bv_unsigned (bb 2) mod 3)
    (window_of (bv_unsigned (bb 2) mod 3) (bv_unsigned (bb 3))).
Proof. intros bs. destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 bs]]]]]]; reflexivity. Qed.

Theorem rta_settings_decode_proofF : rta_settings_decode_stmtF.
Proof.
  unfold rta_settings_decode_stmtF. intros until junk.
  intros ST LO LOG -> -> C0 CA CH S0 SH CUR DAT LEN SET Hp Hp2 Hn SC ZS AP AS AT SPC SPS DP D1 D2 D3 H1 H2 H3 H4 MI.
  rewrite sd_fin_eq.
  eapply evt_mono; [eapply (sd_all ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo C S p n
                              (fun k => nth (Z.to_nat k) bs (Z_to_bv 8 0))); try eassumption|].
  - destruct SPS; lia.
  - intros a R. apply (sd_dsh (bv_unsigned sp) lo C S p (Z.min n 6)); try assumption; lia.
  - intros k Hk. unfold fp. cbn [disjoint_from]. lia.
  - intros k Hk. pose proof (sd_ro_nth m p bs (Z.to_nat k) DAT ltac:(lia)) as R. rewrite Z2Nat.id in R by lia. exact R.
  - intros k Hk. rewrite nth_overflow by lia. reflexivity.
  - intros ms' (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & E & SM). do 16 eexists.
    split; [exact E|exact SM].
Qed.

Theorem rta_settings_decode_proof_h : rta_settings_decode_stmt.
Proof. exact (rta_settings_decode_frozen_of_F rta_settings_decode_proofF). Qed.
