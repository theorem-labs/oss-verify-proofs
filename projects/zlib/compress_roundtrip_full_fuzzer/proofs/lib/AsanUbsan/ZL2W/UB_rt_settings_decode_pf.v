(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_settings_decode_pf — the proof of UB_rt_settings_decodeF's and UB_rt_settings_decode's statements
      (ASan + UBSan image)

      rt_settings_decode reads up to six bytes, one after the other by calls of rt_u8, and fills a record of seven
      integers.  The proof walks each stretch of its code once, between these joins (offsets from the function's
      start):

        0x000 sd_all   nothing read
        0x03c sd_j0    byte 0 read; level
        0x098 sd_j1    byte 1 read; strategy, from the table
        0x100 sd_j2    byte 2 read; format
        0x138 sd_j3    byte 3 read; window
        0x178 sd_j4    window known; window bits
        0x1dc sd_j5    byte 4 read; memory level
        0x234 sd_j6    byte 5 read; the least window that inflate may use
        0x24c sd_iw_raw, sd_iw_nr: inflate's window
        0x2f4 sd_epi   the last store and the return

      The state at a join is [sd_mem]: only the stack frame, the cursor and the record are written, the cursor
      stands after [min n k] of the n bytes, and the record holds the fields so far as functions of the bytes read,
      which are variables.  rt_u8 gives 0 past the end ([bb], hypothesis [Zer]), so the number of bytes makes no case
      ([sd_u8]).  Each lemma goes from its join to the return and uses the lemma of the next join.

      ASan's tests: the shadow byte of a word of the record or of the table is a variable that lets four bytes pass
      ([okb], [shS], [shT]); [chk] crosses the test and its slow path once ([okb] and [chk] stand in UB_shadow_test.v).
      Where the record stands (stack below the frame, or ASan's fake stack) enters only in [sd_dsh]: the shadow is not
      written.  UBSan's tests go by the bounds of the values ([zs]).  The compiler's multiplications for [b % k] are
      checked by computation over the 256 values of one byte ([fb]), or over two small variables ([enumxy]).
      What the walks of this function in all four programs need stands in RtSettingsKit.v. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA2
  AsanUbsan.ZL2W.UB_shadow_test AsanUbsan.ZL2W.UB_rt_settings_decode AsanUbsan.ZL2W.UB_rt_settings_decodeF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_settings_decode
  AsanUbsan.ZL2W.UB_rt_cur Core.ZL2W.UU_rt_cur Core.ZL2W.U_run_init AsanUbsan.ZL2W.UB_rt_piece Core.ZL2W.UU_rt_piece.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtSettingsKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Notation psegs := RtImageB.rtb_psegs.

(** UBSan's overflow tests compare a 32-bit result with the 64-bit one: no overflow, so they are equal *)
Lemma sw32 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x H. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32 / 2) with (2 ^ 31). lia.
Qed.

Ltac brks := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?sg64 in K by lia; try (exfalso; lia).

(** k - y - 1 as the code computes it, k + not y *)
Lemma sw_not : forall k y, 0 <= k < 16 -> 0 <= y < 16 -> bv_swrap 32 (k + Z.lxor y 18446744073709551615) = k - y - 1.
Proof. intros k y Hk Hy. enumxy k Hk y Hy. Qed.
Lemma sw_not0 : forall k, 0 <= k < 16 -> bv_swrap 32 (k + 18446744073709551615) = k - 1.
Proof. intros k Hk. enum k Hk. Qed.

(** one step; a 32-bit wrap that lia decides goes, a branch that lia decides is taken *)
Ltac sw := match goal with
  | |- context [bv_swrap 32 (?k + Z.lxor ?y 18446744073709551615)] => rewrite (sw_not k y) by lia
  | |- context [bv_swrap 32 (?k + 18446744073709551615)] => rewrite (sw_not0 k) by lia
  | |- context [bv_swrap 32 ?x] => rewrite (sw32 x) by lia; rewrite ?Z.add_0_r end.
Local Ltac zs := zstep; repeat sw;
  lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => brks | _ => idtac end.

(** steps up to pc *)
Ltac to pc := repeat (lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
  | |- _ => zs end).

Local Ltac solve_load ::= first [ load_sh | solve_load_base | solve_load_image ].

(** the strategy table's entries *)
Lemma tbl_ro : forall m k, mem_inv psegs m -> 0 <= k < 5 ->
  ro_cells psegs m (rtb_strategy_table + Z.shiftl k 2) [C4 (wz k)].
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
(** the shadow byte of an aligned word stands for the word's four bytes *)
Lemma div4 : forall a, a mod 4 = 0 -> (a + 3) / 8 = a / 8 /\ (a + 3) mod 8 = a mod 8 + 3.
Proof. intros a H. Z.div_mod_to_equations; lia. Qed.
Lemma mod4_add : forall a i, a mod 4 = 0 -> (a + 4 * i) mod 4 = 0.
Proof. intros a i H. replace (a + 4 * i) with (a + i * 4) by lia. rewrite Z.mod_add by lia. exact H. Qed.

(** UBSan's alignment test on the record's address *)
Lemma land3 : forall a, dfact (a mod 4 = 0) -> Z.land a 3 = 0.
Proof. intros a H. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact H. Qed.

Section SD.
Variables (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv
    32).
Variables (m0 : word -> option byte) (lo C S p n : Z) (bb : Z -> byte).
Notation SP := (bv_unsigned sp).

(** the memory that the function writes *)
Definition fp : list (Z * Z) := [(SP - 80, SP); (C, C + 16); (S, S + 28)].

(** the memory part of every join: what is written, the unused stack, the saved registers, the cursor, the record *)
Definition sd_mem (pC nC : Z) (cs : list cell) (m : word -> option byte) : Prop :=
  munch fp m0 m /\ wmono psegs m0 m /\ mem_inv psegs m /\ stk psegs m lo (SP + -64)
  /\ rw_cells psegs m (SP + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ rw_cells psegs m C [C8 (wz pC); C8 (wz nC)] /\ rw_cells psegs m S cs /\ cells_size cs = 28%nat.

(** the state in the function's body: s0 the record, s1 the cursor, s4 the shadow's base *)
Notation bst pc r a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 m :=
  (MS (mkR r (wz (SP + -64)) gp tp t0 t1 t2 (wz S) (wz C) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 (wz SHB) r5 r6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F pc fc None m (seg_rom psegs)) (only parsing).

Definition sd_post (pC nC : Z) (cs : list cell) (ms' : machine_state) : Prop :=
  exists (a0' a1' a2' a3' a4' a5' a6' a7' : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch fp m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m' /\ stk psegs m' lo SP
    /\ rw_cells psegs m' C [C8 (wz pC); C8 (wz nC)] /\ rw_cells psegs m' S cs.

(** arithmetic facts about the addresses; those that the steps do not need stay folded *)
Hypothesis Llo : 0 <= lo.
Hypothesis Lsp : lo <= SP - 80.
Hypothesis HC : 0 < C.
Hypothesis HC2 : C + 16 <= 2 ^ 64.
Hypothesis HSPC : SP <= C.
Hypothesis HS : 0 < S.
Hypothesis HS4 : dfact (S mod 4 = 0).
Hypothesis HS2 : S + 28 <= 2 ^ 64.
Hypothesis HSPS : SP <= S \/ S + 28 <= lo.
Hypothesis HCS : C + 16 <= S \/ S + 28 <= C.
Hypothesis Hn : 0 <= n < 2 ^ 64.
(** the places that the function only reads lie outside what it writes *)
Hypothesis Dsh : dfact (forall a, C <= a < C + 16 \/ p <= a < p + Z.min n 6 \/ S <= a < S + 28
     \/ rtb_strategy_table <= a < rtb_strategy_table + 20 -> disjoint_from fp (shad a) 1).
Hypothesis Dgot : dfact (disjoint_from fp rtb_got_shadow 8 /\ disjoint_from fp rtb_shadow_dyn 8).
Hypothesis Ddat : dfact (forall k, 0 <= k < Z.min n 6 -> disjoint_from fp (p + k) 1).
Hypothesis Hp : dfact (0 < p /\ p + 6 < 2 ^ 64 /\ C mod 8 = 0 /\ rtb_shadow_dyn + 8 <= lo
   /\ (SP <= p \/ p + 6 <= lo) /\ (C + 16 <= p \/ p + 6 <= C) /\ shad C + 2 <= lo /\ shad p + 2 <= lo).
Hypothesis Gsh : UB_rt_cur.rtb_shadow_cells m0.
Hypothesis Zsh : zshR psegs m0 C 2.
Hypothesis Ap : acc psegs m0 p (Z.min n 6).
Hypothesis As : acc psegs m0 S 28.
Hypothesis At : acc psegs m0 rtb_strategy_table 20.
Hypothesis Dat : forall k, 0 <= k < Z.min n 6 -> ro_cells psegs m0 (p + k) [C1 (bb k)].
Hypothesis Zer : forall k, Z.min n 6 <= k -> bv_unsigned (bb k) = 0.

(** a shadow byte that lets four bytes pass, as the code reads it *)
Lemma sh4 : forall m X N a, munch fp m0 m -> acc psegs m0 X N -> 0 <= X -> X <= a -> a + 4 <= X + N -> a mod 4 = 0 ->
  disjoint_from fp (shad a) 1 ->
  exists b, ro_cells psegs m (Z.shiftr a 3 + SHB) [C1 b] /\ dfact (okb b a).
Proof.
  intros m X N a MU AC HX H1 H2 HM HD. destruct (AC (a + 3 - X) ltac:(lia)) as (b & Hb & Hok).
  replace (X + (a + 3 - X)) with (a + 3) in Hb, Hok by lia.
  destruct (div4 a HM) as [E1 E2]. exists b. split.
  - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold shad in Hb. rewrite E1 in Hb.
    eapply ro_cells_transport; [split; [cbn; tauto|exact Hb]|exact MU|exact HD].
  - destruct Hok as [H|[H H3]]; [left; exact H|right]. rewrite E2 in H3. lia.
Qed.

Lemma shS : forall m i, munch fp m0 m -> 0 <= i < 7 ->
  exists b, ro_cells psegs m (Z.shiftr (S + 4 * i) 3 + SHB) [C1 b] /\ dfact (okb b (S + 4 * i)).
Proof.
  intros m i MU Hi. eapply (sh4 m S 28 (S + 4 * i) MU As); try lia; try (apply mod4_add; exact HS4).
  apply (Dsh (S + 4 * i)); lia.
Qed.

Lemma shT : forall m i, munch fp m0 m -> 0 <= i < 5 ->
  exists b, ro_cells psegs m (Z.shiftr (rtb_strategy_table + Z.shiftl i 2) 3 + SHB) [C1 b]
    /\ dfact (okb b (rtb_strategy_table + Z.shiftl i 2)).
Proof.
  intros m i MU Hi. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
  eapply (sh4 m rtb_strategy_table 20 _ MU At); try (unfold rtb_strategy_table; lia);
    try (rewrite (Z.mul_comm i); apply mod4_add; reflexivity).
  apply Dsh; lia.
Qed.

(** one call of rt_u8: the next byte of the input, or 0 past its end *)
Lemma sd_u8 : forall Q r k cs m a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 pc,
  0 <= k < 6 -> ret_pc r = pc ->
  sd_mem (p + Z.min n k) (n - Z.min n k) cs m ->
  (forall a1 a2 a3 a4 a5 a6 a7 m', sd_mem (p + Z.min n (k + 1)) (n - Z.min n (k + 1)) cs m' ->
     evt psegs Q (bst pc r (wz (bv_unsigned (bb k))) a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 m')) ->
  evt psegs Q (bst (wz rtb_u8_entry) r (wz C) a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 m).
Proof.
  intros until pc. intros Hk Hpc (MU & WM & MI & ST & FR & CUR & SC & SZ) H.
  destruct Hp as (P0 & P6 & C8 & LG & DP & DC & SHC & SHP). destruct Gsh as [G1 G2]. destruct Dgot as [DG1 DG2].
  assert (Ex : exists bs, length bs = Z.to_nat (Z.min (n - Z.min n k) 1) /\ UU_rt_cur.u8_of bs = bv_unsigned (bb k)
     /\ ro_cells psegs m (p + Z.min n k) (map C1 bs)).
  { destruct (Z_lt_le_dec k n) as [L|L].
    - exists [bb k]. split; [cbn [length]; lia|]. split; [reflexivity|]. rewrite Z.min_r by lia.
      eapply ro_cells_transport; [exact (Dat k ltac:(lia))|exact MU|exact (Ddat k ltac:(lia))].
    - exists []. split; [cbn [length]; lia|]. split; [cbn; symmetry; apply Zer; lia|].
      apply UU_rt_piece.ro_nilG. lia. }
  destruct Ex as (bs & EL & EV & RB).
  assert (BS : 0 <= SP + -64 < 2 ^ 64) by (pose proof (bv_unsigned_in_range 64 sp); unfold bv_modulus in *;
    change (2 ^ Z.of_N 64) with (2 ^ 64) in *; lia).
  eapply evt_cut; [eapply (UB_rt_piece.rtb_u8c_spec) with (lo := lo) (bs := bs); try eassumption; try lia|].
  - split; (eapply ro_cells_transport; [eassumption|exact MU|assumption]).
  - eapply bytes_at_transport; [exact Zsh|exact MU|]. cbn [repeat length].
    pose proof (Dsh C ltac:(lia)) as D1. pose proof (Dsh (C + 8) ltac:(lia)) as D2.
    unfold fp in *. cbn [disjoint_from] in *. change (Z.of_nat 2) with 2.
    rewrite shad8 in D2. lia.
  - intros i Hi. assert (i = 0) by lia. subst i. destruct (Ap k ltac:(lia)) as (b & Hb & Hok).
    exists b. rewrite Z.add_0_r. rewrite Z.min_r by lia. split; [|exact Hok].
    eapply bytes_at_transport; [exact Hb|exact MU|]. apply (Dsh (p + k)); lia.
  - pose proof (shad_near p (Z.min n k) ltac:(lia)). lia.
  - intros ms' (? & ? & ? & ? & ? & ? & ? & m' & -> & MU' & WM' & MI' & ST' & CUR'). rewrite Hpc, EV.
    apply H.
    assert (MU2 : munch fp m m').
    { eapply munch_weaken; [|exact MU']. unfold sub_fp, fp. cbn [outside]. intros; lia. }
    split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption|]. split; [exact MI'|].
    split; [exact ST'|].
    split; [eapply rw_cells_transport; [exact FR|exact MU'|exact WM'|cbn [disjoint_from cells_size csize Nat.add];
      change (Z.of_nat 64) with 64; lia]|].
    split.
    + replace (p + Z.min n (k + 1)) with (p + Z.min n k + Z.min (n - Z.min n k) 1) by lia.
      replace (n - Z.min n (k + 1)) with (n - Z.min n k - Z.min (n - Z.min n k) 1) by lia. exact CUR'.
    + split; [|exact SZ]. eapply rw_cells_transport; [exact SC|exact MU'|exact WM'|].
      rewrite SZ. cbn [disjoint_from]. change (Z.of_nat 28) with 28. lia.
Qed.

(** the facts of a join, opened; the shadow byte of record word i, or of table entry i, at the current memory *)
Ltac opn := lazymatch goal with H : sd_mem _ _ _ _ |- _ =>
  destruct H as (MU & WM & MI & ST & FR & CUR & SC & SZ); unfold fp in MU end.
Ltac shs i a := lazymatch goal with MU : munch _ _ ?m |- _ =>
  let b := fresh "b" in let RB := fresh "RB" in let OK := fresh "OK" in
  destruct (shS m i MU ltac:(lia)) as (b & RB & OK); change (S + 4 * i) with (S + a) in RB, OK end.
(** from 0x2f4: inflate's window is known; the last store and the return *)
Lemma sd_epi : forall r a0 a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 m pC nC c0 c1 c2 c3 c4 c5 junk v,
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz v)])
    (bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x2f4))) r a0 (wz v) a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 m).
Proof.
  intros until v. intros SM. opn. shs 6 24.
  do 4 zstep. chk 14%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x308)).
  do 11 zstep. release_frame FR ST (bv_unsigned sp).
  apply evt_done. do 9 eexists. split; [reflexivity|]. unfold fp. repeat (split; [assumption|]). exact SC.
Qed.

(** raw format, from 0x24c *)
Lemma sd_iw_raw : forall r a2 a3 a4 a5 a6 a7 r5 r6 m pC nC c0 c1 c2 c3 c4 c5 junk w b5,
  9 <= w < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz (iwbits_of 1 w b5))])
    (bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x24c))) r (wz b5) (wz w) a2 a3 a4 a5 a6 a7 (wz 1)
        (wz w)
       r5 r6 m).
Proof.
  intros until b5. intros Hw Hb SM.
  do 9 zs. rewrite sd_remuw_z by lia.
  pose proof (Z.mod_pos_bound b5 (16 - w) ltac:(lia)) as HB.
  remember (b5 mod (16 - w)) as r1 eqn:Er.
  do 7 zs.
  assert (E : iwbits_of 1 w b5 = 0 - (w + r1)) by (rewrite Er; change (iwbits_of 1 w b5) with (- (w + b5 mod (16 - w)));
    lia).
  rewrite E. eapply sd_epi. exact SM.
Qed.

(** the value in a1 is the model's *)
Ltac iwv V :=
  lazymatch type of V with ?L = _ => lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    let x := eval cbv beta iota delta [tget mkR] in (tget 12%positive R) in
    lazymatch x with Some (Z_to_bv 64 ?v) => let E := fresh "E" in
      assert (E : L = v) by (rewrite V; cbn [Z.eqb Pos.eqb]; repeat (match goal with
        | |- context [if ?x <? ?y then _ else _] => destruct (Z.ltb_spec x y)
        | |- context [if ?x =? ?y then _ else _] => destruct (Z.eqb_spec x y) end; try lia); lia);
      rewrite E end end end.

(** zlib or gzip, from 0x24c *)
Lemma sd_iw_nr : forall r a2 a3 a4 a5 a6 a7 r5 r6 m pC nC c0 c1 c2 c3 c4 c5 junk fmt W w b5,
  fmt = 0 \/ fmt = 2 -> w = (if (fmt =? 0) && (W <? 9) then 9 else W) -> 9 <= w < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz (iwbits_of fmt W b5))])
    (bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x24c))) r (wz b5) (wz w) a2 a3 a4 a5 a6 a7 (wz fmt)
        (wz W)
       r5 r6 m).
Proof.
  intros until b5. intros Hf Ew Hw Hb SM.
  do 7 zs. zstep.
  match goal with |- context [bv_swrap 32 ?e] => assert (E : bv_swrap 32 e = 2 * (17 - w)) by (enum w Hw);
    rewrite E; clear E end.
  zs. zs. rewrite sd_remuw_z by lia.
  pose proof (Z.mod_pos_bound b5 (2 * (17 - w)) ltac:(lia)) as Hk.
  remember (b5 mod (2 * (17 - w))) as k eqn:Ek.
  assert (Hk' : 0 <= k < 16) by lia.
  pose proof (sd_iw_eq fmt W w b5 k Hf Ew Ek) as V.
  zs. zs. destruct (Z.ltb_spec (16 - w) k) as [Lk|Lk]; cbn [Z.b2z].
  - zs. zs.
    match goal with |- context [Z.land ?a ?b] => assert (E : Z.land a b = 17 - w) by (enum w Hw); rewrite E; clear E
        end.
    to (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x2f4)); iwv V; eapply sd_epi; exact SM.
  - zs. zs. rewrite Z.land_0_l. destruct Hf; subst fmt; do 4 zs;
    match goal with |- context [Z.shiftl (Z.b2z (?x <? 1)) 4] =>
      let v := eval vm_compute in (Z.shiftl (Z.b2z (x <? 1)) 4) in change (Z.shiftl (Z.b2z (x <? 1)) 4) with v end;
    to (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x2f4)); iwv V; eapply sd_epi; exact SM.
Qed.

Notation B4 := (bv_unsigned (bb 4)).
Notation B5 := (bv_unsigned (bb 5)).
(** the record at the end, from the first two fields, the format and the window *)
Definition sd_fin (c0 c1 : word) (fmt W : Z) : list cell :=
  [C4 c0; C4 c1; C4 (wz fmt); C4 (wz W); C4 (wz (wbits_of fmt W)); C4 (wz (1 + B4 mod 9)); C4 (wz (iwbits_of fmt W
      B5))].
(** a field read back from the record *)
Ltac sx := rewrite U_run_init.ri_sx32_small by lia.
(** the call of rt_u8 that reads byte k and returns to pc *)
Ltac call8 k ret := eapply (sd_u8 _ _ k) with (pc := Z_to_bv 64 ret); [lia | apply bv_eq; vm_compute; reflexivity
  | split; [eassumption|split; [eassumption|split; [eassumption|split; [eassumption|split; [eassumption|
    split; [eassumption|split; [eassumption|reflexivity]]]]]]]
  | repeat match goal with H : munch _ _ ?m |- _ => clear dependent m | H : cells_size _ = _ |- _ => clear H end;
    intros ? ? ? ? ? ? ? ? SM ].

(** all six bytes read, from 0x234 *)
Lemma sd_j6 : forall r a1 a2 a3 a4 a5 a6 a7 r5 r6 m pC nC c0 c1 c4 c5 junk fmt W b5,
  0 <= fmt < 3 -> (if fmt =? 0 then 8 else 9) <= W < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 (wz fmt); C4 (wz W); C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 (wz fmt); C4 (wz W); C4 c4; C4 c5; C4 (wz (iwbits_of fmt W b5))])
    (bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x234))) r (wz b5) a1 a2 a3 a4 a5 a6 a7 (wz fmt) (wz W)
       r5 r6 m).
Proof.
  intros until b5. intros Hf HW Hb SM.
  assert (FF : fmt = 0 \/ fmt = 1 \/ fmt = 2) by lia.
  destruct FF as [ -> |[ -> | -> ]]; cbn [Z.eqb Pos.eqb] in *;
    to (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x24c)).
  1-2: eapply (sd_iw_nr) with (fmt := 0) (W := W); [lia| |lia|exact Hb|exact SM]; cbn [Z.eqb andb];
    destruct (Z.ltb_spec W 9); lia.
  1-2: eapply sd_iw_raw; [lia|exact Hb|exact SM].
  1-2: eapply (sd_iw_nr) with (fmt := 2) (W := W); [lia|reflexivity|lia|exact Hb|exact SM].
Qed.

(** five bytes read, the window is stored, from 0x1dc *)
Lemma sd_j5 : forall r a1 a2 a3 a4 a5 a6 a7 m c0 c1 junk fmt W,
  0 <= fmt < 3 -> (if fmt =? 0 then 8 else 9) <= W < 16 ->
  sd_mem (p + Z.min n 5) (n - Z.min n 5) [C4 c0; C4 c1; C4 (wz fmt); C4 (wz W); C4 (wz (wbits_of fmt W)); CB 8 junk]
      m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 fmt W))
    (bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x1dc))) r (wz B4) a1 a2 a3 a4 a5 a6 a7 (wz (S + 8))
       (wz (S + 12)) (wz (Z.shiftr (S + 8) 3 + SHB)) (wz (Z.shiftr (S + 12) 3 + SHB)) m).
Proof.
  intros until W. intros Hf HW SM. unfold sd_fin. opn.
  assert (HW2 : 8 <= W < 16) by (destruct (fmt =? 0); lia).
  pose proof (byte_rng (bb 4)) as Hb. revert Hb. generalize (bv_unsigned (bb 4)). intros b Hb.
  shs 5 20. do 4 zstep. chk 14%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x1f0)).
  do 3 zs. fb b Hb (b / 9). do 3 zs. fb b Hb (b mod 9). zs. zs. fb b Hb (1 + b mod 9). zs.
  shs 2 8. zstep. chk 12%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x21c)).
  shs 3 12. zstep. zstep. sx. chk 12%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x228)).
  zstep. sx. zs. zs. call8 5 (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x234)).
  eapply sd_j6; [exact Hf|exact HW|apply byte_rng|exact SM].
Qed.

(** the window's value is known, from 0x178 *)
Lemma sd_j4 : forall r a1 a2 a3 a4 a5 a6 a7 r3 r6 m c0 c1 junk fmt W,
  0 <= fmt < 3 -> (if fmt =? 0 then 8 else 9) <= W < 16 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; C4 (wz fmt); CB 16 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 fmt W))
    (bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x178))) r (wz W) a1 a2 a3 a4 a5 a6 a7 (wz (S + 8))
       r3 (wz (Z.shiftr (S + 8) 3 + SHB)) r6 m).
Proof.
  intros until W. intros Hf HW SM. opn.
  assert (HW2 : 8 <= W < 16) by (destruct (fmt =? 0); lia).
  shs 3 12. do 4 zstep. chk 13%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x18c)).
  zstep. match goal with |- context [Z.land W 255] => replace (Z.land W 255) with W by (enum W HW2) end.
  zs. shs 2 8. zstep. chk 13%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x19c)).
  zstep. sx.
  assert (FF : fmt = 0 \/ fmt = 1 \/ fmt = 2) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => apply (evt_cut psegs (fun ms => exists a0 a2 : word, ms =
      bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x1bc))) r a0 (wz (wbits_of fmt W)) a2 a3 a4 a5 a6 a7
        (wz (S + 8)) (wz (S + 12)) (wz (Z.shiftr (S + 8) 3 + SHB)) (wz (Z.shiftr (S + 12) 3 + SHB)) mm)) end.
  { destruct FF as [ -> |[ -> | -> ]]; to (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x1bc)).
    2: fb W HW2 (wbits_of 1 W). 3: fb W HW2 (wbits_of 2 W).
    all: apply evt_done; do 2 eexists; reflexivity. }
  intros ? (? & ? & ->).
  shs 4 16. do 4 zstep. chk 14%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x1d0)).
  do 3 zs. call8 4 (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x1dc)).
  eapply sd_j5; [exact Hf|exact HW|exact SM].
Qed.

(** four bytes read: the window from byte 3, from 0x138 *)
Lemma sd_j3 : forall r a1 a2 a3 a4 a5 a6 a7 r6 m c0 c1 junk fmt b3,
  0 <= fmt < 3 -> 0 <= b3 < 256 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; C4 (wz fmt); CB 16 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 fmt (window_of fmt b3)))
    (bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x138))) r (wz b3) a1 a2 a3 a4 a5 a6 a7 (wz (S + 8))
       (wz fmt) (wz (Z.shiftr (S + 8) 3 + SHB)) r6 m).
Proof.
  intros until b3. intros Hf Hb SM. zs.
  - assert (fmt = 0) by lia. subst fmt. change (window_of 0 b3) with (8 + b3 mod 8).
    pose proof (Z.mod_pos_bound b3 8 ltac:(lia)) as HW.
    zs. zs. fb b3 Hb (8 + b3 mod 8).
    eapply sd_j4; [exact Hf|cbn [Z.eqb]; lia|exact SM].
  - replace (window_of fmt b3) with (9 + b3 mod 7) by (assert (FF : fmt = 1 \/ fmt = 2) by lia; destruct FF; subst fmt;
      reflexivity).
    pose proof (Z.mod_pos_bound b3 7 ltac:(lia)) as HW.
    zs. zs. zs. fb b3 Hb (b3 * 37 / 256). zs. zs. zs. fb b3 Hb ((b3 - b3 * 37 / 256) / 2). zs.
    zs. fb b3 Hb (b3 / 7). zs. zs. zs. fb b3 Hb (b3 mod 7). zs. fb b3 Hb (9 + b3 mod 7). zs.
    eapply sd_j4; [exact Hf|destruct (fmt =? 0); lia|exact SM].
Qed.

Notation B1 := (bv_unsigned (bb 1)).
Notation B2 := (bv_unsigned (bb 2)).
Notation B3 := (bv_unsigned (bb 3)).

(** three bytes read, from 0x100: format *)
Lemma sd_j2 : forall r a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 m c0 c1 junk,
  sd_mem (p + Z.min n 3) (n - Z.min n 3) [C4 c0; C4 c1; CB 20 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 (B2 mod 3) (window_of (B2 mod 3) B3)))
    (bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x100))) r (wz B2) a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 m).
Proof.
  intros until junk. intros SM. opn.
  pose proof (byte_rng (bb 2)) as Hb. revert Hb. generalize (bv_unsigned (bb 2)). intros b Hb.
  shs 2 8. do 4 zstep. chk 13%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x114)).
  zs. zs. zs. fb b Hb (b / 3). zs. zs. zs. fb b Hb (b mod 3).
  pose proof (Z.mod_pos_bound b 3 ltac:(lia)) as Hf. revert Hf. generalize (b mod 3). intros fmt Hf.
  do 3 zs. call8 3 (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x138)).
  eapply sd_j3; [exact Hf|apply byte_rng|exact SM].
Qed.

(** two bytes read, from 0x098: strategy *)
Lemma sd_j1 : forall r a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 m c0 junk,
  sd_mem (p + Z.min n 2) (n - Z.min n 2) [C4 c0; CB 24 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin c0 (wz (strategy_of B1)) (B2 mod 3) (window_of (B2 mod 3) B3)))
    (bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x98))) r (wz B1) a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 m).
Proof.
  intros until junk. intros SM. opn.
  pose proof (byte_rng (bb 1)) as Hb. revert Hb. generalize (bv_unsigned (bb 1)). intros b Hb.
  change (strategy_of b) with (b mod 5).
  pose proof (Z.mod_pos_bound b 5 ltac:(lia)) as Hx.
  do 5 zs. fb b Hb (b / 5). do 3 zs. fb b Hb (b mod 5). zs. fb b Hb (b mod 5).
  revert Hx. generalize (b mod 5). intros x Hx.
  destruct (shT _ x MU Hx) as (sb & RB & OK). pose proof (tbl_ro _ x MI Hx) as TB.
  assert (HL : Z.shiftl x 2 = 4 * x) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  zs. zs. zs. zs.
  let T := eval cbv delta [rtb_strategy_table] in rtb_strategy_table in change rtb_strategy_table with T in *;
    assert (HQ : 0 < T + Z.shiftl x 2 < 2 ^ 20) by lia; clear HL;
    revert RB OK TB HQ; generalize (T + Z.shiftl x 2). intros Q RB OK TB HQ.
  zs. zs. zs. chk 13%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0xdc)).
  shs 1 4. do 5 zstep. sx. clear TB.
  chk 14%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0xf4)).
  zs. zs. zs. call8 2 (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x100)).
  eapply sd_j2. exact SM.
Qed.

(** one byte read, from 0x03c: level *)
Lemma sd_j0 : forall r a1 a2 a3 a4 a5 a6 a7 r2 r3 r5 r6 m junk,
  sd_mem (p + Z.min n 1) (n - Z.min n 1) [CB 28 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin (wz (level_of (bv_unsigned (bb 0)))) (wz (strategy_of B1)) (B2 mod 3) (window_of (B2 mod 3) B3)))
    (bst (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x3c))) r (wz (bv_unsigned (bb 0))) a1 a2 a3 a4 a5 a6 a7
       r2 r3 r5 r6 m).
Proof.
  intros until junk. intros SM. opn.
  pose proof (byte_rng (bb 0)) as Hb. revert Hb. generalize (bv_unsigned (bb 0)). intros b Hb.
  destruct (shS _ 0 MU ltac:(lia)) as (sb & RB & OK). change (4 * 0) with 0 in RB, OK. rewrite Z.add_0_r in RB, OK.
  zs. zs. rewrite land3 by exact HS4. zs. zs. zs. zs.
  chk 13%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x58)).
  zs. zs. zs. fb b Hb (b * 117 / 256). zs. zs. zs. fb b Hb ((b - b * 117 / 256) / 2). zs. zs.
  fb b Hb (b / 11). zs. zs. zs. fb b Hb (b mod 11). zs. fb b Hb (b mod 11). zs. fb b Hb (level_of b).
  zs. zs. zs. call8 1 (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x98)).
  eapply sd_j1. exact SM.
Qed.

(** the whole function *)
Lemma sd_all : forall a2 a3 a4 a5 a6 a7 junk,
  mem_inv psegs m0 -> stk psegs m0 lo SP -> rw_cells psegs m0 C [C8 (wz p); C8 (wz n)] -> rw_cells psegs m0 S [CB 28
      junk] ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin (wz (level_of (bv_unsigned (bb 0)))) (wz (strategy_of B1)) (B2 mod 3) (window_of (B2 mod 3) B3)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz C) (wz S) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       F (wz (symaddr Symbols.AsanUbsan.s_rt_settings_decode)) fc None m0 (seg_rom psegs)).
Proof.
  intros until junk. intros MI ST CUR SC.
  pose proof (munch_refl fp m0) as MU. unfold fp in MU. pose proof (wmono_refl psegs m0) as WM.
  destruct Gsh as [G1 G2]. unfold rtb_got_shadow, rtb_shadow_dyn in G1, G2.
  assert (LG : rtb_shadow_dyn + 8 <= lo) by (destruct Hp; tauto). unfold rtb_shadow_dyn in LG.
  assert (SZ : cells_size [CB 28 junk] = 28%nat) by reflexivity.
  carve_frame 64%nat ST.
  do 9 zstep. do 6 zs. pose proof (Z.min_r n 0 ltac:(lia)) as E0.
  replace p with (p + Z.min n 0) in CUR by lia. replace (wz n) with (wz (n - Z.min n 0)) in CUR by (f_equal; lia).
  call8 0 (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x3c)).
  eapply sd_j0. exact SM.
Qed.
End SD.

Lemma shad_le : forall a b, a <= b -> shad a <= shad b.
Proof. intros a b H. unfold shad. pose proof (Z.div_le_mono a b 8 ltac:(lia) H). lia. Qed.

(** the shadow of the objects lies outside the memory that the function writes, wherever the record is *)
Lemma sd_dsh : forall sp lo C S p k a,
  lo <= sp - 80 -> 0 < C -> C mod 8 = 0 -> 0 < S -> 0 < p -> k <= 6 -> sp <= C ->
  (sp <= S \/ (S + 28 <= shad 0 \/ (shad UTOP <= S /\ C + 16 <= UTOP /\ p + 6 <= UTOP))) ->
  shad C + 2 <= lo -> shad p + 2 <= lo -> shad S + 5 <= lo -> shad rtb_strategy_table + 4 <= lo ->
  C <= a < C + 16 \/ p <= a < p + k \/ S <= a < S + 28 \/ rtb_strategy_table <= a < rtb_strategy_table + 20 ->
  disjoint_from [(sp - 80, sp); (C, C + 16); (S, S + 28)] (shad a) 1.
Proof.
  intros sp lo C S p k a L HC HC8 HS Hp Hk HSP SPS H1 H2 H3 H4 R.
  let T := eval cbv delta [rtb_strategy_table] in rtb_strategy_table in
    assert (TT : rtb_strategy_table = T) by reflexivity.
  assert (TU : UTOP = 140737488355328) by reflexivity.
  assert (S4 : S <= a < S + 28 -> shad a <= shad S + 4).
  { intros X. pose proof (shad_le a (S + 27) ltac:(lia)) as Y. unfold shad in *.
    assert (E : (S + 27) / 8 <= S / 8 + 4) by (clear; Z.div_mod_to_equations; lia). lia. }
  assert (LL : shad a + 1 <= lo).
  { destruct R as [R|[R|[R|R]]].
    - pose proof (shad_le a (C + 8 + 7) ltac:(lia)) as X. unfold shad in *.
      assert (E : (C + 8 + 7) / 8 = C / 8 + 1) by (clear - HC8; Z.div_mod_to_equations; lia). lia.
    - pose proof (shad_le a (p + 5) ltac:(lia)) as X. pose proof (shad_near p 5 ltac:(lia)). lia.
    - specialize (S4 R). lia.
    - pose proof (shad_le a (rtb_strategy_table + 19) ltac:(lia)) as X.
      change (shad (rtb_strategy_table + 19)) with (shad rtb_strategy_table + 2) in X. lia. }
  assert (LS : shad a + 1 <= S \/ S + 28 <= shad a).
  { destruct SPS as [X|[X|(X & XC & XP)]].
    - left. lia.
    - right. pose proof (shad_le 0 a ltac:(lia)). lia.
    - left. assert (EU : shad (UTOP - 1) = shad UTOP - 1) by reflexivity.
      destruct (Z_lt_le_dec a UTOP) as [LU|LU]; [pose proof (shad_le a (UTOP - 1) ltac:(lia)); lia|].
      specialize (S4 ltac:(lia)). change (shad UTOP) with 17594333495296 in X. unfold shad, SHB in *.
      pose proof (Z.mul_div_le S 8 ltac:(lia)). lia. }
  cbn [disjoint_from]. lia.
Qed.

(** the model's record from the six bytes *)
Lemma sd_fin_eq : forall bs : list byte, let bb := fun k => nth (Z.to_nat k) bs (Z_to_bv 8 0) in
  U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs))) =
  sd_fin bb (wz (level_of (bv_unsigned (bb 0)))) (wz (strategy_of (bv_unsigned (bb 1)))) (bv_unsigned (bb 2) mod 3)
    (window_of (bv_unsigned (bb 2) mod 3) (bv_unsigned (bb 3))).
Proof. intros bs. destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 bs]]]]]]; reflexivity. Qed.

Theorem rtb_settings_decode_proofF : rtb_settings_decode_stmtF.
Proof.
  unfold rtb_settings_decode_stmtF. intros until junk.
  intros ST LO LOG -> -> C0 CA CH S0 SA SH CUR DAT LEN SET Hp Hp2 Hn SC ZS AP AS AT SPC SPS DP D1 D2 D3 H1 H2 H3 H4 MI.
  rewrite sd_fin_eq. unfold pcb_img_lo, pcb_img_hi in SPS.
  eapply evt_mono; [eapply (sd_all ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C
      S p n
                              (fun k => nth (Z.to_nat k) bs (Z_to_bv 8 0))); try eassumption|].
  - exact (proj1 ST).
  - destruct SPS; lia.
  - intros a R. apply (sd_dsh (bv_unsigned sp) lo C S p (Z.min n 6)); try assumption; lia.
  - unfold rtb_got_shadow, rtb_shadow_dyn, fp in *. cbn [disjoint_from]. unfold dfact. lia.
  - intros k Hk. unfold fp. cbn [disjoint_from]. lia.
  - unfold dfact. repeat split; assumption.
  - intros k Hk. pose proof (sd_ro_nth m p bs (Z.to_nat k) DAT ltac:(lia)) as R. rewrite Z2Nat.id in R by lia. exact R.
  - intros k Hk. rewrite nth_overflow by lia. reflexivity.
  - intros ms' (? & ? & ? & ? & ? & ? & ? & ? & ? & E & SM). do 16 eexists. split; [exact E|exact SM].
Qed.

Theorem rtb_settings_decode_proof_h : rtb_settings_decode_stmt.
Proof. exact (rtb_settings_decode_frozen_of_F rtb_settings_decode_proofF). Qed.
