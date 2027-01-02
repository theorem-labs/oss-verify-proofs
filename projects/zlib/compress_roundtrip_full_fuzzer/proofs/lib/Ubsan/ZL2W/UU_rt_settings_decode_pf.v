(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UU_rt_settings_decode_pf — the proof of UU_rt_settings_decode's statement (UBSan image)

      rt_settings_decode reads up to six bytes, one after the other by calls of rt_u8, and fills a record of seven
      integers.  The proof walks each stretch of its code once, between these joins (offsets from the function's
      start):

        0x000 sd_all   nothing read
        0x024 sd_j0    byte 0 read; level
        0x070 sd_j1    byte 1 read; strategy, from the table
        0x0b4 sd_j2    byte 2 read; format
        0x0d8 sd_j3    byte 3 read; window
        0x118 sd_j4    window known; window bits
        0x14c sd_j5    byte 4 read; memory level
        0x180 sd_j6    byte 5 read; the least window that inflate may use
        0x198 sd_iw_raw, sd_iw_nr: inflate's window
        0x240 sd_epi   the last store and the return

      The state at a join is [sd_mem]: only the stack frame, the cursor and the record are written, the cursor
      stands after [min n k] of the n bytes, and the record holds the fields so far as functions of the bytes read,
      which are variables.  rt_u8 gives 0 past the end ([bb], hypothesis [Zer]), so the number of bytes makes no case
      ([sd_u8]).  Each lemma goes from its join to the return and uses the lemma of the next join.

      UBSan's tests go by the bounds of the values ([zs]).  The compiler's multiplications for [b % k] are checked by
      computation over the 256 values of one byte ([fb]), or over two small variables ([enumxy]).
      What the walks of this function in all four programs need stands in RtSettingsKit.v. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.UU_rt_settings_decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_settings_decode
  Core.ZL2W.UU_rt_cur Core.ZL2W.UU_rt_piece Core.ZL2W.U_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtSettingsKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Notation psegs := RtImageU.rtu_psegs.

Lemma byte_rng : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. change (2 ^ Z.of_N 8) with 256 in *.
lia. Qed.
(** UBSan's overflow tests compare a 32-bit result with the 64-bit one: no overflow, so they are equal *)
Lemma sw32 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x H. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32 / 2) with (2 ^ 31). lia.
Qed.

(** signed comparisons of small values *)
Lemma sg64 : forall x, 0 <= x < 2 ^ 63 -> bv_signed (wz x) = x.
Proof.
  intros x H. unfold bv_signed. rewrite (unsigned_lit x) by lia. apply bv_swrap_small.
  unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64 / 2) with (2 ^ 63). lia.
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

(** the strategy table's entries *)
Lemma tbl_ro : forall m k, mem_inv psegs m -> 0 <= k < 5 ->
  ro_cells psegs m ((symaddr Symbols.Ubsan.s_strategy_of_s) + Z.shiftl k 2) [C4 (wz k)].
Proof.
  intros m k HI Hk. assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4) as KK by lia.
  destruct KK as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ];
  (let A := match goal with |- ro_cells _ _ ?A _ => A end in
   let k := match goal with |- ro_cells _ _ _ [C4 (wz ?k)] => k end in
   pose proof (ro_cells_image psegs m A (le4 (wz k)) HI ltac:(vm_compute; reflexivity) ltac:(vm_compute; intro;
       discriminate) ltac:(vm_compute; intro; discriminate)) as R;
   destruct R as [_ Hb]; split; [cbn; tauto | exact Hb]).
Qed.

(** UBSan's alignment test on the record's address *)
Lemma land3 : forall a, dfact (a mod 4 = 0) -> Z.land a 3 = 0.
Proof. intros a H. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact H. Qed.

Section SD.
Variables (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv
    32).
Variables (m0 : word -> option byte) (lo C S p n : Z) (bb : Z -> byte).
Notation SP := (bv_unsigned sp).

(** the memory that the function writes *)
Definition fp : list (Z * Z) := [(SP - 48, SP); (C, C + 16); (S, S + 28)].

(** the memory part of every join: what is written, the unused stack, the saved registers, the cursor, the record *)
Definition sd_mem (pC nC : Z) (cs : list cell) (m : word -> option byte) : Prop :=
  munch fp m0 m /\ wmono psegs m0 m /\ mem_inv psegs m /\ stk psegs m lo (SP + -48)
  /\ (exists fj, rw_cells psegs m (SP + -48) [CB 8 fj; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
  /\ rw_cells psegs m C [C8 (wz pC); C8 (wz nC)] /\ rw_cells psegs m S cs /\ cells_size cs = 28%nat.

(** the state in the function's body: s0 the record, s1 the cursor *)
Notation bst pc r a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 m :=
  (MS (mkR r (wz (SP + -48)) gp tp t0 t1 t2 (wz S) (wz C) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F pc fc None m (seg_rom psegs)) (only parsing).

Definition sd_post (pC nC : Z) (cs : list cell) (ms' : machine_state) : Prop :=
  exists (a0' a1' a2' a3' a4' a5' a6' a7' : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch fp m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m' /\ stk psegs m' lo SP
    /\ rw_cells psegs m' C [C8 (wz pC); C8 (wz nC)] /\ rw_cells psegs m' S cs.

(** arithmetic facts about the addresses; those that the steps do not need stay folded *)
Hypothesis Llo : 0 <= lo.
Hypothesis Lsp : lo <= SP - 48.
Hypothesis HC : 0 < C.
Hypothesis HC2 : C + 16 <= 2 ^ 64.
Hypothesis HSPC : SP <= C \/ C + 16 <= lo.
Hypothesis HS : 0 < S.
Hypothesis HS4 : dfact (S mod 4 = 0).
Hypothesis HS2 : S + 28 <= 2 ^ 64.
Hypothesis HSPS : SP <= S \/ S + 28 <= lo.
Hypothesis HCS : C + 16 <= S \/ S + 28 <= C.
Hypothesis Hn : 0 <= n < 2 ^ 64.
(** the input lies outside what the function writes *)
Hypothesis Ddat : dfact (forall k, 0 <= k < Z.min n 6 -> disjoint_from fp (p + k) 1).
Hypothesis Hp : dfact (0 < p /\ p + 6 < 2 ^ 64 /\ C mod 8 = 0 /\ (C + 16 <= p \/ p + 6 <= C)).
Hypothesis Dat : forall k, 0 <= k < Z.min n 6 -> ro_cells psegs m0 (p + k) [C1 (bb k)].
Hypothesis Zer : forall k, Z.min n 6 <= k -> bv_unsigned (bb k) = 0.

(** one call of rt_u8: the next byte of the input, or 0 past its end *)
Lemma sd_u8 : forall Q r k cs m a1 a2 a3 a4 a5 a6 a7 r2 r3 pc,
  0 <= k < 6 -> ret_pc r = pc ->
  sd_mem (p + Z.min n k) (n - Z.min n k) cs m ->
  (forall a1 a2 a3 a4 a5 a6 a7 m', sd_mem (p + Z.min n (k + 1)) (n - Z.min n (k + 1)) cs m' ->
     evt psegs Q (bst pc r (wz (bv_unsigned (bb k))) a1 a2 a3 a4 a5 a6 a7 r2 r3 m')) ->
  evt psegs Q (bst (wz rtu_u8_entry) r (wz C) a1 a2 a3 a4 a5 a6 a7 r2 r3 m).
Proof.
  intros until pc. intros Hk Hpc (MU & WM & MI & ST & (fj & FR) & CUR & SC & SZ) H.
  destruct Hp as (P0 & P6 & C8 & DC).
  assert (Ex : exists bs, length bs = Z.to_nat (Z.min (n - Z.min n k) 1) /\ UU_rt_cur.u8_of bs = bv_unsigned (bb k)
     /\ ro_cells psegs m (p + Z.min n k) (map C1 bs)).
  { destruct (Z_lt_le_dec k n) as [L|L].
    - exists [bb k]. split; [cbn [length]; lia|]. split; [reflexivity|]. rewrite Z.min_r by lia.
      eapply ro_cells_transport; [exact (Dat k ltac:(lia))|exact MU|exact (Ddat k ltac:(lia))].
    - exists []. split; [cbn [length]; lia|]. split; [cbn; symmetry; apply Zer; lia|].
      apply UU_rt_piece.ro_nilG. lia. }
  destruct Ex as (bs & EL & EV & RB).
  eapply evt_cut; [eapply (UU_rt_cur.rtu_u8_proof) with (C := C) (p := p + Z.min n k) (n := n - Z.min n k) (bs := bs);
    try reflexivity; try eassumption; lia|].
  intros ms' (? & ? & ? & m' & -> & MU' & WM' & MI' & CUR'). rewrite Hpc, EV.
  apply H.
  assert (MU2 : munch fp m m').
  { eapply munch_weaken; [|exact MU']. unfold sub_fp, fp. cbn [outside]. intros; lia. }
  split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption|]. split; [exact MI'|].
  split; [eapply stk_transport_disjoint; [exact ST|exact MU'|exact WM'|cbn [disjoint_from]; lia]|].
  split; [exists fj; eapply rw_cells_transport; [exact FR|exact MU'|exact WM'|cbn [disjoint_from cells_size csize
      Nat.add];
    change (Z.of_nat 48) with 48; lia]|].
  split.
  - replace (p + Z.min n (k + 1)) with (p + Z.min n k + Z.min (n - Z.min n k) 1) by lia.
    replace (n - Z.min n (k + 1)) with (n - Z.min n k - Z.min (n - Z.min n k) 1) by lia. exact CUR'.
  - split; [|exact SZ]. eapply rw_cells_transport; [exact SC|exact MU'|exact WM'|].
    rewrite SZ. cbn [disjoint_from]. change (Z.of_nat 28) with 28. lia.
Qed.

(** the facts of a join, opened; the memory part of a join from the facts at hand *)
Ltac opn := lazymatch goal with H : sd_mem _ _ _ _ |- _ =>
  destruct H as (MU & WM & MI & ST & (fj & FR) & CUR & SC & SZ); unfold fp in MU end.

(** from 0x240: inflate's window is known; the last store and the return *)
Lemma sd_epi : forall r a1 a2 a3 a4 a5 a6 a7 r2 r3 m pC nC c0 c1 c2 c3 c4 c5 junk v,
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz v)])
    (bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x240))) r (wz v) a1 a2 a3 a4 a5 a6 a7 r2 r3 m).
Proof.
  intros until v. intros SM. opn.
  do 8 zstep. release_frame FR ST (bv_unsigned sp).
  apply evt_done. do 9 eexists. split; [reflexivity|]. unfold fp. repeat (split; [assumption|]). exact SC.
Qed.

(** raw format, from 0x198 *)
Lemma sd_iw_raw : forall r a2 a3 a4 a5 a6 a7 m pC nC c0 c1 c2 c3 c4 c5 junk w b5,
  9 <= w < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz (iwbits_of 1 w b5))])
    (bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x198))) r (wz b5) (wz w) a2 a3 a4 a5 a6 a7 (wz 1) (wz w)
       m).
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

(** the value in a0 is the model's *)
Ltac iwv V :=
  lazymatch type of V with ?L = _ => lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    let x := eval cbv beta iota delta [tget mkR] in (tget 11%positive R) in
    lazymatch x with Some (Z_to_bv 64 ?v) => let E := fresh "E" in
      assert (E : L = v) by (rewrite V; cbn [Z.eqb Pos.eqb]; repeat (match goal with
        | |- context [if ?x <? ?y then _ else _] => destruct (Z.ltb_spec x y)
        | |- context [if ?x =? ?y then _ else _] => destruct (Z.eqb_spec x y) end; try lia); lia);
      rewrite E end end end.

(** zlib or gzip, from 0x198 *)
Lemma sd_iw_nr : forall r a2 a3 a4 a5 a6 a7 m pC nC c0 c1 c2 c3 c4 c5 junk fmt W w b5,
  fmt = 0 \/ fmt = 2 -> w = (if (fmt =? 0) && (W <? 9) then 9 else W) -> 9 <= w < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 c2; C4 c3; C4 c4; C4 c5; C4 (wz (iwbits_of fmt W b5))])
    (bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x198))) r (wz b5) (wz w) a2 a3 a4 a5 a6 a7 (wz fmt) (wz W)
       m).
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
    to (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x240)); iwv V; eapply sd_epi; exact SM.
  - zs. zs. rewrite Z.land_0_l. destruct Hf; subst fmt; do 4 zs;
    match goal with |- context [Z.shiftl (Z.b2z (?x <? 1)) 4] =>
      let v := eval vm_compute in (Z.shiftl (Z.b2z (x <? 1)) 4) in change (Z.shiftl (Z.b2z (x <? 1)) 4) with v end;
    to (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x240)); iwv V; eapply sd_epi; exact SM.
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
Ltac sx := rewrite U_run_init.ri_sx32_small by lia.
(** the call of rt_u8 that reads byte k and returns to pc *)
Ltac call8 k ret := eapply (sd_u8 _ _ k) with (pc := Z_to_bv 64 ret); [lia | apply bv_eq; vm_compute; reflexivity
  | split; [eassumption|split; [eassumption|split; [eassumption|split; [eassumption|split; [eexists; eassumption|
    split; [eassumption|split; [eassumption|reflexivity]]]]]]]
  | repeat match goal with H : munch _ _ ?m |- _ => clear dependent m | H : cells_size _ = _ |- _ => clear H end;
    intros ? ? ? ? ? ? ? ? SM ].

(** all six bytes read, from 0x180 *)
Lemma sd_j6 : forall r a1 a2 a3 a4 a5 a6 a7 m pC nC c0 c1 c4 c5 junk fmt W b5,
  0 <= fmt < 3 -> (if fmt =? 0 then 8 else 9) <= W < 16 -> 0 <= b5 < 256 ->
  sd_mem pC nC [C4 c0; C4 c1; C4 (wz fmt); C4 (wz W); C4 c4; C4 c5; CB 4 junk] m ->
  evt psegs (sd_post pC nC [C4 c0; C4 c1; C4 (wz fmt); C4 (wz W); C4 c4; C4 c5; C4 (wz (iwbits_of fmt W b5))])
    (bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x180))) r (wz b5) a1 a2 a3 a4 a5 a6 a7 (wz fmt) (wz W)
       m).
Proof.
  intros until b5. intros Hf HW Hb SM.
  assert (FF : fmt = 0 \/ fmt = 1 \/ fmt = 2) by lia.
  destruct FF as [ -> |[ -> | -> ]]; cbn [Z.eqb Pos.eqb] in *;
    to (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x198)).
  1-2: eapply (sd_iw_nr) with (fmt := 0) (W := W); [lia| |lia|exact Hb|exact SM]; cbn [Z.eqb andb];
    destruct (Z.ltb_spec W 9); lia.
  1-2: eapply sd_iw_raw; [lia|exact Hb|exact SM].
  1-2: eapply (sd_iw_nr) with (fmt := 2) (W := W); [lia|reflexivity|lia|exact Hb|exact SM].
Qed.

(** five bytes read, the window is stored, from 0x14c *)
Lemma sd_j5 : forall r a1 a2 a3 a4 a5 a6 a7 r2 r3 m c0 c1 junk fmt W,
  0 <= fmt < 3 -> (if fmt =? 0 then 8 else 9) <= W < 16 ->
  sd_mem (p + Z.min n 5) (n - Z.min n 5) [C4 c0; C4 c1; C4 (wz fmt); C4 (wz W); C4 (wz (wbits_of fmt W)); CB 8 junk]
      m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 fmt W))
    (bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x14c))) r (wz B4) a1 a2 a3 a4 a5 a6 a7 r2 r3 m).
Proof.
  intros until W. intros Hf HW SM. unfold sd_fin. opn.
  assert (HW2 : 8 <= W < 16) by (destruct (fmt =? 0); lia).
  pose proof (byte_rng (bb 4)) as Hb. revert Hb. generalize (bv_unsigned (bb 4)). intros b Hb.
  do 3 zs. fb b Hb (b / 9). do 3 zs. fb b Hb (b mod 9). zstep. sx. zstep. sx. zs. zs. fb b Hb (1 + b mod 9).
  zs. zs. zs. call8 5 (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x180)).
  eapply sd_j6; [exact Hf|exact HW|apply byte_rng|exact SM].
Qed.

(** the window's value is known, from 0x118 *)
Lemma sd_j4 : forall r a1 a2 a3 a4 a5 a6 a7 r2 r3 m c0 c1 junk fmt W,
  0 <= fmt < 3 -> (if fmt =? 0 then 8 else 9) <= W < 16 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; C4 (wz fmt); CB 16 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 fmt W))
    (bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x118))) r (wz W) a1 a2 a3 a4 a5 a6 a7 r2 r3 m).
Proof.
  intros until W. intros Hf HW SM. opn.
  assert (HW2 : 8 <= W < 16) by (destruct (fmt =? 0); lia).
  zstep. sx. zstep. match goal with |- context [Z.land W 255] => replace (Z.land W 255) with W by (enum W HW2) end.
  zstep. zstep.
  assert (FF : fmt = 0 \/ fmt = 1 \/ fmt = 2) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => apply (evt_cut psegs (fun ms => exists a1 a2 : word, ms =
      bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x140))) r (wz (wbits_of fmt W)) a1 a2 a3 a4 a5 a6 a7
        r2 r3 mm)) end.
  { destruct FF as [ -> |[ -> | -> ]]; to (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x140)).
    2: fb W HW2 (wbits_of 1 W). 3: fb W HW2 (wbits_of 2 W).
    all: apply evt_done; do 2 eexists; reflexivity. }
  intros ? (? & ? & ->).
  do 3 zstep. call8 4 (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x14c)).
  eapply sd_j5; [exact Hf|exact HW|exact SM].
Qed.

(** four bytes read: the window from byte 3, from 0x0d8 *)
Lemma sd_j3 : forall r a1 a2 a3 a4 a5 a6 a7 r3 m c0 c1 junk fmt b3,
  0 <= fmt < 3 -> 0 <= b3 < 256 ->
  sd_mem (p + Z.min n 4) (n - Z.min n 4) [C4 c0; C4 c1; C4 (wz fmt); CB 16 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 fmt (window_of fmt b3)))
    (bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0xd8))) r (wz b3) a1 a2 a3 a4 a5 a6 a7 (wz fmt) r3 m).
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

(** three bytes read, from 0x0b4: format *)
Lemma sd_j2 : forall r a1 a2 a3 a4 a5 a6 a7 r2 r3 m c0 c1 junk,
  sd_mem (p + Z.min n 3) (n - Z.min n 3) [C4 c0; C4 c1; CB 20 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6) (sd_fin c0 c1 (B2 mod 3) (window_of (B2 mod 3) B3)))
    (bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0xb4))) r (wz B2) a1 a2 a3 a4 a5 a6 a7 r2 r3 m).
Proof.
  intros until junk. intros SM. opn.
  pose proof (byte_rng (bb 2)) as Hb. revert Hb. generalize (bv_unsigned (bb 2)). intros b Hb.
  zs. zs. zs. fb b Hb (b / 3). zs. zs. zs. fb b Hb (b mod 3).
  pose proof (Z.mod_pos_bound b 3 ltac:(lia)) as Hf. revert Hf. generalize (b mod 3). intros fmt Hf.
  do 3 zs. call8 3 (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0xd8)).
  eapply sd_j3; [exact Hf|apply byte_rng|exact SM].
Qed.

(** two bytes read, from 0x070: strategy *)
Lemma sd_j1 : forall r a1 a2 a3 a4 a5 a6 a7 r2 r3 m c0 junk,
  sd_mem (p + Z.min n 2) (n - Z.min n 2) [C4 c0; CB 24 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin c0 (wz (strategy_of B1)) (B2 mod 3) (window_of (B2 mod 3) B3)))
    (bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x70))) r (wz B1) a1 a2 a3 a4 a5 a6 a7 r2 r3 m).
Proof.
  intros until junk. intros SM. opn.
  pose proof (byte_rng (bb 1)) as Hb. revert Hb. generalize (bv_unsigned (bb 1)). intros b Hb.
  change (strategy_of b) with (b mod 5).
  pose proof (Z.mod_pos_bound b 5 ltac:(lia)) as Hx.
  do 5 zs. fb b Hb (b / 5). do 3 zs. fb b Hb (b mod 5). zs. fb b Hb (b mod 5).
  revert Hx. generalize (b mod 5). intros x Hx.
  pose proof (tbl_ro _ x MI Hx) as TB.
  assert (HL : Z.shiftl x 2 = 4 * x) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  zs. zs. zs. zs.
  assert (HQ : 0 < symaddr Symbols.Ubsan.s_strategy_of_s + Z.shiftl x 2 < 2 ^ 20) by lia. clear HL.
  revert TB HQ. generalize (symaddr Symbols.Ubsan.s_strategy_of_s + Z.shiftl x 2). intros Q TB HQ.
  zstep. sx. clear TB. zs. zs. zs. call8 2 (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0xb4)).
  eapply sd_j2. exact SM.
Qed.

(** one byte read, from 0x024: level *)
Lemma sd_j0 : forall r a1 a2 a3 a4 a5 a6 a7 r2 r3 m junk,
  sd_mem (p + Z.min n 1) (n - Z.min n 1) [CB 28 junk] m ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin (wz (level_of (bv_unsigned (bb 0)))) (wz (strategy_of B1)) (B2 mod 3) (window_of (B2 mod 3) B3)))
    (bst (wz (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x24))) r (wz (bv_unsigned (bb 0))) a1 a2 a3 a4 a5 a6 a7
       r2 r3 m).
Proof.
  intros until junk. intros SM. opn.
  pose proof (byte_rng (bb 0)) as Hb. revert Hb. generalize (bv_unsigned (bb 0)). intros b Hb.
  zs. zs. rewrite land3 by exact HS4. zs.
  zs. zs. zs. fb b Hb (b * 117 / 256). zs. zs. zs. fb b Hb ((b - b * 117 / 256) / 2). zs. zs.
  fb b Hb (b / 11). zs. zs. zs. fb b Hb (b mod 11). zs. fb b Hb (b mod 11). zs. fb b Hb (level_of b).
  zs. zs. zs. call8 1 (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x70)).
  eapply sd_j1. exact SM.
Qed.

(** the whole function *)
Lemma sd_all : forall a2 a3 a4 a5 a6 a7 junk,
  mem_inv psegs m0 -> stk psegs m0 lo SP -> rw_cells psegs m0 C [C8 (wz p); C8 (wz n)] -> rw_cells psegs m0 S [CB 28
      junk] ->
  evt psegs (sd_post (p + Z.min n 6) (n - Z.min n 6)
      (sd_fin (wz (level_of (bv_unsigned (bb 0)))) (wz (strategy_of B1)) (B2 mod 3) (window_of (B2 mod 3) B3)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz C) (wz S) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       F (wz (symaddr Symbols.Ubsan.s_rt_settings_decode)) fc None m0 (seg_rom psegs)).
Proof.
  intros until junk. intros MI ST CUR SC.
  pose proof (munch_refl fp m0) as MU. unfold fp in MU. pose proof (wmono_refl psegs m0) as WM.
  assert (SZ : cells_size [CB 28 junk] = 28%nat) by reflexivity.
  carve_frame 48%nat ST.
  do 9 zstep. pose proof (Z.min_r n 0 ltac:(lia)) as E0.
  replace p with (p + Z.min n 0) in CUR by lia. replace (wz n) with (wz (n - Z.min n 0)) in CUR by (f_equal; lia).
  call8 0 (symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x24)).
  eapply sd_j0. exact SM.
Qed.
End SD.

(** the model's record from the six bytes *)
Lemma sd_fin_eq : forall bs : list byte, let bb := fun k => nth (Z.to_nat k) bs (Z_to_bv 8 0) in
  U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs))) =
  sd_fin bb (wz (level_of (bv_unsigned (bb 0)))) (wz (strategy_of (bv_unsigned (bb 1)))) (bv_unsigned (bb 2) mod 3)
    (window_of (bv_unsigned (bb 2) mod 3) (bv_unsigned (bb 3))).
Proof. intros bs. destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 bs]]]]]]; reflexivity. Qed.

Theorem rtu_settings_decode_proof_h : rtu_settings_decode_stmt.
Proof.
  unfold rtu_settings_decode_stmt. intros until junk.
  intros ST LO -> -> C0 CA S0 SA CUR DAT LEN SET Hp Hp2 Hn D1 D2 D3 D4 D5 D6 MI.
  pose proof (rw_cells_bound _ _ _ _ CUR) as BC. pose proof (rw_cells_bound _ _ _ _ SET) as BS.
  cbn [cells_size csize Nat.add] in BC, BS. change (Z.of_nat 16) with 16 in BC. change (Z.of_nat 28) with 28 in BS.
  rewrite sd_fin_eq.
  eapply evt_mono; [eapply (sd_all ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C
      S p n
                              (fun k => nth (Z.to_nat k) bs (Z_to_bv 8 0))); try eassumption; try lia|].
  - intros k Hk. unfold fp. cbn [disjoint_from]. lia.
  - unfold dfact. repeat split; assumption.
  - intros k Hk. pose proof (sd_ro_nth m p bs (Z.to_nat k) DAT ltac:(lia)) as R. rewrite Z2Nat.id in R by lia. exact R.
  - intros k Hk. rewrite nth_overflow by lia. reflexivity.
  - intros ms' (? & ? & ? & ? & ? & ? & ? & ? & ? & E & SM). do 16 eexists. split; [exact E|exact SM].
Qed.
