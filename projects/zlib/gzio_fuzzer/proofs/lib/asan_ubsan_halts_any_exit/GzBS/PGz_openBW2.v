(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openBW2 — gz_open's mode loop on gzio's both (ASan + UBSan) image

    gz_open's [while ( *mode)] loop in B (head 0x87b4c, the join point 0x87b68, exit 0x87ce4): the byte in t6 and its
    address in s5 (a4 = the next byte's address); a digit is the level (its shadow check, then [sw]); every other
    byte in '+' .. 'x' goes through the jump table at 0x210ac (s10): '+' to the free of the state (0x87f2c), 'F' /
    'R' / 'h' / 'f' the strategy, 'T' / 'G' direct (1 / -1), 'a' / 'r' / 'w' the mode, 'e' / 'N' the open flags in
    s9 (O_CLOEXEC 0x80000 / O_NONBLOCK 0x800), 'x' the excl flag in t0; every other byte is ignored.  As
    [GzLib.parse_mode] does, one byte of it ([goA_pm_step]) per round.  Each field store has its shadow check (the
    state block, a live chunk: 0).  At the join point B's UBSan arm [beq s5,t4 -> unimp] (t4 = -1: the string
    pointer's increment would wrap) comes first, then the next byte's check reads the mode string's own shadow
    byte, which may be partial: [acc]'s [sh_ok] passes it either way.
    - [goA_char]: one round from the loop head to the next byte's check (or to the free after '+');
    - [goA_next]: the next byte's check, then the head again or the exit;
    - [goA_loop]: the loop, by induction on the rest of the mode string. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzLib GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import PGz_openBW1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac chk K := first [if_lit | br K | idtac].
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(* ------------------------------------------------------------------------- *)
(* The model: one byte of parse_mode (zlib 1.4's, with 'G' and 'N')          *)
(* ------------------------------------------------------------------------- *)

Definition goA_b2z (b : bool) : Z := if b then 1 else 0.

(** The open-flag bits the loop keeps in s0: O_CLOEXEC for 'e', O_NONBLOCK for 'N'. *)
Definition goA_flags (p : gzmode) : Z :=
  Z.lor (if pm_cloexec p then 0x80000 else 0) (if pm_nonblock p then 0x800 else 0).

Definition goA_pm_step (c : Z) (p : gzmode) : option gzmode :=
  if (48 <=? c) && (c <=? 57) then Some (pm_set_level (c - 48) p)
  else if c =? 114 then Some (pm_set_mode GZ_READ p)
  else if c =? 119 then Some (pm_set_mode GZ_WRITE p)
  else if c =? 97 then Some (pm_set_mode GZ_APPEND p)
  else if c =? 43 then None
  else if c =? 101 then Some (pm_set_cloexec p)
  else if c =? 120 then Some (pm_set_excl p)
  else if c =? 102 then Some (pm_set_strategy Z_FILTERED p)
  else if c =? 104 then Some (pm_set_strategy Z_HUFFMAN_ONLY p)
  else if c =? 82 then Some (pm_set_strategy Z_RLE p)
  else if c =? 70 then Some (pm_set_strategy Z_FIXED p)
  else if c =? 71 then Some (pm_set_direct (-1) p)
  else if c =? 78 then Some (pm_set_nonblock p)
  else if c =? 84 then Some (pm_set_direct 1 p)
  else Some p.

Lemma goA_parse_cons : forall c m p,
  parse_mode (c :: m) p = match goA_pm_step c p with None => None | Some p' => parse_mode m p' end.
Proof.
  intros c m p. cbn [parse_mode]. unfold goA_pm_step.
  destruct ((48 <=? c) && (c <=? 57)); [reflexivity|].
  destruct (c =? 114); [reflexivity|]. destruct (c =? 119); [reflexivity|]. destruct (c =? 97); [reflexivity|].
  destruct (c =? 43); [reflexivity|]. destruct (c =? 101); [reflexivity|]. destruct (c =? 120); [reflexivity|].
  destruct (c =? 102); [reflexivity|]. destruct (c =? 104); [reflexivity|]. destruct (c =? 82); [reflexivity|].
  destruct (c =? 70); [reflexivity|]. destruct (c =? 71); [reflexivity|]. destruct (c =? 78); [reflexivity|].
  destruct (c =? 84); reflexivity.
Qed.

Lemma goA_land255 : forall c, 0 <= c < 256 -> Z.land c 255 = c.
Proof. intros c Hc. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. cbn. lia. Qed.

Lemma goA_step_digit : forall c p, 48 <= c <= 57 -> goA_pm_step c p = Some (pm_set_level (c - 48) p).
Proof.
  intros c p Hc. unfold goA_pm_step.
  replace ((48 <=? c) && (c <=? 57)) with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma goA_step_other : forall c p, c < 43 \/ 120 < c -> goA_pm_step c p = Some p.
Proof.
  intros c p Hc. unfold goA_pm_step.
  replace ((48 <=? c) && (c <=? 57)) with false
    by (symmetry; apply andb_false_iff; destruct Hc; [left; apply Z.leb_gt; lia| right; apply Z.leb_gt; lia]).
  repeat (rewrite (proj2 (Z.eqb_neq c _)) by lia). reflexivity.
Qed.

Definition GOA_LH : Z := 0x87b0c.      (* the loop head (the byte in t6) *)
Definition GOA_LN : Z := 0x87b28.      (* the join point: the UBSan pointer check, then the next byte's check *)
Definition GOA_PLUS : Z := 0x87eec.    (* '+': free(state) *)
Definition GOA_LX : Z := 0x87ca4.      (* the loop's exit *)

Section Loop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (lo usp P A : Z).
Variables (gp tp : word) (F : bvmap 5 word) (fc : bv 32).

Definition goA_lms (pc : Z) (p : gzmode) (a : Z) (vra va1 vs6 vt6 : word) (m : mem) : machine_state :=
  MS (mkR vra (wz (usp + -176)) gp tp (wz (goA_b2z (pm_excl p))) (wz 8192) (wz 1) (wz ((A + 24) ≫ 3 + SHB))
          (wz 0x800) (wz A) va1 (wz (A + 96)) (wz (A + 100)) (wz (a + 1)) (wz ((A + 64) ≫ 3 + SHB))
          (wz ((A + 96) ≫ 3 + SHB)) (wz ((A + 100) ≫ 3 + SHB)) (wz (A + 24)) (wz (-1)) (wz P) (wz a) vs6
          (wz (A + 64)) (wz SHB) (wz (goA_flags p)) (wz 0x210ac) (wz 7247) (wz 9) (wz (-1)) (wz 77) vt6)
     F (wz pc) fc None m (seg_rom bsegs).

(** The state block's loop fields as [p] has them. *)
Definition goA_lcells (p : gzmode) (j0 j1 j2 j3 j4 j4b j5 : list byte) : list cell :=
  goA_cells (pm_mode p) (pm_direct p) (pm_level p) (pm_strategy p) j0 j1 j2 j3 j4 j4b j5.

(** One round's end: the next byte's check with the mode stepped, or the free after '+'. *)
Definition goA_char_post (c : Z) (p : gzmode) (a : Z) (vra : word) (j0 j1 j2 j3 j4 j4b j5 : list byte) (m : mem)
    : machine_state -> Prop :=
  fun ms' => match goA_pm_step c p with
  | Some p' => exists va1 vs6 vt6 m', ms' = goA_lms GOA_LN p' a vra va1 vs6 vt6 m'
                 /\ rw_cells bsegs m' A (goA_lcells p' j0 j1 j2 j3 j4 j4b j5)
                 /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
  | None => exists va1 vs6 vt6, ms' = goA_lms GOA_PLUS p a vra va1 vs6 vt6 m
  end.

(* the B join point 0x87b68 = 555880, the free after '+' 0x87f2c = 556844 *)
Local Ltac goA_run :=
  repeat lazymatch goal with
         | |- evt _ _ (MS _ _ (Z_to_bv 64 555816) _ _ _ _) => fail
         | |- evt _ _ (MS _ _ (Z_to_bv 64 556780) _ _ _ _) => fail
         | _ => first [if_lit | zstep]
         end.

(** One byte at the loop head. *)
Lemma goA_char : forall (Σ : rts RT) c p a (vra va1 vs6 : word) j0 j1 j2 j3 j4 j4b j5 (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < c < 256 -> 0 < A -> A mod 16 = 0 -> A + 248 <= lo -> A + 248 < 2 ^ 47 ->
  rw_cells bsegs m A (goA_lcells p j0 j1 j2 j3 j4 j4b j5) ->
  rw_cells bsegs m (usp + -112) [C8 (wz 31153)] -> mem_inv bsegs m ->
  evt bsegs (goA_char_post c p a vra j0 j1 j2 j3 j4 j4b j5 m) (goA_lms GOA_LH p a vra va1 vs6 (wz c) m).
Proof using AF.
  intros Σ c p a vra va1 vs6 j0 j1 j2 j3 j4 j4b j5 m HA LOW IN Hc HA0 HA16 HAlo HAh Hcells H64 Hmi.
  pose proof (munch_refl [(A, A + 248)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold goA_lcells, goA_cells in Hcells.
  assert (EA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  unfold goA_lms.
  zstep. zstep. brf K.
  1:{ zstep. zstep. brf K2.
      1:{ apply evt_done; unfold goA_char_post; cbv beta; rewrite (goA_step_other c p ltac:(lia)).
          do 4 eexists. split; [reflexivity|].
          split; [eassumption|]; split; [eassumption|]; split; eassumption. }
      assert (Ec : c = 43 + Z.of_nat (Z.to_nat (c - 43))) by lia.
      assert (Hk : (Z.to_nat (c - 43) < 78)%nat) by lia.
      remember (Z.to_nat (c - 43)) as k eqn:Ek; clear Ek.
      do 78 (destruct k as [|k];
             [ vm_compute in Ec; subst c;
               first [ exfalso; lia
                     | goA_run; apply evt_done; unfold goA_char_post; cbv beta;
                       lazymatch goal with
                       | |- context [goA_pm_step ?c0 ?p0] =>
                           let v := eval cbn -[pm_set_level pm_set_mode pm_set_cloexec pm_set_excl pm_set_strategy
                                              pm_set_direct pm_set_nonblock] in (goA_pm_step c0 p0) in
                           change (goA_pm_step c0 p0) with v
                       end;
                       cbv iota;
                       destruct (pm_cloexec p) eqn:Ec1, (pm_nonblock p) eqn:Ec2;
                       unfold goA_lms, goA_flags, goA_lcells, goA_cells in *;
                       cbn [pm_set_level pm_set_mode pm_set_cloexec pm_set_excl pm_set_strategy pm_set_direct
                            pm_set_nonblock pm_cloexec pm_nonblock pm_mode pm_direct pm_excl pm_level pm_strategy];
                       rewrite ?Ec1, ?Ec2;
                       first [ do 3 eexists; reflexivity
                             | do 4 eexists; split; [reflexivity|];
                               split; [eassumption|]; split; [eassumption|]; split; eassumption ] ]
             | ]);
      exfalso; lia. }
  zstep. zstep. chk K1. zstep. zstep. zstep.
  assert (Hd : 48 <= c <= 57) by lia.
  apply evt_done; unfold goA_char_post; cbv beta; rewrite (goA_step_digit c p Hd).
  do 4 eexists. split; [reflexivity|].
  lazymatch goal with H : rw_cells _ _ A _ |- _ => rewrite (goA_land255 c ltac:(lia)) in H end.
  split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.


(** The join point 0x87b68: B's UBSan pointer check on s5 = [a] (never -1 here), the next byte's check (the
    string's shadow byte [b] for [a + 1]: 0, or partial with [a + 1] inside), then the next byte [c'] read: a byte,
    the loop head again; NUL, the loop's exit. *)
Definition goA_next_post (p : gzmode) (a c' : Z) (vra vs6 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists va1, if c' =? 0 then ms' = goA_lms GOA_LX p (a + 1) vra va1 vs6 (wz 0) m
                         else ms' = goA_lms GOA_LH p (a + 1) vra va1 vs6 (wz c') m.

Lemma goA_u8 : forall c, 0 <= c < 256 -> bv_unsigned (Z_to_bv 8 c) = c.
Proof. intros c Hc. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. Qed.

(* R_isPoisoned's sxb_small / signed_lit64 / land7, local copies. *)
Lemma goA_sxb : forall b : byte, bv_unsigned b < 128 -> sxb b = wz (bv_unsigned b).
Proof.
  intros b Hb. unfold sxb. f_equal. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R.
  cbn [Z.of_N] in R. unfold bv_signed, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn -[bv_unsigned Z.modulo Z.add Z.sub Z.ltb Z.mul]. change (2 ^ 8 / 2) with 128. change (2 ^ 8) with 256.
  rewrite Z.mod_small; lia.
Qed.

Lemma goA_signed : forall z, - 2 ^ 63 <= z < 2 ^ 63 -> bv_signed (wz z) = z.
Proof. intros z Hz. rewrite Z_to_bv_signed. apply bv_swrap_small. change (bv_half_modulus 64) with (2 ^ 63). lia. Qed.

Lemma goA_land7 : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma goA_next : forall p a (vra va1 vs6 vt6 : word) (b : byte) c' (m : mem),
  bytes_at bsegs m ((a + 1) ≫ 3 + SHB) [b] -> sh_ok b (a + 1) -> bytes_at bsegs m (a + 1) [Z_to_bv 8 c'] ->
  0 <= c' < 256 -> 0 <= a -> a + 2 < 2 ^ 47 -> mem_inv bsegs m ->
  evt bsegs (goA_next_post p a c' vra vs6 m) (goA_lms GOA_LN p a vra va1 vs6 vt6 m).
Proof using.
  intros p a vra va1 vs6 vt6 b c' m HB SB HC Hc' Ha Hah MI.
  unfold goA_lms, GOA_LN, GOA_LH, GOA_LX.
  unfold sh_ok in SB.
  (* B's UBSan arm on the string pointer: s5 = a is never -1 *)
  zstep. br KT.
  destruct SB as [Sb0 | (Sb1 & Sb2)].
  - assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity); subst b.
    pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
    pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HC ltac:(cbn; lia)) as RD2.
    rewrite Z.add_0_r in RD, RD2. cbn [firstn skipn] in RD, RD2.
    zstep. zstep. zstep. zstep. chk K10.
    zstep. zstep. rewrite ?(goA_u8 c' Hc'). zstep.
    destruct (Z.eq_dec c' 0) as [E|E].
    + subst c'. zstep. first [if_lit | idtac]. zstep.
      replace (a + 2) with (a + 1 + 1) by lia; apply evt_done; unfold goA_next_post; do 1 eexists; cbn [Z.eqb]; reflexivity.
    + zstep. br K12.
      * replace (a + 2) with (a + 1 + 1) by lia; apply evt_done; unfold goA_next_post; do 1 eexists.
        rewrite (proj2 (Z.eqb_neq c' 0) E). rewrite (goA_u8 c' Hc'). reflexivity.
      * exfalso; rewrite (goA_u8 c' Hc') in K12; lia.
  - assert (Eb : sxb b = wz (bv_unsigned b)) by (apply goA_sxb; lia).
    pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
    pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HC ltac:(cbn; lia)) as RD2.
    rewrite Z.add_0_r in RD, RD2. cbn [firstn skipn] in RD, RD2.
    zstep. zstep. zstep. rewrite ?Eb. zstep. br K10.
    + zstep. zstep. br K11.
      * zstep. zstep. rewrite ?(goA_u8 c' Hc'). zstep.
        destruct (Z.eq_dec c' 0) as [E|E].
        -- subst c'. zstep. first [if_lit | idtac]. zstep.
           replace (a + 2) with (a + 1 + 1) by lia; apply evt_done; unfold goA_next_post; do 1 eexists; cbn [Z.eqb]; reflexivity.
        -- zstep. br K12.
           ++ replace (a + 2) with (a + 1 + 1) by lia; apply evt_done; unfold goA_next_post; do 1 eexists.
              rewrite (proj2 (Z.eqb_neq c' 0) E). rewrite (goA_u8 c' Hc'). reflexivity.
           ++ exfalso; rewrite (goA_u8 c' Hc') in K12; lia.
      * exfalso. pose proof (Z.mod_pos_bound (a + 1) 8 ltac:(lia)).
        first [ solve [ revert K11; rewrite ?goA_land7 by lia;
                        rewrite ?goA_signed by (try rewrite goA_land7 by lia; lia); lia ]
              | revert K11; lazymatch goal with |- ?G => fail 100 "SHOW" G end ].
Qed.


(* ------------------------------------------------------------------------- *)
(* The loop                                                                    *)
(* ------------------------------------------------------------------------- *)

(** Where the loop leaves: the exit 0x87ce4 with the parsed mode, or the free after a '+'. *)
Definition goA_loop_post (o : option gzmode) (vra : word) (j0 j1 j2 j3 j4 j4b j5 : list byte) (m : mem)
    : machine_state -> Prop :=
  fun ms' => match o with
  | Some p' => exists a' va1 vs6 m', ms' = goA_lms GOA_LX p' a' vra va1 vs6 (wz 0) m'
                 /\ rw_cells bsegs m' A (goA_lcells p' j0 j1 j2 j3 j4 j4b j5)
                 /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
  | None => exists p'' a' va1 vs6 vt6 m', ms' = goA_lms GOA_PLUS p'' a' vra va1 vs6 vt6 m'
                 /\ rw_cells bsegs m' A (goA_lcells p'' j0 j1 j2 j3 j4 j4b j5)
                 /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
  end.

Lemma goA_art : forall (Σ : rts RT) (m m' : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  munch [(A, A + 248)] m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof.
  intros Σ m m' HA LOW IN MU WM. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU WM).
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 248. split; [exact IN| lia].
Qed.

Lemma goA_shad_mono : forall x y, 0 <= x <= y -> shad x <= shad y.
Proof. intros x y H. unfold shad. pose proof (Z.div_le_mono x y 8 ltac:(lia) ltac:(lia)). lia. Qed.

Lemma goA_shad_sr : forall a, 0 <= a -> shad a = a ≫ 3 + SHB.
Proof. intros a Ha. unfold shad. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

(** The mode string's shadow bytes survive the state block's stores. *)
Lemma goA_acc_tr : forall (m m' : mem) a n, acc bsegs m a n -> munch [(A, A + 248)] m m' -> 0 <= a -> 0 < n ->
  shad (a + n - 1) + 1 <= A \/ A + 248 <= shad a -> acc bsegs m' a n.
Proof.
  intros m m' a n ACC MU Ha Hn Hd i Hi. destruct (ACC i Hi) as (b & Hb & Hok). exists b. split; [| exact Hok].
  apply (bytes_at_transport bsegs [(A, A + 248)] m m' _ _ Hb MU). cbn [disjoint_from length Z.of_nat].
  pose proof (goA_shad_mono a (a + i) ltac:(lia)). pose proof (goA_shad_mono (a + i) (a + n - 1) ltac:(lia)).
  split; [lia| exact I].
Qed.

Lemma goA_len : forall l : list Z, Z.of_nat (length (gz_bytes (l ++ [0]))) = zlen l + 1.
Proof. intros l. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. Qed.

(** The loop from its head 0x87b4c with the byte [c] in t6, its address [a] in s5, and the rest of the mode
    string at [a + 1]: its bytes and their shadow ([acc]) both off the state block. *)
Lemma goA_loop : forall rest (Σ : rts RT) c p a (vra va1 vs6 : word) j0 j1 j2 j3 j4 j4b j5 (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo -> A + 248 < 2 ^ 47 ->
  0 < c < 256 -> Forall (fun x => 0 < x < 256) rest -> 0 <= a -> a + 1 + zlen rest + 1 < 2 ^ 47 ->
  bytes_at bsegs m (a + 1) (gz_bytes (rest ++ [0])) -> acc bsegs m (a + 1) (zlen rest + 1) ->
  a + 1 + zlen rest + 1 <= A \/ A + 248 <= a + 1 ->
  shad (a + 1 + zlen rest) + 1 <= A \/ A + 248 <= shad (a + 1) ->
  rw_cells bsegs m A (goA_lcells p j0 j1 j2 j3 j4 j4b j5) ->
  A + 248 <= usp + -112 -> rw_cells bsegs m (usp + -112) [C8 (wz 31153)] -> mem_inv bsegs m ->
  evt bsegs (goA_loop_post (parse_mode (c :: rest) p) vra j0 j1 j2 j3 j4 j4b j5 m)
    (goA_lms GOA_LH p a vra va1 vs6 (wz c) m).
Proof using AF.
  induction rest as [|c' rest IH];
    intros Σ c p a vra va1 vs6 j0 j1 j2 j3 j4 j4b j5 m HA LOW IN HA0 HA16 HAlo HAh Hc Hr HS1 HS1h Hb Hacc Hd Hsd
           Hcells HF H64 Hmi;
    (eapply evt_cut; [apply (goA_char Σ c p a vra va1 vs6 j0 j1 j2 j3 j4 j4b j5 m); assumption|]);
    intros ms1 Hp; unfold goA_char_post in Hp; rewrite goA_parse_cons;
    (destruct (goA_pm_step c p) as [p'|] eqn:Ep;
     [| destruct Hp as (va1' & vs6' & vt6' & ->); apply evt_done; unfold goA_loop_post;
        exists p, a, va1', vs6', vt6', m; split; [reflexivity|];
        split; [exact Hcells|]; split; [apply munch_refl|]; split; [apply wmono_refl| exact Hmi]]);
    destruct Hp as (va1' & vs6' & vt6' & m1 & -> & Hc1 & MU1 & WM1 & MI1);
    (assert (H64' : rw_cells bsegs m1 (usp + -112) [C8 (wz 31153)])
       by (apply (rw_cells_transport bsegs [(A, A + 248)] m m1 _ _ H64 MU1 WM1);
           cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; split; [lia| exact I]));
    lazymatch goal with Hb : bytes_at _ _ (a + 1) (gz_bytes (?r ++ [0])) |- _ =>
    (assert (Hz : 0 <= zlen r) by (unfold zlen; lia));
    (assert (Hacc1 : acc bsegs m1 (a + 1) (zlen r + 1))
       by (apply (goA_acc_tr m m1 (a + 1) _ Hacc MU1); [lia| unfold zlen; lia|];
           replace (a + 1 + (zlen r + 1) - 1) with (a + 1 + zlen r) by lia; exact Hsd));
    (destruct (Hacc1 0 ltac:(unfold zlen; lia)) as (b & HB0 & SB0));
    rewrite Z.add_0_r in HB0, SB0; rewrite goA_shad_sr in HB0 by lia;
    (assert (Hb1 : bytes_at bsegs m1 (a + 1) (gz_bytes (r ++ [0])))
       by (apply (bytes_at_transport bsegs [(A, A + 248)] m m1 _ _ Hb MU1); cbn [disjoint_from];
           rewrite goA_len; split; [lia| exact I]))
    end;
    clear Hb; unfold gz_bytes in Hb1; cbn [app map] in Hb1.
  - eapply evt_cut; [apply (goA_next p' a vra va1' vs6' vt6' b 0 m1); first [exact HB0| exact SB0| exact Hb1| lia| exact MI1]|].
    intros ms2 (va1'' & Hp2). change (0 =? 0) with true in Hp2; cbv iota in Hp2. subst ms2. apply evt_done. cbn [parse_mode]. unfold goA_loop_post.
    exists (a + 1), va1'', vs6', m1. split; [reflexivity|].
    split; [exact Hc1|]. split; [exact MU1|]. split; [exact WM1| exact MI1].
  - apply Forall_cons_iff in Hr. destruct Hr as [Hc' Hr].
    apply (proj1 (bytes_at_app bsegs m1 (a + 1) [Z_to_bv 8 c'] _)) in Hb1. destruct Hb1 as [Hb1 Hb2].
    cbn [length Z.of_nat Pos.of_succ_nat] in Hb2.
    eapply evt_cut; [apply (goA_next p' a vra va1' vs6' vt6' b c' m1); first [exact HB0| exact SB0| exact Hb1| lia| exact MI1]|].
    intros ms2 (va1'' & Hp2).
    rewrite (proj2 (Z.eqb_neq c' 0) ltac:(lia)) in Hp2. subst ms2.
    assert (HA1 : ART RT Σ m1) by (apply (goA_art Σ m m1); assumption).
    assert (Hacc2 : acc bsegs m1 (a + 1 + 1) (zlen rest + 1))
      by (apply (acc_sub bsegs m1 (a + 1) (zlen (c' :: rest) + 1)); [exact Hacc1| lia| unfold zlen; cbn [length]; lia]).
    assert (Hsd2 : shad (a + 1 + 1 + zlen rest) + 1 <= A \/ A + 248 <= shad (a + 1 + 1))
      by (replace (a + 1 + 1 + zlen rest) with (a + 1 + zlen (c' :: rest)) by (unfold zlen; cbn [length]; lia);
          pose proof (goA_shad_mono (a + 1) (a + 1 + 1) ltac:(lia)); lia).
    eapply evt_mono.
    { apply (IH Σ c' p' (a + 1) vra va1'' vs6' j0 j1 j2 j3 j4 j4b j5 m1);
        first [ exact HA1 | exact Hc1 | exact MI1 | exact Hacc2 | exact Hr | exact Hb2 | exact Hsd2 | assumption
              | unfold zlen in *; cbn [length] in *; lia
              | idtac ]. }
    intros ms3 Hp3. unfold goA_loop_post in *. destruct (parse_mode (c' :: rest) p') as [p''|].
    + destruct Hp3 as (a3 & w1 & w2 & m2 & -> & Hc2 & MU2 & WM2 & MI2).
      exists a3, w1, w2, m2. split; [reflexivity|]. split; [exact Hc2|].
      split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption| exact MI2].
    + destruct Hp3 as (p3 & a3 & w1 & w2 & w3 & m2 & -> & Hc2 & MU2 & WM2 & MI2).
      exists p3, a3, w1, w2, w3, m2. split; [reflexivity|]. split; [exact Hc2|].
      split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption| exact MI2].
Qed.

End Loop.
