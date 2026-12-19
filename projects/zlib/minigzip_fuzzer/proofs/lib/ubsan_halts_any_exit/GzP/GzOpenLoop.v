(** * GzP.GzOpenLoop — gz_open's mode loop on gzio_fuzzer's image (c1)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    gz_open's [while ( *mode)] loop (0x176bc..0x17144; '+'..'x' through the jump table at 0x10830): each
    byte updates the state block's mode / direct / level / strategy fields and the registers holding the
    mode and the 'T', 'x' and 'e' flags, as [GzLib.parse_mode] does; '+' leaves for the free at 0x178d4. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzLib GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition b2z (b : bool) : Z := if b then 1 else 0.

(** One byte of [parse_mode]. *)
Definition pm_step (c : Z) (p : gzmode) : option gzmode :=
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

Lemma parse_mode_cons : forall c m p,
  parse_mode (c :: m) p = match pm_step c p with None => None | Some p' => parse_mode m p' end.
Proof.
  intros c m p. cbn [parse_mode]. unfold pm_step.
  destruct ((48 <=? c) && (c <=? 57)); [reflexivity|].
  destruct (c =? 114); [reflexivity|]. destruct (c =? 119); [reflexivity|]. destruct (c =? 97); [reflexivity|].
  destruct (c =? 43); [reflexivity|]. destruct (c =? 101); [reflexivity|]. destruct (c =? 120); [reflexivity|].
  destruct (c =? 102); [reflexivity|]. destruct (c =? 104); [reflexivity|]. destruct (c =? 82); [reflexivity|].
  destruct (c =? 70); [reflexivity|]. destruct (c =? 71); [reflexivity|]. destruct (c =? 78); [reflexivity|].
  destruct (c =? 84); reflexivity.
Qed.

Lemma land255 : forall c, 0 <= c < 256 -> Z.land c 255 = c.
Proof.
  intros c Hc. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. cbn. lia.
Qed.

Lemma pm_step_digit : forall c p, 48 <= c <= 57 -> pm_step c p = Some (pm_set_level (c - 48) p).
Proof.
  intros c p Hc. unfold pm_step.
  replace ((48 <=? c) && (c <=? 57)) with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma pm_step_other : forall c p, c < 43 \/ 120 < c -> pm_step c p = Some p.
Proof.
  intros c p Hc. unfold pm_step.
  replace ((48 <=? c) && (c <=? 57)) with false
    by (symmetry; apply andb_false_iff; destruct Hc; [left; apply Z.leb_gt; lia| right; apply Z.leb_gt; lia]).
  repeat (rewrite (proj2 (Z.eqb_neq c _)) by lia). reflexivity.
Qed.

(** What a parsed mode can hold. *)
Definition pm_ok (p : gzmode) : Prop :=
  (pm_mode p = GZ_NONE \/ pm_mode p = GZ_READ \/ pm_mode p = GZ_WRITE \/ pm_mode p = GZ_APPEND)
  /\ (pm_direct p = -1 \/ pm_direct p = 0 \/ pm_direct p = 1) /\ -1 <= pm_level p <= 9 /\ 0 <= pm_strategy p <= 4.

Lemma pm_ok_mode0 : pm_ok mode0.
Proof. unfold pm_ok, mode0. cbn. unfold GZ_NONE, Z_DEFAULT_COMPRESSION, Z_DEFAULT_STRATEGY. lia. Qed.

Lemma pm_step_ok : forall c p p', pm_step c p = Some p' -> pm_ok p -> pm_ok p'.
Proof.
  intros c p p' E Hp. unfold pm_ok in *. destruct Hp as (Hm & Hd & Hl & Hs). unfold pm_step in E.
  repeat (lazymatch type of E with
          | (if ?b then _ else _) = _ => let Eb := fresh "Eb" in destruct b eqn:Eb
          end);
  first [discriminate E | injection E as <-];
  repeat match goal with
         | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
         | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
         end;
  cbn [pm_mode pm_direct pm_level pm_strategy pm_set_level pm_set_mode pm_set_cloexec pm_set_excl pm_set_strategy
       pm_set_direct pm_set_nonblock];
  unfold GZ_NONE, GZ_READ, GZ_WRITE, GZ_APPEND, Z_FILTERED, Z_HUFFMAN_ONLY, Z_RLE, Z_FIXED in *;
  repeat split; try lia; try tauto.
Qed.

Lemma parse_mode_ok : forall m p p', parse_mode m p = Some p' -> pm_ok p -> pm_ok p'.
Proof.
  induction m as [|c m IH]; intros p p' E Hp.
  - cbn in E. injection E as <-. exact Hp.
  - rewrite parse_mode_cons in E. destruct (pm_step c p) as [p''|] eqn:Ep; [|discriminate E].
    exact (IH p'' p' E (pm_step_ok c p p'' Ep Hp)).
Qed.

(** The state block during the loop: the fields the loop writes as 4-byte cells, the rest as gz_open
    left it (size 0, want 8192; 1.4: err 0 at 120 and msg NULL at 128, level / strategy at 96 / 100). *)
Definition go_cells (p : gzmode) (j0 j1 j2 j3 j4 j4b j5 : list byte) : list cell :=
  [CB 24 j0; C4 (wz (pm_mode p)); CB 12 j1; C4 (wz 0); C4 (wz 8192); CB 16 j2; C4 (wz (pm_direct p));
   CB 28 j3; C4 (wz (pm_level p)); C4 (wz (pm_strategy p)); CB 16 j4; C4 (wz 0); CB 4 j4b; C8 (wz 0); CB 112 j5].

(** 1.4: open()'s 'e' / 'N' flags, OR-ed into s4 (O_CLOEXEC 0x80000, O_NONBLOCK 0x800). *)
Definition pm_flags (p : gzmode) : Z :=
  Z.lor (if pm_cloexec p then 524288 else 0) (if pm_nonblock p then 2048 else 0).

(** The machine during the loop (1.4): a0 the state, a1 / a3 / a4 the direct word, the mode and 'x', s4 the 'e' /
    'N' flags; t0 = 3, t1 = O_CLOEXEC, t2 = 2, a2 = 1, a5 = 9, a6 = 77, a7 = 4, s2 = GZ_WRITE, s5 = O_NONBLOCK,
    t3 the jump table, t4 = GZ_READ; s1 the next mode byte.  [s4] / [s5] stay in the binder list, unused. *)
Definition go_ms (pc : Z) (p : gzmode) (ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 : word) (A : Z)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp (wz 3) (wz 524288) (wz 2) s0 s1 (wz A) (wz (pm_direct p)) (wz 1) (wz (pm_mode p))
          (wz (b2z (pm_excl p))) (wz 9) (wz 77) (wz 4) (wz 31153) s3 (wz (pm_flags p)) (wz 2048) s6 s7 s8 s9 s10
          s11 (wz 67636) (wz 7247) t5 t6)  (* mgz-w r11: t3 = the release jump table 0x10834 (auipc t4 + addi t3 at 0x176b0 / 0x176cc; the move gave 0x10831 by an end-of-block rule) *)
     F (wz pc) fc None m (seg_rom psegs).

Definition go_char_post (c : Z) (p : gzmode) (ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (A : Z)
    (j0 j1 j2 j3 j4 j4b j5 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => match pm_step c p with
  | Some p' => exists t5 t6 m', ms' = go_ms (symaddr (Symbols.Plain.s_gz_open + 0xd4)%Z) p' ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 A F fc m'
                 /\ rw_cells psegs m' A (go_cells p' j0 j1 j2 j3 j4 j4b j5)
                 /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
  | None => exists t5 t6, ms' = go_ms (symaddr (Symbols.Plain.s_gz_open + 0x25c)%Z) p ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 A F fc m
  end.

Ltac go_run :=
  repeat (let symaddr_p1 := constr:(symaddr (Symbols.Plain.s_gz_open + 0xd4)%Z) in let symaddr_p2 := constr:(symaddr (Symbols.Plain.s_gz_open + 0x25c)%Z) in lazymatch goal with
         | |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail
         | |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p2) _ _ _ _) => fail
         | _ => zstep
         end).

(** One byte at the loop head 0x17694. *)
Lemma go_char : forall c p ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 A j0 j1 j2 j3 j4 j4b j5 F fc m,
  0 < c < 256 -> 0 <= A -> A + 248 < 2 ^ 64 ->
  rw_cells psegs m A (go_cells p j0 j1 j2 j3 j4 j4b j5) -> mem_inv psegs m ->
  evt psegs (go_char_post c p ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 A j0 j1 j2 j3 j4 j4b j5 F fc m)
    (go_ms (symaddr (Symbols.Plain.s_gz_open + 0xe0)%Z) p ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz c) t6 A F fc m).
Proof.
  intros c p ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 A j0 j1 j2 j3 j4 j4b j5 F fc m Hc HA0 HA1 Hcells Hmi.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold go_cells in Hcells.
  (* 1.4: the 'e' / 'N' flags are bits of s4; with them concrete, every arm's s4 is a literal *)
  destruct (pm_cloexec p) eqn:Ec1, (pm_nonblock p) eqn:Ec2;
  unfold go_ms, pm_flags; rewrite ?Ec1, ?Ec2;
  (zstep; zstep; brf K;
   [ (* a digit: the level *)
     assert (Hd : 48 <= c <= 57) by lia;
     zstep; zstep; zstep;
     apply evt_done; unfold go_char_post; cbv beta; rewrite (pm_step_digit c p Hd);
     do 3 eexists; split;
     [ unfold go_ms, pm_flags; cbn [pm_set_level pm_cloexec pm_nonblock]; rewrite ?Ec1, ?Ec2; reflexivity |];
     lazymatch goal with H : rw_cells _ _ A _ |- _ => rewrite (land255 c ltac:(lia)) in H end;
     split; [eassumption|]; split; [eassumption|]; split; eassumption
   | zstep; zstep; brf K2;
     [ (* below '+' or above 'x': ignored *)
       apply evt_done; unfold go_char_post; cbv beta; rewrite (pm_step_other c p ltac:(lia));
       do 3 eexists; split; [ unfold go_ms, pm_flags; rewrite ?Ec1, ?Ec2; reflexivity |];
       split; [eassumption|]; split; [eassumption|]; split; eassumption
     | (* '+'..'x' through the jump table: one case per byte *)
       assert (Ec : c = 43 + Z.of_nat (Z.to_nat (c - 43))) by lia;
       assert (Hk : (Z.to_nat (c - 43) < 78)%nat) by lia;
       remember (Z.to_nat (c - 43)) as k eqn:Ek; clear Ek;
       do 78 (destruct k as [|k];
              [ vm_compute in Ec; subst c;
                first [ exfalso; lia
                      | go_run; apply evt_done; unfold go_char_post; cbv beta;
                        lazymatch goal with
                        | |- context [pm_step ?c0 ?p0] =>
                            let v := eval cbn -[pm_set_level pm_set_mode pm_set_cloexec pm_set_excl pm_set_strategy
                                               pm_set_direct pm_set_nonblock] in (pm_step c0 p0) in
                            change (pm_step c0 p0) with v
                        end;
                        cbv iota;
                        unfold go_ms, pm_flags;
                        cbn [pm_set_level pm_set_mode pm_set_cloexec pm_set_excl pm_set_strategy pm_set_direct
                             pm_set_nonblock pm_cloexec pm_nonblock pm_mode pm_direct pm_excl];
                        rewrite ?Ec1, ?Ec2;
                        first [ do 2 eexists; reflexivity
                              | do 3 eexists; split; [reflexivity|];
                                split; [eassumption|]; split; [eassumption|]; split; eassumption ] ]
              | ]);
       exfalso; lia ] ]).
Qed.

(** Where the loop leaves: 0x17718 with the parsed mode, or the free at 0x17814 after a '+'. *)
Definition go_loop_post (o : option gzmode) (ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (A : Z)
    (j0 j1 j2 j3 j4 j4b j5 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => match o with
  | Some p' => exists s1 t5 t6 m', ms' = go_ms (symaddr (Symbols.Plain.s_gz_open + 0x174)%Z) p' ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 A F fc m'
                 /\ rw_cells psegs m' A (go_cells p' j0 j1 j2 j3 j4 j4b j5)
                 /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
  | None => exists p'' s1 t5 t6 m', ms' = go_ms (symaddr (Symbols.Plain.s_gz_open + 0x25c)%Z) p'' ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 A F fc m'
                 /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
  end.

Lemma u8_lit : forall c, 0 <= c < 256 -> bv_unsigned (Z_to_bv 8 c) = c.
Proof. intros c Hc. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. Qed.

Lemma munch_agree1 : forall (m m' : mem) A S n, munch [(A, A + 136)] m m' -> (S + n <= A \/ A + 136 <= S) ->
  agree_on m m' S n.
Proof. intros m m' A S n MU Hd x Hx. apply MU. cbn [outside]. split; [lia| exact I]. Qed.


(** The rest of the mode string survives the loop's stores: it lies outside the head, or in rodata. *)
Lemma str_transport : forall (m m1 : mem) A S1 l, munch [(A, A + 136)] m m1 -> mem_inv psegs m1 ->
  bytes_at psegs m S1 l -> ((S1 + Z.of_nat (length l) <= A \/ A + 136 <= S1) \/ ro_bytes psegs S1 l) ->
  bytes_at psegs m1 S1 l.
Proof.
  intros m m1 A S1 l MU Hmi Hb [Hd|Hro].
  - apply (bytes_at_agree psegs m m1 S1 _ Hb). apply (munch_agree1 m m1 A); [exact MU| exact Hd].
  - destruct Hb as (H0 & Hl & _). apply ro_bytes_at; assumption.
Qed.

(** The loop from its head 0x17694 with the byte [c] in t5 and the rest of the mode string at [S1]. *)
Lemma go_loop : forall rest c p ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 A j0 j1 j2 j3 j4 j4b j5 F fc m S1,
  0 < c < 256 -> Forall (fun x => 0 < x < 256) rest -> 0 <= A -> A + 248 < 2 ^ 64 ->
  bytes_at psegs m S1 (gz_bytes (rest ++ [0])) ->
  (S1 + zlen rest + 1 <= A \/ A + 136 <= S1) \/ ro_bytes psegs S1 (gz_bytes (rest ++ [0])) ->
  rw_cells psegs m A (go_cells p j0 j1 j2 j3 j4 j4b j5) -> mem_inv psegs m ->
  evt psegs (go_loop_post (parse_mode (c :: rest) p) ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 A
               j0 j1 j2 j3 j4 j4b j5 F fc m)
    (go_ms (symaddr (Symbols.Plain.s_gz_open + 0xe0)%Z) p ra sp gp tp s0 (wz S1) s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz c) t6 A F fc m).
Proof.
  induction rest as [|c' rest IH];
    intros c p ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 A j0 j1 j2 j3 j4 j4b j5 F fc m S1
           Hc Hr HA0 HA1 Hb Hd Hcells Hmi;
    (eapply evt_cut; [apply go_char; eassumption|]);
    intros ms1 Hp; unfold go_char_post in Hp; rewrite parse_mode_cons;
    destruct (pm_step c p) as [p'|] eqn:Ep.
  - (* the last byte, then the NUL *)
    destruct Hp as (t5 & t6' & m1 & -> & Hc1 & MU1 & WM1 & MI1). cbn [parse_mode].
    pose proof (str_transport m m1 A S1 _ MU1 MI1 Hb) as Hb1.
    assert (Hb1' : bytes_at psegs m1 S1 (gz_bytes ([] ++ [0]))).
    { apply Hb1. destruct Hd as [Hd|Hd]; [left| right; exact Hd].
      unfold gz_bytes. rewrite length_map. cbn [length app] in *. unfold zlen in Hd. cbn [length] in Hd. lia. }
    clear Hb Hb1. cbn [gz_bytes app map] in Hb1'.
    pose proof (u8ro_read psegs m1 S1 _ 0 _ (wz S1) Hb1' eq_refl ltac:(lia)
                  ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RD.
    unfold go_ms. zstep. zstep. zstep.
    apply evt_done. unfold go_loop_post. do 4 eexists. split; [reflexivity|].
    split; [exact Hc1|]. split; [exact MU1|]. split; [exact WM1| exact MI1].
  - destruct Hp as (t5 & t6' & ->). apply evt_done. unfold go_loop_post.
    exists p, (wz S1), t5, t6', m. split; [reflexivity|].
    split; [apply munch_refl|]. split; [apply wmono_refl| exact Hmi].
  - (* the next byte *)
    destruct Hp as (t5 & t6' & m1 & -> & Hc1 & MU1 & WM1 & MI1).
    apply Forall_cons_iff in Hr. destruct Hr as [Hc' Hr].
    pose proof (str_transport m m1 A S1 _ MU1 MI1 Hb) as Hb1.
    assert (Hb1' : bytes_at psegs m1 S1 (gz_bytes ((c' :: rest) ++ [0]))).
    { apply Hb1. destruct Hd as [Hd|Hd]; [left| right; exact Hd].
      unfold gz_bytes. rewrite length_map, length_app. unfold zlen in Hd. cbn [length] in *. lia. }
    clear Hb Hb1. cbn [gz_bytes app map] in Hb1'.
    pose proof (u8ro_read psegs m1 S1 _ 0 _ (wz S1) Hb1' eq_refl ltac:(lia)
                  ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RD.
    unfold go_ms. zstep. zstep. zstep.
    rewrite (u8_lit c' ltac:(lia)). brf K3.
    { exfalso. lia. }
    apply (proj1 (bytes_at_app psegs m1 S1 [Z_to_bv 8 c'] _)) in Hb1'. destruct Hb1' as [_ Hb2].
    cbn [length Z.of_nat Pos.of_succ_nat] in Hb2.
    assert (Hd2 : (S1 + 1 + zlen rest + 1 <= A \/ A + 136 <= S1 + 1)
                  \/ ro_bytes psegs (S1 + 1) (gz_bytes (rest ++ [0]))).
    { destruct Hd as [Hd|Hd]; [left; unfold zlen in *; cbn [length] in Hd; lia| right].
      cbn [gz_bytes app map ro_bytes] in Hd. exact (proj2 Hd). }
    eapply evt_mono.
    { apply (IH c' p' ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6' A j0 j1 j2 j3 j4 j4b j5 F fc m1 (S1 + 1));
        [lia| exact Hr| exact HA0| exact HA1| exact Hb2| exact Hd2| exact Hc1| exact MI1]. }
    intros ms2 Hp2. unfold go_loop_post in *. destruct (parse_mode (c' :: rest) p') as [p''|].
    + destruct Hp2 as (s1' & t5' & t6'' & m2 & -> & Hc2 & MU2 & WM2 & MI2).
      exists s1', t5', t6'', m2. split; [reflexivity|]. split; [exact Hc2|].
      split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption| exact MI2].
    + destruct Hp2 as (p3 & s1' & t5' & t6'' & m2 & -> & MU2 & WM2 & MI2).
      exists p3, s1', t5', t6'', m2. split; [reflexivity|].
      split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption| exact MI2].
  - destruct Hp as (t5 & t6' & ->). apply evt_done. unfold go_loop_post.
    exists p, (wz S1), t5, t6', m. split; [reflexivity|].
    split; [apply munch_refl|]. split; [apply wmono_refl| exact Hmi].
Qed.
