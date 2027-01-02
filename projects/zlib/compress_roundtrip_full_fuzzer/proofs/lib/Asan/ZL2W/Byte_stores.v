(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** A run of byte stores through one base register.  ASan writes the shadow bytes of a stack frame in this way, up to
    196 of them one after another.  [sb_run] reads such a run from the code by computation and gives the bytes after
    it; [evt_sb_run] steps over the whole run at once, so that no walk has to split the array into single bytes.
    The bytes are written as numbers, [map (Z_to_bv 8) zs]: numbers are what computation can compare. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The value of register [r] in the register file [R]. *)
Definition reg_val (R : bvmap 5 word) (r : bv 5) : word := if is_x0 r then w0 else reg_get R r.

(** [n] instructions [sb rs, k(base)] from [pc] on: the array [zs], which begins [d] bytes after the base address,
    after them; [None] when the code is something else or a store lies outside the array. *)
Fixpoint sb_run (segs : list Segment) (R : bvmap 5 word) (base : bv 5) (d : Z) (n : nat) (pc : Z) (zs : list Z)
  : option (list Z) :=
  match n with
  | O => Some zs
  | S n' =>
      match fetch_word segs (wz pc) with
      | Some w =>
          if is_ecall w then None else
          match decode_any w with
          | Some (Store SZ1 rs1 rs2 imm, 4) =>
              let k := bv_unsigned (sext 64 imm) - d in
              if ((bv_unsigned rs1 =? bv_unsigned base) && ((0 <=? k) && (k <? Z.of_nat (length zs))))%bool then
                sb_run segs R base d n' (pc + 4) (upd zs (Z.to_nat k) (bv_unsigned (bv_extract 0 8 (reg_val R rs2))))
              else None
          | _ => None
          end
      | None => None
      end
  end.

Lemma byte_num : forall b : byte, Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros b. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small, bv_unsigned_in_range. Qed.

Lemma map_upd : forall {X Y} (f : X -> Y) l i x, map f (upd l i x) = upd (map f l) i (f x).
Proof. intros X Y f l. induction l as [|y l IH]; intros [|i] x; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Lemma evt_sb_run_len : forall segs (R : bvmap 5 word) F fc ro base B d A n pc (m : mem) zs zs',
  sb_run segs R base d n pc zs = Some zs' -> reg_val R base = wz B -> A = B + d ->
  u8arr segs m A (map (Z_to_bv 8) zs) -> mem_inv segs m ->
  evt segs (fun ms' => exists m' : mem,
              ms' = MS R F (wz (pc + 4 * Z.of_nat n)) fc None m' ro
              /\ munch [(A, A + Z.of_nat (length zs))] m m' /\ wmono segs m m' /\ mem_inv segs m'
              /\ u8arr segs m' A (map (Z_to_bv 8) zs') /\ length zs' = length zs
              /\ forall lo hi, stk segs m lo hi -> stk segs m' lo hi)
    (MS R F (wz pc) fc None m ro).
Proof.
  intros segs R F fc ro base B d A n. induction n as [|n IH]; intros pc m zs zs' H EA AD SH MI.
  { injection H as <-. apply evt_done. exists m. rewrite Z.mul_0_r, Z.add_0_r.
    split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl|].
    split; [exact MI|]. split; [exact SH|]. split; [reflexivity|]. intros lo hi ST; exact ST. }
  cbn [sb_run] in H.
  destruct (fetch_word segs (wz pc)) as [w|] eqn:EF; [|discriminate].
  destruct (is_ecall w) eqn:EE; [discriminate|].
  destruct (decode_any w) as [[i z]|] eqn:ED; [|discriminate].
  destruct i as [| | | | | |sz rs1 rs2 imm| | | | | | | | | | | | | | | | | | | | | | | | | | | |]; try discriminate.
  destruct sz; try discriminate.
  destruct z as [|z|z]; try discriminate. do 3 (destruct z as [z|z|]; try discriminate).
  cbv zeta in H. destruct (_ && _)%bool eqn:EK; [|discriminate].
  apply andb_prop in EK. destruct EK as [EB EK]. apply andb_prop in EK. destruct EK as [K0 EK].
  apply Z.eqb_eq in EB. apply Z.leb_le in K0. apply Z.ltb_lt in EK.
  apply bv_eq in EB. subst rs1.
  set (k := bv_unsigned (sext 64 imm) - d) in *.
  pose proof (u8arr_bound _ _ _ _ SH) as BD.
  assert (EL : length (map (Z_to_bv 8) zs) = length zs) by apply length_map. rewrite EL in BD.
  assert (EX : (reg_val R base + sext 64 imm)%bv = wa (A + k)).
  { rewrite EA. apply bv_eq. unfold wa. rewrite bv_add_unsigned, !Z_to_bv_unsigned. unfold bv_wrap.
    rewrite Zplus_mod_idemp_l. f_equal. unfold k. lia. }
  assert (EP : (wz pc + wz 4)%bv = wz (pc + 4)).
  { apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned. unfold bv_wrap. rewrite <- Zplus_mod. reflexivity. }
  pose proof (u8arr_store_ok _ _ _ _ k _ SH ltac:(rewrite EL; lia) EX) as OK.
  set (b := bv_extract 0 8 (reg_val R rs2)) in *.
  assert (E1 : Z_to_le_bytes 1 (bv_unsigned b) = [b]) by (cbn [Z_to_le_bytes]; rewrite byte_num; reflexivity).
  eapply (evt_step_gen segs _ R F (wz pc) fc None m ro w _ 4
            (MS R F (wz (pc + 4)) fc None (write_to_mem m (wa (A + k)) [b]) ro) EF EE ED).
  { cbn [exec store_val]. change (rget _ base) with (reg_val R base). change (rget _ rs2) with (reg_val R rs2).
    rewrite EX in *. cbn [interp_eff]. change (width_bytes 8) with 1%nat. rewrite OK.
    fold b. rewrite E1. cbn. rewrite EP. reflexivity. }
  pose proof (u8arr_write _ _ _ _ k b SH ltac:(rewrite EL; lia)) as SH1.
  assert (EU : upd (map (Z_to_bv 8) zs) (Z.to_nat k) b = map (Z_to_bv 8) (upd zs (Z.to_nat k) (bv_unsigned b)))
    by (rewrite map_upd, byte_num; reflexivity).
  rewrite EU in SH1.
  assert (MI1 : mem_inv segs (write_to_mem m (wa (A + k)) [b])).
  { apply mem_inv_store; [exact MI|]. rewrite <- EX. exact OK. }
  refine (evt_cut _ _ _ _ (IH _ _ _ _ H EA AD SH1 MI1) _).
  intros ms' (m' & E & MU & WM & MI' & SH' & EL' & SK). rewrite upd_length in MU, EL'.
  apply evt_done. exists m'.
  split; [rewrite E; do 2 f_equal; lia|].
  split; [|split; [|split; [exact MI'|split; [assumption|split; [assumption|]]]]].
  - eapply munch_trans; [|exact MU].
    apply munch_write; [apply munch_refl | lia | cbn [length]; lia | cbn [length]; left; lia].
  - eapply wmono_trans; [|exact WM]. apply wmono_write, wmono_refl.
  - intros lo hi ST. apply SK, stk_write; [exact ST | lia | cbn [length]; lia].
Qed.

(** The run in the form that a walk uses: the length [L] of the array and the end [pc'] of the run are literals. *)
Theorem evt_sb_run : forall segs (R : bvmap 5 word) F fc ro base B d n pc pc' A l L (m : mem) zs zs',
  sb_run segs R base d n pc zs = Some zs' -> pc + 4 * Z.of_nat n = pc' -> reg_val R base = wz B -> A = B + d ->
  Z.of_nat l = L -> rw_cells segs m A [CB l (map (Z_to_bv 8) zs)] -> mem_inv segs m ->
  evt segs (fun ms' => exists m' : mem,
              ms' = MS R F (wz pc') fc None m' ro
              /\ munch [(A, A + L)] m m' /\ wmono segs m m' /\ mem_inv segs m'
              /\ rw_cells segs m' A [CB l (map (Z_to_bv 8) zs')])
    (MS R F (wz pc) fc None m ro).
Proof.
  intros segs R F fc ro base B d n pc pc' A l L m zs zs' H <- EA AD <- SH MI.
  assert (EL : length zs = l) by (destruct SH as [[[W _] _] _]; cbn in W; rewrite length_map in W; exact W).
  eapply evt_mono; [exact (evt_sb_run_len _ _ F fc ro _ _ _ _ _ _ _ _ _ H EA AD (u8arr_of_rw_cells _ _ _ _ _ SH) MI)|].
  intros ms' (m' & E & MU & WM & MI' & SH' & EL' & _). rewrite EL in *. exists m'. repeat (split; [assumption|]).
  apply rw_cells_of_u8arr in SH'. rewrite length_map, EL' in SH'. exact SH'.
Qed.

(** The same with a piece of free stack, which stays free stack even if the array lies in it. *)
Theorem evt_sb_run_stk : forall segs (R : bvmap 5 word) F fc ro base B d n pc pc' A l L (m : mem) zs zs' lo hi,
  sb_run segs R base d n pc zs = Some zs' -> pc + 4 * Z.of_nat n = pc' -> reg_val R base = wz B -> A = B + d ->
  Z.of_nat l = L -> rw_cells segs m A [CB l (map (Z_to_bv 8) zs)] -> stk segs m lo hi -> mem_inv segs m ->
  evt segs (fun ms' => exists m' : mem,
              ms' = MS R F (wz pc') fc None m' ro
              /\ munch [(A, A + L)] m m' /\ wmono segs m m' /\ mem_inv segs m'
              /\ rw_cells segs m' A [CB l (map (Z_to_bv 8) zs')] /\ stk segs m' lo hi)
    (MS R F (wz pc) fc None m ro).
Proof.
  intros segs R F fc ro base B d n pc pc' A l L m zs zs' lo hi H <- EA AD <- SH ST MI.
  assert (EL : length zs = l) by (destruct SH as [[[W _] _] _]; cbn in W; rewrite length_map in W; exact W).
  eapply evt_mono; [exact (evt_sb_run_len _ _ F fc ro _ _ _ _ _ _ _ _ _ H EA AD (u8arr_of_rw_cells _ _ _ _ _ SH) MI)|].
  intros ms' (m' & E & MU & WM & MI' & SH' & EL' & SK). rewrite EL in *. exists m'. repeat (split; [assumption|]).
  split; [|exact (SK _ _ ST)]. apply rw_cells_of_u8arr in SH'. rewrite length_map, EL' in SH'. exact SH'.
Qed.

(** An array of [n] unknown bytes in this form, with one number for each byte. *)
Lemma bytes_as_numbers : forall (js : list byte) n, length js = n ->
  js = map (Z_to_bv 8) (map (fun i => nth i (map bv_unsigned js) 0) (seq 0 n)).
Proof.
  intros js n <-. rewrite map_map. set (f := fun i => Z_to_bv 8 (nth i (map bv_unsigned js) 0)).
  apply nth_ext with (d := Z_to_bv 8 0) (d' := f 0%nat).
  { rewrite length_map, length_seq. reflexivity. }
  intros i Hi. rewrite (map_nth f), seq_nth by exact Hi. unfold f. cbn [Nat.add].
  change 0 with (bv_unsigned (Z_to_bv 8 0)) at 2. rewrite map_nth, byte_num. reflexivity.
Qed.

(** [n] byte stores through the register [base], into the array of the hypothesis [H], which begins [d] bytes after
    the register's value; [sb_steps] for an array that begins there. *)
Ltac sb_steps_at base d n H :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A [CB ?l (map _ ?zs)] =>
      eapply evt_cut;
      [ eapply (evt_sb_run segs _ _ _ _ base _ d n _ _ A l _ m zs);
        [ lazymatch goal with |- ?run = _ => let r := eval vm_compute in run in exact (eq_refl r <: run = r) end
        | reflexivity | reflexivity | first [reflexivity | symmetry; apply Z.add_0_r] | reflexivity | exact H
          | eassumption ]
      | clear H; post_call segs m; lazymatch goal with H1 : rw_cells segs _ A [CB l _] |- _ => rename H1 into H end ]
  end.
Ltac sb_steps base n H := sb_steps_at base 0 n H.
(** as [sb_steps_at], with the free stack of the hypothesis [ST] *)
Ltac sb_steps_stk base d n H ST :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A [CB ?l (map _ ?zs)] =>
      eapply evt_cut;
      [ eapply (evt_sb_run_stk segs _ _ _ _ base _ d n _ _ A l _ m zs);
        [ lazymatch goal with |- ?run = _ => let r := eval vm_compute in run in exact (eq_refl r <: run = r) end
        | reflexivity | reflexivity | reflexivity | reflexivity | exact H | exact ST | eassumption ]
      | clear H ST; post_call segs m;
        lazymatch goal with H1 : rw_cells segs _ A [CB l _] |- _ => rename H1 into H end;
        lazymatch goal with H1 : stk segs _ _ _ |- _ => rename H1 into ST end ]
  end.
