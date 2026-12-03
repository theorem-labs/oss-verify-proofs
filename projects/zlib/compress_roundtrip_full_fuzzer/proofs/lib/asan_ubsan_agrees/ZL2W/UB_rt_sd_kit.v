(* r2 (pc-inflate           ,           s3): rtb_sd_case: the plan S may also sit on the ASan fake arm below lo, as in A's UA_rt_sd_kit r2 (B's image top         ) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * ZL2W.UB_rt_sd_kit — the lemmas and tactics of the both-image rt_settings_decode proof (rt_settings_decode at
              in the ASan + UBSan 1.3.1 image), and its statement by input length (rtb_sd_case k); the cases are
      UB_rt_sd_c0 .. c6, the assembly UB_rt_settings_decode_pf (          ,           ).  The shadow lemmas and the
      check tactics are        's ASan runner's; the byte folds, enumerations and the remainder split are the plain
      proof's (U_rt_sd_kit); the calls to rt_u8 go through UB_rt_piece.rtb_u8c_spec; the check, call and fold
      dispatchers by pc are new. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA2 UB_rt_settings_decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require U_rt_settings_decode UB_rt_cur UU_rt_cur U_run_init UB_rt_piece
  UU_rt_piece UA_rt_piece.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ---- from the plain kit (U_rt_sd_kit) ---- *)

Lemma byte_rng : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. change (2 ^ Z.of_N 8) with 256 in *. lia. Qed.

Lemma in_rng : forall N x, 0 <= x < N -> In (Z.to_nat x) (seq 0 (Z.to_nat N)).
Proof. intros N x H. apply in_seq. lia. Qed.

Lemma brute1 : forall N (P : Z -> bool),
  forallb (fun i => P (Z.of_nat i)) (seq 0 (Z.to_nat N)) = true ->
  forall x, 0 <= x < N -> P x = true.
Proof.
  intros N P H x Hx. rewrite forallb_forall in H. specialize (H _ (in_rng N x Hx)).
  rewrite Z2Nat.id in H by lia. exact H.
Qed.

Lemma brute2 : forall N1 N2 (P : Z -> Z -> bool),
  forallb (fun i => forallb (fun j => P (Z.of_nat i) (Z.of_nat j)) (seq 0 (Z.to_nat N2))) (seq 0 (Z.to_nat N1)) = true ->
  forall x, 0 <= x < N1 -> forall y, 0 <= y < N2 -> P x y = true.
Proof.
  intros N1 N2 P H x Hx y Hy. rewrite forallb_forall in H. specialize (H _ (in_rng N1 x Hx)).
  rewrite forallb_forall in H. specialize (H _ (in_rng N2 y Hy)).
  rewrite !Z2Nat.id in H by lia. exact H.
Qed.

Lemma brute3 : forall N1 N2 N3 (P : Z -> Z -> Z -> bool),
  forallb (fun i => forallb (fun j => forallb (fun k => P (Z.of_nat i) (Z.of_nat j) (Z.of_nat k))
    (seq 0 (Z.to_nat N3))) (seq 0 (Z.to_nat N2))) (seq 0 (Z.to_nat N1)) = true ->
  forall x, 0 <= x < N1 -> forall y, 0 <= y < N2 -> forall z, 0 <= z < N3 -> P x y z = true.
Proof.
  intros N1 N2 N3 P H x Hx y Hy z Hz. rewrite forallb_forall in H. specialize (H _ (in_rng N1 x Hx)).
  rewrite forallb_forall in H. specialize (H _ (in_rng N2 y Hy)).
  rewrite forallb_forall in H. specialize (H _ (in_rng N3 z Hz)).
  rewrite !Z2Nat.id in H by lia. exact H.
Qed.

Lemma brute4 : forall N1 N2 N3 N4 (P : Z -> Z -> Z -> Z -> bool),
  forallb (fun i => forallb (fun j => forallb (fun k => forallb (fun l => P (Z.of_nat i) (Z.of_nat j) (Z.of_nat k) (Z.of_nat l))
    (seq 0 (Z.to_nat N4))) (seq 0 (Z.to_nat N3))) (seq 0 (Z.to_nat N2))) (seq 0 (Z.to_nat N1)) = true ->
  forall x, 0 <= x < N1 -> forall y, 0 <= y < N2 -> forall z, 0 <= z < N3 -> forall w, 0 <= w < N4 -> P x y z w = true.
Proof.
  intros N1 N2 N3 N4 P H x Hx y Hy z Hz w Hw. rewrite forallb_forall in H. specialize (H _ (in_rng N1 x Hx)).
  rewrite forallb_forall in H. specialize (H _ (in_rng N2 y Hy)).
  rewrite forallb_forall in H. specialize (H _ (in_rng N3 z Hz)).
  rewrite forallb_forall in H. specialize (H _ (in_rng N4 w Hw)).
  rewrite !Z2Nat.id in H by lia. exact H.
Qed.

Lemma imp_t : forall c d : bool, (negb c || d) = true -> c = true -> d = true.
Proof. intros [] []; cbn; congruence. Qed.
Lemma imp_f : forall c d : bool, (c || d) = true -> c = false -> d = true.
Proof. intros [] []; cbn; congruence. Qed.

Lemma wz_eq_of : forall a b, (a mod 2 ^ 64 =? b mod 2 ^ 64) = true -> wz a = wz b.
Proof.
  intros a b H. apply Z.eqb_eq in H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). exact H.
Qed.

Lemma zeq_of : forall a b, (a =? b) = true -> a = b.
Proof. intros a b H. apply Z.eqb_eq. exact H. Qed.

Lemma cons_eq : forall (A : Type) (a b : A) l1 l2, a = b -> l1 = l2 -> a :: l1 = b :: l2.
Proof. intros; subst; reflexivity. Qed.

Lemma C4_eq : forall x y, x = y -> C4 x = C4 y.
Proof. intros; subst; reflexivity. Qed.
Lemma C8_eq : forall x y, x = y -> C8 x = C8 y.
Proof. intros; subst; reflexivity. Qed.


Ltac zfree c := match goal with v : Z |- _ => lazymatch c with context [v] => fail 2 | _ => fail end | _ => idtac end.
Ltac revK :=
  repeat match goal with K : ?c = ?bb |- _ =>
    lazymatch bb with true => idtac | false => idtac end;
    first [ lazymatch c with context [@bv_unsigned 8 _] => revert K end
          | zfree c; lazymatch c with context [@bv_unsigned 8 _] => fail | _ => revert K end ] end.

Ltac boolify :=
  lazymatch goal with
  | |- (?c = true) -> _ => let K := fresh "KB" in intro K; boolify; revert K; apply imp_t
  | |- (?c = false) -> _ => let K := fresh "KB" in intro K; boolify; revert K; apply imp_f
  | |- wz _ = wz _ => apply wz_eq_of
  | |- _ = true => idtac
  | |- @eq Z _ _ => apply zeq_of
  end.

Ltac absvars :=
  try (match goal with |- context [bv_unsigned ?b mod 3] =>
    generalize (Z.mod_pos_bound (bv_unsigned b) 3 ltac:(lia)); generalize (bv_unsigned b mod 3) end);
  try (match goal with |- context [bv_unsigned ?b mod 8] =>
    generalize (Z.mod_pos_bound (bv_unsigned b) 8 ltac:(lia)); generalize (bv_unsigned b mod 8) end);
  try (match goal with |- context [bv_unsigned ?b mod 7] =>
    generalize (Z.mod_pos_bound (bv_unsigned b) 7 ltac:(lia)); generalize (bv_unsigned b mod 7) end);
  repeat match goal with |- context [@bv_unsigned 8 ?b] =>
    generalize (byte_rng b); generalize (bv_unsigned b) end.

Ltac brute_nok :=
  boolify; absvars;
  first [ refine (brute4 _ _ _ _ _ _) | refine (brute3 _ _ _ _ _) | refine (brute2 _ _ _ _) | refine (brute1 _ _ _) | idtac ];
  vm_compute; reflexivity.

Ltac brute :=
  revK; boolify; absvars;
  first [ refine (brute4 _ _ _ _ _ _) | refine (brute3 _ _ _ _ _) | refine (brute2 _ _ _ _) | refine (brute1 _ _ _) | idtac ];
  vm_compute; reflexivity.

Ltac brute_b :=
  boolify;
  repeat match goal with |- context [@bv_unsigned 8 ?b] =>
    generalize (byte_rng b); generalize (bv_unsigned b) end;
  first [ refine (brute2 _ _ _ _) | refine (brute1 _ _ _) | idtac ];
  vm_compute; reflexivity.

Ltac fold_fmt :=
  try lazymatch goal with H : rw_cells _ _ ?S (_ :: _ :: C4 (wz ?E) :: _) |- _ =>
    lazymatch E with context [@bv_unsigned 8 ?b2] =>
      let HE := fresh "HE" in assert (HE : E = bv_unsigned b2 mod 3) by brute_b; rewrite HE in * end end.

Ltac fold_win :=
  try lazymatch goal with H : rw_cells _ _ ?S (_ :: _ :: _ :: C4 (wz ?E) :: _) |- _ =>
    lazymatch E with context [@bv_unsigned 8 ?b3] =>
      let HE := fresh "HE" in
      first [ assert (HE : E = 8 + bv_unsigned b3 mod 8) by brute_b
            | assert (HE : E = 9 + bv_unsigned b3 mod 7) by brute_b ]; rewrite HE in * end end.

Ltac cur_cell := apply C8_eq; apply wz_eq_of; apply Z.eqb_eq; rewrite ?Z.min_l, ?Z.min_r by lia;
  rewrite ?Zmod_mod; first [ reflexivity | f_equal; lia | rewrite !Z.mod_small by lia; lia ].

Ltac fixst := lazymatch goal with
  | |- context [write_to_mem ?mm ?a (Z_to_le_bytes 8 ?k)] => change (Z_to_le_bytes 8 k) with (le8 (wz k)); mem_after_store
  | |- context [write_to_mem ?mm ?a (Z_to_le_bytes 4 ?k)] => change (Z_to_le_bytes 4 k) with (le4 (wz k)); mem_after_store
  end.

Ltac lit_z x := lazymatch x with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
(** a remuw on two literals computes; name its value so lia can read a branch on it *)
Ltac fold_remuw :=
  repeat match goal with |- context [v_remuw (wz ?a) (wz ?b)] =>
    lit_z a; lit_z b;
    let v := eval vm_compute in (bv_unsigned (v_remuw (wz a) (wz b))) in
    replace (v_remuw (wz a) (wz b)) with (wz v) by (vm_compute; reflexivity) end.
Ltac brk2 := let K := fresh "K" in try fold_remuw; if_cases K; first [ (zify_cond K; exfalso; lia) | idtac ].
Ltac zs := zstep; try fixst.

(** the same, checked by one vm_compute over the 256 values (brute_b) instead of 256 destructs *)
Ltac sd_fold_tb b t :=
  match goal with |- context [wz ?e] =>
    lazymatch e with t => fail | _ =>
    lazymatch e with context [bv_unsigned b] =>
    let E := fresh "E" in
    assert (E : e = t) by brute_b;
    rewrite E; clear E
    end end
  end.

Ltac sd_case3 b :=
  let C := fresh "CF" in
  assert (C : bv_unsigned b mod 3 = 0 \/ bv_unsigned b mod 3 = 1 \/ bv_unsigned b mod 3 = 2)
    by (pose proof (Z.mod_pos_bound (bv_unsigned b) 3); lia);
  destruct C as [C|[C|C]]; rewrite C;
  let KF := fresh "KF" in pose proof (proj2 (Z.eqb_eq _ _) C) as KF.

(** remuw of zero is zero, whatever the divisor (a zero divisor returns the dividend) *)
Lemma sd_remuw_0l : forall y, v_remuw (wz 0) y = wz 0.
Proof.
  intros y. unfold v_remuw. change (bv_unsigned (wz 0)) with 0.
  change (bv_wrap 32 0) with 0. rewrite Zmod_0_l. change (bv_swrap 32 0) with 0.
  destruct (_ =? 0); reflexivity.
Qed.
(** hide a fact from lia (zsimp's side conditions run lia over the whole context; a mod fact there costs each
    step) and show it again *)
Ltac hide H := let T := type of H in change (dfact T) in H.
Ltac unhide H := unfold dfact in H.

(** split the window byte's residue into literals, keeping the boolean fact for leaf's revK *)
Ltac sd_case8 b :=
  let C := fresh "CW" in
  assert (C : bv_unsigned b mod 8 = 0 \/ bv_unsigned b mod 8 = 1 \/ bv_unsigned b mod 8 = 2 \/
              bv_unsigned b mod 8 = 3 \/ bv_unsigned b mod 8 = 4 \/ bv_unsigned b mod 8 = 5 \/
              bv_unsigned b mod 8 = 6 \/ bv_unsigned b mod 8 = 7)
    by (pose proof (Z.mod_pos_bound (bv_unsigned b) 8); lia);
  destruct C as [C|[C|[C|[C|[C|[C|[C|C]]]]]]]; rewrite C;
  let KW := fresh "KW" in pose proof (proj2 (Z.eqb_eq _ _) C) as KW.
Ltac sd_case7 b :=
  let C := fresh "CW" in
  assert (C : bv_unsigned b mod 7 = 0 \/ bv_unsigned b mod 7 = 1 \/ bv_unsigned b mod 7 = 2 \/
              bv_unsigned b mod 7 = 3 \/ bv_unsigned b mod 7 = 4 \/ bv_unsigned b mod 7 = 5 \/
              bv_unsigned b mod 7 = 6)
    by (pose proof (Z.mod_pos_bound (bv_unsigned b) 7); lia);
  destruct C as [C|[C|[C|[C|[C|[C|C]]]]]]; rewrite C;
  let KW := fresh "KW" in pose proof (proj2 (Z.eqb_eq _ _) C) as KW.

(** a term with no hypothesis variable in it *)
Ltac closed c := match c with context [?x] => is_var x; fail 1 | _ => idtac end.
(** brk2 with a fast path: a closed branch condition is decided by computation, not by lia over the context *)
Ltac brk3 := let K := fresh "K" in try fold_remuw; if_cases K;
  lazymatch type of K with ?c = ?bb =>
    tryif closed c then
      (let v := eval vm_compute in c in
       tryif constr_eq v bb then idtac
       else (exfalso; revert K; vm_compute; let H := fresh in intro H; discriminate H))
    else first [ (zify_cond K; exfalso; lia) | idtac ]
  end.

(** a word-named remainder still stalls each later step (zsimp's side conditions on bv_unsigned RW).  So:
    rewrite the remainder to bv_unsigned b mod k, and name THAT as a Z with its bounds visible to lia (the defining
    equation hidden) *)
Lemma sd_remuw_byte : forall (b : byte) k, 1 <= k < 2 ^ 31 ->
  v_remuw (wz (bv_unsigned b)) (wz k) = wz (bv_unsigned b mod k).
Proof.
  intros b k Hk. pose proof (byte_rng b) as Hb. unfold v_remuw.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (Z.of_N 64) with 64. change (Z.of_N 32) with 32.
  rewrite (Z.mod_small (bv_unsigned b) (2 ^ 64)) by lia.
  rewrite (Z.mod_small k (2 ^ 64)) by lia.
  rewrite (Z.mod_small (bv_unsigned b) (2 ^ 32)) by lia.
  rewrite (Z.mod_small k (2 ^ 32)) by lia.
  destruct (Z.eqb_spec k 0) as [E|E]; [lia|].
  f_equal. pose proof (Z.mod_pos_bound (bv_unsigned b) k ltac:(lia)) as HM.
  unfold bv_swrap, bv_half_modulus, bv_wrap, bv_modulus. change (Z.of_N 32) with 32.
  change (2 ^ 32 `div` 2) with (2 ^ 31).
  rewrite Z.mod_small by lia. lia.
Qed.
Ltac name_remuw2 :=
  match goal with |- context [v_remuw (wz (bv_unsigned ?b)) (wz ?k)] =>
    lit_z k; rewrite (sd_remuw_byte b k) by lia;
    let R := fresh "RM" in let HR := fresh "HRM" in let HB := fresh "HBM" in
    remember (bv_unsigned b mod k) as R eqn:HR;
    assert (HB : 0 <= R < k) by (rewrite HR; apply Z.mod_pos_bound; lia);
    hide HR end.
(** fold_closed ran past 30 s after the remainder was named (step itself took 0.02 s), likely a `change`
    that leaves the goal as it was, re-found forever by the repeat.  This one looks only at the register file and
    makes each change progress *)
Ltac fold_closed2 :=
  repeat (match goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with Z0 => fail | Zpos _ => fail | Zneg _ => fail | _ => idtac end;
      let v := eval vm_compute in e in lit_z v;
      progress change (Z_to_bv 64 e) with (Z_to_bv 64 v) end end).

(** with the remainder a bounded Z, the and / sltu steps after it still cost 17-20 s each (zsimp and lia on
    Z.land of a b2z over RM).  So split the remainder into its literals (k <= 16 cases): everything after it is closed *)
Ltac zcases R lo hi :=
  lazymatch eval vm_compute in (lo + 1 =? hi) with
  | true => assert (R = lo) by lia; subst R
  | false => let lo' := eval vm_compute in (lo + 1) in
             destruct (Z.eq_dec R lo); [ subst R | zcases R lo' hi ]
  end.
Ltac split_rm :=
  match goal with HB : 0 <= ?R < ?k |- _ =>
    is_var R; lazymatch goal with H : dfact (R = bv_unsigned _ mod _) |- _ => idtac end;
    zcases R 0 k end.

(** the literal remainder as a boolean fact for leaf's revK, written (b - r) mod k = 0 so that absvars (which
    generalizes b mod 3 / 7 / 8) does not cut it from b *)
Ltac rm_bool :=
  repeat match goal with H : dfact (?r = bv_unsigned ?b mod ?k) |- _ =>
    unfold dfact in H;
    let KR := fresh "KR" in
    assert (KR : ((bv_unsigned b - r) mod k =? 0) = true)
      by (apply Z.eqb_eq; rewrite H at 1; rewrite Zminus_mod_idemp_r, Z.sub_diag; reflexivity);
    clear H end.

(** leaf5 closes the settings cells but costs 11 s a goal, because brute reverts every boolean fact about any
    byte and so enumerates bytes the cell does not mention.  bruteK reverts only the facts whose bytes the goal
    mentions (closing over the bytes they bring in).  And with n symbolic the cursor cells need min n 6 = 6. *)
Ltac revK2 :=
  repeat match goal with K : ?c = ?bb |- ?g =>
    lazymatch bb with true => idtac | false => idtac end;
    match c with context [@bv_unsigned 8 ?b] => lazymatch g with context [b] => revert K end end end.
Ltac bruteK :=
  revK2; boolify; absvars;
  first [ refine (brute4 _ _ _ _ _ _) | refine (brute3 _ _ _ _ _) | refine (brute2 _ _ _ _) | refine (brute1 _ _ _) | idtac ];
  vm_compute; reflexivity.
Ltac cur_fix :=
  lazymatch goal with |- rw_cells _ _ ?A ?y => lazymatch goal with H : rw_cells _ _ A ?x |- _ =>
    replace y with x; [exact H|]; repeat (apply cons_eq; [cur_cell|]); reflexivity end end.

(** ---- from        's ASan runner text ---- *)

Lemma sh_rdA : forall (m : mem) A E (b : byte) (a : word),
  ro_cells psegs m A [C1 b] -> A = Z.shiftr E 3 + SHB -> a = Z_to_bv 64 (Z.shiftr E 3 + SHB) ->
  ov_read_bytes psegs m a 1 = Some [b].
Proof. intros m A E b a H -> ->. apply (sh_rd1 psegs m E b); [exact H|reflexivity]. Qed.

Ltac sh_eq := rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB; lia.

Lemma sh_rdB : forall (m : mem) E (b : byte),
  ro_cells psegs m (E / 8 + 2147450880) [C1 b] -> 0 <= E ->
  ov_read_bytes psegs m (Z_to_bv 64 (Z.shiftr E 3 + SHB)) 1 = Some [b].
Proof.
  intros m E b H HE. apply (sh_rdA m _ E b _ H); [|reflexivity].
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Ltac solve_load_shA :=
  match goal with
  | |- context [ov_read_bytes psegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      match goal with
      | H : ro_cells psegs m (E / 8 + 2147450880) [C1 ?b] |- _ =>
          rewrite (sh_rdB m E b H) by lia
      end
  end; fold_lit_load; load_post.

Lemma sh_rdC : forall (m : mem) A (b : byte),
  ro_cells psegs m (A + 2147450880) [C1 b] ->
  ov_read_bytes psegs m (Z_to_bv 64 (A + SHB)) 1 = Some [b].
Proof.
  intros m A b H. change [b] with (cbytes (C1 b)).
  apply (ro_cells_read_at psegs m (A + 2147450880) [C1 b] 0 (C1 b) 1); [exact H | reflexivity | reflexivity |].
  unfold wa. f_equal. unfold SHB. lia.
Qed.

Ltac solve_load_shC :=
  match goal with
  | |- context [ov_read_bytes psegs ?m (Z_to_bv 64 (?A + SHB)) 1] =>
      match goal with
      | H : ro_cells psegs m (A + 2147450880) [C1 ?b] |- _ => rewrite (sh_rdC m A b H)
      end
  end; fold_lit_load; load_post.

Ltac sh_guard :=
  match goal with
  | |- context [ov_read_bytes psegs _ (Z_to_bv 64 (Z.shiftr _ 3 + SHB)) 1] => idtac "SHLOAD-FAIL"; fail 2
  | |- context [ov_read_bytes psegs _ (Z_to_bv 64 (_ + SHB)) 1] => idtac "SHLOAD-FAIL"; fail 2
  | _ => fail
  end.


Ltac bad_br :=
  let K := fresh "K" in
  zstep; if_cases K; zify_cond K;
  [ first [ (exfalso; lia) | (let T := type of K in idtac "BADBR:" T; fail) ] | ].

Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?v)) _) =>
      change (Z_to_le_bytes 4 v) with (le4 (wz v)); mem_after_store
  end.
Ltac zsl := zstep; try fix_lit_store.
Ltac fix_remuw :=
  repeat match goal with
  | |- context [v_remuw (Z_to_bv 64 ?a) (Z_to_bv 64 ?b)] =>
      let v := eval vm_compute in (bv_unsigned (v_remuw (Z_to_bv 64 a) (Z_to_bv 64 b))) in
      let E := fresh "E" in
      assert (E : v_remuw (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 v) by (apply bv_eq; vm_compute; reflexivity);
      rewrite E; clear E
  end.
Ltac zgo := zstep; try fix_lit_store; try fix_remuw;
  try (let K := fresh "K" in if_cases K; zify_cond K; try solve [exfalso; lia]).

Lemma signed_small : forall x, 0 <= x < 2 ^ 63 -> bv_signed (wz x) = x.
Proof.
  intros x Hx. unfold bv_signed. rewrite (unsigned_lit x) by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma sh_ok_lit : forall (b : byte) a, sh_ok b a ->
  b = Z_to_bv 8 0 \/ exists k, 1 <= k <= 7 /\ a mod 8 < k /\ b = Z_to_bv 8 k.
Proof.
  intros b a [H0 | [H1 H2]].
  - left. apply bv_eq. rewrite H0. reflexivity.
  - right. exists (bv_unsigned b). split; [lia|]. split; [lia|]. apply bv_eq. rewrite Z_to_bv_unsigned.
    unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma bytes_at1_det : forall (m : mem) x b b', bytes_at psegs m x [b] -> bytes_at psegs m x [b'] -> b = b'.
Proof.
  intros m x b b' (_ & _ & H) (_ & _ & H').
  specialize (H 0%nat ltac:(cbn; lia)). specialize (H' 0%nat ltac:(cbn; lia)).
  rewrite H in H'. cbn in H'. congruence.
Qed.

(** the shadow byte of a 4-byte access ASan allows *)
Lemma acc4_lit : forall (m : mem) a, acc psegs m a 4 -> 0 <= a ->
  exists b, ro_cells psegs m (Z.shiftr a 3 + SHB) [C1 b] /\
    (b = Z_to_bv 8 0 \/ exists k, 1 <= k <= 7 /\ a mod 8 + 3 < k /\ b = Z_to_bv 8 k).
Proof.
  intros m a H Ha.
  destruct (H 0 ltac:(lia)) as (b & Hb & Hok). rewrite Z.add_0_r in Hb, Hok. exists b.
  split.
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [cbn; tauto|]. exact Hb. }
  pose proof (Z.mod_pos_bound a 8 ltac:(lia)) as MB.
  pose proof (Z.div_mod a 8 ltac:(lia)) as DM.
  destruct (Z_lt_ge_dec (a mod 8) 5) as [L|L].
  - destruct (H 3 ltac:(lia)) as (b3 & Hb3 & Hok3).
    assert (E : shad (a + 3) = shad a).
    { unfold shad. f_equal. replace (a + 3) with ((a mod 8 + 3) + (a / 8) * 8) by lia.
      rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia. }
    rewrite E in Hb3. rewrite (bytes_at1_det m _ b3 b Hb3 Hb) in Hok3.
    assert (E3 : (a + 3) mod 8 = a mod 8 + 3).
    { replace (a + 3) with ((a mod 8 + 3) + (a / 8) * 8) by lia. rewrite Z.mod_add by lia.
      apply Z.mod_small. lia. }
    destruct (sh_ok_lit b (a + 3) Hok3) as [E0|(k & Hk & Hk2 & Ek)]; [left; exact E0|].
    right. exists k. rewrite E3 in Hk2. split; [lia|]. split; [lia|exact Ek].
  - destruct (H (7 - a mod 8) ltac:(lia)) as (b7 & Hb7 & Hok7).
    assert (E : shad (a + (7 - a mod 8)) = shad a).
    { unfold shad. f_equal. replace (a + (7 - a mod 8)) with (7 + (a / 8) * 8) by lia.
      rewrite Z.div_add by lia. reflexivity. }
    rewrite E in Hb7. rewrite (bytes_at1_det m _ b7 b Hb7 Hb) in Hok7.
    assert (E7 : (a + (7 - a mod 8)) mod 8 = 7).
    { replace (a + (7 - a mod 8)) with (7 + (a / 8) * 8) by lia. rewrite Z.mod_add by lia. reflexivity. }
    left. destruct Hok7 as [H0|[H1 H2]]; [|rewrite E7 in H2; lia].
    apply bv_eq. rewrite H0. reflexivity.
Qed.

Lemma acc_sub : forall (m : mem) a n k j, acc psegs m a n -> 0 <= k -> k + j <= n -> acc psegs m (a + k) j.
Proof. intros m a n k j H Hk Hj i Hi. replace (a + k + i) with (a + (k + i)) by lia. apply H. lia. Qed.

(** crossing one ASan check: the registers [i], [j] (key = register number + 1) are clobbered *)
Ltac chk_cut i j pc :=
  lazymatch goal with
  | |- evt ?sg ?Q (MS ?R ?F _ ?fc ?o ?m ?rom) =>
      apply (evt_cut sg (fun ms => exists x y : word, ms = MS (tset i x (tset j y R)) F (wz pc) fc o m rom) Q)
  end.
Ltac chk_cutV i j v pc :=
  lazymatch goal with
  | |- evt ?sg ?Q (MS ?R ?F _ ?fc ?o ?m ?rom) =>
      eapply (evt_cut sg (fun ms => exists x y : word, ms = MS (tset i x (tset j y (tset v _ R))) F (wz pc) fc o m rom) Q)
  end.
Ltac chk_post := let x := fresh "x" in let y := fresh "y" in
  intros ? (x & y & ->); cbn [tset].
Ltac chk_done := apply evt_done; do 2 eexists; reflexivity.

(** the settings store check, at the lb: the shadow byte literal SB / OK *)
Ltac lit_cases OK :=
  let Eb := fresh "Eb" in let k := fresh "k" in let Hk := fresh "Hk" in let Hpk := fresh "Hpk" in
  let KK := fresh "KK" in
  destruct OK as [Eb | (k & Hk & Hpk & Eb)]; subst;
  try (assert (k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) as KK by lia;
       destruct KK as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]).
Ltac kill_blt KB :=
  try solve [ match goal with
              | H : context [bv_signed (wz (Z.land ?a 7 + ?c))] |- _ =>
                  rewrite (UU_rt_cur.land7_mod8 a) in H by lia;
                  rewrite signed_small in H by (pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia); exfalso; lia
              | H : context [bv_signed (wz (Z.land ?a 7))] |- _ =>
                  rewrite (UU_rt_cur.land7_mod8 a) in H by lia;
                  rewrite signed_small in H by (pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia); exfalso; lia
              end ].
Ltac in_chk OK :=
  let KA := fresh "KA" in let KB := fresh "KB" in
  lit_cases OK; try solve [exfalso; lia];
  zstep; zstep; if_cases KA; zify_cond KA; try solve [exfalso; lia];
  try chk_done;
  zstep; zstep; if_cases KB; zify_cond KB; kill_blt KB; chk_done.

Ltac st_chk OK :=
  let KA := fresh "KA" in let KB := fresh "KB" in
  lit_cases OK; try solve [exfalso; lia];
  zstep; zstep; if_cases KA; zify_cond KA; try solve [exfalso; lia];
  try chk_done;
  zstep; zstep; zstep; if_cases KB; zify_cond KB; try solve [exfalso; lia]; kill_blt KB; chk_done.

Ltac st_chkV OK :=
  let KA := fresh "KA" in let KB := fresh "KB" in
  lit_cases OK; try solve [exfalso; lia];
  zstep; zstep; zstep; if_cases KA; zify_cond KA; try solve [exfalso; lia];
  try chk_done;
  zstep; zstep; zstep; if_cases KB; zify_cond KB; try solve [exfalso; lia]; kill_blt KB; chk_done.


(** ----             the additions for the both image ---- *)

(** two reads of one shadow cell give the same byte *)
Lemma ro1_det : forall (m : mem) A b b', ro_cells psegs m A [C1 b] -> ro_cells psegs m A [C1 b'] -> b = b'.
Proof. intros m A b b' [_ H] [_ H']. exact (bytes_at1_det m A b b' H H'). Qed.

(** the strategy table: the five ints 0 .. 4 at         (image rodata) *)
Lemma tbl_roB : forall m k, mem_inv psegs m -> 0 <= k < 5 -> ro_cells psegs m (135296 + Z.shiftl k 2) [C4 (wz k)].
Proof.
  intros m k HI Hk. assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4) as KK by lia.
  destruct KK as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ];
  (let A := match goal with |- ro_cells _ _ ?A _ => A end in
   let k := match goal with |- ro_cells _ _ _ [C4 (wz ?k)] => k end in
   pose proof (ro_cells_image psegs m A (le4 (wz k)) HI ltac:(vm_compute; reflexivity) ltac:(vm_compute; intro; discriminate) ltac:(vm_compute; intro; discriminate)) as R;
   destruct R as [_ Hb]; split; [cbn; tauto | exact Hb]).
Qed.

(** a one-byte shadow read at a literal address (the table's shadow, once its index is a literal) *)
Lemma sh_rdL : forall (m : mem) L (b : byte), ro_cells psegs m L [C1 b] -> ov_read_bytes psegs m (Z_to_bv 64 L) 1 = Some [b].
Proof.
  intros m L b H. change [b] with (cbytes (C1 b)).
  apply (ro_cells_read_at psegs m L [C1 b] 0 (C1 b) 1); [exact H | reflexivity | reflexivity |].
  unfold wa. f_equal. lia.
Qed.

Ltac solve_load_shL :=
  match goal with
  | |- context [ov_read_bytes psegs ?m (Z_to_bv 64 ?L) 1] =>
      lit_z L;
      match goal with H : ro_cells psegs m L [C1 ?b] |- _ => rewrite (sh_rdL m L b H) end
  end; fold_lit_load; load_post.

Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shA | solve_load_shC | solve_load_shL | solve_load_shzR psegs
        | solve_load_shzL psegs | sh_guard | solve_load_base | solve_load_image ].

(** UBSan's alignment test on the settings pointer: s & 3 as s mod 4 *)
Lemma land3_mod4 : forall a, 0 <= a -> Z.land a 3 = a mod 4.
Proof. intros a Ha. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

(** fold a closed register value to a literal, leaving any value that mentions SHB as it is (the shadow loaders
    match `_ + SHB` by syntax) *)
Ltac fold_closed_ns :=
  repeat (match goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with Z0 => fail | Zpos _ => fail | Zneg _ => fail | _ => idtac end;
      lazymatch e with context [SHB] => fail | _ => idtac end;
      closed e;
      let v := eval vm_compute in e in lit_z v;
      progress change (Z_to_bv 64 e) with (Z_to_bv 64 v) end end).

(** the strategy index b1 mod 5 as a bounded Z, its definition hidden; its shift by 2 as 4 times it (UBSan's
    pointer-overflow test on the table address is decided by lia) *)
Ltac name_rs :=
  match goal with |- context [bv_unsigned ?b mod 5] =>
    let R := fresh "RS" in let HR := fresh "HRS" in let HB := fresh "RSB" in let HL := fresh "RSL" in
    remember (bv_unsigned b mod 5) as R eqn:HR;
    assert (HB : 0 <= R < 5) by (rewrite HR; apply Z.mod_pos_bound; lia);
    assert (HL : Z.shiftl R 2 = 4 * R) by (rewrite Z.shiftl_mul_pow2 by lia; lia);
    hide HR end.
Ltac unname_rs :=
  repeat match goal with H : dfact (?R = bv_unsigned _ mod 5) |- _ => is_var R; unfold dfact in H; subst R end.

(** the facts a check consumes, tagged by what they are about (a tactic definition cannot name a hypothesis):
    okS i = the shadow byte of the settings word at S + 4 i, okT i = of table entry i; btag i b = b is input
    byte i *)
Definition okS (i : nat) (P : Prop) : Prop := P.
Definition okT (i : nat) (P : Prop) : Prop := P.
Definition btag (i : nat) (b : byte) : Prop := True.
Lemma tag_okS : forall i (P : Prop), P -> okS i P. Proof. intros i P H. exact H. Qed.
Lemma tag_okT : forall i (P : Prop), P -> okT i P. Proof. intros i P H. exact H. Qed.
Ltac oks i := lazymatch goal with H : okS i _ |- _ => unfold okS in H; st_chk H end.
Ltac oksV i := lazymatch goal with H : okS i _ |- _ => unfold okS in H; st_chkV H end.
Ltac okt i := lazymatch goal with H : okT i _ |- _ => unfold okT in H; st_chk H end.
Ltac byte_of i := lazymatch goal with _ : btag i ?b |- _ => constr:(b) end.

(** the table's shadow check (inside the cut): the index split into its five literals, each shadow byte read at
    its literal address *)
Ltac tbl_chk :=
  lazymatch goal with
  | RB : 0 <= ?R < 5, HR : dfact (?R = bv_unsigned _ mod 5) |- _ =>
      zcases R 0 5; fold_closed2;
      [ okt 0%nat | okt 1%nat | okt 2%nat | okt 3%nat | okt 4%nat ]
  | _ => fold_closed2; okt 0%nat
  end.

(** the table entry's cell at the current memory, at a named address Q (so the load at Q + 0 finds it) *)
Ltac tbl_load :=
  try match goal with
  | RB : 0 <= ?R < 5, HR : dfact (?R = bv_unsigned _ mod 5) |- context [Z_to_bv 64 (?T + Z.shiftl ?R 2)] =>
      (*                     the base is the statement's table rtb_strategy_table, the upper bound computed from it
         (the moved text's upper bound literal lay below the base, so the bound assert failed and the try hid it) *)
      let T0 := eval cbv [rtb_strategy_table] in rtb_strategy_table in
      constr_eq T T0;
      let T16 := eval vm_compute in (T + 16) in
      lazymatch goal with H : mem_inv psegs ?mm |- _ =>
        let TB := fresh "TBQ" in pose proof (tbl_roB mm R H RB) as TB;
        let Q := fresh "Q" in let EQ := fresh "EQ" in let QB := fresh "QB" in
        destruct (ex_intro (fun q => q = T + Z.shiftl R 2) _ eq_refl) as [Q EQ];
        assert (QB : T <= Q <= T16) by (rewrite EQ, Z.shiftl_mul_pow2 by lia; lia);
        rewrite <- EQ in TB |- *; hide EQ
      end
  end.

(** one ASan check: cut at the shadow load; the fact of kind [kind] (1 settings word, 2 table) and index [idx]
    closes the fast and the slow path.  (The kind is a number, not a tactic argument: an Ltac argument written
    ltac:(match goal ..) runs when the argument is evaluated, before the cut.) *)
Ltac chk_k kind idx :=
  lazymatch kind with
  | 1%nat => oks idx
  | 2%nat => tbl_chk
  end.
(** inside a check's own cut goal the check reads only the shadow-byte fact and the address facts, so the
    disjunctions and negations in scope are cleared first: lia case-splits on each one *)
Ltac sd_clear_disj := repeat match goal with
  | H : ?A \/ ?B |- _ => clear H
  | H : ~ ?A |- _ => clear H
  end.
Ltac chk_go i j ret kind idx :=
  first [ chk_cut i j ret; [ sd_clear_disj; chk_k kind idx | chk_post ]
        | idtac "CHKFAIL" ret; fail 100 ].
Ltac chk_goV i j v ret idx :=
  first [ chk_cutV i j v ret; [ sd_clear_disj; oksV idx | chk_post ]
        | idtac "CHKFAIL" ret; fail 100 ].

(** the store check of the seventh settings word, proved once over the register file with only the two
    registers it reads fixed (the address and its shadow address), and applied at each visit *)
Lemma sd_chk6_site : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (S : Z) (sb : byte),
  0 < S -> S mod 4 = 0 -> S + 28 <= 2 ^ 64 -> mem_inv psegs m ->
  ro_cells psegs m ((S + 24) / 8 + 2147450880) [C1 sb] ->
  okS 6 (sb = Z_to_bv 8 0 \/ exists k : Z, 1 <= k <= 7 /\ (S + 24) mod 8 + 3 < k /\ sb = Z_to_bv 8 k) ->
  evt psegs (fun ms => exists x y : word,
      ms = MS (tset 13%positive x (tset 14%positive y (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (S + 24)) x11 (wz (Z.shiftr (S + 24) 3 + SHB)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31))) F (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x308)%Z)) fc None m
             (seg_rom psegs))
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (S + 24)) x11 (wz (Z.shiftr (S + 24) 3 + SHB)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x300)%Z)) fc None m (seg_rom psegs)).
Proof. intros. oks 6%nat. Qed.
Ltac chk6_site :=
  first [ chk_cut 13%positive 14%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x308)%Z);
          [ eapply sd_chk6_site; [ assumption | assumption | assumption | assumption | eassumption
                                 | assumption ]
          | chk_post ]
        | chk_go 13%positive 14%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x308)%Z) 1%nat 6%nat ].

(** the checks of rt_settings_decode in the both image, by the pc of their shadow load (the input bytes are
    checked inside rt_u8; here the settings stores, the table read and the re-reads of the format and window) *)
Ltac achk :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) =>
    lazymatch pc with
    | 0x856c8 => chk_go 12%positive 13%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x58)%Z) 1%nat 0%nat
    | 0x8574c => chk_go 12%positive 13%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0xdc)%Z) 2%nat 0%nat
    | 0x85760 => tbl_load; chk_goV 13%positive 14%positive 11%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0xf4)%Z) 1%nat
    | 0x85784 => chk_go 12%positive 13%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x114)%Z) 1%nat 2%nat
    | 0x857fc => chk_go 12%positive 13%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x18c)%Z) 1%nat 3%nat
    | 0x8580c => chk_go 11%positive 13%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x19c)%Z) 1%nat 2%nat
    | 0x85840 => chk_go 13%positive 14%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x1d0)%Z) 1%nat 4%nat
    | 0x85860 => chk_go 13%positive 14%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x1f0)%Z) 1%nat 5%nat
    | 0x8588c => chk_go 11%positive 12%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x21c)%Z) 1%nat 2%nat
    | 0x85894 => chk_goV 11%positive 12%positive 19%positive (symaddr (Symbols.AsanUbsan.s_rt_settings_decode + 0x228)%Z) 3%nat
    | 0x85978 => chk6_site
    end
  end.

(** a call to rt_u8 (       ), through its caller spec: the cursor's next byte when it has one, the empty read
    otherwise; the returned value normalised *)
Ltac acall :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 0x854c8) _ _ _ _) =>
    lazymatch goal with H : rw_cells psegs _ _ [C8 (wz ?pp); C8 (wz ?nn)] |- _ =>
      tryif (assert_succeeds (assert (0 < nn) by lia))
      then (call UB_rt_piece.rtb_u8c_spec; UB_rt_piece.b8_side1 pp)
      else (call UB_rt_piece.rtb_u8c_spec; UB_rt_piece.b8_side0);
      UB_rt_piece.cur_norm; cbn [UU_rt_cur.u8_of]
    end
  end.

(** the byte arithmetic, folded where the image's multiply-shift sequences would otherwise double the term (each
    fold checked on the 256 byte values); the pc is the one after the instruction that makes the value *)
Ltac afold :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) =>
    lazymatch pc with
    | 0x856bc => rewrite land3_mod4 by lia
    | 0x856dc => let b := byte_of 0%nat in sd_fold_tb b (bv_unsigned b * 117 / 256)
    | 0x856e8 => let b := byte_of 0%nat in sd_fold_tb b ((bv_unsigned b - bv_unsigned b * 117 / 256) / 2)
    | 0x856f0 => let b := byte_of 0%nat in sd_fold_tb b (bv_unsigned b / 11)
    | 0x856fc => let b := byte_of 0%nat in sd_fold_tb b (bv_unsigned b mod 11)
    | 0x85700 => let b := byte_of 0%nat in sd_fold_tb b (bv_unsigned b mod 11)
    | 0x85704 => let b := byte_of 0%nat in sd_fold_tb b (bv_unsigned b mod 11 - 1)
    | 0x85724 => let b := byte_of 1%nat in sd_fold_tb b (bv_unsigned b / 5)
    | 0x85730 => let b := byte_of 1%nat in sd_fold_tb b (bv_unsigned b mod 5)
    | 0x85734 => let b := byte_of 1%nat in sd_fold_tb b (bv_unsigned b mod 5); name_rs
    | 0x85798 => let b := byte_of 2%nat in sd_fold_tb b (bv_unsigned b / 3)
    | 0x857a4 => let b := byte_of 2%nat in sd_fold_tb b (bv_unsigned b mod 3); sd_case3 b
    | 0x857c0 => let b := byte_of 3%nat in sd_fold_tb b (bv_unsigned b * 37 / 256)
    | 0x857cc => let b := byte_of 3%nat in sd_fold_tb b ((bv_unsigned b - bv_unsigned b * 37 / 256) / 2)
    | 0x857d4 => let b := byte_of 3%nat in sd_fold_tb b (bv_unsigned b / 7)
    | 0x857e0 => let b := byte_of 3%nat in sd_fold_tb b (bv_unsigned b mod 7)
    | 0x857e4 => let b := byte_of 3%nat in sd_fold_tb b (bv_unsigned b mod 7 + 9)
    | 0x857f0 => let b := byte_of 3%nat in sd_fold_tb b (bv_unsigned b mod 8 + 8)
    | 0x85808 => let b := byte_of 3%nat in
                 first [ sd_fold_tb b (bv_unsigned b mod 8 + 8) | sd_fold_tb b (bv_unsigned b mod 7 + 9) ]
    | 0x85874 => let b := byte_of 4%nat in sd_fold_tb b (bv_unsigned b / 9)
    | 0x85880 => let b := byte_of 4%nat in sd_fold_tb b (bv_unsigned b mod 9)
    | 0x85884 => let b := byte_of 4%nat in sd_fold_tb b (bv_unsigned b mod 9 + 1)
    | 0x85888 => let b := byte_of 4%nat in sd_fold_tb b (bv_unsigned b mod 9 + 1)
    | 0x858ac => let b := byte_of 3%nat in first [ sd_case8 b | sd_case7 b ]
    end
  end.

(** a pending store of a literal is absorbed first *)
Ltac astep := first [ fixst | achk | acall | afold | progress fold_closed_ns | progress rewrite ?sd_remuw_0l
                    | (name_remuw2; split_rm) | zstep | brk3 ].
Ltac awalk := repeat astep.
Ltac awalk_to pc := repeat (lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
  | |- _ => astep end).
Ltac show_pc := match goal with
  | |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "AT" pc
  | |- ?g => idtac "GOAL" g end.

(** the leaf (after release_frame in the case script): the cursor and settings cells matched against the
    statement's *)
Ltac aleaf :=
  unname_rs;
  rm_bool;
  finish;
  (* finish may close every goal (the cells convert), so no [ .. | _ ] here *)
  try (lazymatch goal with |- rw_cells _ _ ?A ?y => lazymatch goal with H : rw_cells _ _ A ?x |- _ =>
         replace y with x; [exact H|] end end);
  lazymatch goal with
  | |- [C8 _; C8 _] = _ => repeat (apply cons_eq; [cur_cell|]); reflexivity
  | |- _ = U_rt_settings_decode.settings_cells _ =>
      fold_fmt; fold_win; unfold U_rt_settings_decode.settings_cells, window_of;
      cbn [settings_decode rd8 map fst s_level s_strategy s_format s_window s_wbits s_mem s_iwbits];
      unfold window_of;
      try (unfold strategy_of; match goal with H : bv_unsigned _ mod 5 = _ |- _ => rewrite H end);
      repeat (apply cons_eq; [apply C4_eq; first [ brute_nok | bruteK ] |]); reflexivity
  | |- rw_cells _ _ _ _ => cur_fix
  | _ => idtac
  end.


(** the frozen statement with the length of the six-byte read as its first premise *)
Definition rtb_sd_case (k : nat) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (length bs = k)%nat ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> rtb_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz S ->
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> 0 < S -> S mod 4 = 0 -> S + 28 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 < p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UB_rt_cur.rtb_shadow_cells m ->
    zshR psegs m C 2 -> acc psegs m p (Z.min n 6) -> acc psegs m S 28 -> acc psegs m rtb_strategy_table 20 ->
    bv_unsigned sp <= C ->
    (bv_unsigned sp <= S \/ (S + 28 <= lo /\ (S + 28 <= 65536 \/ 6287360 <= S)
                             /\ (S + 28 <= shad 0 \/ (shad 140737488355328 <= S /\ C + 16 <= 140737488355328
                                                     /\ p + 6 <= 140737488355328)))) ->
    (bv_unsigned sp <= p \/ p + 6 <= lo) ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    shad C + 2 <= lo -> shad p + 2 <= lo -> shad S + 5 <= lo -> shad rtb_strategy_table + 4 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 80, bv_unsigned sp); (C, C + 16); (S, S + 28)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 6)); C8 (wz (n - Z.min n 6))]
                 /\ rw_cells psegs m' S
                      (U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs)))))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_settings_decode_entry) fc None m (seg_rom psegs)).
