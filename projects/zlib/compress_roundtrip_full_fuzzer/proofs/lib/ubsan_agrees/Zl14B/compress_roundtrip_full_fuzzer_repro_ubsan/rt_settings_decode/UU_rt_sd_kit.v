(** * UU_rt_sd_kit (                       ) — the lemmas and tactics of the plain rt_settings_decode proof, and its statement by
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
      input length (rt_sd_case k); the cases are U_rt_sd_c0 .. c6, the assembly U_rt_settings_decode_pf
      (          ,           ).  The walk / leaf tactics and the scripts of cases n = 0 - 2 are        's runner's;
      the statement stays in U_rt_settings_decode.v. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtImageU UU_rt_settings_decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require U_run_init U_rt_settings_decode UU_rt_piece UU_rt_cur.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Local Notation wz := (Z_to_bv 64).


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

Lemma tbl_ro : forall m k, mem_inv psegs m -> 0 <= k < 5 -> ro_cells psegs m ((symaddr Symbols.Ubsan.s_strategy_of_s) + Z.shiftl k 2) [C4 (wz k)].
Proof.
  intros m k HI Hk. assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4) as KK by lia.
  destruct KK as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ];
  (let A := match goal with |- ro_cells _ _ ?A _ => A end in
   let k := match goal with |- ro_cells _ _ _ [C4 (wz ?k)] => k end in
   pose proof (ro_cells_image psegs m A (le4 (wz k)) HI ltac:(vm_compute; reflexivity) ltac:(vm_compute; intro; discriminate) ltac:(vm_compute; intro; discriminate)) as R;
   destruct R as [_ Hb]; split; [cbn; tauto | exact Hb]).
Qed.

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

Ltac load_tbl :=
  (let symaddr_p1 := constr:(symaddr Symbols.Ubsan.s_strategy_of_s) in lazymatch goal with |- context [wz (symaddr_p1 + Z.shiftl ?E 2)] =>
    lazymatch E with context [@bv_unsigned 8 ?b1] =>
      let HE := fresh "HE" in let HK := fresh "HK" in
      assert (HE : E = bv_unsigned b1 mod 5) by brute_b;
      rewrite HE; clear HE;
      pose proof (Z.mod_pos_bound (bv_unsigned b1) 5 ltac:(lia)) as HK;
      assert (HK' : bv_unsigned b1 mod 5 = 0 \/ bv_unsigned b1 mod 5 = 1 \/ bv_unsigned b1 mod 5 = 2 \/
                    bv_unsigned b1 mod 5 = 3 \/ bv_unsigned b1 mod 5 = 4) by lia; clear HK;
      destruct HK' as [HK|[HK|[HK|[HK|HK]]]]; rewrite HK
    end end).

Ltac cur_cell := apply C8_eq; apply wz_eq_of; apply Z.eqb_eq; rewrite ?Z.min_l, ?Z.min_r by lia;
  rewrite ?Zmod_mod; first [ reflexivity | f_equal; lia | rewrite !Z.mod_small by lia; lia ].

Ltac leaf :=
  finish;
  [ .. | lazymatch goal with |- rw_cells _ _ ?A ?y => lazymatch goal with H : rw_cells _ _ A ?x |- _ =>
           replace y with x; [exact H|] end end ];
  lazymatch goal with
  | |- [C8 _; C8 _] = _ => repeat (apply cons_eq; [cur_cell|]); reflexivity
  | |- _ = U_rt_settings_decode.settings_cells _ =>
      fold_fmt; fold_win; unfold U_rt_settings_decode.settings_cells, window_of; cbn [settings_decode rd8 map fst s_level s_strategy s_format s_window s_wbits s_mem s_iwbits];
      try (unfold strategy_of; match goal with H : bv_unsigned _ mod 5 = _ |- _ => rewrite H end);
      repeat (apply cons_eq; [apply C4_eq; first [ brute_nok | brute ] |]); reflexivity
  | _ => idtac
  end.

Ltac brk := let K := fresh "K" in if_cases K;
  first [ (exfalso; revert K; lazymatch goal with |- ?c = _ -> False => zfree c end;
           vm_compute; let H := fresh in intro H; discriminate H)
        | (zify_cond K; exfalso; lia) | idtac ].
Ltac fixst := lazymatch goal with
  | |- context [write_to_mem ?mm ?a (Z_to_le_bytes 8 ?k)] => change (Z_to_le_bytes 8 k) with (le8 (wz k)); mem_after_store
  | |- context [write_to_mem ?mm ?a (Z_to_le_bytes 4 ?k)] => change (Z_to_le_bytes 4 k) with (le4 (wz k)); mem_after_store
  end.
Ltac walk := repeat (first [ zstep | brk | fixst | (load_tbl; zstep) ]).

(**             the same walk without brk's vm_compute attempt on a symbolic condition (the n >= 3 cases'
    time sink): a branch lia cannot decide keeps both arms. *)
Ltac lit_z x := lazymatch x with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
(** a remuw on two literals computes; name its value so lia can read a branch on it *)
Ltac fold_remuw :=
  repeat match goal with |- context [v_remuw (wz ?a) (wz ?b)] =>
    lit_z a; lit_z b;
    let v := eval vm_compute in (bv_unsigned (v_remuw (wz a) (wz b))) in
    replace (v_remuw (wz a) (wz b)) with (wz v) by (vm_compute; reflexivity) end.
Ltac brk2 := let K := fresh "K" in try fold_remuw; if_cases K; first [ (zify_cond K; exfalso; lia) | idtac ].
Ltac zs := zstep; try fixst.

(** name an image expression over the byte [b] as [b mod k], checked on all 256 byte values *)
Ltac sd_fold b k :=
  match goal with |- context [wz ?e] =>
    lazymatch e with bv_unsigned b => fail | _ =>
    lazymatch e with context [bv_unsigned b] =>
    let E := fresh "E" in
    assert (E : e = bv_unsigned b mod k);
    [ let HBR := fresh "HBR" in
      pose proof (byte_rng b) as HBR;
      generalize (bv_unsigned b) HBR; let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
      replace x with (Z.of_nat (Z.to_nat x)) by lia;
      let Hn := fresh "Hn" in assert (Hn : (Z.to_nat x < 256)%nat) by lia;
      generalize (Z.to_nat x) Hn; let n := fresh "n" in let Hn' := fresh "Hn" in intros n Hn';
      do 256 (destruct n as [|n]; [reflexivity|]); lia
    | rewrite E; clear E ]
    end end
  end.

(** the strategy table read without the five-way split: fold the index to b mod 5, name the entry's address Q
    (a variable, so the load at Q + 0 finds the cell), and read the entry from the image *)
Ltac load_tbl2 :=
  (let symaddr_p2 := constr:(symaddr Symbols.Ubsan.s_strategy_of_s) in lazymatch goal with |- context [wz (symaddr_p2 + Z.shiftl ?E 2)] =>
    lazymatch E with context [@bv_unsigned 8 ?b1] =>
      let HE := fresh "HE" in
      assert (HE : E = bv_unsigned b1 mod 5) by brute_b;
      rewrite HE; clear HE;
      let HK := fresh "HK" in
      pose proof (Z.mod_pos_bound (bv_unsigned b1) 5 ltac:(lia)) as HK;
      let TB := fresh "TB" in
      lazymatch goal with H : mem_inv psegs ?mm |- _ => pose proof (tbl_ro mm (bv_unsigned b1 mod 5) H HK) as TB end;
      let Q := fresh "Q" in let EQ := fresh "EQ" in
      destruct (ex_intro (fun q => q = (symaddr Symbols.Ubsan.s_strategy_of_s) + Z.shiftl (bv_unsigned b1 mod 5) 2) _ eq_refl) as [Q EQ];
      rewrite <- EQ in TB |- *
    end end).

(** name an image expression over the byte [b] as the target [t] (an expression over bv_unsigned b), checked on all
    256 byte values *)
Ltac sd_fold_t b t :=
  match goal with |- context [wz ?e] =>
    lazymatch e with t => fail | _ =>
    lazymatch e with context [bv_unsigned b] =>
    let E := fresh "E" in
    assert (E : e = t);
    [ let HBR := fresh "HBR" in
      pose proof (byte_rng b) as HBR;
      generalize (bv_unsigned b) HBR; let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
      replace x with (Z.of_nat (Z.to_nat x)) by lia;
      let Hn := fresh "Hn" in assert (Hn : (Z.to_nat x < 256)%nat) by lia;
      generalize (Z.to_nat x) Hn; let n := fresh "n" in let Hn' := fresh "Hn" in intros n Hn';
      do 256 (destruct n as [|n]; [reflexivity|]); lia
    | rewrite E; clear E ]
    end end
  end.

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
Ltac walk2 := repeat (first [ zstep | brk2 | fixst | (load_tbl; zstep) ]).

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

(** the image's b % 7 + 9 (       ..       ), folded at each step where zsimp's term would otherwise double:
    q = b * 37 >> 8, then b - q, (b - q) >> 1, ((b - q) >> 1 + q) >> 2 = b / 7, b - 7 (b / 7), plus 9 *)
Ltac sd_win7 b :=
  zs; (do 3 zs); sd_fold_tb b (bv_unsigned b * 37 / 256);
  zs; sd_fold_tb b (bv_unsigned b - bv_unsigned b * 37 / 256);
  zs; zs; sd_fold_tb b ((bv_unsigned b - bv_unsigned b * 37 / 256) / 2);
  zs; zs; sd_fold_tb b (bv_unsigned b / 7);
  zs; zs; zs; sd_fold_tb b (bv_unsigned b mod 7);
  zs; zs; sd_fold_tb b (bv_unsigned b mod 7 + 9).
(** the runner's leaf, with window_of unfolded after settings_decode is computed: window_of hides b3 mod 8 and
    b3 mod 7 from absvars, which then enumerated b3 apart from its own mod 8 *)
Ltac leaf2 :=
  finish;
  [ .. | lazymatch goal with |- rw_cells _ _ ?A ?y => lazymatch goal with H : rw_cells _ _ A ?x |- _ =>
           replace y with x; [exact H|] end end ];
  lazymatch goal with
  | |- [C8 _; C8 _] = _ => repeat (apply cons_eq; [cur_cell|]); reflexivity
  | |- _ = U_rt_settings_decode.settings_cells _ =>
      fold_fmt; fold_win; unfold U_rt_settings_decode.settings_cells, window_of;
      cbn [settings_decode rd8 map fst s_level s_strategy s_format s_window s_wbits s_mem s_iwbits];
      unfold window_of;
      try (unfold strategy_of; match goal with H : bv_unsigned _ mod 5 = _ |- _ => rewrite H end);
      repeat (apply cons_eq; [apply C4_eq; first [ brute_nok | brute ] |]); reflexivity
  | _ => idtac
  end.
(** the common start of every case with three bytes or more: level, strategy, format; ends with the format
    folded to b2 mod 3 and split three ways *)
Ltac sd_pre b2 :=
  zs; zs; brk2; (do 21 zs); brk2; (do 13 zs); load_tbl2;
  (do 5 zs); zs; brk2; (do 12 zs); sd_fold b2 3; sd_case3 b2.

(** step until the pc is [pc] *)
Ltac walk_to pc := repeat (lazymatch goal with
  | |- evt _ _ (MS _ _ (wz pc) _ _ _ _) => fail
  | |- _ => first [ progress rewrite ?sd_remuw_0l | zstep | brk2 | fixst ] end).

(** the image's b % 9 + 1 for mem_level (       ..       ), folded where zsimp's term would double:
    q = b * 57 >> 9 = b / 9, then b - q, b - q - 8 q = b mod 9, plus 1 *)
Ltac sd_mem9 b :=
  (do 9 zs); sd_fold_tb b (bv_unsigned b / 9);
  zs; zs; sd_fold_tb b (bv_unsigned b - bv_unsigned b / 9);
  zs; sd_fold_tb b (bv_unsigned b mod 9);
  zs; zs; sd_fold_tb b (bv_unsigned b mod 9 + 1).

Ltac walk3 := repeat (first [ progress rewrite ?sd_remuw_0l | zstep | brk2 | fixst | (load_tbl; zstep) ]).

(** compute a register value that is a closed expression (zsimp leaves Z.land / Z.lxor / Z.b2z of literals
    unevaluated, and its side conditions on them cost ~30 s a step) *)
Ltac fold_closed :=
  repeat match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with Z0 => fail | Zpos _ => fail | Zneg _ => fail | _ => idtac end;
    let v := eval vm_compute in e in lit_z v;
    change (Z_to_bv 64 e) with (Z_to_bv 64 v) end.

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

Ltac walk4 := repeat (first [ progress fold_closed | progress rewrite ?sd_remuw_0l | zstep | brk2 | fixst ]).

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
Ltac walk5 := repeat (first [ progress fold_closed | progress rewrite ?sd_remuw_0l | zstep | brk3 | fixst ]).

(** b5 enters inf_window_bits through remuw by a literal: name the remainder as a fresh word, so the steps after it
    carry a variable instead of v_remuw's unfolded body (the unnamed walk ran past 32 GB); leaf3 substitutes it
    back before the per-byte enumeration *)
Ltac name_remuw :=
  match goal with |- context [v_remuw (wz (bv_unsigned ?b)) (wz ?k)] =>
    lit_z k; let RW := fresh "RW" in let HRW := fresh "HRW" in
    remember (v_remuw (wz (bv_unsigned b)) (wz k)) as RW eqn:HRW; hide HRW end.
Ltac walk6 := repeat (first [ progress fold_closed | progress rewrite ?sd_remuw_0l | name_remuw | zstep | brk3 | fixst ]).
(** the equation is hidden from lia while walking (with it visible, each step after the remainder ran past
    60 s, zify unfolding v_remuw through the equation) *)
Ltac unname_remuw := repeat match goal with H : dfact (?RW = v_remuw _ _) |- _ => unfold dfact in H; subst RW end.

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
Ltac walk7 := repeat (first [ progress fold_closed2 | progress rewrite ?sd_remuw_0l | name_remuw2 | zstep | brk3 | fixst ]).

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
Ltac walk8 := repeat (first [ progress fold_closed2 | progress rewrite ?sd_remuw_0l | (name_remuw2; split_rm)
                            | zstep | brk3 | fixst ]).
(** the literal remainder as a boolean fact for leaf's revK, written (b - r) mod k = 0 so that absvars (which
    generalizes b mod 3 / 7 / 8) does not cut it from b *)
Ltac rm_bool :=
  repeat match goal with H : dfact (?r = bv_unsigned ?b mod ?k) |- _ =>
    unfold dfact in H;
    let KR := fresh "KR" in
    assert (KR : ((bv_unsigned b - r) mod k =? 0) = true)
      by (apply Z.eqb_eq; rewrite H at 1; rewrite Zminus_mod_idemp_r, Z.sub_diag; reflexivity);
    clear H end.
Ltac leaf5 := rm_bool; leaf2.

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
Ltac leaf7 :=
  rm_bool;
  finish;
  [ .. | lazymatch goal with |- rw_cells _ _ ?A ?y => lazymatch goal with H : rw_cells _ _ A ?x |- _ =>
           replace y with x; [exact H|] end end ];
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
Ltac unname_remuw2 :=
  repeat match goal with H : dfact (?R = bv_unsigned _ mod _) |- _ => is_var R; unfold dfact in H; subst R end.
Ltac leaf4 := unname_remuw2; leaf2.
Ltac leaf3 := unname_remuw; leaf2.



Definition rtu_sd_case (k : nat) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (length bs = k)%nat ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 ->
    a0 = wz C -> a1 = wz S ->
    0 < C -> C mod 8 = 0 -> 0 < S -> S mod 4 = 0 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 < p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    (bv_unsigned sp <= C \/ C + 16 <= lo) -> (bv_unsigned sp <= S \/ S + 28 <= lo) ->
    (bv_unsigned sp <= p \/ p + 6 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (C, C + 16); (S, S + 28)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 6)); C8 (wz (n - Z.min n 6))]
                 /\ rw_cells psegs m' S
                      (U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs)))))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_settings_decode_entry) fc None m (seg_rom psegs)).
Ltac u8c := call UU_rt_piece.rtu_u8c_spec.

Definition btag (i : nat) (b : byte) : Prop := True.
Ltac byte_of i := lazymatch goal with _ : btag i ?b |- _ => constr:(b) end.
Lemma land3_mod4 : forall a, 0 <= a -> Z.land a 3 = a mod 4.
Proof. intros a Ha. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

Ltac ucall :=
  (let symaddr_p3 := constr:(symaddr Symbols.Ubsan.s_rt_u8) in lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p3) _ _ _ _) =>
    lazymatch goal with H : rw_cells psegs _ _ [C8 (wz ?pp); C8 (wz ?nn)] |- _ =>
      tryif (assert_succeeds (assert (0 < nn) by lia))
      then (call UU_rt_piece.rtu_u8c_spec; UU_rt_piece.u8_side1 pp)
      else (call UU_rt_piece.rtu_u8c_spec; UU_rt_piece.u8_side0);
      UU_rt_piece.cur_norm; cbn [UU_rt_cur.u8_of]
    end
  end).

Ltac show_pc := match goal with
  | |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "AT" pc
  | |- ?g => idtac "GOAL" g end.
Ltac failpc := lazymatch goal with
  | |- evt _ _ ?ms => lazymatch ms with MS _ _ ?pc _ _ _ _ => 
       (match goal with H : ?T |- _ => fail 0 "AT" pc "LASTHYP" T end) end
  | |- ?g => fail 0 "GOAL" g end.

Ltac name_rs :=
  match goal with |- context [bv_unsigned ?b mod 5] =>
    let R := fresh "RS" in let HR := fresh "HRS" in let HB := fresh "RSB" in let HL := fresh "RSL" in
    remember (bv_unsigned b mod 5) as R eqn:HR;
    assert (HB : 0 <= R < 5) by (rewrite HR; apply Z.mod_pos_bound; lia);
    assert (HL : Z.shiftl R 2 = 4 * R) by (rewrite Z.shiftl_mul_pow2 by lia; lia);
    hide HR end.
Ltac unname_rs :=
  repeat match goal with H : dfact (?R = bv_unsigned _ mod 5) |- _ => is_var R; unfold dfact in H; subst R end.
Ltac tbl_load :=
  try (let symaddr_p4 := constr:(symaddr Symbols.Ubsan.s_strategy_of_s) in lazymatch goal with
  | RB : 0 <= ?R < 5, HR : dfact (?R = bv_unsigned _ mod 5) |- context [Z_to_bv 64 (symaddr_p4 + Z.shiftl ?R 2)] =>
      lazymatch goal with H : mem_inv psegs ?mm |- _ =>
        let TB := fresh "TBQ" in pose proof (tbl_ro mm R H RB) as TB;
        let Q := fresh "Q" in let EQ := fresh "EQ" in
        destruct (ex_intro (fun q => q = (symaddr Symbols.Ubsan.s_strategy_of_s) + Z.shiftl R 2) _ eq_refl) as [Q EQ];
        rewrite <- EQ in TB |- *; hide EQ
      end
  end).

Ltac afold :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) =>
    (let symaddr_p10 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x64)%Z) in let symaddr_p11 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x84)%Z) in let symaddr_p12 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x90)%Z) in let symaddr_p13 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x94)%Z) in let symaddr_p14 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x98)%Z) in let symaddr_p15 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0xc0)%Z) in let symaddr_p16 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0xcc)%Z) in let symaddr_p17 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0xe8)%Z) in let symaddr_p18 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0xf4)%Z) in let symaddr_p19 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0xfc)%Z) in let symaddr_p20 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x108)%Z) in let symaddr_p21 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x10c)%Z) in let symaddr_p22 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x118)%Z) in let symaddr_p23 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x158)%Z) in let symaddr_p24 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x164)%Z) in let symaddr_p25 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x170)%Z) in let symaddr_p26 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x174)%Z) in let symaddr_p27 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x180)%Z) in let symaddr_p5 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x3c)%Z) in let symaddr_p6 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x48)%Z) in let symaddr_p7 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x50)%Z) in let symaddr_p8 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x5c)%Z) in let symaddr_p9 := constr:(symaddr (Symbols.Ubsan.s_rt_settings_decode + 0x60)%Z) in lazymatch pc with
    | symaddr_p5 => let b := byte_of 0%nat in sd_fold_tb b (bv_unsigned b * 117 / 256)
    | symaddr_p6 => let b := byte_of 0%nat in sd_fold_tb b ((bv_unsigned b - bv_unsigned b * 117 / 256) / 2)
    | symaddr_p7 => let b := byte_of 0%nat in sd_fold_tb b (bv_unsigned b / 11)
    | symaddr_p8 => let b := byte_of 0%nat in sd_fold_tb b (bv_unsigned b mod 11)
    | symaddr_p9 => let b := byte_of 0%nat in sd_fold_tb b (bv_unsigned b mod 11)
    | symaddr_p10 => let b := byte_of 0%nat in sd_fold_tb b (bv_unsigned b mod 11 - 1)
    | symaddr_p11 => let b := byte_of 1%nat in sd_fold_tb b (bv_unsigned b / 5)
    | symaddr_p12 => let b := byte_of 1%nat in sd_fold_tb b (bv_unsigned b mod 5)
    | symaddr_p13 => let b := byte_of 1%nat in sd_fold_tb b (bv_unsigned b mod 5)
    | symaddr_p14 => name_rs
    | symaddr_p15 => let b := byte_of 2%nat in sd_fold_tb b (bv_unsigned b / 3)
    | symaddr_p16 => let b := byte_of 2%nat in sd_fold_tb b (bv_unsigned b mod 3); sd_case3 b
    | symaddr_p17 => let b := byte_of 3%nat in sd_fold_tb b (bv_unsigned b * 37 / 256)
    | symaddr_p18 => let b := byte_of 3%nat in sd_fold_tb b ((bv_unsigned b - bv_unsigned b * 37 / 256) / 2)
    | symaddr_p19 => let b := byte_of 3%nat in sd_fold_tb b (bv_unsigned b / 7)
    | symaddr_p20 => let b := byte_of 3%nat in sd_fold_tb b (bv_unsigned b mod 7)
    | symaddr_p21 => let b := byte_of 3%nat in sd_fold_tb b (bv_unsigned b mod 7 + 9)
    | symaddr_p22 => let b := byte_of 3%nat in sd_fold_tb b (bv_unsigned b mod 8 + 8)
    | symaddr_p23 => let b := byte_of 4%nat in sd_fold_tb b (bv_unsigned b / 9)
    | symaddr_p24 => let b := byte_of 4%nat in sd_fold_tb b (bv_unsigned b mod 9)
    | symaddr_p25 => let b := byte_of 4%nat in sd_fold_tb b (bv_unsigned b mod 9 + 1)
    | symaddr_p26 => let b := byte_of 4%nat in sd_fold_tb b (bv_unsigned b mod 9 + 1)
    | symaddr_p27 => let b := byte_of 3%nat in first [ sd_case8 b | sd_case7 b ]
    end)
  end.
Ltac fold_closed_ns :=
  repeat (match goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with Z0 => fail | Zpos _ => fail | Zneg _ => fail | _ => idtac end;
      closed e;
      let v := eval vm_compute in e in lit_z v;
      progress change (Z_to_bv 64 e) with (Z_to_bv 64 v) end end).
Ltac fix_land3 := match goal with |- context [Z.land ?a 3] => rewrite (land3_mod4 a) by lia end.
Ltac astep := first [ fixst | ucall | afold | progress fix_land3 | progress fold_closed_ns | progress rewrite ?sd_remuw_0l
                    | (name_remuw2; split_rm) | (tbl_load; zstep) | zstep | brk3 ].
Ltac awalk := repeat astep.
Ltac aleaf :=
  unname_rs;
  rm_bool;
  finish;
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
