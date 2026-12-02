(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzGrowS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS GzGrowArmsS.
Import ListNotations.
Open Scope Z_scope.

Module PM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module PM2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model2.
Module PAS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.

 
Lemma zlength_cons_ru : forall {A} (x : A) l, zlength (x :: l) = zlength l + 1.
Proof. intros A x l. unfold zlength. cbn [length]. lia. Qed.

Lemma digits_aux_len : forall fuel base dig x acc, zlength (PM.digits_aux fuel base dig x acc) <= Z.of_nat fuel + zlength acc.
Proof.
  induction fuel as [|f IH]; intros base dig x acc; cbn [PM.digits_aux]; [lia|].
  destruct (x =? 0); [lia|].
  specialize (IH base dig (x / base) (dig (x mod base) :: acc)). rewrite zlength_cons_ru in IH. lia.
Qed.

Lemma zlength_firstn_le : forall {A} k (l : list A), zlength (firstn k l) <= zlength l.
Proof. intros A k l. unfold zlength. rewrite length_firstn. lia. Qed.

Lemma zlength_nonneg_ru : forall {A} (l : list A), 0 <= zlength l.
Proof. intros A l. unfold zlength. lia. Qed.

 
Definition flok (fl : Z) : Prop :=
  Z.land fl (Z.lor FmtFp.LEFT_ADJ FmtFp.ZERO_PAD) = 0
  \/ Z.land (Z.lxor fl FmtFp.ZERO_PAD) (Z.lor FmtFp.LEFT_ADJ FmtFp.ZERO_PAD) = 0
  \/ Z.land (Z.lxor fl FmtFp.LEFT_ADJ) (Z.lor FmtFp.LEFT_ADJ FmtFp.ZERO_PAD) = 0.

Lemma pad_lt : forall c w l fl ps, PM.pad_pieces c w l fl = Some ps ->
  Z.land fl (Z.lor FmtFp.LEFT_ADJ FmtFp.ZERO_PAD) = 0 -> w < l + 256.
Proof.
  intros c w l fl ps H F. unfold PM.pad_pieces in H. rewrite F in H. revert H. cbn [Z.eqb negb orb].
  destruct (Z.leb_spec w l) as [Hwl|Hwl]; [intros _; lia|]. cbn [orb].
  destruct (Z.leb_spec 256 (w - l)); [discriminate| intros _; lia].
Qed.

Lemma tail_lt : forall cnt fl w p prefix body ps cnt', PM.tail_pieces cnt fl w p prefix body = Some (ps, cnt') -> flok fl ->
  cnt' < cnt + zlength prefix + zlength body + 512.
Proof.
  intros cnt fl w p prefix body ps cnt' H F. unfold PM.tail_pieces in H. cbv zeta in H.
  revert H.
  repeat lazymatch goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [match PM.pad_pieces ?c ?w ?l ?f with _ => _ end] =>
             let E := fresh "P" in destruct (PM.pad_pieces c w l f) eqn:E
         end; intros H; try discriminate H.
  injection H as _ <-.
  match goal with E : PM.pad_pieces 48 _ _ 0 = Some _ |- _ => pose proof (pad_lt _ _ _ _ _ E eq_refl) as Hp3 end.
  pose proof (zlength_nonneg_ru prefix). pose proof (zlength_nonneg_ru body).
  destruct F as [F|[F|F]].
  - match goal with E : PM.pad_pieces 32 _ _ fl = Some _ |- _ => pose proof (pad_lt _ _ _ _ _ E F) as Hw end. lia.
  - match goal with E : PM.pad_pieces 48 _ _ (Z.lxor fl FmtFp.ZERO_PAD) = Some _ |- _ =>
      pose proof (pad_lt _ _ _ _ _ E F) as Hw end. lia.
  - match goal with E : PM.pad_pieces 32 _ _ (Z.lxor fl FmtFp.LEFT_ADJ) = Some _ |- _ =>
      pose proof (pad_lt _ _ _ _ _ E F) as Hw end. lia.
Qed.

 
Definition normfl (d : PM.dir) : Z :=
  if Z.land (PM.d_fl d) FmtFp.LEFT_ADJ =? 0 then PM.d_fl d else Z.land (PM.d_fl d) (Z.lnot FmtFp.ZERO_PAD).
Definition argsz (a : PM.parg) : Z := match a with PM.PA_s s => zlength s | _ => 0 end.

 
Lemma dec_len : forall x, zlength (PM.dec_digits x) <= 20.
Proof. intros x. unfold PM.dec_digits. pose proof (digits_aux_len 20 10 (fun v => 48 + v) x []) as L. unfold zlength in *. cbn [length] in L. lia. Qed.
Lemma hex_len : forall t x, zlength (PM.hex_digits t x) <= 16.
Proof.
  intros t x. unfold PM.hex_digits. pose proof (digits_aux_len 16 16 (fun v => Z.lor (znth PM.XDIGITS v) t) x []) as L.
  unfold zlength in *. cbn [length] in L. lia.
Qed.
Lemma oct_len : forall x, zlength (PM2.oct_digits x) <= 22.
Proof. intros x. unfold PM2.oct_digits. pose proof (digits_aux_len 22 8 (fun v => 48 + v) x []) as L. unfold zlength in *. cbn [length] in L. lia. Qed.

 
Ltac cv_lens :=
  repeat match goal with
         | _ : context [zlength (PM.dec_digits ?x)] |- _ =>
             assert_fails (assert (zlength (PM.dec_digits x) <= 20) by assumption); pose proof (dec_len x)
         | _ : context [zlength (PM.hex_digits ?t ?x)] |- _ =>
             assert_fails (assert (zlength (PM.hex_digits t x) <= 16) by assumption); pose proof (hex_len t x)
         | _ : context [zlength (PM2.oct_digits ?x)] |- _ =>
             assert_fails (assert (zlength (PM2.oct_digits x) <= 22) by assumption); pose proof (oct_len x)
         | _ : context [zlength (firstn ?k ?s)] |- _ =>
             assert_fails (assert (zlength (firstn k s) <= zlength s) by assumption); pose proof (zlength_firstn_le k s)
         end;
  unfold zlength in *; cbn [length] in *.

Lemma conv_lt : forall cnt d a ps cnt', PM.conv_pieces cnt d a = Some (ps, cnt') ->
  flok (normfl d) -> flok (Z.land (normfl d) (Z.lnot FmtFp.ZERO_PAD)) -> cnt' < cnt + argsz a + 600.
Proof.
  intros cnt d a ps cnt' H F1 F2. unfold PM.conv_pieces, PM.int_pieces in H. fold (normfl d) in H. cbv zeta in H.
  set (fl := normfl d) in *. clearbody fl.
  destruct a as [s|i|u|g|i|u]; cbn [argsz]; revert H;
    repeat lazymatch goal with |- context [if ?b then _ else _] => destruct b end; cbv beta iota; intros H;
    try discriminate H;
    apply tail_lt in H; first [exact F1 | exact F2 | idtac];
    cv_lens; lia.
Qed.

Lemma conv2_lt : forall cnt d a ps cnt', PM2.conv_pieces2 cnt d a = Some (ps, cnt') ->
  flok (normfl d) -> flok (Z.land (normfl d) (Z.lnot FmtFp.ZERO_PAD)) -> cnt' < cnt + argsz a + 600.
Proof.
  intros cnt d a ps cnt' H F1 F2.
  destruct (PM.d_t d =? 99) eqn:E99; [| destruct (PM.d_t d =? 111) eqn:E111].
  - unfold PM2.conv_pieces2 in H. fold (normfl d) in H. cbv zeta in H. rewrite E99 in H. cbv beta iota in H.
    set (fl := normfl d) in *. clearbody fl.
    destruct a as [s|i|u|g|i|u]; try discriminate H. revert H.
    destruct (negb _); [discriminate|]. intros H. apply tail_lt in H; [| exact F2].
    cbn [argsz]. unfold zlength in *. cbn [length] in *. lia.
  - unfold PM2.conv_pieces2 in H. fold (normfl d) in H. cbv zeta in H. rewrite E99, E111 in H. cbv beta iota zeta in H.
    unfold PM.int_pieces in H. cbv zeta in H.
    set (fl := normfl d) in *. clearbody fl.
    destruct a as [s|i|u|g|i|u]; try discriminate H; cbn [argsz]; revert H;
      repeat lazymatch goal with |- context [if ?b then _ else _] => destruct b end; cbv beta iota; intros H;
      try discriminate H;
      apply tail_lt in H; first [exact F1 | exact F2 | idtac];
      cv_lens; lia.
  - assert (E : PM2.conv_pieces2 cnt d a = PM.conv_pieces cnt d a)
      by (unfold PM2.conv_pieces2; cbv zeta; rewrite E99, E111; reflexivity).
    rewrite E in H. exact (conv_lt cnt d a ps cnt' H F1 F2).
Qed.

 
 
Ltac flok_tac := unfold flok, normfl; vm_compute; lia.

 
Lemma loop2_step : forall f s args cnt, PM2.printf_pieces_loop2 (S f) s args cnt =
  match s with
  | nil => None
  | c :: _ =>
      if c =? 0 then Some (nil, cnt) else
      let lit := PM.lit_run s in
      let l0 := zlength lit in
      let s1 := skipn (length lit) s in
      match s1 with
      | nil => None
      | c1 :: s2 =>
          if (c1 =? 37) && match s2 with nil => true | c2 :: _ => c2 =? 37 end then None else
          if 0 <? l0 then
            if FmtFp.INT_MAX - cnt <? l0 then None else
            match PM2.printf_pieces_loop2 f s1 args (cnt + l0) with
            | Some (ps, r) => Some (lit :: ps, r)
            | None => None
            end
          else
            match PM.parse_dir s2 with
            | Some (d, s3) =>
                match args with
                | nil => None
                | a :: args' =>
                    match PM.conv_pieces cnt d a with
                    | Some (ps1, cnt') =>
                        match PM2.printf_pieces_loop2 f s3 args' cnt' with
                        | Some (ps, r) => Some (nil :: ps1 ++ ps, r)
                        | None => None
                        end
                    | None => None
                    end
                end
            | None =>
                match PM2.parse_dir_new s2 with
                | Some (d, true, s3) =>
                    match args with
                    | PM.PA_i pv :: nil => None
                    | PM.PA_i pv :: a :: args' =>
                        match PM2.conv_pieces2 cnt (PM2.star_dir d pv) a with
                        | Some (ps1, cnt') =>
                            match PM2.printf_pieces_loop2 f s3 args' cnt' with
                            | Some (ps, r) => Some (nil :: ps1 ++ ps, r)
                            | None => None
                            end
                        | None => None
                        end
                    | _ => None
                    end
                | Some (d, false, s3) =>
                    match args with
                    | nil => None
                    | a :: args' =>
                        match PM2.conv_pieces2 cnt d a with
                        | Some (ps1, cnt') =>
                            match PM2.printf_pieces_loop2 f s3 args' cnt' with
                            | Some (ps, r) => Some (nil :: ps1 ++ ps, r)
                            | None => None
                            end
                        | None => None
                        end
                    end
                | None => None
                end
            end
      end
  end.
Proof. intros. reflexivity. Qed.

 
Ltac cap_clear_all := repeat match goal with Hc : _ |- _ => clear Hc end.
Ltac cap_closed t := assert_succeeds (let T := type of t in assert (T) by (cap_clear_all; exact t)).
Ltac cap_isb v := match v with true => idtac | false => idtac end.



Ltac cap_run H :=
  repeat (first
    [ match type of H with context [length ?s] => cap_closed s;
        let v := eval vm_compute in (length s) in progress change (length s) with v in H end
    | match type of H with context [PM.lit_run ?s] => cap_closed s;
        let v := eval vm_compute in (PM.lit_run s) in progress change (PM.lit_run s) with v in H end
    | match type of H with context [skipn ?n ?s] => cap_closed n; cap_closed s;
        let v := eval vm_compute in (skipn n s) in progress change (skipn n s) with v in H end
    | match type of H with context [zlength ?s] => cap_closed s;
        let v := eval vm_compute in (zlength s) in progress change (zlength s) with v in H end
    | match type of H with context [PM.parse_dir ?s] => cap_closed s;
        let v := eval vm_compute in (PM.parse_dir s) in progress change (PM.parse_dir s) with v in H end
    | match type of H with context [PM2.parse_dir_new ?s] => cap_closed s;
        let v := eval vm_compute in (PM2.parse_dir_new s) in progress change (PM2.parse_dir_new s) with v in H end
    | match type of H with context [Z.eqb ?x ?y] => cap_closed x; cap_closed y;
        let v := eval vm_compute in (Z.eqb x y) in cap_isb v; change (Z.eqb x y) with v in H end
    | match type of H with context [Z.ltb ?x ?y] => cap_closed x; cap_closed y;
        let v := eval vm_compute in (Z.ltb x y) in cap_isb v; change (Z.ltb x y) with v in H end
    | progress (cbv beta iota zeta delta [negb andb orb] in H)
    | match type of H with context [match PM.conv_pieces ?c ?d ?x with _ => _ end] =>
        let E := fresh "C" in destruct (PM.conv_pieces c d x) as [[?ps ?cn]|] eqn:E;
        cbv beta iota in H; try discriminate H end
    | match type of H with context [match PM2.conv_pieces2 ?c ?d ?x with _ => _ end] =>
        let E := fresh "C" in destruct (PM2.conv_pieces2 c d x) as [[?ps ?cn]|] eqn:E;
        cbv beta iota in H; try discriminate H end
    | match type of H with context [if ?b then _ else _] => cap_closed b;
        let v := eval vm_compute in b in cap_isb v; change b with v in H; cbv beta iota in H end
    | match type of H with context [if ?b then _ else _] => destruct b; cbv beta iota in H; try discriminate H end
    | match type of H with context [PM2.printf_pieces_loop2 (S ?f) ?s ?a ?c] => rewrite (loop2_step f s a c) in H end
    | match type of H with context [PM2.printf_pieces_loop2 ?n ?s ?a ?c] => cap_closed n;
        let v := eval vm_compute in n in progress change n with v in H end ]).

 
Ltac cap_convs :=
  repeat match goal with
         | C : PM.conv_pieces _ _ _ = Some _ |- _ =>
             apply conv_lt in C; [| flok_tac | flok_tac]; cbn [argsz] in C
         | C : PM2.conv_pieces2 _ _ _ = Some _ |- _ =>
             apply conv2_lt in C; [| flok_tac | flok_tac]; cbn [argsz] in C
         end.

Lemma cap_generic : forall f args ps r B, PM2.printf_pieces2 f args = Some (ps, r) -> r <= B ->
  B <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound f args <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof.
  intros f args ps r B H Hr HB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound. rewrite H.
  assert (0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP)
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP; lia).
  lia.
Qed.
Lemma cap_none : forall f args, PM2.printf_pieces2 f args = None ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound f args <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof.
  intros f args H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound. rewrite H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP. lia.
Qed.
Lemma step_big : 41000 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP. change (2 ^ 21) with 2097152. lia. Qed.

 
Ltac cap_case k :=
  intros a str w Hs;
  destruct (PM2.printf_pieces2 (PAS.pf_fmt k) (PAS.pf_args k a str w)) as [[ps r]|] eqn:H; [| apply cap_none; exact H];
  apply (cap_generic _ _ ps r 41000 H); [| exact step_big];
  let f := eval vm_compute in (PAS.pf_fmt k) in change (PAS.pf_fmt k) with f in H;
  unfold PM2.printf_pieces2, PAS.pf_args in H; cbv beta iota in H;
  repeat match type of H with
         | context [PM.PA_i ?x] => assert_fails (is_var x); let v := fresh "v" in set (v := x) in H; clearbody v
         | context [PM.PA_u ?x] => assert_fails (is_var x); let v := fresh "v" in set (v := x) in H; clearbody v
         | context [PM.PA_li ?x] => assert_fails (is_var x); let v := fresh "v" in set (v := x) in H; clearbody v
         end;
  cap_run H; injection H as _ <-; cap_convs; lia.

Lemma cap_0 : forall a str w, zlength str <= 255 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt 0) (PAS.pf_args 0 a str w) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof. cap_case 0%N. Qed.
Lemma cap_1 : forall a str w, zlength str <= 255 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt 1) (PAS.pf_args 1 a str w) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof. cap_case 1%N. Qed.
Lemma cap_2 : forall a str w, zlength str <= 255 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt 2) (PAS.pf_args 2 a str w) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof. cap_case 2%N. Qed.
Lemma cap_3 : forall a str w, zlength str <= 255 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt 3) (PAS.pf_args 3 a str w) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof. cap_case 3%N. Qed.
Lemma cap_4 : forall a str w, zlength str <= 255 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt 4) (PAS.pf_args 4 a str w) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof. cap_case 4%N. Qed.
Lemma cap_5 : forall a str w, zlength str <= 255 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt 5) (PAS.pf_args 5 a str w) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof. cap_case 5%N. Qed.
Lemma cap_7 : forall a str w, zlength str <= 255 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt 7) (PAS.pf_args 7 a str w) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof. cap_case 7%N. Qed.
Lemma cap_8 : forall a str w, zlength str <= 255 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt 8) (PAS.pf_args 8 a str w) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof. cap_case 8%N. Qed.

 
Lemma cap_6t : forall w t, zlength t <= 40000 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt 6) [PM.PA_i w; PM.PA_s t] <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof.
  intros w t Ht.
  destruct (PM2.printf_pieces2 (PAS.pf_fmt 6) [PM.PA_i w; PM.PA_s t]) as [[ps r]|] eqn:H; [| apply cap_none; exact H].
  apply (cap_generic _ _ ps r 41000 H); [| exact step_big].
  let f := eval vm_compute in (PAS.pf_fmt 6) in change (PAS.pf_fmt 6) with f in H.
  unfold PM2.printf_pieces2 in H. cap_run H. injection H as _ <-. cap_convs. lia.
Qed.
Lemma cap_6 : forall a str w,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt 6) (PAS.pf_args 6 a str w) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof.
  intros a str w. change (PAS.pf_args 6 a str w) with [PM.PA_i w; PM.PA_s (repeat 65 (Z.to_nat PAS.ASTR_MAX))].
  apply cap_6t. unfold zlength. rewrite repeat_length. unfold PAS.ASTR_MAX. lia.
Qed.

 
Lemma pf_default : forall fmt, (8 <= fmt)%N ->
  PAS.pf_fmt fmt = PAS.pf_fmt 8 /\ (forall a s w, PAS.pf_args fmt a s w = PAS.pf_args 8 a s w).
Proof.
  intros fmt H. destruct fmt as [|p]; [lia |].
  do 3 (try destruct p as [p|p|]); try lia; (split; [reflexivity | intros; reflexivity]).
Qed.

 
 
Lemma gz_printf_cap_any : forall fmt a (str : list Z) w, (length str <= 255)%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowS.gzprintf_bound (PAS.pf_fmt fmt) (PAS.pf_args fmt a str w)
    <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP.
Proof.
  intros fmt a str w Hs.
  assert (Hz : zlength str <= 255) by (unfold zlength; lia).
  assert (K : (fmt = 0 \/ fmt = 1 \/ fmt = 2 \/ fmt = 3 \/ fmt = 4 \/ fmt = 5 \/ fmt = 6 \/ fmt = 7 \/ 8 <= fmt)%N) by lia.
  destruct K as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | K]]]]]]]].
  - exact (cap_0 a str w Hz).
  - exact (cap_1 a str w Hz).
  - exact (cap_2 a str w Hz).
  - exact (cap_3 a str w Hz).
  - exact (cap_4 a str w Hz).
  - exact (cap_5 a str w Hz).
  - exact (cap_6 a str w).
  - exact (cap_7 a str w Hz).
  - destruct (pf_default fmt K) as [E1 E2]. rewrite E1, E2. exact (cap_8 a str w Hz).
Qed.

 
Lemma gz_printf_arm_cap : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGrowArmsS.gz_printf_arm_cap_stmt.
Proof. intros fmt a str w _ Hs _. exact (gz_printf_cap_any fmt a str w Hs). Qed.
