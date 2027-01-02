(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2 Printf_sn2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzErrorS StrError GzRunS GzRunFacts GzErrorRun
  SysState GzWriteRun GzCompRunPf GzPrintf_m GzPrintfRun GzGrowS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzVprintfRunW6 GzCompRunCPf GzCompFrame GzGrowW_proof.
Import ListNotations.
Open Scope Z_scope.

Module PM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module PM2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model2.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
Module PAS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.

Ltac pp_if H := match type of H with context [if ?b then _ else _] => destruct b end.

Lemma pp_bl_app : forall l1 l2, WM.byte_list l1 -> WM.byte_list l2 -> WM.byte_list (l1 ++ l2).
Proof. intros l1 l2 A B. apply Forall_app. split; assumption. Qed.

Lemma pp_bl_concat : forall ps, Forall WM.byte_list ps -> WM.byte_list (concat ps).
Proof. induction 1; cbn; [constructor | apply pp_bl_app; assumption]. Qed.

Lemma pp_bl_firstn : forall n l, WM.byte_list l -> WM.byte_list (firstn n l).
Proof.
  intros n l H. unfold WM.byte_list in *. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. exact (proj1 H).
Qed.

Lemma pp_bl_repeat : forall c n, 0 <= c < 256 -> WM.byte_list (repeat c n).
Proof. intros c n H. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst. exact H. Qed.

Lemma pp_zrepeat : forall c n, 0 <= c < 256 -> WM.byte_list (Prelim.zrepeat c n).
Proof. intros c n H. unfold Prelim.zrepeat. apply pp_bl_repeat. exact H. Qed.

Lemma pp_pad : forall c w l fl ps, 0 <= c < 256 -> PM.pad_pieces c w l fl = Some ps -> Forall WM.byte_list ps.
Proof.
  intros c w l fl ps Hc H. unfold PM.pad_pieces in H.
  pp_if H; [injection H as <-; constructor |].
  pp_if H; [discriminate | injection H as <-].
  constructor; [apply pp_zrepeat; exact Hc | constructor].
Qed.

Lemma pp_tail : forall cnt fl w p pre body ps c', WM.byte_list pre -> WM.byte_list body ->
  PM.tail_pieces cnt fl w p pre body = Some (ps, c') -> Forall WM.byte_list ps.
Proof.
  intros cnt fl w p pre body ps c' Hp Hb H. unfold PM.tail_pieces in H. cbv zeta in H.
  pp_if H; [discriminate |]. pp_if H; [discriminate |].
  repeat match type of H with
  | context [match PM.pad_pieces ?c ?w0 ?l0 ?f with _ => _ end] =>
      let E := fresh "E" in destruct (PM.pad_pieces c w0 l0 f) as [?q|] eqn:E; [| discriminate]
  end.
  injection H as <- _.
  repeat first [ assumption | apply Forall_nil | apply Forall_cons | (apply Forall_app; split)
               | (eapply pp_pad; [| eassumption]; lia) ].
Qed.

Lemma pp_int : forall cnt fl w p xp argi pre body ps c', WM.byte_list pre -> WM.byte_list body ->
  PM.int_pieces cnt fl w p xp argi pre body = Some (ps, c') -> Forall WM.byte_list ps.
Proof.
  intros cnt fl w p xp argi pre body ps c' Hp Hb H. unfold PM.int_pieces in H. cbv zeta in H.
  repeat pp_if H; try discriminate;
    (eapply pp_tail; [| | exact H]; [exact Hp | first [exact Hb | constructor]]).
Qed.

Lemma pp_digits : forall fuel base dig x acc, 0 < base -> (forall v, 0 <= v < base -> 0 <= dig v < 256) ->
  WM.byte_list acc -> WM.byte_list (PM.digits_aux fuel base dig x acc).
Proof.
  induction fuel as [|f IH]; intros base dig x acc Hb Hd Ha; cbn [PM.digits_aux]; [exact Ha |].
  destruct (x =? 0); [exact Ha |].
  apply IH; [exact Hb | exact Hd |]. constructor; [apply Hd; apply Z.mod_pos_bound; exact Hb | exact Ha].
Qed.

Lemma pp_log2_small : forall a, 0 <= a < 256 -> Z.log2 a < 8.
Proof.
  intros a Ha. destruct (Z.eq_dec a 0) as [-> | N0]; [cbn; lia |].
  apply Z.log2_lt_pow2; [lia | change (2 ^ 8) with 256; lia].
Qed.

Lemma pp_lor : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lor a b < 256.
Proof.
  intros a b Ha Hb. assert (L : 0 <= Z.lor a b) by (apply Z.lor_nonneg; lia). split; [exact L |].
  destruct (Z.eq_dec (Z.lor a b) 0) as [E | E]; [lia |].
  change 256 with (2 ^ 8). apply Z.log2_lt_pow2; [lia |].
  rewrite Z.log2_lor by lia. pose proof (pp_log2_small a Ha). pose proof (pp_log2_small b Hb). lia.
Qed.

Lemma pp_land : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.land a b < 256.
Proof.
  intros a b Ha Hb. assert (L : 0 <= Z.land a b) by (apply Z.land_nonneg; lia). split; [exact L |].
  destruct (Z.eq_dec (Z.land a b) 0) as [E | E]; [lia |].
  change 256 with (2 ^ 8). apply Z.log2_lt_pow2; [lia |].
  pose proof (Z.log2_land a b (proj1 Ha) (proj1 Hb)). pose proof (pp_log2_small a Ha). lia.
Qed.

Lemma pp_land32 : forall t, 0 <= Z.land t 32 < 256.
Proof.
  intros t. assert (E : Z.land t 32 = Z.land (Z.land t (Z.ones 8)) 32).
  { rewrite <- Z.land_assoc. reflexivity. }
  rewrite E, Z.land_ones by lia. apply pp_land; [apply Z.mod_pos_bound; lia | lia].
Qed.

Lemma pp_hexdig : forall lower v, 0 <= lower < 256 -> 0 <= v < 16 ->
  0 <= Z.lor (Prelim.znth PM.XDIGITS v) lower < 256.
Proof.
  intros lower v Hl Hv. apply pp_lor; [| exact Hl].
  assert (H16 : v = 0 \/ v = 1 \/ v = 2 \/ v = 3 \/ v = 4 \/ v = 5 \/ v = 6 \/ v = 7 \/ v = 8 \/ v = 9 \/ v = 10 \/
                v = 11 \/ v = 12 \/ v = 13 \/ v = 14 \/ v = 15) by lia.
  repeat destruct H16 as [-> | H16]; try subst v;
    match goal with |- context [Prelim.znth ?l ?i] =>
      let x := eval vm_compute in (Prelim.znth l i) in change (Prelim.znth l i) with x end; lia.
Qed.

Lemma pp_dec : forall x, WM.byte_list (PM.dec_digits x).
Proof. intros x. unfold PM.dec_digits. apply pp_digits; [lia | intros v Hv; lia | constructor]. Qed.

Lemma pp_oct : forall x, WM.byte_list (PM2.oct_digits x).
Proof. intros x. unfold PM2.oct_digits. apply pp_digits; [lia | intros v Hv; lia | constructor]. Qed.

Lemma pp_hex : forall t x, WM.byte_list (PM.hex_digits (Z.land t 32) x).
Proof.
  intros t x. unfold PM.hex_digits. apply pp_digits; [lia | intros v Hv; apply pp_hexdig; [apply pp_land32 | lia] |].
  constructor.
Qed.

Definition pp_argok (a : PM.parg) : Prop := match a with PM.PA_s s => WM.byte_list s | _ => True end.

Lemma pp_conv : forall cnt d a ps c', pp_argok a -> PM.conv_pieces cnt d a = Some (ps, c') -> Forall WM.byte_list ps.
Proof.
  intros cnt d a ps c' Ha H. unfold PM.conv_pieces in H.
  set (fl0 := if (Z.land (PM.d_fl d) FmtFp.LEFT_ADJ =? 0) then PM.d_fl d
              else Z.land (PM.d_fl d) (Z.lnot FmtFp.ZERO_PAD)) in H.
  cbv zeta in H.
  destruct a; cbn [pp_argok] in Ha; cbv beta iota in H; try discriminate;
    repeat (pp_if H; cbv beta iota in H; try discriminate); try discriminate;
    match type of H with
    | PM.tail_pieces _ _ _ _ _ _ = _ =>
        eapply pp_tail; [| | exact H]; [exact (Forall_nil _) | apply pp_bl_firstn; exact Ha]
    | PM.int_pieces _ _ _ _ _ _ _ _ = _ =>
        eapply pp_int; [| | exact H];
          [ unfold WM.byte_list; repeat constructor; lia
          | match goal with
            | |- WM.byte_list (PM.dec_digits _) => apply pp_dec
            | |- WM.byte_list (PM.hex_digits _ _) => apply pp_hex
            end ]
    end.
Qed.

Lemma pp_conv2 : forall cnt d a ps c', pp_argok a -> PM2.conv_pieces2 cnt d a = Some (ps, c') -> Forall WM.byte_list ps.
Proof.
  intros cnt d a ps c' Ha H. unfold PM2.conv_pieces2 in H.
  set (fl0 := if (Z.land (PM.d_fl d) FmtFp.LEFT_ADJ =? 0) then PM.d_fl d
              else Z.land (PM.d_fl d) (Z.lnot FmtFp.ZERO_PAD)) in H.
  cbv zeta in H.
  destruct (PM.d_t d =? 99); cbv beta iota in H.
  - destruct a; cbv beta iota in H; try discriminate.
    destruct (negb (PM.d_ty d =? PM.T_INT)); cbv beta iota in H; [discriminate |].
    eapply pp_tail; [| | exact H]; [constructor |]. constructor; [apply Z.mod_pos_bound; lia | constructor].
  - destruct (PM.d_t d =? 111); cbv beta iota in H; [| exact (pp_conv _ _ _ _ _ Ha H)].
    destruct a; cbv beta iota in H; try discriminate; repeat (pp_if H; cbv beta iota in H); try discriminate;
      (eapply pp_int; [| | exact H]; [constructor | apply pp_oct]).
Qed.

 
Lemma pp_default : forall fmt, (8 <= fmt)%N ->
  PAS.pf_fmt fmt = PAS.pf_fmt 8 /\ (forall a s w, PAS.pf_args fmt a s w = PAS.pf_args 8 a s w).
Proof.
  intros fmt H. destruct fmt as [|p]; [lia |].
  do 3 (try destruct p as [p|p|]); try lia; (split; [reflexivity | intros; reflexivity]).
Qed.

Ltac pp_loop H :=
  repeat match type of H with
  | context [match PM.conv_pieces ?c ?d ?x with _ => _ end] =>
      let E := fresh "C" in destruct (PM.conv_pieces c d x) as [[?ps ?cn]|] eqn:E;
      cbv beta iota in H; try discriminate
  | context [match PM2.conv_pieces2 ?c ?d ?x with _ => _ end] =>
      let E := fresh "C" in destruct (PM2.conv_pieces2 c d x) as [[?ps ?cn]|] eqn:E;
      cbv beta iota in H; try discriminate
  | context [if ?b then _ else _] => destruct b; cbv beta iota in H; try discriminate
  end.

Ltac pp_close Hs :=
  repeat match goal with
  | C : PM.conv_pieces _ _ ?x = Some (?p, _) |- _ =>
      let F := fresh "F" in
      assert (F : Forall WM.byte_list p)
        by (eapply pp_conv; [| exact C]; cbn [pp_argok]; first [exact I | assumption]);
      clear C
  | C : PM2.conv_pieces2 _ _ ?x = Some (?p, _) |- _ =>
      let F := fresh "F" in
      assert (F : Forall WM.byte_list p)
        by (eapply pp_conv2; [| exact C]; cbn [pp_argok]; first [exact I | assumption]);
      clear C
  end;
  repeat first [ assumption | apply Forall_nil | apply Forall_cons | (apply Forall_app; split) ];
  try (unfold WM.byte_list; repeat constructor; lia).

 
Ltac pp_isb v := match v with true => idtac | false => idtac end.
Ltac pp_isz v := match v with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.



Ltac pp_gen H :=
  repeat match type of H with
  | context [PM.PA_i ?x] => assert_fails (is_var x); let v := fresh "v" in set (v := x) in H; clearbody v
  | context [PM.PA_u ?x] => assert_fails (is_var x); let v := fresh "v" in set (v := x) in H; clearbody v
  | context [PM.PA_li ?x] => assert_fails (is_var x); let v := fresh "v" in set (v := x) in H; clearbody v
  | context [PM.PA_lu ?x] => assert_fails (is_var x); let v := fresh "v" in set (v := x) in H; clearbody v
  end.

 
Lemma pp_loop2_step : forall f s args cnt, PM2.printf_pieces_loop2 (S f) s args cnt =
  match s with
  | nil => None
  | c :: _ =>
      if c =? 0 then Some (nil, cnt) else
      let lit := PM.lit_run s in
      let l0 := Prelim.zlength lit in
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

 
Ltac pp_clear_all := repeat match goal with Hc : _ |- _ => clear Hc end.
Ltac pp_closed t := assert_succeeds (let T := type of t in assert (T) by (pp_clear_all; exact t)).




Ltac pp_run H :=
  repeat (first
    [ match type of H with context [length ?s] =>
        let v := eval vm_compute in (length s) in progress change (length s) with v in H end
    | match type of H with context [PM.lit_run ?s] =>
        let v := eval vm_compute in (PM.lit_run s) in progress change (PM.lit_run s) with v in H end
    | match type of H with context [skipn ?n ?s] =>
        let v := eval vm_compute in (skipn n s) in progress change (skipn n s) with v in H end
    | match type of H with context [Prelim.zlength ?s] =>
        let v := eval vm_compute in (Prelim.zlength s) in progress change (Prelim.zlength s) with v in H end
    | match type of H with context [PM.parse_dir ?s] =>
        let v := eval vm_compute in (PM.parse_dir s) in progress change (PM.parse_dir s) with v in H end
    | match type of H with context [PM2.parse_dir_new ?s] =>
        let v := eval vm_compute in (PM2.parse_dir_new s) in progress change (PM2.parse_dir_new s) with v in H end
    | match type of H with context [Z.eqb ?x ?y] =>
        pp_closed x; pp_closed y;
        let v := eval vm_compute in (Z.eqb x y) in pp_isb v; change (Z.eqb x y) with v in H end
    | match type of H with context [Z.ltb ?x ?y] =>
        pp_closed x; pp_closed y;
        let v := eval vm_compute in (Z.ltb x y) in pp_isb v; change (Z.ltb x y) with v in H end
    | match type of H with context [Z.sub ?x ?y] =>
        pp_closed x; pp_closed y;
        let v := eval vm_compute in (Z.sub x y) in pp_isz v; change (Z.sub x y) with v in H end
    | match type of H with context [Z.add ?x ?y] =>
        pp_closed x; pp_closed y;
        let v := eval vm_compute in (Z.add x y) in pp_isz v; change (Z.add x y) with v in H end
    | progress (cbv beta iota zeta delta [negb andb orb] in H)
    | match type of H with context [match PM.conv_pieces ?c ?d ?x with _ => _ end] =>
        let E := fresh "C" in destruct (PM.conv_pieces c d x) as [[?ps ?cn]|] eqn:E;
        cbv beta iota in H; try discriminate end
    | match type of H with context [match PM2.conv_pieces2 ?c ?d ?x with _ => _ end] =>
        let E := fresh "C" in destruct (PM2.conv_pieces2 c d x) as [[?ps ?cn]|] eqn:E;
        cbv beta iota in H; try discriminate end
    | match type of H with context [if ?b then _ else _] =>
        pp_closed b;
        let v := eval vm_compute in b in pp_isb v; change b with v in H; cbv beta iota in H end
    | match type of H with context [if ?b then _ else _] =>
        destruct b; cbv beta iota in H; try discriminate end
    | match type of H with context [PM2.printf_pieces_loop2 (S ?f) ?s ?a ?c] =>
        rewrite (pp_loop2_step f s a c) in H end ]).


Ltac pp_case H Hs :=
  match type of H with context [PAS.pf_fmt ?k] =>
    let f := eval vm_compute in (PAS.pf_fmt k) in change (PAS.pf_fmt k) with f in H end;
  unfold PM2.printf_pieces2, PAS.pf_args in H; cbv beta iota in H; pp_gen H;
  pp_run H; injection H as <- _; pp_close Hs.

Lemma pp_fmt6 : forall w t ps r, WM.byte_list t ->
  PM2.printf_pieces2 (PAS.pf_fmt 6) [PM.PA_i w; PM.PA_s t] = Some (ps, r) -> Forall WM.byte_list ps.
Proof.
  intros w t ps r Ht H.
  let f := eval vm_compute in (PAS.pf_fmt 6) in change (PAS.pf_fmt 6) with f in H.
  unfold PM2.printf_pieces2 in H. cbn -[PM.conv_pieces PM2.conv_pieces2] in H.
  repeat (match type of H with
          | context [PM.flag_bit ?c] =>
              let v := eval vm_compute in (PM.flag_bit c) in change (PM.flag_bit c) with v in H
          | context [PM.getint ?s ?n] =>
              let v := eval vm_compute in (PM.getint s n) in change (PM.getint s n) with v in H
          end; cbn -[PM.conv_pieces PM2.conv_pieces2] in H).
  pp_loop H; injection H as <- _; pp_close Ht.
Qed.

Lemma pp_case6 : forall a s w ps r,
  PM2.printf_pieces2 (PAS.pf_fmt 6) (PAS.pf_args 6 a s w) = Some (ps, r) -> Forall WM.byte_list ps.
Proof.
  intros a s w ps r H.
  assert (EA : PAS.pf_args 6 a s w = [PM.PA_i w; PM.PA_s (repeat 65 (Z.to_nat PAS.ASTR_MAX))])
                by reflexivity.
  rewrite EA in H.
  assert (HB : WM.byte_list (repeat 65 (Z.to_nat PAS.ASTR_MAX))) by (apply pp_bl_repeat; lia).
  exact (pp_fmt6 w _ ps r HB H).
Qed.


 
Lemma pp_f0 : forall a s w ps r, WM.byte_list s ->
  PM2.printf_pieces2 (PAS.pf_fmt 0) (PAS.pf_args 0 a s w) = Some (ps, r) -> Forall WM.byte_list ps.
Proof. intros a s w ps r Hs H. pp_case H Hs. Qed.
Lemma pp_f1 : forall a s w ps r, WM.byte_list s ->
  PM2.printf_pieces2 (PAS.pf_fmt 1) (PAS.pf_args 1 a s w) = Some (ps, r) -> Forall WM.byte_list ps.
Proof. intros a s w ps r Hs H. pp_case H Hs. Qed.
Lemma pp_f2 : forall a s w ps r, WM.byte_list s ->
  PM2.printf_pieces2 (PAS.pf_fmt 2) (PAS.pf_args 2 a s w) = Some (ps, r) -> Forall WM.byte_list ps.
Proof. intros a s w ps r Hs H. pp_case H Hs. Qed.
Lemma pp_f3 : forall a s w ps r, WM.byte_list s ->
  PM2.printf_pieces2 (PAS.pf_fmt 3) (PAS.pf_args 3 a s w) = Some (ps, r) -> Forall WM.byte_list ps.
Proof. intros a s w ps r Hs H. pp_case H Hs. Qed.
Lemma pp_f4 : forall a s w ps r, WM.byte_list s ->
  PM2.printf_pieces2 (PAS.pf_fmt 4) (PAS.pf_args 4 a s w) = Some (ps, r) -> Forall WM.byte_list ps.
Proof. intros a s w ps r Hs H. pp_case H Hs. Qed.
Lemma pp_f5 : forall a s w ps r, WM.byte_list s ->
  PM2.printf_pieces2 (PAS.pf_fmt 5) (PAS.pf_args 5 a s w) = Some (ps, r) -> Forall WM.byte_list ps.
Proof. intros a s w ps r Hs H. pp_case H Hs. Qed.
Lemma pp_f7 : forall a s w ps r, WM.byte_list s ->
  PM2.printf_pieces2 (PAS.pf_fmt 7) (PAS.pf_args 7 a s w) = Some (ps, r) -> Forall WM.byte_list ps.
Proof. intros a s w ps r Hs H. pp_case H Hs. Qed.
Lemma pp_f8 : forall a s w ps r, WM.byte_list s ->
  PM2.printf_pieces2 (PAS.pf_fmt 8) (PAS.pf_args 8 a s w) = Some (ps, r) -> Forall WM.byte_list ps.
Proof. intros a s w ps r Hs H. pp_case H Hs. Qed.

Lemma pp_op48 : forall fmt a s w ps r, WM.byte_list s ->
  PM2.printf_pieces2 (PAS.pf_fmt fmt) (PAS.pf_args fmt a s w) = Some (ps, r) -> WM.byte_list (concat ps).
Proof.
  intros fmt a s w ps r Hs H. apply pp_bl_concat.
  assert (K : (fmt = 0 \/ fmt = 1 \/ fmt = 2 \/ fmt = 3 \/ fmt = 4 \/ fmt = 5 \/ fmt = 6 \/ fmt = 7 \/ 8 <= fmt)%N) by lia.
  destruct K as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | K]]]]]]]].
  - exact (pp_f0 a s w ps r Hs H).
  - exact (pp_f1 a s w ps r Hs H).
  - exact (pp_f2 a s w ps r Hs H).
  - exact (pp_f3 a s w ps r Hs H).
  - exact (pp_f4 a s w ps r Hs H).
  - exact (pp_f5 a s w ps r Hs H).
  -  
    exact (pp_case6 a s w ps r H).
  - exact (pp_f7 a s w ps r Hs H).
  - destruct (pp_default fmt K) as [E1 E2]. rewrite E1, E2 in H. exact (pp_f8 a s w ps r Hs H).
Qed.

 
 

Import GzStateS.

Module VWF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module VWW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module VWE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzErrorRun.
Module VW6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzVprintfRunW6.
Module GCR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.
Module GPM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.

 
Lemma pr_wok_bounds : forall g, VWW.gz_wokw g -> gz_size g <> 0 ->
  (forall a, gz_next_in g = GpAt a -> a = 0 /\ gz_avail_in g = 0)
  /\ (forall q, gz_next_in g = GpBuf q -> 0 < gz_avail_in g -> 0 <= q /\ q + gz_avail_in g <= gz_size g)
  /\ 0 <= gz_avail_in g <= gz_size g.
Proof.
  intros g [(MD & W8 & W2 & DR & SK & AG & RS & FN & Z0 & ZN) _] NZ.
  destruct (ZN NZ) as (E1 & E2 & E3 & E4 & E5).
  destruct E3 as [(A0 & [NX | (q & NX & Q)]) | (q & NX & Q0 & AP & QA)].
  - split; [intros a E; rewrite NX in E; injection E as <-; split; [reflexivity | exact A0] |].
    split; [intros q E; rewrite NX in E; discriminate E | lia].
  - split; [intros a E; rewrite NX in E; discriminate E |].
    split; [intros q' _ AP; lia | lia].
  - split; [intros a E; rewrite NX in E; discriminate E |].
    split; [intros q' E _; rewrite NX in E; injection E as <-; split; lia | lia].
Qed.

 
Lemma pr_wokwc_setin : forall g b s s', VWW.gz_wokwc g -> gz_size g <> 0 -> gz_in g = Some (b, s) ->
  length s' = length s -> WM.byte_list s' -> VWW.gz_wokwc (gz_set_in (Some (b, s')) g).
Proof.
  intros g b s s' [[HM [W1 [W2 [W3 [W4 [W5 [W6 [W7 [S0 S1]]]]]]]]] WX] Hs Hin Ls BL. split; [| exact WX].
  refine (conj HM (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 (conj W7 (conj _ _))))))))).
  - intros E. exfalso. exact (Hs E).
  - intros _. destruct (S1 Hs) as (E1 & (b0 & bs0 & Hin0 & Hl0 & Hb0) & E3 & E4 & E5).
    rewrite Hin in Hin0. injection Hin0 as <- <-.
    split; [exact E1 |].
    split; [exists b, s'; split; [reflexivity | split; [unfold WM.zlen in *; rewrite Ls; exact Hl0 | exact BL]] |].
    split; [exact E3 | split; [exact E4 | exact E5]].
Qed.

 
Lemma pr_splice_len : forall l off src, 0 <= off -> (Z.to_nat off + length src <= length l)%nat ->
  length (GPM.gzv_splice l off src) = length l.
Proof. intros l off src O0 L. unfold GPM.gzv_splice. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

Lemma pr_splice_bl : forall l off src, WM.byte_list l -> WM.byte_list src -> WM.byte_list (GPM.gzv_splice l off src).
Proof.
  intros l off src Hl Hs. unfold GPM.gzv_splice. apply pp_bl_app; [apply VW6.vw_forall_firstn; exact Hl |].
  apply pp_bl_app; [exact Hs | apply VW6.vw_forall_skipn; exact Hl].
Qed.

Lemma pr_wrel_perm : forall g p k k', VWW.wrel g p k -> Permutation k k' -> VWW.wrel g p k'.
Proof.
  intros g p k k' (W & P & S & E) Pk. split; [exact W |]. split; [eapply perm_trans; [exact P | exact Pk] |].
  split; [exact S | exact E].
Qed.

 
Definition pr_wpost (g : gzst) (p : Z * gzst) (kept : list N) : Prop :=
  VWW.wrel g p kept /\ gz_have (snd p) = gz_have g.

Definition pr_post (g : gzst) (p : Z * gzst) (kept : list N) : Prop :=
  (gz_mode g = GZ_WRITE -> VWW.wrel g p kept)
  /\ (gz_mode g <> GZ_WRITE -> p = (GPM.Z_STREAM_ERROR, g) /\ Permutation (gz_blks g) kept)
  /\ gz_have (snd p) = gz_have g.

Lemma pr_post_w : forall g p kept, gz_mode g = GZ_WRITE -> pr_wpost g p kept -> pr_post g p kept.
Proof.
  intros g p kept MW (WR & HV). split; [intros _; exact WR |].
  split; [intros NW; exfalso; exact (NW MW) | exact HV].
Qed.

Lemma pr_ret : forall g gk kept a, VWW.gz_wokw gk -> Permutation (gz_blks gk) kept -> gz_self gk = gz_self g ->
  gz_s32 (gz_err gk) -> gz_have gk = gz_have g -> pr_wpost g (a, gk) kept.
Proof.
  intros g gk kept a W P S E H. split; [| exact H].
  split; [exact W |]. split; [exact P |]. split; [exact S | intros _; exact E].
Qed.

 
Lemma pr_last : forall g g5 out r kept q,
  VWW.gz_wokwc g5 -> gz_size g5 <> 0 -> gz_next_in g5 = GpBuf q -> 0 <= q -> 0 <= gz_avail_in g5 ->
  q + gz_avail_in g5 <= gz_size g5 ->
  Permutation (gz_blks g5) kept -> gz_self g5 = gz_self g -> gz_s32 (gz_err g5) -> gz_have g5 = gz_have g ->
  WM.byte_list out ->
  VWF.gz_runL 2 2 ZHooksD.G0 (fun hk =>
    let off := GPM.gzv_off (gz_next_in g5) + gz_avail_in g5 in
    let n := gz_size g5 in
    let bs1 := GPM.gzv_splice (GPM.gzv_inb g5) (off + n - 1) [0] in
    let k := Z.min r (n - 1) in
    let bs2 := GPM.gzv_splice bs1 off (firstn (Z.to_nat k) out ++ [0]) in
    let g6 := GPM.gzv_set_inb bs2 g5 in
    if (r =? 0) || (r <? 0) || (n <=? r) || negb (nth (Z.to_nat (off + n - 1)) bs2 0 =? 0)
    then ZIface.sret (0, g6) else GPM.gzv_tail hk g6 r) kept (pr_wpost g).
Proof.
  intros g g5 out r kept q W5 NZ NX Q0 A0 QA P5 SF5 ES5 HV5 BO.
  pose proof W5 as [[_ [_ [_ [_ [_ [_ [_ [_ [_ S1]]]]]]]]] _].
  destruct (S1 NZ) as (_ & (b & bs & Hin & Hl & Hb) & _ & _ & _).
  pose proof (VW6.vw_wokwc_size g5 W5 NZ) as WS.
  cbv zeta. unfold GPM.gzv_inb, GPM.gzv_set_inb. rewrite Hin, NX. cbv beta iota. cbn [GPM.gzv_off].
  set (bs2 := GPM.gzv_splice (GPM.gzv_splice bs (q + gz_avail_in g5 + gz_size g5 - 1) [0]) (q + gz_avail_in g5)
                (firstn (Z.to_nat (Z.min r (gz_size g5 - 1))) out ++ [0])).
  unfold WM.zlen in Hl.
  assert (L2 : length bs2 = length bs).
  { unfold bs2. rewrite pr_splice_len; [rewrite pr_splice_len; [reflexivity | lia | cbn [length]; lia] | lia |].
    rewrite pr_splice_len by (cbn [length]; lia). rewrite length_app, length_firstn. cbn [length]. lia. }
  assert (BL2 : WM.byte_list bs2).
  { unfold bs2. apply pr_splice_bl; [apply pr_splice_bl; [exact Hb |] |].
    - unfold WM.byte_list. repeat constructor; lia.
    - apply pp_bl_app; [apply VW6.vw_forall_firstn; exact BO | unfold WM.byte_list; repeat constructor; lia]. }
  set (g6 := gz_set_in (Some (b, bs2)) g5).
  pose proof (pr_wokwc_setin g5 b bs bs2 W5 NZ Hin L2 BL2) as W6. fold g6 in W6.
  assert (EB : gz_blks g6 = gz_blks g5).
  { unfold g6, gz_blks. cbn [gz_set_in]. rewrite Hin. reflexivity. }
  match goal with |- context [if ?c then _ else _] => destruct c eqn:GD end.
  - apply VWF.gz_runL_ret; [lia | lia |].
    assert (WW6 : VWW.gz_wokw g6).
    { apply VW6.vw_wokwc_strict; [exact W6 | intros _; split].
      - intros a E. exfalso. change (gz_next_in g6) with (gz_next_in g5) in E. congruence.
      - intros q' E _. change (gz_next_in g6) with (gz_next_in g5) in E. rewrite NX in E. injection E as <-.
        change (gz_avail_in g6) with (gz_avail_in g5). change (gz_size g6) with (gz_size g5). exact QA. }
    apply pr_ret; [exact WW6 | rewrite EB; exact P5 | exact SF5 | exact ES5 | exact HV5].
  - apply Bool.orb_false_iff in GD as [GD GD4]. apply Bool.orb_false_iff in GD as [GD GD3].
    apply Bool.orb_false_iff in GD as [GD1 GD2].
    apply Z.eqb_neq in GD1. apply Z.ltb_ge in GD2. apply Z.leb_gt in GD3.
    assert (TL := VW6.vw_tail_runL GzCompRunCPf.gz_comp_run_bufs_c g6 r q W6 NZ NX Q0 A0 ltac:(lia) GD3 QA
                    ltac:(change (gz_avail_in g6) with (gz_avail_in g5); change (gz_want g6) with (gz_want g5); lia)).
    assert (TL' := VWF.gz_runL_perm 2 2 ZHooksD.G0 _ (gz_blks g6) kept _ ltac:(rewrite EB; exact P5)
                     (fun a k k' Pk (H : VWW.wrel g6 a k /\ _) => conj (pr_wrel_perm _ _ _ _ (proj1 H) Pk) (proj2 H)) TL).
    refine (VWF.gz_runL_weaken 2 2 2 2 _ _ _ _ _ ltac:(lia) ltac:(lia) _ TL').
    intros p k ((Wp & Pp & Sp & Ep) & SK & HV & PO).
    split; [| rewrite HV; exact HV5].
    split; [exact Wp |]. split; [exact Pp |]. split; [rewrite Sp; exact SF5 | intros _; exact (Ep ES5)].
Qed.

 
Lemma pr_run : forall g out r, (gz_mode g = GZ_WRITE -> VWW.gz_wokw g) -> WM.byte_list out ->
  VWF.gz_runL 16 16 ZHooksD.G0 (fun hk => GPM.gzvprintf_x hk g out r) (gz_blks g) (pr_post g).
Proof.
  intros g out r WG BO. unfold GPM.gzvprintf_x.
  destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:REF.
  - apply VWF.gz_runL_ret; [lia | lia |]. split; [| split; [intros _; split; [reflexivity | apply Permutation_refl] | reflexivity]].
    intros MW. pose proof (WG MW) as W. split; [exact W |]. split; [apply Permutation_refl |].
    split; [reflexivity | intros H; exact H].
  - assert (MW : gz_mode g = GZ_WRITE).
    { apply Bool.orb_false_iff in REF. destruct REF as [R1 _]. apply Bool.negb_false_iff, Z.eqb_eq in R1. exact R1. }
    pose proof (WG MW) as W.
    apply (VWF.gz_runL_weaken (0 + (7 + (1 + (1 + 2)))) (0 + (7 + (1 + (1 + 2)))) 16 16 ZHooksD.G0 _ _ (pr_wpost g));
      [lia | lia | intros p kept H; exact (pr_post_w g p kept MW H) |].
    apply (VWF.gz_runL_bind 0 0 (7 + (1 + (1 + 2))) (7 + (1 + (1 + 2))))
      with (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g Z_OK None None); [lia | |].
    { apply VWE.gz_error_none_runL; [exact (proj1 (proj2 W)) | apply Permutation_refl]. }
    intros g1 kept1 (P1 & E1).
    assert (W1 : VWW.gz_wokw g1) by (rewrite E1; apply VW6.vw_error_m_wokw; exact W).
    assert (SF1 : gz_self g1 = gz_self g) by (rewrite E1; apply VW6.vw_error_m_self).
    assert (HV1 : gz_have g1 = gz_have g) by (rewrite E1; apply VW6.vw_error_m_psh).
    assert (ES1 : gz_s32 (gz_err g1)).
    { rewrite E1. destruct (VW6.vw_error_m_err g Z_OK None None) as [-> | ->];
        unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt | apply Z.leb_le | apply Z.ltb_lt]; reflexivity. }
    clear E1. cbv beta.
     
    apply (VWF.gz_runL_bind 7 7 (1 + (1 + 2)) (1 + (1 + 2))) with (R1 := GCR.irel g1); [lia | |].
    { destruct (Z.eqb_spec (gz_size g1) 0) as [SZ | SZ].
      - eapply VWF.gz_runL_perm; [exact P1 | intros a k k' Pk (WR & X); exact (conj (pr_wrel_perm _ _ _ _ WR Pk) X) |].
        apply GCR.init_runL6; [exact W1 | exact SZ].
      - apply VWF.gz_runL_ret; [lia | lia |]. unfold GCR.irel. cbn [fst snd].
        split; [split; [exact W1 | split; [exact P1 | split; [reflexivity | intros H; exact H]]] |].
        split; [right; split; [reflexivity | exact SZ] |]. split; [reflexivity | split; reflexivity]. }
    intros [ri g2] kept2 (WR2 & RS2 & SK2 & PO2 & HV2). cbn [fst snd] in WR2, RS2, SK2, PO2, HV2. cbv beta iota.
    destruct WR2 as (W2 & P2 & SF2 & ES2). cbn [snd] in W2, P2, SF2, ES2.
    destruct (Z.eqb_spec ri (-1)) as [RI | RI].
    { apply VWF.gz_runL_ret; [lia | lia |].
      apply pr_ret; [exact W2 | exact P2 | rewrite SF2; exact SF1 | exact (ES2 ES1) | rewrite HV2; exact HV1]. }
    destruct RS2 as [[RI' _] | [RI0 NZ2]]; [exfalso; exact (RI RI') |]. subst ri.
     
    apply (VWF.gz_runL_bind 1 1 (1 + 2) (1 + 2)) with (R1 := GCR.zrel_pb g2 kept2); [lia | |].
    { destruct (gz_skip g2 =? 0) eqn:SKZ; cbn [negb].
      - apply VWF.gz_runL_ret; [lia | lia |]. unfold GCR.zrel_pb, GCR.zrel. cbn [fst snd].
        split; [| split; [intros PB U; split; [exact PB | split; [exact U | reflexivity]] | reflexivity]].
        split; [exact W2 |]. split; [exact P2 |]. split; [reflexivity |]. split; [reflexivity |].
        split; [intros H; exact H |].
        split; [intros B U; split; [exact B | split; [exact U | reflexivity]] | left; split; reflexivity].
      - unfold GzWrite_m.gz_zero_m. rewrite (proj2 (Z.eqb_neq _ _) NZ2).
        apply (VWF.gz_runL_weaken (0 + 1) (0 + 1) 1 1 ZHooksD.G0 _ _ (GCR.zrel_pb g2 kept2));
          [lia | lia | intros a k H; exact H |].
        apply (VWF.gz_runL_bind 0 0 1 1) with (R1 := fun p k => p = (0, g2) /\ k = kept2); [lia | |].
        { apply VWF.gz_runL_ret; [lia | lia | split; reflexivity]. }
        intros p k (-> & ->). cbv beta iota. change (0 =? -1) with false. cbv iota.
        apply (VWF.gz_runL_of_runLd GCR.ntz 1); [intros a; unfold GCR.ntz; destruct (fst a =? -1); lia |].
        exact (GCR.zero_rest_pb g2 kept2 W2 NZ2 P2). }
    intros [rz g3] kept3 ((W3 & P3 & SF3 & SZ3 & ES3 & _ & _) & _ & HV3). cbn [fst snd] in *. cbv beta iota.
    destruct (Z.eqb_spec rz (-1)) as [RZ | RZ].
    { apply VWF.gz_runL_ret; [lia | lia |].
      apply pr_ret; [exact W3 | exact P3 | rewrite SF3, SF2; exact SF1 | exact (ES3 (ES2 ES1)) | rewrite HV3, HV2; exact HV1]. }
     
    assert (NZ3 : gz_size g3 <> 0) by (rewrite SZ3; exact NZ2).
    destruct (pr_wok_bounds g3 W3 NZ3) as (NUL3 & _ & AV3).
    apply (VWF.gz_runL_bind 1 1 2 2) with (R1 := VW6.vw_post g3); [lia | |].
    { eapply VWF.gz_runL_perm; [exact P3 | intros a k k' Pk (Pa & X); exact (conj (perm_trans Pa Pk) X) |].
      exact (VW6.vw_vacate_runL GzCompRunCPf.gz_comp_run_bufs_c g3 (VWW.gz_wokw_wokwc g3 W3) NZ3 NUL3). }
    intros [v g4] kept4 (P4 & W4c & SF4 & AV4 & V01 & V0 & V1 & SZ4 & ES4 & _ & _ & HV4). cbn [fst snd] in *.
    assert (Ev : v = 0).
    { destruct V01 as [Ev | Ev]; [exact Ev | exfalso]. destruct (V1 Ev) as (_ & L). lia. }
    subst v. destruct (V0 eq_refl) as (NUL4 & BQ4).
    assert (W4 : VWW.gz_wokw g4) by (apply VW6.vw_wokwc_strict; [exact W4c | intros _; split; [exact NUL4 | exact BQ4]]).
    assert (NZ4 : gz_size g4 <> 0) by (rewrite SZ4; exact NZ3).
    assert (SF4' : gz_self g4 = gz_self g) by (rewrite SF4, SF3, SF2; exact SF1).
    assert (ES4' : gz_s32 (gz_err g4)) by exact (ES4 (ES3 (ES2 ES1))).
    assert (HV4' : gz_have g4 = gz_have g) by (rewrite HV4, HV3, HV2; exact HV1).
    destruct (pr_wok_bounds g4 W4 NZ4) as (NUL4' & BQ4' & AV4').
    cbv beta iota.
    destruct (negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0)).
    { apply VWF.gz_runL_ret; [lia | lia |]. apply pr_ret; [exact W4 | exact P4 | exact SF4' | exact ES4' | exact HV4']. }
    change (0 =? 1) with false. rewrite andb_false_r. cbv iota.
    destruct (Z.eqb_spec (gz_avail_in g4) 0) as [A4 | A4].
    + apply (pr_last g (gz_set_next_in (GpBuf 0) g4) out r kept4 0
               (VW6.vw_wokwc_avail0 g4 W4c A4) NZ4 eq_refl ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)
               P4 SF4' ES4' HV4' BO).
    + assert (XQ : exists q4, gz_next_in g4 = GpBuf q4).
      { destruct (gz_next_in g4) as [q4 | a4] eqn:NX4; [exists q4; reflexivity |].
        exfalso. destruct (NUL4' a4 eq_refl) as (_ & A0). exact (A4 A0). }
      destruct XQ as (q4 & NX4). destruct (BQ4' q4 NX4 ltac:(lia)) as (Q4 & QA4).
      apply (pr_last g g4 out r kept4 q4 W4c NZ4 NX4 Q4 ltac:(lia) QA4 P4 SF4' ES4' HV4' BO).
Qed.

 
Lemma pr_runP : forall g fmt a str wc, (gz_mode g = GZ_WRITE -> VWW.gz_wokw g) -> WM.byte_list str ->
  VWF.gz_runL 16 16 ZHooksD.G0
    (fun hk => GPM.gzprintf_x hk g (PAS.pf_fmt fmt) (PAS.pf_args fmt a str wc)) (gz_blks g) (pr_post g).
Proof.
  intros g fmt a str wc WG BS. unfold GPM.gzprintf_x.
  destruct (PM2.printf_pieces2 (PAS.pf_fmt fmt) (PAS.pf_args fmt a str wc)) as [[ps r]|] eqn:EP.
  - apply pr_run; [exact WG | exact (pp_op48 fmt a str wc ps r BS EP)].
  - apply pr_run; [exact WG | apply Forall_nil].
Qed.

Theorem gzprintf_run : GzPrintfRun.gzprintf_run_stmt.
Proof.
  intros g fmt a str wc WG BS. apply VWF.gz_runS_of_runL.
  apply (VWF.gz_runL_weaken 16 16 16 16 ZHooksD.G0 _ _ (pr_post g)); [lia | lia | | exact (pr_runP g fmt a str wc WG BS)].
  intros p kept (H1 & H2 & _). split; [exact H1 | exact H2].
Qed.

Theorem gzprintf_run_h : forall g fmt a str wc,
  (gz_mode g = GZ_WRITE -> VWW.gz_wokw g) -> WM.byte_list str ->
  GzRunS.gz_runS 16 16 ZHooksD.G0
    (fun hk => GPM.gzprintf_x hk g (PAS.pf_fmt fmt) (PAS.pf_args fmt a str wc)) (gz_blks g)
    (fun r _ => gz_have (snd r) = gz_have g).
Proof.
  intros g fmt a str wc WG BS. apply VWF.gz_runS_of_runL.
  apply (VWF.gz_runL_weaken 16 16 16 16 ZHooksD.G0 _ _ (pr_post g)); [lia | lia | | exact (pr_runP g fmt a str wc WG BS)].
  intros p kept (_ & _ & H3). exact H3.
Qed.

 



Module FRM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompFrame.
Module GGW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzGrowW_proof.

 
Lemma pg_vacate_fr : forall {G : Type} (hk : ZHooksS.gzhooks G) g s p s',
  GPM.vacate_x hk g s = Prog.MRet (p, s') -> FRM.gz_frame g (snd p).
Proof.
  intros G hk g s p s' H. unfold GPM.vacate_x in H.
  destruct (gz_next_in g) as [q | a]; cbv iota in H.
  - destruct (q + gz_avail_in g <=? gz_size g); cbv iota in H.
    + apply FRM.sret_ret in H as (-> & _). apply FRM.fr_refl.
    + apply FRM.sbind_ret in H as (p1 & s1 & E1 & H).
      pose proof (FRM.gz_comp_x_frame_h hk _ g [] 0 s p1 s1 E1) as F1.
      destruct p1 as [[r1 g1] e1]. cbn [fst snd] in F1. cbv beta iota zeta in H.
      eapply FRM.fr_trans; [exact F1 |].
      destruct (gz_avail_in g1 =? 0); cbv iota in H; apply FRM.sret_ret in H as (-> & _); cbn [snd];
        unfold GPM.gzv_set_inb; [| destruct (gz_in g1) as [[b0 s0] |]]; FRM.frs.
  - apply FRM.sret_ret in H as (-> & _). apply FRM.fr_refl.
Qed.

 
Lemma pg_tail : forall {G : Type} (hk : ZHooksS.gzhooks G) g r s p s',
  GPM.gzv_tail hk g r s = Prog.MRet (p, s') ->
  gz_skip (snd p) = gz_skip g /\ gz_have (snd p) = gz_have g
  /\ (gz_pos (snd p) = SysState.s64 (gz_pos g + r) \/ gz_pos (snd p) = SysState.s64 (gz_pos g)).
Proof.
  intros G hk g r s p s' H. unfold GPM.gzv_tail in H. cbv zeta in H.
  apply FRM.sbind_ret in H as ([v g2] & s2 & E2 & H).
  pose proof (pg_vacate_fr hk _ s (v, g2) s2 E2) as (PO2 & SK2 & HV2). cbn [snd gz_pos gz_skip gz_have] in PO2, SK2, HV2.
  cbv beta iota in H.
  destruct (v =? 1); cbv iota in H.
  - assert (EP : SysState.s64 (gz_pos g2 - r) = SysState.s64 (gz_pos g)).
    { change (gz_pos (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (SysState.s64 (gz_pos g + r)) in PO2.
      rewrite PO2. apply VW6.vw_s64_undo. }
    match type of H with context [if ?c then _ else _] => destruct c end; cbv iota in H.
    + unfold GPM.gzv_stall in H. apply FRM.sbind_ret in H as (g3 & s3 & E3 & H).
      pose proof (FRM.gz_error_h_frame hk _ _ _ _ _ _ E3) as (PO3 & SK3 & HV3).
      apply FRM.sret_ret in H as (-> & _). cbn [snd].
      rewrite PO3, SK3, HV3. cbn [gz_pos gz_skip gz_have gz_set_pos gz_set_avail_in].
      split; [exact SK2 |]. split; [exact HV2 | right; exact EP].
    + apply FRM.sret_ret in H as (-> & _). cbn [snd gz_pos gz_skip gz_have gz_set_pos gz_set_avail_in].
      split; [exact SK2 |]. split; [exact HV2 | right; exact EP].
  - destruct (negb (gz_err g2 =? Z_OK) && (gz_again g2 =? 0)); cbv iota in H; apply FRM.sret_ret in H as (-> & _);
      cbn [snd]; (split; [exact SK2 | split; [exact HV2 | left; exact PO2]]).
Qed.

 
Lemma pg_gzv : forall g out rr gh p gh', GzGrowS.gz_entry g -> GzBoundS.gz_bndU g ->
  (gz_mode g = GZ_WRITE -> gz_have g = 0) -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GPM.gzvprintf_x (ZHooksS.hooksS ZHooksD.G0) g out rr gh = Prog.MRet (p, gh') -> GzGrowS.grow (Z.max 0 rr) g (snd p).
Proof.
  intros g out rr gh p gh' EN BD H0 SW E. unfold GPM.gzvprintf_x in E.
  destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:REF; cbv iota in E.
  { apply FRM.sret_ret in E as (-> & _). apply (GGW.grow_mono 0); [apply Z.le_max_l | apply GGW.grow_refl]. }
  assert (MW : gz_mode g = GZ_WRITE).
  { apply Bool.orb_false_iff in REF. destruct REF as [R1 _]. apply Bool.negb_false_iff, Z.eqb_eq in R1. exact R1. }
  pose proof (GGW.entry_wokw g EN MW) as W.
  apply FRM.sbind_ret in E as (g1 & gh1 & E1 & E).
  destruct (GGW.err_none_step g gh g1 gh1 W SW E1) as (W1 & SW1 & PO1 & SK1 & HV1).
   
  apply FRM.sbind_ret in E as ([ri g2] & gh2 & E2 & E). cbv beta iota in E.
  assert (ST2 : VWW.gz_wokw g2 /\ SysState.sys_wf (ZHooksS.gs_sys gh2) /\ gz_pos g2 = gz_pos g1
                /\ gz_skip g2 = gz_skip g1 /\ gz_have g2 = gz_have g1 /\ (ri = -1 \/ (ri = 0 /\ gz_size g2 <> 0))).
  { destruct (gz_size g1 =? 0) eqn:SZ; cbv iota in E2.
    - apply Z.eqb_eq in SZ.
      destruct (GGW.runL_at _ _ _ _ _ _ gh1 (ri, g2) gh2 (GCR.init_runL6 g1 W1 SZ) SW1 E2)
        as [SW2 [kept2 ((W2 & _) & RS & SK & PO & HV)]].
      cbn [fst snd] in *. split; [exact W2 |]. split; [exact SW2 |]. split; [exact PO |]. split; [exact SK |].
      split; [exact HV |]. destruct RS as [[RS _] | RS]; [left; exact RS | right; exact RS].
    - apply Z.eqb_neq in SZ. apply FRM.sret_ret in E2 as (E2 & ->). injection E2 as -> ->.
      split; [exact W1 |]. split; [exact SW1 |]. split; [reflexivity |]. split; [reflexivity |].
      split; [reflexivity | right; split; [reflexivity | exact SZ]]. }
  destruct ST2 as (W2 & SW2 & PO2 & SK2 & HV2 & RS2).
  assert (G02 : GzGrowS.grow 0 g g2) by (apply GGW.grow_eq; congruence).
  assert (B2 : GzBoundS.gz_bndU g2) by (apply (GGW.bndU_eq g); [congruence | congruence | congruence | exact BD]).
  assert (U2 : gz_u32 (gz_have g2)) by (rewrite HV2, HV1, (H0 MW); unfold gz_u32; lia).
  destruct (ri =? -1) eqn:RI; cbv iota in E.
  { apply FRM.sret_ret in E as (-> & _). cbn [snd]. apply (GGW.grow_mono 0); [apply Z.le_max_l | exact G02]. }
  apply Z.eqb_neq in RI. destruct RS2 as [RI' | [-> NZ2]]; [exfalso; exact (RI RI') |].
   
  apply FRM.sbind_ret in E as ([rz g3] & gh3 & E3 & E). cbv beta iota in E.
  assert (ST3 : VWW.gz_wokw g3 /\ SysState.sys_wf (ZHooksS.gs_sys gh3) /\ gz_size g3 = gz_size g2
                /\ GzBoundS.gz_bndU g3 /\ gz_u32 (gz_have g3) /\ GzBoundS.gz_sum g3 = GzBoundS.gz_sum g2).
  { destruct (negb (gz_skip g2 =? 0)) eqn:SKZ; cbv iota in E3.
    - unfold GzWrite_m.gz_zero_m in E3. rewrite (proj2 (Z.eqb_neq _ _) NZ2) in E3. cbv iota in E3.
      apply FRM.sbind_ret in E3 as (p0 & s0 & E30 & E3). apply FRM.sret_ret in E30 as (-> & ->). cbv beta iota in E3.
      change (0 =? -1) with false in E3. cbv iota in E3.
      destruct (GGW.runLd_at _ _ _ _ _ _ gh2 (rz, g3) gh3
                  (GCR.zero_rest_pb g2 (gz_blks g2) W2 NZ2 (Permutation_refl _)) SW2 E3)
        as [SW3 [kept3 ((W3 & _ & _ & SZ3 & _ & BN & _) & _ & _)]].
      cbn [snd] in *. destruct (BN B2 U2) as (B3 & U3 & S3).
      split; [exact W3 |]. split; [exact SW3 |]. split; [exact SZ3 |]. split; [exact B3 |]. split; [exact U3 | exact S3].
    - apply FRM.sret_ret in E3 as (E3 & ->). injection E3 as -> ->.
      split; [exact W2 |]. split; [exact SW2 |]. split; [reflexivity |]. split; [exact B2 |]. split; [exact U2 | reflexivity]. }
  destruct ST3 as (W3 & SW3 & SZ3 & B3 & U3 & S3).
  assert (G03 : GzGrowS.grow 0 g g3).
  { intros _. split; [exact (proj1 B3) |]. rewrite S3. unfold GzBoundS.gz_sum in *. rewrite PO2, SK2, HV2, PO1, SK1, HV1. lia. }
  destruct (rz =? -1) eqn:RZ; cbv iota in E.
  { apply FRM.sret_ret in E as (-> & _). cbn [snd]. apply (GGW.grow_mono 0); [apply Z.le_max_l | exact G03]. }
   
  assert (NZ3 : gz_size g3 <> 0) by (rewrite SZ3; exact NZ2).
  destruct (pr_wok_bounds g3 W3 NZ3) as (NUL3 & _ & AV3).
  apply FRM.sbind_ret in E as ([v g4] & gh4 & E4 & E). cbv beta iota in E.
  destruct (GGW.runL_at _ _ _ _ _ _ gh3 (v, g4) gh4
              (VW6.vw_vacate_runL GzCompRunCPf.gz_comp_run_bufs_c g3 (VWW.gz_wokw_wokwc g3 W3) NZ3 NUL3) SW3 E4)
    as [SW4 [kept4 (_ & W4c & _ & AV4 & V01 & V0 & V1 & SZ4 & _ & PO4 & SK4 & HV4)]].
  cbn [fst snd] in *.
  assert (Ev : v = 0).
  { destruct V01 as [Ev | Ev]; [exact Ev | exfalso]. destruct (V1 Ev) as (_ & L). lia. }
  subst v. destruct (V0 eq_refl) as (NUL4 & BQ4).
  assert (W4 : VWW.gz_wokw g4) by (apply VW6.vw_wokwc_strict; [exact W4c | intros _; split; [exact NUL4 | exact BQ4]]).
  assert (G04 : GzGrowS.grow 0 g g4) by exact (GGW.grow_trans 0 0 g g3 g4 G03 (GGW.grow_eq g3 g4 PO4 SK4 HV4)).
  assert (B4 : GzBoundS.gz_bndU g4) by exact (GGW.bndU_eq g3 g4 PO4 SK4 HV4 B3).
  assert (U4 : gz_u32 (gz_have g4)) by (rewrite HV4; exact U3).
  assert (NZ4 : gz_size g4 <> 0) by (rewrite SZ4; exact NZ3).
  assert (SB4 : gz_size g4 <= 4194320).
  { destruct W4 as [(_ & _ & WB & _ & _ & _ & _ & _ & _ & ZN) _]. destruct (ZN NZ4) as (E1' & _). lia. }
  destruct (negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0)); cbv iota in E.
  { apply FRM.sret_ret in E as (-> & _). cbn [snd]. apply (GGW.grow_mono 0); [apply Z.le_max_l | exact G04]. }
  change (0 =? 1) with false in E. rewrite andb_false_r in E. cbv iota zeta in E.
   
  set (g5 := if gz_avail_in g4 =? 0 then gz_set_next_in (GpBuf 0) g4 else g4) in E.
  assert (FR5 : FRM.gz_frame g4 g5 /\ gz_size g5 = gz_size g4).
  { unfold g5. destruct (gz_avail_in g4 =? 0); (split; [FRM.frs | reflexivity]). }
  clearbody g5. destruct FR5 as (FR5 & SZ5).
  match type of E with context [GPM.gzv_set_inb ?bs g5] => set (g6 := GPM.gzv_set_inb bs g5) in E end.
  assert (FR6 : FRM.gz_frame g5 g6 /\ gz_size g6 = gz_size g5).
  { unfold g6, GPM.gzv_set_inb. destruct (gz_in g5) as [[b0 s0] |]; (split; [FRM.frs | reflexivity]). }
  clearbody g6. destruct FR6 as (FR6 & SZ6).
  pose proof (FRM.fr_trans _ _ _ FR5 FR6) as (PO6 & SK6 & HV6).
  match type of E with context [if ?c then _ else _] => destruct c eqn:GD end; cbv iota in E.
  { apply FRM.sret_ret in E as (-> & _). cbn [snd]. apply (GGW.grow_mono 0); [apply Z.le_max_l |].
    exact (GGW.grow_trans 0 0 g g4 g6 G04 (GGW.grow_eq g4 g6 PO6 SK6 HV6)). }
  apply Bool.orb_false_iff in GD as [GD GD4]. apply Bool.orb_false_iff in GD as [GD GD3].
  apply Bool.orb_false_iff in GD as [GD1 GD2].
  apply Z.eqb_neq in GD1. apply Z.ltb_ge in GD2. apply Z.leb_gt in GD3. rewrite SZ5 in GD3.
  destruct (pg_tail _ g6 rr gh4 p gh' E) as (SKp & HVp & POp). clear E GD4.
  intros L. destruct (G04 L) as (L4 & S4).
  destruct B4 as ((LS4 & LP4) & BS4). unfold gz_u32 in U4. unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in *.
  assert (P0 : SysState.s64 (gz_pos g6) = gz_pos g6) by (apply GCR.s64_id; rewrite PO6; lia).
  assert (P1 : SysState.s64 (gz_pos g6 + rr) = gz_pos g6 + rr) by (apply GCR.s64_id; rewrite PO6; lia).
  unfold GzBoundS.gz_lowU. rewrite SKp, HVp, SK6, HV6.
  destruct POp as [POp | POp]; rewrite POp; [rewrite P1 | rewrite P0]; rewrite PO6; split; [split | | split |]; lia.
Qed.

Theorem gzprintf_grow : GzGrowS.gzprintf_grow_stmt.
Proof.
  intros g fmt args gh r gh' EN BD H0 SW E. unfold GPM.gzprintf_x in E. unfold GzGrowS.gzprintf_bound.
  destruct (PM2.printf_pieces2 fmt args) as [[ps rr] |].
  - exact (pg_gzv g (concat ps) rr gh r gh' EN BD H0 SW E).
  - apply (GGW.grow_mono (Z.max 0 (-1))); [lia | exact (pg_gzv g [] (-1) gh r gh' EN BD H0 SW E)].
Qed.
