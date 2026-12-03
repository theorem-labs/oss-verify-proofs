(* unit-d           , M0 inflate / route (A) phase (b): inflate_table of the two models (Z/Inftrees against
   spec/zmodel/Inftrees) gives the same answer at the translated code type. The helpers over shared types are equal
   through the loop lemmas (never by conversion: their loops have literal bounds); it_step is walked in lockstep;
   it_loop by tr_iterZ. *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoop
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrFastA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.
Module ZT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Module ST := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.
Open Scope Z_scope.

Lemma loopZ_id : forall {A} n (step step' : A -> bool * A) a,
  (forall a, step' a = step a) -> SI.loopZ n step' a = ZI.loopZ n step a.
Proof.
  intros A n step step' a H. symmetry. apply (tr_loopZ (fun x : A => x)). intros a0. rewrite H. split; reflexivity.
Qed.

Lemma iterZ_id : forall {A B} n (step step' : A -> A + B) (d d' : A -> B) a,
  (forall a, step' a = step a) -> (forall a, d' a = d a) -> SI.iterZ n step' d' a = ZI.iterZ n step d a.
Proof.
  intros A B n step step' d d' a H HD. symmetry.
  apply (tr_iterZ (fun x : A => x) (fun x : B => x)); [| intros a0; rewrite HD; reflexivity].
  intros a0. rewrite H. destruct (step a0); reflexivity.
Qed.

Lemma forZ_id : forall {A} lo hi (body body' : Z -> A -> A) a,
  (forall i a, body' i a = body i a) -> SI.forZ lo hi body' a = ZI.forZ lo hi body a.
Proof.
  intros A lo hi body body' a H. unfold SI.forZ, ZI.forZ. f_equal. apply loopZ_id.
  intros [i a0]. rewrite H. reflexivity.
Qed.

Definition trCT (t : ZS.codetype) : SS.codetype :=
  match t with ZS.CODES => SS.CODES | ZS.LENS => SS.LENS | ZS.DISTS => SS.DISTS end.

Lemma t_zero_count : forall c, ST.it_zero_count c = ZT.it_zero_count c.
Proof. intros c. apply forZ_id; reflexivity. Qed.
Lemma t_count : forall l o n c, ST.it_count l o n c = ZT.it_count l o n c.
Proof. intros l o n c. apply forZ_id; reflexivity. Qed.
Lemma t_find_max : forall c, ST.it_find_max c = ZT.it_find_max c.
Proof. intros c. apply loopZ_id; reflexivity. Qed.
Lemma t_find_min : forall c m, ST.it_find_min c m = ZT.it_find_min c m.
Proof. intros c m. apply loopZ_id; reflexivity. Qed.
Lemma t_left_check : forall c, ST.it_left_check c = ZT.it_left_check c.
Proof. intros c. apply iterZ_id; intros a0; try destruct a0; reflexivity. Qed.
Lemma t_offs : forall c o, ST.it_offs c o = ZT.it_offs c o.
Proof. intros c o. unfold ST.it_offs, ZT.it_offs. apply forZ_id; reflexivity. Qed.
Lemma t_sort : forall l o n ow, ST.it_sort l o n ow = ZT.it_sort l o n ow.
Proof. intros l o n ow. apply forZ_id; intros i [of w]; reflexivity. Qed.
Lemma t_fill : forall h i hu d n f t, ST.it_fill h i hu d n f t = ZT.it_fill h i hu d n f t.
Proof. intros. unfold ST.it_fill, ZT.it_fill. f_equal; apply loopZ_id; intros [f0 t0]; reflexivity. Qed.
Lemma t_incr_back : forall h l, ST.it_incr_back h l = ZT.it_incr_back h l.
Proof. intros h l. apply loopZ_id; reflexivity. Qed.
Lemma t_subtable_curr : forall c l d m, ST.it_subtable_curr c l d m = ZT.it_subtable_curr c l d m.
Proof. intros. unfold ST.it_subtable_curr, ZT.it_subtable_curr. f_equal; apply loopZ_id; intros [cu lf]; reflexivity. Qed.
Lemma t_match : forall t, ST.it_match (trCT t) = ZT.it_match t. Proof. intros []; reflexivity. Qed.
Lemma t_base : forall t w i, ST.it_base (trCT t) w i = ZT.it_base t w i. Proof. intros []; reflexivity. Qed.
Lemma t_extra : forall t w i, ST.it_extra (trCT t) w i = ZT.it_extra t w i. Proof. intros []; reflexivity. Qed.
Lemma t_not_enough : forall t u, ST.it_not_enough (trCT t) u = ZT.it_not_enough t u. Proof. intros []; reflexivity. Qed.
Lemma t_eqb_codes : forall t, ST.codetype_eqb (trCT t) SS.CODES = ZT.codetype_eqb t ZS.CODES. Proof. intros []; reflexivity. Qed.
Lemma h_code_pack : SS.code_pack = ZS.code_pack. Proof. reflexivity. Qed.
Lemma h_wrap16 : SI.wrap16 = ZI.wrap16. Proof. reflexivity. Qed.
Lemma h_swrap32 : SI.swrap32 = ZI.swrap32. Proof. reflexivity. Qed.
Lemma h_arr_make : forall A, @SI.arr_make A = @ZI.arr_make A. Proof. reflexivity. Qed.
#[global] Hint Rewrite t_zero_count t_count t_find_max t_find_min t_left_check t_offs t_sort t_fill t_incr_back
  t_subtable_curr t_match t_base t_extra t_not_enough t_eqb_codes h_code_pack h_wrap16 h_swrap32 h_arr_make : trt.

(* the same helpers as FUNCTION equalities (closed left sides match syntactically; an applied left side lets rewrite
   unify two different helpers by unfolding their literal-bound loops) *)
Lemma f_zero_count : ST.it_zero_count = ZT.it_zero_count.
Proof. apply functional_extensionality. exact t_zero_count. Qed.
Lemma f_count : ST.it_count = ZT.it_count.
Proof. do 4 (apply functional_extensionality; intro). apply t_count. Qed.
Lemma f_find_max : ST.it_find_max = ZT.it_find_max.
Proof. apply functional_extensionality. exact t_find_max. Qed.
Lemma f_find_min : ST.it_find_min = ZT.it_find_min.
Proof. do 2 (apply functional_extensionality; intro). apply t_find_min. Qed.
Lemma f_left_check : ST.it_left_check = ZT.it_left_check.
Proof. apply functional_extensionality. exact t_left_check. Qed.
Lemma f_offs : ST.it_offs = ZT.it_offs.
Proof. do 2 (apply functional_extensionality; intro). apply t_offs. Qed.
Lemma f_sort : ST.it_sort = ZT.it_sort.
Proof. do 4 (apply functional_extensionality; intro). apply t_sort. Qed.
#[global] Hint Rewrite f_zero_count f_count f_find_max f_find_min f_left_check f_offs f_sort h_code_pack h_wrap16
  h_swrap32 h_arr_make : trtf.

Definition trCtx (x : ZT.ItCtx) : ST.ItCtx :=
  ST.mkItCtx (trCT (ZT.x_ty x)) (ZT.x_lens x) (ZT.x_lens_ofs x) (ZT.x_table x) (ZT.x_root x) (ZT.x_max x) (ZT.x_mask x).
Definition trSt (st : ZT.ItSt) : ST.ItSt :=
  ST.mkItSt (ZT.t_huff st) (ZT.t_sym st) (ZT.t_len st) (ZT.t_next st) (ZT.t_curr st) (ZT.t_drop st) (ZT.t_low st)
            (ZT.t_used st) (ZT.t_min st) (ZT.t_count st) (ZT.t_tbl st) (ZT.t_work st).
Definition trStep (r : ZT.ItStep) : ST.ItStep :=
  match r with ZT.ItCont s => ST.ItCont (trSt s) | ZT.ItBreak s => ST.ItBreak (trSt s) | ZT.ItFail s => ST.ItFail (trSt s) end.

Lemma t_step : forall x st, ST.it_step (trCtx x) (trSt st) = trStep (ZT.it_step x st).
Proof.
  intros [ty lens lo tb rt mx mk] [hu sy ln nx cu dr lw us mn co tl wk].
  cbv beta zeta delta [ST.it_step ZT.it_step trCtx trSt ST.x_ty ST.x_lens ST.x_lens_ofs ST.x_table ST.x_root ST.x_max ST.x_mask
    ZT.x_ty ZT.x_lens ZT.x_lens_ofs ZT.x_table ZT.x_root ZT.x_max ZT.x_mask ST.t_huff ST.t_sym ST.t_len ST.t_next ST.t_curr
    ST.t_drop ST.t_low ST.t_used ST.t_min ST.t_count ST.t_tbl ST.t_work ZT.t_huff ZT.t_sym ZT.t_len ZT.t_next ZT.t_curr
    ZT.t_drop ZT.t_low ZT.t_used ZT.t_min ZT.t_count ZT.t_tbl ZT.t_work].
  cbv iota.
  autorewrite with trt trh.
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end; cbv iota beta).
  all: reflexivity.
Qed.

Definition trLoopR (r : ZT.ItSt + ZT.ItSt) : ST.ItSt + ST.ItSt :=
  match r with inl s => inl (trSt s) | inr s => inr (trSt s) end.

Lemma t_loop : forall x codes st, ST.it_loop (trCtx x) codes (trSt st) = trLoopR (ZT.it_loop x codes st).
Proof.
  intros x codes st. unfold ST.it_loop, ZT.it_loop. symmetry.
  apply (tr_iterZ trSt trLoopR); [| intros s; reflexivity].
  intros s. rewrite t_step. destruct (ZT.it_step x s); reflexivity.
Qed.

Theorem t_inflate_table : forall ty lens lo codes tbl table bits work,
  ST.inflate_table (trCT ty) lens lo codes tbl table bits work = ZT.inflate_table ty lens lo codes tbl table bits work.
Proof.
  intros. unfold ST.inflate_table, ZT.inflate_table. autorewrite with trtf trh. rewrite ?t_not_enough, ?t_eqb_codes.
  destruct (ZT.it_find_max _ =? 0); [reflexivity|].
  destruct (ZT.it_left_check _) as [lft|]; [| reflexivity].
  destruct (_ && _); [reflexivity|].
  destruct (ZT.it_sort _ _ _ _) as [of wk].
  destruct (ZT.it_not_enough _ _); [reflexivity|].
  lazymatch goal with |- context [ST.it_loop ?X codes ?S] =>
    lazymatch goal with |- context [ZT.it_loop ?X0 codes ?S0] =>
      replace (ST.it_loop X codes S) with (ST.it_loop (trCtx X0) codes (trSt S0)) by reflexivity end end.
  rewrite t_loop. destruct (ZT.it_loop _ _ _) as [s|s]; cbn [trLoopR trSt ST.t_huff ST.t_tbl ST.t_next ST.t_len ST.t_drop
    ST.t_used ST.t_work]; autorewrite with trh trt; reflexivity.
Qed.
