(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Fixpoint pulls (k : nat) (w : iw) : iw :=
  match k with O => w | S k' => pulls k' (pull1 w) end.
Lemma pulls_next : forall j w, ir_next (w_r (pulls j w)) = ir_next (w_r w) + Z.of_nat j.
Proof.
  induction j as [|j IH]; intros w; cbn [pulls]; [lia|].
  rewrite IH. unfold pull1. cbn [w_r wset_r ir_next]. lia.
Qed.
Lemma pulls_input : forall j w, ic_input (w_c (pulls j w)) = ic_input (w_c w).
Proof. induction j as [|j IH]; intros w; cbn [pulls]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma pulls_s : forall j w, w_s (pulls j w) = w_s w.
Proof. induction j as [|j IH]; intros w; cbn [pulls]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma pulls_have : forall j w, Z.of_nat j <= ir_have (w_r w) < 2 ^ 32 ->
  ir_have (w_r (pulls j w)) = ir_have (w_r w) - Z.of_nat j.
Proof.
  induction j as [|j IH]; intros w Hj; cbn [pulls]; [lia|].
  rewrite IH; unfold pull1; cbn [w_r wset_r ir_have]; rewrite ?wrap32_id; lia.
Qed.
Lemma pulls_bits : forall j w, 0 <= ir_bits (w_r w) -> ir_bits (w_r w) + 8 * Z.of_nat j < 2 ^ 32 ->
  ir_bits (w_r (pulls j w)) = ir_bits (w_r w) + 8 * Z.of_nat j.
Proof.
  induction j as [|j IH]; intros w H0 Hj; cbn [pulls]; [lia|].
  rewrite IH; unfold pull1; cbn [w_r wset_r ir_bits]; rewrite ?wrap32_id; lia.
Qed.
Lemma pulls_put : forall j w, ir_put (w_r (pulls j w)) = ir_put (w_r w).
Proof. induction j as [|j IH]; intros w; cbn [pulls]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma pulls_left : forall j w, ir_left (w_r (pulls j w)) = ir_left (w_r w).
Proof. induction j as [|j IH]; intros w; cbn [pulls]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma needbits_k_done : forall k n w, n <= ir_bits (w_r w) -> NEEDBITS_k k n w = ARun tt w.
Proof.
  intros [|k] n w Hb; [reflexivity|]. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) n) as [B|B]; [lia|]. reflexivity.
Qed.
Lemma needbits_k_pull : forall k n w, ir_bits (w_r w) < n -> ir_have (w_r w) <> 0 ->
  NEEDBITS_k (S k) n w = NEEDBITS_k k n (pull1 w).
Proof.
  intros k n w Hb Hh. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) n) as [B|B]; [|lia]. cbv beta iota.
  unfold PULLBYTE at 1. cbv zeta. destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [E|E]; [contradiction|].
  reflexivity.
Qed.
Lemma needbits_k_leave : forall k n w, ir_bits (w_r w) < n -> ir_have (w_r w) = 0 ->
  NEEDBITS_k (S k) n w = ALeave w.
Proof.
  intros k n w Hb Hh. cbn [NEEDBITS_k]. cbv beta iota delta [abind gr aret].
  destruct (Z.ltb_spec (ir_bits (w_r w)) n) as [B|B]; [|lia]. cbv beta iota.
  unfold PULLBYTE at 1. cbv zeta. rewrite Hh. reflexivity.
Qed.
Lemma needbits_k_pulls : forall j k n w,
  (forall i, (i < j)%nat -> ir_bits (w_r (pulls i w)) < n /\ ir_have (w_r (pulls i w)) <> 0) ->
  NEEDBITS_k (j + k) n w = NEEDBITS_k k n (pulls j w).
Proof.
  induction j as [|j IH]; intros k n w H; [reflexivity|].
  cbn [Nat.add pulls]. destruct (H 0%nat ltac:(lia)) as [B0 H0]. cbn [pulls] in B0, H0.
  rewrite needbits_k_pull by assumption. apply IH. intros i Hi. apply (H (S i)). lia.
Qed.
Definition erase (w : iw) : iw :=
  wset_c (wset_r w (irset_have (irset_next (w_r w) 0) 0)) (icset_input (w_c w) (arr_of_list [])).
Lemma erase_refill : forall w bs, erase (refill w bs) = erase w.
Proof. reflexivity. Qed.
Lemma erase_pull1 : forall w1 w2, erase w1 = erase w2 ->
  arr_get (ic_input (w_c w1)) (ir_next (w_r w1)) = arr_get (ic_input (w_c w2)) (ir_next (w_r w2)) ->
  erase (pull1 w1) = erase (pull1 w2).
Proof.
  intros [s1 [i1 a1 b1 c1 d1 e1 f1 g1 h1 k1 l1] [n1 v1 p1 q1 o1 t1 x1 y1 z1]]
         [s2 [i2 a2 b2 c2 d2 e2 f2 g2 h2 k2 l2] [n2 v2 p2 q2 o2 t2 x2 y2 z2]] E B.
  unfold erase, pull1 in *. cbn in E, B |- *. injection E as -> -> -> -> -> -> -> -> -> -> -> -> -> -> -> -> -> ->.
  rewrite B. reflexivity.
Qed.
Lemma pulls_erase : forall j w1 w2, erase w1 = erase w2 ->
  (forall i, 0 <= i < Z.of_nat j ->
     arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + i) = arr_get (ic_input (w_c w2)) (ir_next (w_r w2) + i)) ->
  erase (pulls j w1) = erase (pulls j w2).
Proof.
  induction j as [|j IH]; intros w1 w2 E B; cbn [pulls]; [exact E|].
  apply IH.
  - apply erase_pull1; [exact E|]. rewrite <- (Z.add_0_r (ir_next (w_r w1))), <- (Z.add_0_r (ir_next (w_r w2))).
    apply B. lia.
  - intros i Hi. unfold pull1. cbn [w_c w_r wset_r ir_next].
    rewrite <- !Z.add_assoc. apply B. lia.
Qed.
Lemma erase_hold : forall w1 w2, erase w1 = erase w2 -> ir_hold (w_r w1) = ir_hold (w_r w2).
Proof. intros w1 w2 E. exact (f_equal (fun w => ir_hold (w_r w)) E). Qed.
Lemma erase_bits : forall w1 w2, erase w1 = erase w2 -> ir_bits (w_r w1) = ir_bits (w_r w2).
Proof. intros w1 w2 E. exact (f_equal (fun w => ir_bits (w_r w)) E). Qed.
Lemma erase_put : forall w1 w2, erase w1 = erase w2 -> ir_put (w_r w1) = ir_put (w_r w2).
Proof. intros w1 w2 E. exact (f_equal (fun w => ir_put (w_r w)) E). Qed.
Lemma erase_left : forall w1 w2, erase w1 = erase w2 -> ir_left (w_r w1) = ir_left (w_r w2).
Proof. intros w1 w2 E. exact (f_equal (fun w => ir_left (w_r w)) E). Qed.
Lemma erase_ret : forall w1 w2, erase w1 = erase w2 -> ir_ret (w_r w1) = ir_ret (w_r w2).
Proof. intros w1 w2 E. exact (f_equal (fun w => ir_ret (w_r w)) E). Qed.
Lemma erase_s : forall w1 w2, erase w1 = erase w2 -> w_s w1 = w_s w2.
Proof. intros w1 w2 E. exact (f_equal w_s E). Qed.
Lemma erase_msg : forall w1 w2, erase w1 = erase w2 -> ic_msg (w_c w1) = ic_msg (w_c w2).
Proof. intros w1 w2 E. exact (f_equal (fun w => ic_msg (w_c w)) E). Qed.
Lemma arr_get_of_list_ib : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make.
  replace ((0 <=? i) && (i <? 0 + zlength l) && ((0 <=? i) && (i <? zlength l))) with true
    by (symmetry; repeat rewrite andb_true_iff; repeat split; [apply Z.leb_le | apply Z.ltb_lt | apply Z.leb_le
                                                               | apply Z.ltb_lt]; lia).
  rewrite Z.sub_0_r. reflexivity.
Qed.
Lemma refill_old : forall w bs i, 0 <= ir_have (w_r w) -> 0 <= i < ir_have (w_r w) ->
  arr_get (ic_input (w_c (refill w bs))) i = arr_get (ic_input (w_c w)) (ir_next (w_r w) + i).
Proof.
  intros w bs i Hh Hi. unfold refill. cbn [w_c wset_r wset_c ic_input icset_input].
  assert (Lr : zlength (rest_in w) = ir_have (w_r w)) by (unfold rest_in; rewrite arr_slice_length; lia).
  rewrite arr_get_of_list_ib.
  - rewrite app_nth1 by (unfold zlength in Lr; lia). unfold rest_in, arr_slice.
    rewrite arr_slice_nat_nth by lia. f_equal. lia.
  - unfold zlength in *. rewrite length_app. lia.
Qed.
Lemma refill_new : forall w bs i, 0 <= ir_have (w_r w) -> 0 <= i < zlength bs ->
  arr_get (ic_input (w_c (refill w bs))) (ir_have (w_r w) + i) = arr_get (arr_of_list bs) i.
Proof.
  intros w bs i Hh Hi. unfold refill. cbn [w_c wset_r wset_c ic_input icset_input].
  assert (Lr : zlength (rest_in w) = ir_have (w_r w)) by (unfold rest_in; rewrite arr_slice_length; lia).
  rewrite arr_get_of_list_ib, arr_get_of_list_ib by (unfold zlength in *; rewrite ?length_app; lia).
  rewrite app_nth2 by (unfold zlength in Lr; lia). f_equal. unfold zlength in Lr. lia.
Qed.
Lemma refill_next : forall w bs, ir_next (w_r (refill w bs)) = 0.
Proof. reflexivity. Qed.
Lemma refill_have : forall w bs, 0 <= ir_have (w_r w) ->
  ir_have (w_r (refill w bs)) = ir_have (w_r w) + zlength bs.
Proof.
  intros w bs Hh. unfold refill. cbn [w_r wset_r wset_c irset_have ir_have].
  assert (Lr : zlength (rest_in w) = ir_have (w_r w)) by (unfold rest_in; rewrite arr_slice_length; lia).
  unfold zlength in *. rewrite length_app. lia.
Qed.
Section Lift.
  Context {A : Type}.
  Variable a : AM A.
  Lemma lift_run : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst) x w',
    a (b_w b) = ARun x w' -> lift OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in a b = BOk A x (bset_w b w').
  Proof.
    intros b x w' E. unfold lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|].
    cbn [lift_k]. rewrite E. reflexivity.
  Qed.
  Lemma lift_null : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst) w1,
    a (b_w b) = ALeave w1 -> snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b)) = [] ->
    lift OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in a b =
    BOut A (mkB (set_ret (null_in w1) Z_BUF_ERROR) (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b))) (b_o b)).
  Proof.
    intros b w1 E Hn. unfold lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|].
    cbn [lift_k]. rewrite E. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b)) as [i' bytes]. cbn [snd fst] in Hn |- *.
    subst bytes. reflexivity.
  Qed.
  Lemma lift_refill : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst) bs w1 x w',
    a (b_w b) = ALeave w1 -> b_i b = (false, bs) -> bs <> [] -> a (refill (b_w b) bs) = ARun x w' ->
    lift OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in a b = BOk A x (mkB w' (true, bs) (b_o b)).
  Proof.
    intros b bs w1 x w' E Hbi Hne E2. unfold lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|].
    destruct k as [|k]; [discriminate|].
    cbn [lift_k]. rewrite E, Hbi. destruct bs as [|y bs']; [contradiction|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in].
    cbn [b_w]. rewrite E2. reflexivity.
  Qed.
  Lemma lift_refill_null : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst) bs w1 w2,
    a (b_w b) = ALeave w1 -> b_i b = (false, bs) -> bs <> [] -> a (refill (b_w b) bs) = ALeave w2 ->
    lift OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in a b = BOut A (mkB (set_ret (null_in w2) Z_BUF_ERROR) (true, bs) (b_o b)).
  Proof.
    intros b bs w1 w2 E Hbi Hne E2. unfold lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|].
    destruct k as [|k]; [discriminate|].
    cbn [lift_k]. rewrite E, Hbi. destruct bs as [|y bs']; [contradiction|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in].
    cbn [b_w]. rewrite E2. cbn [b_i]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in]. reflexivity.
  Qed.
End Lift.
Definition room_w (w : iw) : iw :=
  mkW (iset_whave (w_s w) (is_wsize (w_s w))) (w_c w) (irset_left (irset_put (w_r w) 0) (is_wsize (w_s w))).
Lemma room_left : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst),
  ir_left (w_r (b_w b)) <> 0 -> ROOM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b = BOk unit tt b.
Proof.
  intros b Hl. unfold ROOM. cbv zeta. destruct (Z.eqb_spec (ir_left (w_r (b_w b))) 0) as [E|E]; [contradiction|].
  reflexivity.
Qed.
Lemma room_flush : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst),
  ir_left (w_r (b_w b)) = 0 ->
  ROOM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b =
  let r := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b)))) in
  if snd r then BOut unit (mkB (set_ret (room_w (b_w b)) Z_BUF_ERROR) (b_i b) (fst r))
  else BOk unit tt (mkB (room_w (b_w b)) (b_i b) (fst r)).
Proof.
  intros b Hl. unfold ROOM. cbv zeta. rewrite Hl. cbn [Z.eqb].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b))))) as [o' stop].
  cbn [fst snd]. destruct stop; reflexivity.
Qed.
Lemma ib_in_fst_nil : forall c, snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in c) = [] -> fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in c) = c.
Proof. intros [[|] [|x bs]] H; cbn in H |- *; try reflexivity. discriminate H. Qed.
Lemma pull_have : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst),
  ir_have (w_r (b_w b)) <> 0 -> PULL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in b = BOk unit tt b.
Proof.
  intros b Hh. unfold PULL. cbv zeta. destruct (Z.eqb_spec (ir_have (w_r (b_w b))) 0) as [E|E]; [contradiction|].
  reflexivity.
Qed.
Lemma pull_null : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst),
  ir_have (w_r (b_w b)) = 0 -> snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b)) = [] ->
  PULL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in b =
  BOut unit (mkB (set_ret (null_in (b_w b)) Z_BUF_ERROR) (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b))) (b_o b)).
Proof.
  intros b Hh Hn. unfold PULL. cbv zeta. rewrite Hh. cbn [Z.eqb].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b)) as [i' bytes]. cbn [snd fst] in Hn |- *. subst bytes. reflexivity.
Qed.
Lemma pull_refill : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst) bs,
  ir_have (w_r (b_w b)) = 0 -> b_i b = (false, bs) -> bs <> [] ->
  PULL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in b = BOk unit tt (mkB (refill (b_w b) bs) (true, bs) (b_o b)).
Proof.
  intros b bs Hh Hbi Hne. unfold PULL. cbv zeta. rewrite Hh, Hbi. cbn [Z.eqb].
  destruct bs as [|y bs']; [contradiction|]. reflexivity.
Qed.
Section Tr.
  Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
  Variable v : ibcv.
  Lemma ibmem_tr : forall (b : ibst) (I0 I0' : Z) (M : word -> option byte) (w' : iw),
    IBMEM v b I0 M -> erase w' = erase (b_w b) -> ir_have (w_r w') = ir_have (w_r (b_w b)) ->
    I0' + ir_next (w_r w') = I0 + ir_next (w_r (b_w b)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
       arr_get (ic_input (w_c w')) (ir_next (w_r w') + j)
       = arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j)) ->
    IBMEM v (bset_w b w') I0' M.
  Proof.
    intros b I0 I0' M w' HM E Eh En Eb.
    pose proof (erase_s _ _ E) as Es. pose proof (erase_put _ _ E) as Ep.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mput Mrng Mctx Minp Mzs Mtab Mfr Msh MmF MmN MmZ MmS MmW
                    MmC Mmcs Marr Mrt Minv Mawin].
    constructor; cbn [b_w bset_w b_i b_o]; rewrite ?Es, ?Ep, ?Eh, ?En; try assumption.
    intros j Hj. cbv beta. rewrite Eb by exact Hj. exact (Min j Hj).
  Qed.
End Tr.
