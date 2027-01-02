(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Malloc MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_PCaps LB_Proph.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Fixpoint first_in_class (c : Z) (n : Z) (fuel : nat) : Z :=
  match fuel with O => n | S f => if size_to_class n =? c then n else first_in_class c (n + 1) f end.
Definition minreq (c : Z) : Z := first_in_class c 1 (Z.to_nat 140000).    

 
Definition ARENA_LIVE_MAX : Z := 4194304.
Definition arena_cap (c : Z) : Z := ARENA_LIVE_MAX / Z.max 16 (minreq c).
 
Definition LIB_CAP : Z := 160.    
Definition SLACK : Z := 21.       
Definition BIG_CAP : Z := 101.    

Definition Pdsl (c : Z) : Z :=
  if (0 <=? c) && (c <? 48) then arena_cap c + LIB_CAP + SLACK else if c =? 63 then BIG_CAP else 0.

Lemma Pdsl_nonneg : forall c, 0 <= Pdsl c.
Proof.
  intros c. unfold Pdsl, arena_cap, ARENA_LIVE_MAX, LIB_CAP, SLACK, BIG_CAP.
  destruct ((0 <=? c) && (c <? 48)); [| destruct (c =? 63); lia].
  assert (0 <= 4194304 / Z.max 16 (minreq c)) by (apply Z.div_pos; lia). lia.
Qed.

Lemma Pdsl_amb : forall c, validc c = true -> AMBC <= Pdsl c.
Proof.
  intros c Hc. unfold validc in Hc. unfold Pdsl, LIB_CAP, SLACK, BIG_CAP, AMBC.
  destruct ((0 <=? c) && (c <? 48)) eqn:E; [| cbn in Hc; rewrite Hc; lia].
  assert (0 <= arena_cap c) by (unfold arena_cap, ARENA_LIVE_MAX; apply Z.div_pos; lia). lia.
Qed.



Lemma minreq_table_p1 : map minreq (firstn 36 classes) =
  [1; 13; 29; 45; 61; 77; 93; 109; 125; 141; 157; 189; 237; 285; 317; 397; 493; 573; 669; 797; 1005; 1149; 1341; 1629;
   2029; 2333; 2717; 3261; 4077; 4669; 5437; 6541; 8173; 9341; 10909; 13085].
Proof. vm_compute. reflexivity. Qed.
Lemma minreq_table_p2 : map minreq (firstn 6 (skipn 36 classes)) = [16365; 18701; 21821; 26189; 32749; 37437].
Proof. vm_compute. reflexivity. Qed.
Lemma minreq_table_p3 : map minreq (firstn 3 (skipn 42 classes)) = [43677; 52413; 65517].
Proof. vm_compute. reflexivity. Qed.
Lemma minreq_table_p4 : map minreq (firstn 2 (skipn 45 classes)) = [74877; 87357].
Proof. vm_compute. reflexivity. Qed.
Lemma minreq_table_p5 : map minreq (skipn 47 classes) = [104829].
Proof. vm_compute. reflexivity. Qed.

 
Lemma minreq_table : map minreq classes =
  [1; 13; 29; 45; 61; 77; 93; 109; 125; 141; 157; 189; 237; 285; 317; 397; 493; 573; 669; 797; 1005; 1149; 1341; 1629;
   2029; 2333; 2717; 3261; 4077; 4669; 5437; 6541; 8173; 9341; 10909; 13085; 16365; 18701; 21821; 26189; 32749; 37437; 43677;
   52413; 65517; 74877; 87357; 104829].
Proof.
  assert (EC : classes = firstn 36 classes ++ firstn 6 (skipn 36 classes) ++ firstn 3 (skipn 42 classes)
                         ++ firstn 2 (skipn 45 classes) ++ skipn 47 classes) by (vm_compute; reflexivity).
  rewrite EC, !map_app, minreq_table_p1, minreq_table_p2, minreq_table_p3, minreq_table_p4, minreq_table_p5.
  reflexivity.
Qed.

Lemma PHI_Pdsl_eq : PHI Pdsl = 631662592.
Proof.
  

  pose (TAB := [1; 13; 29; 45; 61; 77; 93; 109; 125; 141; 157; 189; 237; 285; 317; 397; 493; 573; 669; 797; 1005; 1149; 1341; 1629;
                2029; 2333; 2717; 3261; 4077; 4669; 5437; 6541; 8173; 9341; 10909; 13085; 16365; 18701; 21821; 26189; 32749; 37437; 43677;
                52413; 65517; 74877; 87357; 104829]).
  assert (HT : map minreq classes = TAB) by exact minreq_table.
  assert (EC : forall c, 0 <= c < 48 -> nth (Z.to_nat c) classes 0 = c)
    by (intros c Hc; unfold classes; change 0 with (Z.of_nat O); rewrite map_nth; rewrite seq_nth by lia;
        rewrite Nat.add_0_l; apply Z2Nat.id; lia).
  assert (EM : forall c, 0 <= c < 48 -> minreq c = nth (Z.to_nat c) TAB 0)
    by (intros c Hc; rewrite <- HT;
        rewrite (@nth_indep Z (map minreq classes) (Z.to_nat c) 0 (minreq 0))
          by (rewrite length_map; unfold classes; rewrite length_map, length_seq; lia);
        rewrite map_nth; rewrite (EC c Hc); reflexivity).
  pose (Ptab := fun c : Z => if (0 <=? c) && (c <? 48) then ARENA_LIVE_MAX / Z.max 16 (nth (Z.to_nat c) TAB 0) + LIB_CAP + SLACK
                             else if c =? 63 then BIG_CAP else 0).
  assert (E : forall c, Pdsl c = Ptab c)
    by (intros c; unfold Pdsl, Ptab, arena_cap;
        destruct ((0 <=? c) && (c <? 48)) eqn:B; [|reflexivity];
        apply andb_true_iff in B; destruct B as [B1 B2]; apply Z.leb_le in B1; apply Z.ltb_lt in B2;
        rewrite (EM c) by lia; reflexivity).
  assert (ECAP0 : forall c, CAP0 Pdsl c = CAP0 Ptab c) by (intros c; unfold CAP0; rewrite (E c); reflexivity).
  assert (ECAP : forall c, CAP Pdsl c = CAP Ptab c)
    by (intros c; unfold CAP, HOSTSTD; rewrite (ECAP0 c); apply f_equal; apply f_equal; apply map_ext;
        intros c'; cbv beta; rewrite (ECAP0 c'); reflexivity).
  assert (ENG : NG Pdsl = NG Ptab)
    by (unfold NG; rewrite (E 63); apply (f_equal2 Z.add); [|reflexivity]; apply f_equal; apply map_ext;
        intros c; cbv beta; rewrite (ECAP c); reflexivity).
  assert (EPHI : PHI Pdsl = PHI Ptab)
    by (unfold PHI, NCAP; rewrite ENG;
        apply (f_equal2 Z.add); [|reflexivity]; apply (f_equal2 Z.add); [|reflexivity];
        apply (f_equal2 Z.add); [|reflexivity]; apply f_equal; apply map_ext;
        intros c; cbv beta; rewrite (ECAP c); reflexivity).
  rewrite EPHI. vm_compute. reflexivity.
Qed.

Lemma Pdsl_ok : PQOK Pdsl.
Proof.
  

  pose (TAB := [1; 13; 29; 45; 61; 77; 93; 109; 125; 141; 157; 189; 237; 285; 317; 397; 493; 573; 669; 797; 1005; 1149; 1341; 1629;
                2029; 2333; 2717; 3261; 4077; 4669; 5437; 6541; 8173; 9341; 10909; 13085; 16365; 18701; 21821; 26189; 32749; 37437; 43677;
                52413; 65517; 74877; 87357; 104829]).
  assert (HT : map minreq classes = TAB) by exact minreq_table.
  assert (EC : forall c, 0 <= c < 48 -> nth (Z.to_nat c) classes 0 = c)
    by (intros c Hc; unfold classes; change 0 with (Z.of_nat O); rewrite map_nth; rewrite seq_nth by lia;
        rewrite Nat.add_0_l; apply Z2Nat.id; lia).
  assert (EM : forall c, 0 <= c < 48 -> minreq c = nth (Z.to_nat c) TAB 0)
    by (intros c Hc; rewrite <- HT;
        rewrite (@nth_indep Z (map minreq classes) (Z.to_nat c) 0 (minreq 0))
          by (rewrite length_map; unfold classes; rewrite length_map, length_seq; lia);
        rewrite map_nth; rewrite (EC c Hc); reflexivity).
  pose (Ptab := fun c : Z => if (0 <=? c) && (c <? 48) then ARENA_LIVE_MAX / Z.max 16 (nth (Z.to_nat c) TAB 0) + LIB_CAP + SLACK
                             else if c =? 63 then BIG_CAP else 0).
  assert (E : forall c, Pdsl c = Ptab c)
    by (intros c; unfold Pdsl, Ptab, arena_cap;
        destruct ((0 <=? c) && (c <? 48)) eqn:B; [|reflexivity];
        apply andb_true_iff in B; destruct B as [B1 B2]; apply Z.leb_le in B1; apply Z.ltb_lt in B2;
        rewrite (EM c) by lia; reflexivity).
  assert (ECAP0 : forall c, CAP0 Pdsl c = CAP0 Ptab c) by (intros c; unfold CAP0; rewrite (E c); reflexivity).
  assert (ECAP : forall c, CAP Pdsl c = CAP Ptab c)
    by (intros c; unfold CAP, HOSTSTD; rewrite (ECAP0 c); apply f_equal; apply f_equal; apply map_ext;
        intros c'; cbv beta; rewrite (ECAP0 c'); reflexivity).
  assert (ENG : NG Pdsl = NG Ptab)
    by (unfold NG; rewrite (E 63); apply (f_equal2 Z.add); [|reflexivity]; apply f_equal; apply map_ext;
        intros c; cbv beta; rewrite (ECAP c); reflexivity).
  assert (ENGM : NGM Pdsl = NGM Ptab)
    by (unfold NGM; apply f_equal; apply map_ext; intros c; cbv beta; rewrite (ECAP c); reflexivity).
  unfold PQOK, NCAP, NCNT. rewrite ENG, ENGM, (E 63). vm_compute. split; discriminate.
Qed.



Definition RHOLD_D : Z := 2 * (2^26 + 8192) + BIG_CAP * 135168.

Lemma PHI_Pdsl_fits : PHI Pdsl + RHOLD_D + (2^26 + 8192) <= LBUDGET.
Proof. rewrite PHI_Pdsl_eq. unfold RHOLD_D, BIG_CAP, LBUDGET. cbn. lia. Qed.
