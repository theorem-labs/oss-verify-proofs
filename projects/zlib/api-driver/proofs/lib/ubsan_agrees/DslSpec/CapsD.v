(* [comment removed for export]













 *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Malloc MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_PCaps LB_Proph.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_CapsD () := KReplay.lz_vm "##+^K47Corelib4Init5Logic2eq01I!s@19Datatypes4list00!sF,7Numbers7BinNums1Z00K!sdA2K!sd?!sD>8positive03!sKG1!sKG2!t{B!v%3!vC,0C!s@+5Lists7ListDef3mapC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec5CapsD6minreq!soW4Spec9LB_Tables7classes".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** smallest request filed in slot class [c] (first n >= 1 with [size_to_class n = c]; classes 0..47) *)
Fixpoint first_in_class (c : Z) (n : Z) (fuel : nat) : Z :=
  match fuel with O => n | S f => if size_to_class n =? c then n else first_in_class c (n + 1) f end.
Definition minreq (c : Z) : Z := first_in_class c 1 (Z.to_nat 140000).   (* [Z.to_nat]: so that [Z.of_nat fuel] rewrites (Z2Nat.id) instead of computing *)

(** arena blocks of class c that fit in DSL_LIVE_MAX (every arena block is >= 16 bytes: 16-byte header + n >= 0) *)
Definition ARENA_LIVE_MAX : Z := 4194304.
Definition arena_cap (c : Z) : Z := ARENA_LIVE_MAX / Z.max 16 (minreq c).
(** library blocks (all classes together) at an arm boundary, and the slack for an arm's transient streams + the driver's ambient blocks *)
Definition LIB_CAP : Z := 80.
Definition SLACK : Z := 8.
Definition BIG_CAP : Z := 96.   (* was 48 until             the concrete library invariant (LibInvD) bounds big blocks by count (<= 80 + 7 transient + the caller) *)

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

(** the table of minimal requests per class (documentation; classes 0..47) *)
Lemma minreq_table : map minreq classes =
  [1; 13; 29; 45; 61; 77; 93; 109; 125; 141; 157; 189; 237; 285; 317; 397; 493; 573; 669; 797; 1005; 1149; 1341; 1629;
   2029; 2333; 2717; 3261; 4077; 4669; 5437; 6541; 8173; 9341; 10909; 13085; 16365; 18701; 21821; 26189; 32749; 37437; 43677;
   52413; 65517; 74877; 87357; 104829].
Proof. ltac2:(KReplay.run1z (kr_t_CapsD ()) [] "##>tp%1g0000g000JS1!s-$jS11O1g001HS12Q1!s1$hS13g002FS14O1Q!s>$Q!s9%kS15g003PS16Q15Q14O1O1S17O1S18!sS-!sC$!sI%!sL,9!s,%:!sN<6!sQ+;O1S1<O1O1!sS99O1S1=!sR%>!sv?!sy,?O1S1@O1S1A!s~=<O1S1B!sF=8!sA%!sC9=O1S1C!t<%D!tc??!sj%S1E!ss=AO1S1F!sF=B!tX?:!sC?EO1S1G!sF=F!sc?!vt+!xa$H!sO%S1I!sX=>!su?GO1S1J!t=@!t@+!y&$K!st'S1L!s]=I!tB?D!sC?J!sC?LO!v8A!s2+HO1S1M!sT'S1N!s]@!s/%CO1S1O!sZ'O!v/F6Q1@!t-%P!t9,Q!sbI5Q!vi%S1R!sb,S!sb=N!tcB!s/%OO1S1TO!u:BQO1S1U!sF=S!t:E!u;+!w'&S1V!s/'W!tvFTO1S1X!tvCU!tVB!vk/!vd$S1Y!sY'S1Z!sb=WO!uWD5Q1XO1S1[O!tsB!v-/!s8%!x{-\!sdCZ!t%H5Q!v}%S1]O!t]H5Q1[O1S1^!sUF!s%%!tx+S1_!sUC!tc+Y!t,/S1`!t6F!u7+S1aO!u<E!u70!sR9_!sC?`!sC?!tO&O1g0045Q11O1O3!s$~3O3S1bO2g004UQ10Q!#>;%4o!ti$1g005Kg006TO4Q1bO3do").
Qed.

Lemma PHI_Pdsl_eq : PHI Pdsl = 557488128.
Proof.
  (* (C) row 9g, proof only (      ,           ): the laid proof was one computed check that ran [minreq] (a linear
     search with fuel       ) for every class, twice, and the kernel ran it again. The 48 values are read here from
     [minreq_table] above (no search); [Pdsl] is put in its table form [Ptab], equal at every class; [PHI] sees its
     function only through [CAP] and [NG], so [PHI Pdsl = PHI Ptab] by [map_ext]; the last step is the laid one, over
     the table. The same local facts stand in [Pdsl_ok] below. *)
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
  (* (C) row 9g, proof only: the local facts of [PHI_Pdsl_eq] above, word for word; then [NCAP] and [NCNT] over the
     table form, and the laid last step. *)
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

(** big-block bytes a DSL run may hold besides the request: two read buffers while growing (<= 2^26 + 64 each, as Spec/LB_PTarget's RHOLD),
    the library's big blocks (deflate head/pending_buf at memLevel 9 are       -byte requests: 48 x        page-rounded) *)
Definition RHOLD_D : Z := 2 * (2^26 + 8192) + BIG_CAP * 135168.

Lemma PHI_Pdsl_fits : PHI Pdsl + RHOLD_D + (2^26 + 8192) <= LBUDGET.
Proof. rewrite PHI_Pdsl_eq. unfold RHOLD_D, BIG_CAP, LBUDGET. cbn. lia. Qed.
