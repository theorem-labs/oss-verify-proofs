(*                (J3 (b),           ): DUA/OwnA.afreeD_STOT_stmt (OwnA r4,          's j3r4), on          NEW.
   - [aev_ok_frame]: an allocator event on a memory node keeps the frame (vm_only from the action's start, minv, not
     halted) along with any agreement it keeps; [EV_F_mem]: free's events are memory nodes.
   - [afreeD_totK_x]: mmap-port's AFreeKT.afreeD_totK on        's afree_total_x, with the frame and the allocator
     facts OWN_A needs in its post.
   - [live_cmem_le]: the live chunks' class memory is at most the owned blocks' prim_sizesA; [alloc_cap_step]: a step
     that moves each class by a carve at most keeps alloc_capA under caps_okA.
   - [afreeD_STOT]: (b) at OWN_A. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad StepB RSim PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA AStot AEvents AKl AFreeK AFreeKE AFreeKT OwnA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_AFreeOwn () := KReplay.lz_vm "#$L+I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4Spec8AsanCtrl6astate00C!sv`9AsanQTotM5akeep!u2,4Init5Logic3and!t7c=!u/'Props7addr_ok!szo3awfC!v{eQTot4qinv!srkacap!wkk6nfresh!su\3DUA4OwnA:alloc_capA!sse8caps_okAC56Stdlib6ZArith6BinInt1Z2leK!{|?2!sD=8positive03!sKG1!yio8cls_roomC!}ki7get_cls!v&@1!t;j6a_nres!stnsec!stj<a_qloc_byt!tpl=a_qglob!s{%!#4w72eq00!zc<6modulo!t]j;a_ptr_array!syj2PG!{Do6cls_!#62gCtrl9max_count!swj@c_allocated_user!y>kc_mapp!s{q;c_num_freed!syjC!tv+free!y_p7c!wpp:K_USER_MAP!wjkK_FREEAR!s{$!~&,5Lists7ListDef6Forall!#B2mchunk!#@yb!sv$QTot8!su$_okC!#4;09Datatypes3app!xBk!u3%!#9R,!t:24list!#9TgQTot5nsecs!ssj7cls_!#A]c!su+4hel!}<k=size_of_class!#92;3mul!sC=add!#@JF2!u&j4UWIN!}@wX!#37lMAX_SIZE!sxj5Q!tmn7Q_CACH!tj]!#G@'4QSEC!tdj>K_CHUNKS_BLOCK!s|j@K_PTRARR_RESERVE!}:jB!|F0_ge32!|-=eqb!zmmBATCH_CLASSI!#5b;bool!#D9>of_nat!#7^;6lengthC4!sf&!#:6$4List6filt!#?>gQTot5cprim!#:~kbatch!#:~g!sv%_qlo!#J2j7!#I6%!w[34Znat5Nat2Z9is_nonneg!w@+9micromega9SatDivModCZ_mod!sP&!sW'!xY;7div_modC!#XH7not!zu=div!sC<=mod_pos_bound!#Rw=t!siAneg!si25!ud$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!ub74Tru!#SF^3Lib9LiaTuning9zify_doneK!#NH:1!}U<:comparison!}[>7!sL%e!#A$A2I!yB5:ZM!s1';!s|%!u`$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N!wA=!vR%!u~76VarMap1t03!sD@1!sD@!wT7!sD,!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!z2F3Op2!spG1K!urA!sF=6option!tZK5!vCF!sJG3!sJF7!unE3!sIE5!uOI3!ys<8B!t_&!sH6!}H-CZ!sT$Checker_soundK!#@@@1!sxA=!sx0!sR6!|x&4f!{c5!#7>$5False!{`8!#4a75!sOK7!sOK4!wg>3Pol!zX/!#dl53!t6K3!t6C2!sGC!sh7!#6o:!teL!}qF4!#?x<sub!#5&<prod00I4ELinuxProcessSemantics?!s<25State5Mode!#YXl3aev!ss^3Lib5Nodes4nod!#uS^!sp$ITree4respI!#5CB!u&b!t8$5itree00I:!sqd3Exc3exc!#xMgEmbed8aev_tree!vq`8RunConst4ATOP!wdf5enode!#T7_6AFreeK8mem_!ssd5AStot6aev_ok!#mz9x!#{rp;good_answerC:!u2^8!v#$Own9!s/'S4AKLfC!}Ee7vm_only!sqf4m!#|j_LibA6ModelX5stripI45stdpp9bitvector;definitions2bv00!#9G=N02C!#6/O8m_halted!wq`2J35PhiPA!s+%!#7ZQevent!#5sb!wS$5nstep!#D9C1!t9hexi!#QP83and!t2jsafe!ysb!sp$A7!sq$A!~Hb5StepB2NFK!|Gfnode01!#Wn79False_ind!t7l2!spl3!spl4!spl5!spl6!spl7!spl8!y;85proj!#Up<3nat00!#5dP;eff_copyins!}vf@nstep_mm_!#9f%!v0l9!spl:!spl;!spl<!spl=!spl>!spl?!spl@!splA!splB!splC!#GmfE!}9&advise!}>tD!splE!spl!#=3lG!#DChBminv_strip!wG'!#7w78eq_ind_r!#kI9x!#B3g=!tQ&_trans".
Open Scope Z_scope.

#[local] Notation STOTA := (STOT (St:=PStateA) nstep (fun R0 => texit (R:=R0) nstep nexit)).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** sums                                                                                                           *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition zsum {A} (f : A -> Z) (l : list A) : Z := fold_right (fun x acc => f x + acc) 0 l.

Lemma zsum_app : forall {A} (f : A -> Z) l1 l2, zsum f (l1 ++ l2) = zsum f l1 + zsum f l2.
Proof.
  intros A f l1 l2. induction l1 as [|x l1 IH]; cbn [app]; unfold zsum in *; cbn [fold_right]; [lia|].
  rewrite IH. lia.
Qed.

Lemma zsum_nonneg : forall {A} (f : A -> Z) l, (forall x, In x l -> 0 <= f x) -> 0 <= zsum f l.
Proof.
  intros A f l HP. induction l as [|x l IH]; unfold zsum in *; cbn [fold_right]; [lia|].
  assert (0 <= f x) by (apply HP; left; reflexivity).
  assert (0 <= fold_right (fun x acc => f x + acc) 0 l) by (apply IH; intros y Hy; apply HP; right; exact Hy). lia.
Qed.

(** a duplicate-free sublist of nonnegative weights weighs no more than the list *)
Lemma zsum_incl_le : forall {A} (f : A -> Z) (L X : list A), List.NoDup L -> incl L X -> (forall x, In x X -> 0 <= f x) ->
  zsum f L <= zsum f X.
Proof.
  intros A f L. induction L as [|a L IH]; intros X HN HI HP.
  - unfold zsum at 1. cbn [fold_right]. apply zsum_nonneg. exact HP.
  - apply List.NoDup_cons_iff in HN as [NI HN].
    destruct (in_split a X (HI a (or_introl eq_refl))) as (X1 & X2 & ->).
    assert (HI' : incl L (X1 ++ X2)).
    { intros y Hy. assert (y <> a) by (intros ->; exact (NI Hy)).
      pose proof (HI y (or_intror Hy)) as Hy'. apply in_app_or in Hy' as [Hy'|[E|Hy']].
      - apply in_or_app. left. exact Hy'.
      - congruence.
      - apply in_or_app. right. exact Hy'. }
    assert (HP' : forall x, In x (X1 ++ X2) -> 0 <= f x).
    { intros x Hx. apply HP. apply in_app_or in Hx as [Hx|Hx]; apply in_or_app; [left; exact Hx| right; right; exact Hx]. }
    pose proof (IH (X1 ++ X2) HN HI' HP') as LE.
    rewrite zsum_app in LE |- *. unfold zsum in *. cbn [fold_right]. lia.
Qed.

Lemma zsum_const : forall {A} (f : A -> Z) l k, (forall x, In x l -> f x = k) -> zsum f l = Z.of_nat (length l) * k.
Proof.
  intros A f l k H. induction l as [|x l IH]; unfold zsum in *; cbn [fold_right length]; [lia|].
  rewrite IH by (intros y Hy; apply H; right; exact Hy). rewrite (H x (or_introl eq_refl)). lia.
Qed.

Lemma nodup_map_filter : forall {A B} (f : A -> B) (P : A -> bool) l,
  List.NoDup (map f l) -> List.NoDup (map f (List.filter P l)).
Proof.
  intros A B f P l. induction l as [|x l IH]; intros HN; [constructor|].
  cbn [map] in HN. apply List.NoDup_cons_iff in HN as [NI HN]. cbn [List.filter].
  destruct (P x); [|exact (IH HN)]. cbn [map]. constructor; [|exact (IH HN)].
  intros Hin. apply NI. apply in_map_iff in Hin as (y & Ey & Hy). apply in_map_iff. exists y. split; [exact Ey|].
  apply List.filter_In in Hy as [Hy _]. exact Hy.
Qed.

Lemma nprim_filter : forall c (ml : list (N * achunk)),
  nprim c (map snd ml) = Z.of_nat (length (List.filter (fun x => cprim c (snd x)) ml)).
Proof.
  intros c ml. induction ml as [|x ml IH]; [reflexivity|]. cbn [map List.filter]. rewrite nprim_cons, IH.
  destruct (cprim c (snd x)); cbn [length]; lia.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the capacity under caps_okA                                                                                   *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Lemma size_of_class_le : forall c, 1 <= c <= 31 -> size_of_class c <= K_MAX_SIZE.
Proof.
  intros c Hc. assert (H : forallb (fun c => size_of_class c <=? K_MAX_SIZE) (zseq 1 31) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. apply Z.leb_le. apply H. apply zseq_spec. lia.
Qed.

Lemma prim_bytes_nonneg : forall m, 0 <= m -> 0 <= prim_bytes m.
Proof.
  intros m Hm. unfold prim_bytes. destruct (is_primary m) eqn:Hp; [|lia].
  pose proof (primary_class_facts m Hm Hp) as F. cbv zeta in F. destruct F as (_ & _ & F3 & _). lia.
Qed.

Lemma live_wf : forall st p ch, Forall achunk_wf (achunks st) -> (a_live st) !! p = Some ch -> achunk_wf ch.
Proof.
  intros st p ch HW Hl. rewrite Forall_forall in HW. apply HW. unfold achunks. apply in_or_app. left.
  apply in_map_iff. exists (p, ch). split; [reflexivity|]. apply list_elem_of_In. apply elem_of_map_to_list. exact Hl.
Qed.

(** the live chunks of class c take at most the owned blocks' class bytes *)
Lemma live_cmem_le : forall (st : astate) (X : list (aptr * Z)) c,
  (forall p ch, (a_live st) !! p = Some ch -> In (p, chunk_size ch) X) ->
  Forall achunk_wf (map snd (map_to_list (a_live st))) ->
  (forall x, In x X -> 0 <= prim_bytes (snd x)) ->
  nprim c (map snd (map_to_list (a_live st))) * size_of_class c <= prim_sizesA X.
Proof.
  intros st X c HO HW HP.
  set (ml := map_to_list (a_live st)) in *.
  set (FL := List.filter (fun x => cprim c (snd x)) ml).
  set (L := map (fun x => (fst x, chunk_size (snd x))) FL).
  assert (KEYS : List.NoDup (map fst ml)) by (subst ml; apply NoDup_ListNoDup; apply NoDup_fst_map_to_list).
  assert (INM : forall x, In x ml -> (a_live st) !! (fst x) = Some (snd x)).
  { intros [k v] Hx. subst ml. cbn [fst snd]. apply elem_of_map_to_list. apply list_elem_of_In. exact Hx. }
  assert (NDL : List.NoDup L).
  { apply (List.NoDup_map_inv fst). subst L. rewrite map_map. exact (nodup_map_filter fst _ ml KEYS). }
  assert (INC : incl L X).
  { intros y Hy. subst L. apply in_map_iff in Hy as (x & <- & Hx). subst FL. apply List.filter_In in Hx as [Hx _].
    apply HO. apply INM. exact Hx. }
  assert (SUM : zsum (fun b => prim_bytes (snd b)) L = Z.of_nat (length L) * size_of_class c).
  { apply zsum_const. intros y Hy. subst L. apply in_map_iff in Hy as (x & <- & Hx). subst FL.
    apply List.filter_In in Hx as [Hx Hc].
    assert (Wx : achunk_wf (snd x)) by (rewrite Forall_forall in HW; apply HW; apply in_map; exact Hx).
    destruct x as [k [c' m|mb ms m]]; cbn [snd cprim] in Hc, Wx |- *; [|discriminate].
    apply Z.eqb_eq in Hc. subst c'. destruct Wx as (_ & Hp & Ec). cbn [chunk_size].
    unfold prim_bytes. rewrite Hp, <- Ec. reflexivity. }
  assert (LEN : Z.of_nat (length L) = nprim c (map snd ml)).
  { subst L. rewrite length_map. rewrite nprim_filter. reflexivity. }
  rewrite <- LEN, <- SUM. exact (zsum_incl_le (fun b => prim_bytes (snd b)) L X NDL INC HP).
Qed.

(** a step that moves each class by a carve at most keeps alloc_capA: the carve's base is the held class memory,
    the live part under PRIM_CAP and the quarantine's under 29 / 8 of its bytes *)
Lemma alloc_cap_step : forall PRIM_CAP ALLOC_CAP CNT_CAP (st st' : astate) (X : list (aptr * Z)),
  caps_okA PRIM_CAP ALLOC_CAP CNT_CAP -> akeep st -> qshape st -> Forall achunk_wf (achunks st) ->
  alloc_capA ALLOC_CAP st ->
  (forall p ch, (a_live st) !! p = Some ch -> In (p, chunk_size ch) X) ->
  (forall x, In x X -> 0 <= prim_bytes (snd x)) -> prim_sizesA X <= PRIM_CAP ->
  (forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls st c) (get_cls st' c)) ->
  alloc_capA ALLOC_CAP st'.
Proof.
  intros PRIM_CAP ALLOC_CAP CNT_CAP st st' X HC HK HS HW HA HO HP HX CV c Hc.
  destruct HK as (Hao & Hwf & Hq & Hcap & Hfr).
  destruct Hcap as (_ & _ & _ & A4). destruct (A4 c Hc) as (C1 & _ & _).
  destruct (HA c Hc) as (H1 & H2). destruct (CV c Hc) as (V1 & V2).
  destruct HC as (K0 & K1 & K2 & _).
  unfold achunks in HW. apply Forall_app in HW as [HWl HWq].
  pose proof (live_cmem_le st X c HO HWl HP) as LV.
  destruct (qmem_state st c Hq HS HWq) as [QV _].
  rewrite held_split in C1.
  pose proof (size_of_class_le c Hc) as SZ. pose proof (size_of_class_ge32 c Hc) as SG.
  unfold Q_MAX, Q_CACHE, K_MAX_SIZE, K_USER_MAP in *.
  split; lia.
Qed.

Lemma cls_room_of_cap : forall PRIM_CAP ALLOC_CAP CNT_CAP st c,
  akeep st -> alloc_capA ALLOC_CAP st -> caps_okA PRIM_CAP ALLOC_CAP CNT_CAP -> 1 <= c <= 31 -> cls_room (get_cls st c).
Proof.
  ltac2:(KReplay.run1z (kr_t_AFreeOwn ()) [] "#'-ep%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q!s%$g000N!s-%1^f1O1g002lS11g003GS12f2O1Q!s5$4[S13!s5,5kS14!s5,77S15f2!sg$8CS16f2O1O2O2O2g009RS17f5f3!s4$:_S18f7f6f5O3!se%;jS19g00<FS1:g00<dS1;O1f4O2Q19f4Q!s<$=IS1<Q!s%,;O1O1S1=O1S1>O1S1?O1S1@!tC&=nS1Ag00?CS1B!t;$2O1pB1000!s+/f0Q12f4!u?$Q13f5!s0&4!s0+5!s0%6f5!uI'!sQ&6!sQ+!s0'5!s0%6f6!sQ%Q17f9f7O2Q18f;f:f9!uh$Q19Q1:!u7$f8!uY%8Q!u/%Q1AQ1B!sP$!t}<3f8!tH+9!tH+!s0$6f9!tH'!sE$:!sE+!s0$6f:O1!te%=f;!te%?f>f=!te4<!te%<!te1>f=!te=4f<!t<+=!t<%=!t<%!s9$>!s9%!s,$7fAf?!tM%CfBfA!tM4@!tM%@!tM1BfA!tM=5f@!t0%A!t0%DfB!t0%FfEfD!t04C!t0%C!t0+1Q!zA$@RS1Cg00A0S1DfE!u7+9Q!s=$B>S1E!s=5CLS1F!s=5D`S1G!s=+g00F5S1H!}#%FOS1Ig00FoS1JfE!|I$HBS1KO2Q1CO3!}X$!u%00!u%%0!u%&S1Lg00ILS1Mg00J_S1NfGf!t9$B!s/%O2!v=%i201cpB1120!{#%!vp+FfEO2O1f<!u%%Q1DfG!u;0Q1EfH!s82F!s84G!s8-H!u/$IQ1JfHO1Q!uF1LQ1MQ1NfJ!tv'J!tv/!tq3!tR-I!tR4!s83G!s8-!tR-I!tR<K!tR'K!tR;!vC&JfI!vC$0!t],K!t]4L!t]4L!t]7L!t]<N!t]'N!t]=!t>-M!t>4M!t>7M!t><O!t>'O!t>9!us&NfM!us1FfO!tI4P!tI7P!tI<R!tI'R!tI;!t&-Q!t&7Q!t&<S!t&'S!t&7!uK&RfQ!uK1GfS!t57T!t5<V!t5'V!t59!sn1U!sn<W!sn'W!sn5!t{&VfU!t{'!sy-W!sy<Z!sy'Z!sy5f0fXfD!to&!#4V+L0S1OQ1BfYfXO2S1PO1S1QO2!sG$Qg00MHS1RQ!s>%S!wi0g00N]S1T!sC$!s>1P0S1U!s[&V!tB4QKS1W!sD&X!t9&XQ1N!tR%!t2+!ui+Sg00RZS1Y!uj+!sA+Vg00SlS1Z!sA&!se%!si+!yc+!uY$ZfYO2S1[O1S1\!tF&\Q1RQ!s9%]!z?2T!s>$!s90U!sQ&^!t-3W!s?&_!s}&_!wU%Y!uE7]Q!u@7^Q!u;4!xt&[fZ!xt'!uF1\f[O2S1`O1S1a!tG&a!uF$`O1!uC5Bf]f\O2S1b!uL5bO1S1c!uL6!s?$d!t'&dQ1N!sk%!uL5R!sR$!uQ8c!uQ7!th1^f]O2S1e!th5eO1S1f!th6!s?$g!th&gQ1N!sk%!th8e!th:f!th3!w9&_f^!#3+0!ts$`f_O2!tp5Bfaf`O2S1hO1S1i!ty6!s?$j!ty&jQ1N!sX%!ty8h!ty:i!ty5!tS1bfaO2S1kO1S1l!tS6!s?$m!tS&mQ1N!sX%!tS8k!tS:l!tS1!vL&cfb!vL1!t^$dfc!vL-!tX/BfefdO2S1nO1S1o!ta&oQ1N!s?%!ta8n!ta:U!sA&!tf1!t@4ffeO2S1pO1S1q!t@&qQ1N!s?%!t@8p!t@=p!t@1!u~&gff!}_4!tK$hfgO2O1S1r!tH&rQ1N!s<&!tH7BfifhO2S1s!tQ=s!tQ3!sj4jfiO2S1t!sj=t!sj/!u;&kfj!#9j3!su$lfkO2!sr=Bfmfl!sG%!sx,1g00UAS1ug00UbS1vg00W2S1wg00XBS1xQ!s9$X_S1yfnO1g00YnS1zQ1vO1O3S1{!sl$!t8%g00ZNS1|Q1{O1Q1EfnO1O3!w2-CO2S1}!tb$Lg00[[S1~Q1Bfpf1O2g00\jS20fpQ!t-&Q1Cf1O4g00^6S21f1O1O3!#AB9ofn!v4$]Q1uQ1vQ1wQ!u3$Q1yf!x{$!u%'!t~-Q1|!sK,q!sK0!u5$q!u5+!u&&Q!t}%sf1O2Q20fs!tx2Q!ts=!tA7r!tA5r!tA:t!tA't!tAI!v4&sfr!yB1!tL-t!tL5t!tL:w!tL'w!tLK!si4x!si'x!siG!u5&wfv!u5'!st1{!st'{!stGf0fyfe!wL-g00_KS22g00_hS23Q23!#98%zfyO2S24O1Q1WQ24O!t6&z!t6/yO4O2Q21fy!#6<$O!sO%!{P'23Q1R!s9$!#Xj$`ES25Q!s%2!#Xp%26O1S27O1S28O1S29O1S2:O1S2;!{x$`jS2!#UF$Q1U!sz$g00b6S2=!#4H222Q!u?/{fzO2S2>!u?&>O!vO7z!u?'z!u?+>!u?5>O1Q2;O2Q!tX/!s;$=!}7-|f{!z%0!t^2}f|O2S2?!t^&?!t^'}!t^/|!t^'|!t^+?!t^41Bf~f}O2S2@!tg7@!tg-!s\0p+01@f~O2S2A!s_7A!s_&!uF%p+01A!sY$!#<$+!sp/!sG%O2!sp6!sB%C!sL$!sG%=O2fp!s;$fn!tf+1O!sP&D!s@$O2S2BO1S2!s_$F!st&RQ2BO1!vh$CQ1!#F+-!sg-E!sl$O2S2DO1S2!s5$G!sg,D!sg&E!sg&!uW,F!sd$!#>Y,!sx'G!tR&O1p+01I!sr+!sD%H!t/&S2F!t%%1OQ!s1$!t-'!#8?%p+01L!wN/22Q1:Q!{U%G!y5%!sJ$g00cKS2HO2!si'!sP%1<!|9$=O1S2IO1S2J!t>$g00d]g00ejO2O2S2K!sW%2!u+$K!xi1!t0%K!tI'!}/,L!t9$S2MO2!x0/!u1-J!um%!t$$!sq,Jg00g9S2N!tC&Lg00h@O2S2OO!#cd$iVS2PO!#JA/!s_$!vi&O1ft!t3,NO2S2Q!vA0!t</OQ!v40!u`0N!u`7NQ!uH>M!uH8MQ!uC%!u6$Q!u1/!tc:P!tc>O!tc7O!tc62Q!tY6N!tY8!vb,N!u<&!}H-!sh2R!tj>Q!tj7R!vO?Q!vO8Q!tt:!t#1S!t#?R!t#8R!t#6!us,R!u:'!us-!s]$U!t8?U!t88U!t86g00jnp+01Tp!#5N$!sk$:Q!#:3$RQ2!~k$TO!#C2$l!~d$Ug00le!s7$n:S2SQ2S!tI%!}]%nZS2Tg00o:S2U!#Dy$oZS2V!s1$105S2Wp+01WO1!#?~'p+01X!#@%/3O2S2XO1S2Y!t,$0f0!u?$TQ2Ug011BS2ZQ1xQ2Zg012RS2[!sj&g013`S2\!s5&O3!#F|$CO2Q1Cn010!s#$20000O2O2f0g014oS2]Q2UQ!sz'Q!su%WO1Q!sp%W!sp%S2^O!w,&!tY$^!#:p$]Q2X!s>,YO2g015TS2_!#6=+Y!t^%2S2`O1S2a!#I#%!sX%!#U}&!#8<$S2b!s4'I!sg,!t_$ZO2S2c!#6s'!#@~'000Q2_!#9~+Z!tA$O2S2dO1S2eQ1ZfdO3!s}'!sm$f!t3-UQ2cO1S2g!sB&h!t&'g016ES2iQ!sA&g016fS2j!#E1&ZQ1CO3S2kO1S2l!s<'!tU'!vY$[O2O1S2m!}n&1Zg017?S2nQ2m!sz$O2Q1I!s3'S2oO2!#CP&g017\S2p!sC'g018CS2q!u;,r!{]+!#L`'p+01]!tL$O2S2sO1S2t!sT&uO2Q2qQ2u!tF&!t4+8_S2vQ!sN&Q2q!uO&2S2wQ11!s7'!t/-^!t4$O2S2xO1S2y!t/&z!}-&z!sd$!t/-9FS2{Q!sN&Q2k!#Af&n!sy,_!s~$O2S2|O1S2}!#Np+!sl,lS2~Q!sA'!sl+!tg/`!sq$O2S30O1S3!#O^%31!sl-:RS32g01:nS33Q!sI&S34eQ34Q2i!z1,a!sw$O2S35O1S36!zr%!xk,Y!xk%37O1S38!s<'!sd'b!si$O2S39O1S3:!xn'YQ2nQ3:!#>v'I!s3'S3;!xi,Q2p!s>'Q!x_&!sI$<!x_1!t;'c!t@$O2S3=O1S3>!sT&?!sd%3?!|?0Q2vQ!sI&!t&$!u>$2S3@!xZ'Y!t&0d!t/$O2S3AO1S3B!t&&!#t_$Q3C!xZ0Q2{Q!sI&Q37!xU-!st'e!sy$O2S3DO1S3!#B~$!xU-Q2~Q!s<'!sg+!t]/f!sl$O2S3FO1S3G!t]&HQ3G!sj+32Q33Q!sB+IeQ3If4g01<?S3Jg01<YS3Kg01=?S3L!v|'O2Q3<eO1S3M!w+9g!tN$O2S3NO1S3O!t,&P!w+&P!sl&f;Q3JQ3KQ!t%&!~B%2r!t%$Q!}h9h!t-$O2S3RO1S3S!zS&T!t%&T!}h'-0!s%+!v7$!s%6g01=`S3Ug01>@S3Vg01>lS3Wg01?XS3X!sI%@AS3Y!s1&jS3ZQ!s%'g01AIS3[O1O1S3\O1S3]O1S3^O2S3_Q!sf$Q!sa$Q3]O2S3`!s4'[O2S3aO3O3g01AhS3!zO$cQ3UQ3VQ!s/A1zQ3V!#;@%3!si&BTS3d!s=$g01C4S3e!t5$!s+3g01CRS3fQ10O1f8g01D0S3gQ10f8O2S3hO4f8Q!s7%4O2O4f2!sk1!s@$6O2S3if8Q!so&!s[%!sG-7O2S3j!sG/O4O4f1!t_5!sW&5O2!su03!t%1!sl,g01DNS3k!s7$g01DlS3lg01EPS3m!s;'F;S3ng01FZS3oQ3og01G:S3pQ3lQ!sL&Q3nQ!sB$Q3pg01GZS3q!sB:H>S3r!vZ%HiS3s!yP$<!#JI,3tO2S3ug01ILS3vg01J3S3w!sN$CO2S3x!u-$JVS3yO7S3zg01K6S3{Q3oO1Q!tG9Q!tB$Q!t=,7O1O2S3|Q3v!s<&!#V#%!$/t'3}O1S3~O2S40O4Q3yO7O8Q!t5+!ur8!s=<zQ!tnN25Q3~O1S41O2S42!tq$x!tQd!tF@ug01KXS43!t8,S44!t9'g01L?S45!t#WQ43Q3|!sz&g01LcS46!sX7f:O6!uVG!tU:!s{:;O6!tpB|!tp$u!v~'7!v~Yg01MGS47!xm:O6S48!xrI40Q!{\$MkS49!|7%NNS4:!vm'2O!vo$3!y#~!zG-1<Q3tO1S4;!|?$4<Q!y:/!tI+!y2W!sr&!t8-26O1S4=!t8%>!t2'!xH:<!yEw=!yEC4>Q43Q4<!yEM!w,@xg01O1S4?!#4I&;O2S4@!}9+A!t,bQ!t$+!#6_&2S4B!x+3!t&W4>!#4F/S4C!tya|!su2D!#60I!uY$!|7$Q4@!s/'BQ3xO3!|2-!s$7g01OX!t%,pO2S4Eg01P:f0f2Q3JQ2Sg01PlS4FO2Q1H!s6%QLf0f2O2Q4FO3dg01R8!x$$Cf1O3O4S4Gi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__p!t>%<i2=4__p!t>%=i2>4__p!t>%>i2?4__p!t>%?!#D0F!#G\$f!#G}$S4H!s6&5f4!#GH'!s8%3!sH&I!s6&9!#HW/qf4!#>'$4J!#J8$f5f7O2f;!#Ic'11f<Q2qf7f5!#L;$!sl$6!sl$g01RWS4K!sQ%S4L!sD&8!#Lw$f7f<O2f9!#La-qf;!#WP%!t<$<f;O2f@!t</A!sK$f<!t<%9Q1C!$Ed$!s0$9!tP+>!uN&MQ4M!#Z9'f;Q23f<!#Ku%!#V<0!s+\124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!$$2+!#J0,jp+01iO2S4NO!#QZ%4O!ub%4O!vE&!#Kh,4NO1S4!#KI$S4QO2S4R!sR$Q!x2&SQ2nQ!sG&Q1ZQ4OQ4Q!s7%!#\E$!#[D2j!#[D'j!#\6'!sO%1vQ2V!s+$W!ts%!#]`0j!#]`2O1f4f5f6f2f8f<f1fAfBfkflOGi2@7__arith!}=$@i2A2H0!s2$Ai2B2H8!s2$B!x4+!tQ9f!tQ2g!tQ5!sb,!u^2g!u^+g!#^n/O2O2ei2C3H12!tS$Ci2D3H11!s3$Di2E3H1!ty%Ei2F2H9!s2$F!u#%i2G2H7!s2$Gi2H2H6!s2$Hi2I2H5!s2$Ii2J2H4!s2$Ji2K2H3!s2$K!uu'L1H!s1$Li2M7__sat3!sH%Mi2N!s7&!se%Ni2O5cstr!t^%Oi2P4cstr!s4$PQ!#`l$!vR2V!vR2W!#b_34T!#`|-4T!#`|$!#`d,X!s^%2O1S4U!yp&!sU$4UO2Q!#`V12d!#`G>2`!{L$fcO3Q!#`&-2e!#]C/Q2i!s9'Q!#_W'2g!#_C'Q2n!#`:&O2Q2h!#YH0!s@&Q!#^v-2o!#^T%o!t72v!#_]&Q!#^D-2u!#]z%u!#XF3!#^~'!#]u,!#^1&!#X/0!#^G31I!#]m+}!#Wm1!s?&S4VeQ4V!#]8%30O1S4W!#Xv%!#\k&36!#\T06!#W~&1I!s3'S4X!#\T1!#]n%!#\I-3;O2S4YQ2qQ3;!wz0Q2v!#]-'!#[w-3?!#[U%?!#[U4>!#Zl12n!#[i'!#[>1!#\#21I!#[R+E!#Z|2!s?%S4ZeQ4ZQ!#ZR-3H!#Y,%H!uv'!#Ym43NO1S4[!vy&\!sW%4\!yP'10!#W9&Q!#W&%!#U+%1O2Q!#TY%!#Fk;A!#AlW3x!#Jm-4EQ4G!}u$!#3v$!#41$!#>Q$4!tm$9Q1C!$SJ%!#;#%1!wB0!#:<$f0!#608h!~\2i!#7[5AO!tD%@!#4?$!s+$!#70Be!s~2f!#705!tt%e!sv$C!s+$D!s+$E!s+$!#6?%!s+$!ux%!#5\$I!s+$J!s+$K!t`-L!s+$M!s+$N!s+$Pi2Q1bn0112Q0002010!vc%Q!u3'0p+01V!$&e,p+01UO4O2S4]eQ4]!$'H$p+01!#6&%!u-$0!#rn%W!s3%1W!#4e%0!sx&Z!sx2YO!wq$3J!sI,[!sI2ZO4S4^!#@H'0Q4^O3S4_eQ4_!s_'!tB$!$I+%!#C>%!s:,3S4`eQ4`!sS&1WQ2sO1S4a!sT-4aO3S4beQ4b!sM'TQ2xO1S4c!sM+6Q4cO3S4deQ4d!#85%2|O1S4e!#8%/e!#8%-4X!#7t431Q1Zfj!#7o11UQ35O1S4f!#7w3!s9&Q!#pP-39O1S4!#8#04!#8#'1I!s3'S4!#8214!#825!tM&=O1S4!$EI$S4j!~Q&j!#8E3!sI&Q!#oc43AO1S4k!sh&l!v2%4l!#5I3!sI&!#oO23DO1S4m!#8`6!s<'!#o;13FO1S4n!sB%4n!#5Y1!s?&S4oeQ4oQ2iQ!#hb%Q!#nM-3RO1S4p!#8h/4p!#8h,!s3+!ve0p!#8e4!#j&-i!#3K$2O1S4q!#70%r!vq&r!#9%3!sI&!#9%/4QO2Q4S!vV0P!#8y4!t@+kp+01j!t@%s!#956!s<'!#mM7l!si$!sd%t!sN%4t!vn3!s?%S4ueQ4uQ!#lu:m!sv$!sq%v!sX&w!uq&w!#9h<!sc%n!sh$O2S4xO!#IM&y!sc&y!zI'!#OJ,!#OM?!s%4!#jn%WQ!#lU&S4S4z!s1&]S4{!sN$:Q1>!#W'$|Q!sD$!#lD0Z!s%U^O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5!#fq$5<O1O2!ta054O2S5=g01TFS5>!uF%ToS5?!s1%UP!#YM&5@!sY'!s4$AO3S5BO3S5CO3S5DQ5DO3O3!t'&!ur%!u{'g01UnS5E!s1%VWS5FQ!#g-%tO1S5Gg01W8S5!yq$!tH$!$i@&O2Q1;!s9'CO2S5IO4S5JO3O2S5K!t<0!tl&6O2S5L!s4'7O2S5MO3!t`'!wm$2RO2S5NQ5MO3S5OO3S5PO3S5Q!u6:Q!t82!t,,0O2S5RO3S5S!sB'NQ!s7%TO3S5UO3S5V!s}?aO3S5W!sH3!tu%;O2S5X!uU'`!w%'!sc&X!un03\O2S5Y!sJ&!s$,Q3bO2S5Z!{#&!s/5!{9'!tI0!$;4'!s%&JO1!s$%S5[!x|%\!{F0!yP$Q!y9,:O2S5]O3S5^Q!y7%_Q5_!y75!t;'25Q!t#$!t%$`!t%@!xh$aO3!s6&4}O2S5bO3S5c!t1C!$Fs2?!uL'!uP%d!tM%e!w#'cQ3`!sv4!sE/5Y!sE5!u32]!s/'a!s/'AQ3!tt$O3S5f!u$7!t0,f!tO@!s;%!v4&5O2S5gQ!v7$!te7!wu'!};$Q!}6%1<Q3~O1Q!|]%!sA03}!s<&!sp5X!sp64;!sU&S5hQ5P!s[>hQ5U!sE@!#{,$!u33!}Q45\Q!|f45\Q!|X4!vL,`!z?Dd!z?%!s`'Y!w$1;O2Q5B!|c'!u48Y!wA'!tJ25Y!#8O,!|N&iO3!s$G!}u&j!}l'j!#}f4!#M]+!#}\8!#{W&f>!#N#%=O2S5kO4f4Q3h!#}K9<O2S5lf6!s5&>O2O4!sg+!~<$m!#};A;O2S5nf>!#}2,!sf'9O2S5o!#}O$!sX%jf5!#~<0!#OpB!#rS\1!uu$p!#kU05q!#PgI!#|?-IO2S5r!#tVb!tIL!#ta-}O1S5s!y`%t!uA2u!#v1x5p!#uql!sr&|!#uYA@O6S5v!#u\tAO6S5w!#{~F5pO!#{~`Q!#{y95qO6!xfI5rQ3v!#Wr&:!v\&5tO!#{l~!#{l%42!xa0S5x!xd`!su%!#{?CBO6S5y!xduCO6S5z!#{EG2O!#{Ei!#z>,6O2S5{!vi+|!t$awQ!#FF'}Q4?Q!#{;'S5~!t$a!t|$5sO2S60!u5,5GO2S61!~[3!ylX9!{='!u;%;O2S62O3!t;,4!s9$3!t;h:!tA,!#aF+!$5=&!#LI%64O3Q5{O3Q4BO3S65Q3vQ60!tNJ!#~XD!#~'-!{0P!ytF64!xg'66!{`;DO6!u=FA!ts~!vj'S67!sVA!z2%!#<D+7!tcx!$;t$!#Pq&S68!|Q$!x_,!yh@!{|%!si%@O2S69!#34h!zc/61!zx&!|2&LO2S6:Q5pO3O3Q!|<'!|16!{rF@!{L&;!si$5!#98'!s$G!#j[@!$'Z$!$'R$!$'J$!$'B$!$':$!$'2$!$'&&R4__x!s:%Ri2S5__x10!s5$Si2T!s5$!$'H$Ti2U!s5$!$'I$Ui2V!s5$!tB%Vi2W!s5$!tK%W!s+$<!s+$=!s+$>!s+$?i2X4__p!tk%X!#[M\!#fO$4Q!$zo+f;f:!$+'15!sE/?!#_2/q!$'J$!$&g&7f=O2!#l|$!sf%1fBQ2qf=f7O!$'}+8!sv%!$'x&!s<&>!$'u%9fBO2f?!$'u0A!t4/BfAO2fF!t4/G!sK$fBO!$'u+:!s0%2R!$'u$9fAf>!s9&3fCQ2!$+a%!#av&!$p_%f;!u9$>O2f<O2f!un,G!u'$S6<Q6!#co+f!|?$=fP!tD+?O2S6>!sG,H!tJ%HfI!ti%!s>%!%En%!sC'!%Gq'!$bU%fG!t^$LfF!s=$!ty$!sR%Q22fCfDO2!u#,CfE!v+%fDO!$-'j!s+S!$-[TR!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!$/#5!s+$Xf0Q19fFQ1Np+0!#p<$o!xh,!#dt-!sC+S6?O1S6@!#dw$6A!sS%6!yn'!#f9,!sO%!$V{%6!sD&6!$V{$Q2nQ!sA&Q1ZQ6AQ6C!s7$O!s]$!t:$Q2<p+022Q1YfEfFfGfH!$-S1IfJfXf]fafqfrfvf~p!$u$&[fLOVpB!#vH622fE!xg1EfCO2!|;$!xg$!#u|wi2Y6heq_n!$:|$Yi2Z!s6$cn!s6$Zi2[!s6$sz!s6$[i2\!s6$hd!s6$\!u0&3f2!u0/3f1O2f0O2f!$lJ$!#uM-\!#uM1[O4S6D!}^'f1Q6DO3S6EeQ6E!#uM/\!#uM,4!s:-3S6FeQ6F!#uM,xO1S6G!sT-6GO3S6HeQ6H!#uM,|O1S6I!sM+7Q6IO3S6JeQ6JQ2_Q!$&4&!#u7%W!#uE$4Y!|'/!sN$fQ1Zfk!#u=-4h!#u,/g!#u,14i!#t}0i!#t}&4j!#q31i!#tr44l!#m<%l!#t_4k!#t_7!#sZ%S6K!{T&K!#tW4m!#tW4!#su&!#pk1n!sP24\Q4[!#pO2!$&-%6LeQ6L!uz$!#sM&!#t?&4q!#t70q!#p?&4r!uz2q!#t/-4R!ur$Q!#s`4P!#s`41I!#rj&S6!$we%6M!ur5s!#ss4!#ry&!ur2t!sP24wQ4v!ur3!#ri%6NeQ6N!#sC54!z^$!$a'%6!$a'%6P!#s7Bop+01nO2S6QO1S6R!w$&S!sf&S!#s:`!#j|@!#hV+:!#hM%6T!#Eb$U!#c7&!#gU$!#it1<O2!#b]'!s9&2O2S6V!sV'R!#gZ%O3S6W!#g16!t/+6WQ!#bd$!tp1!#n['!#gP-!#f^'6X!#d&0=Q5b!#cw+N!s4$O3S6Y!t#=6X!#fc6!te+5L!u+7!te,=Q5=O!#fF>4!#l?$2S6Z!sZ-YO3S6[!tC3!sH/iO3S6\!t#>!#mR/>O1S6]!#mW,!#g^'=!#r3$6^!uX<Y!sH&_!sH<i!w+4g!w+0g!#f{+!sfI!#p;%~O2S6`!sq/6`!sq+!sk6!tu$aO3!s$;!#hm$6b!{T&!s/5!{f;!vY$2S6c!tq,!yJ06[!s/'\!uY1cQ!vw45NQ!vi$!s4,a!tr6d!ti'd!#jaU5of=Q5lO4f=Q3j!#jR35nf5Q5k!sE%h!#j7;5mf4!$hE9=!sO'if=!#j$h!$e%P8O2S6eQ3vQ!$fLo!#h[]!$e5+Q!$e0\6e!#bKA?!$^d_5v!#WtAe!$dkgQ!$dJO!#gR/3u!#gR$6e!#gRd!#f}g!#lc+5w!w@_y!xmB|!#fGn!#Xz$!#b&75rO3Q4>!#ar'f!#c<f!$EV%>!srJ!#fqa!uB&0Q!#e\1=O2S6g!uFg6fQ3vQ!#fPK!#d^D!}+C!#uh-!yxZ!wgF!#c,'Q5z!#e7~!#e7E!vy,!v8@3!#co/!v:y!#d|$!#mB,!sS@1!sS$!#dq6!zq@!#cQ&5}!#d9%;!#54'O!#cL~!#cL/!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!#bi5!s+$!#baZ!$gY'9f7!#M='4IQ4M!s2'!$g8+!$ez:!$g8$!$fu';!$fu'AO2f=!#a~0@!#a~-Af?O2fE!sy/FQ2qf?fA!#_u'2f7f8!#Wb-7f>!#ci$f8!#\a+fBO2S6h!sX$R!#bX'3f@!#`J$=O!#bE5B!tJ%f<!uM$!#bE&E!#bE%iQ6i!#a|+EO2S6jfOO2Q!#b;$6jQ19fE!#aW%!#b40E!tM$fE!#b4-2fBQ2R!u>$fBf!$Tj0!s+~!s+-!#aYr!#aSAG!#aS%1p+0!%`t&!#aS3!sC'S6k!$GI&6!$N&%6l!#aP5kO1S6m!#TF%n!sO&n!#aP+m!#aP&fFQ6lQ6nfG!s;$O!sa$!t;$Q2<Q1YfHfI!#aK1EfJfKf^fbfrfsfwp+01@p!%V~&\OT!~1$!#aL6F!xG+!&,j$!$X=}Y!s+$Z!s+$[!s+$!#`o&4!tS+4f!%mZ$!#`b-]!#`b1\O4S6o!{{'f2Q6oO3S6peQ6p!#`b/]!#`b,5!s:-3S6qeQ6q!#`b,|O1S6r!sT-6rO3S6seQ6s!#`b+30O1S6t!sM+8Q6tO3S6ueQ6uQ2_Q36!$AS8!s%+6T!$AZ,6v!s1,wO1S6x!yI+36!s1+6xO2S6y!yb,3>!s:$!}:1Q2_Q4gQ6xflO3Q!sU/4i!sU0Q2i!s9'!%Cj+6x!#3?%zO1S6{!#\m&k!#_&%6xQ2nQ4k!so&!s|$!s3'!#_2/!s;%Q!%CP$!u/%|!#\]/4m!s=&}!#\F%}!tk2v!sI'!sD$!te$2S6~!#_[%6x!sk$n!sk%7!$b4%70!#_[4!sI%Q6z!#_[,[!s:%!#_[1[!sP21IQ3S!s:%3S!#_c1!s?&S71eQ71!vi$q!se&!vS+P!vS1P!vS/P!vS7!s;%Q!vH3s!t9&2!v&%72!vH5!sI%Q!v=3t!s`&3!v=&3!v=5t!v=6v!v=8v!v=56O!s:&O!v=2!s?&S74eQ74f4!%DN/!u}&6|eS7!&C&&!#5u-QO1S76!sg&7!uk&7!s]&f;Q!s[46@!sS&8!sS&8!v@'!#?$I3UQ3Vg01WYS79Q3a!$W7-XES7!#PB$X!s+$!#b<$8O2S7;Q5LO3Q!sE/5iQ5!#Z#+6a!#[,8!$Ok'!&G5/!s%7!%4P%!sP5!$M{/!s$F2Q5i!#[S-3aO3S7<!#[1+!#\$-M!uO%!uI&S!s/'!#eK$!#d%$=Q!$VV%@Q1;Q5IO4O3Q7;!s\,O!s/'=!v''!#ec'T!#cQ%!#\}3O2!#\|%79!w519O2S7!so'5R!#dX'!#_,6!zP$3a!tX,^!s/'g!ta35B!tX0!tR1!t'+!xN0M!#bR$!s:/7!#dT$!u]'!$QI'iQ!v~;gQ3!#ck+!vu3JO3Q!$YR,5N!$R8'!tp&!#`70!#`3Dnf6!#_9,!#_Q-!#`='!$L9%5Q!$KF8jf<Q!$Jx0!t$%l!%If/<!#`0g!%@[:!#OT?wQ!xg&S7!%8o0!$D=J4B!#[i27>!$:o+!%>[$O3Q63!#[vN!u%@!#b?$7O2S7?Q3v!$9h+!s}`!$FU$!#`n+!srB6!t<b}!#UF0!#Ye_BQ!$yS-7>O!$@8h@!#ZY+3}O2S7@!w-h{!$:M,!#Co?!#Cu%w!#7>8S7AO1S7BO2S7C!tg&S7!#[/`!#_w47?Q6gO3Q60O3!#`%$3vQ4!v#h63!#\D~!#\D,!#_Y+!#i&9>!$BmF!$J?b!tY$7?!uda4A!zrG!$KB'O7S7E!y$a!xz/@!y7&6:!|s%!$A/+!{5/7A!z]%FO2S7G!uf3!uO:7E!xOWg01XnQ!~a&@!tY%7!$R,+!sw966!v|<!#j99|Q7D!sv=!v^L4B!vU$!vS+!v;-!siF!$ET,1:!%Q0$7HO2!$E|04!sH,6vO1S7I!$$m$!$F3$G!$ge%!tT$4?Q!#3>'!s$-!#`v~!#`vH<!#HJJ6z!$B`22!#MN'f<!#^^%3!sG06f3!$DU,<!%u>&!&d?$9Q2R!#^h$9f6Q23f5!#K7&19f6!#_;%f:Q7BO!#_43=f>!#aS$!#`#%!t3'@Q!$EP$1Q6=f!&1+&C!$CN&1CfAO2S7J!#_O+!tN&!sv$!tc&!t/$B!$B/$!t`'2;O2Q7!sw$1!t+$>Q19f?f!&cX/1YQS7Kf@f?O!#O`$Q11Q!t;&1Q6hQ19fB!uE$O!&$,/f!#M+$!t3/!&&&&7H!sI&AQ7IO2!yj%!t'&!so%!s$'!#VX-!s+t!#`Zl<!#`<$H!#`<%2p+02!&SB$!%&o,!s=+S7LO1S7M!v>&1!s=%1fIfGQ1IQ!s?&fHfJp+024Q1UQ7LO1Q1T!s-%7MQ1O!s1$f8fAfCfKfLfYfZf^fcftfxf|p!&8g&EfNO!#^?$!#_Z1!&W}0!#RR$N!wj%7NQ76!x<-7KQ76Q!sD$!xm'!s_&T!s_&O!yX+!#[p%!&,P%6R!y-6Q!#Sb%!y/?Q7O!y0C!#aU~!#aU5!vN12sO1S7!$L]%7PQ1R!s9&Q!vV2QQ!sL%Y!vV2!sT%R!vV22t!v'&t!&>\323Q7!$=c$!&=a0!vV3R!vV0!$?h$=!vV0Q1A!tM$ei2]2B!#6z$]i2^2B!#74$^i2_2!$F7%_i2`2!$Fc%`i2a2!$F_%ai2b2!$G3%bi2c2H!%P]$ci2d3S3!s{%di2e2_HpB012ei2f2K!$UB$ff1f0O2n20!&/D&12!s/&!sF$Li2g2K!$U}$g!sR+1!sR;h2K!s2%h!sR=i2i2H!tL%ii2j2H!t+%j!tX=i2k1a!u=$ki2l2C!#:<$li2m2C!so%m!u=En2C!t7%n!t7?o2c!%PT$oi2p2A!#;H$pi2q3_!tv&q!t9Er3_H!s3%r!sSC!s+$e!vK?s2F!#<j$si2t2F!#<|$t!tSEu2F!u4%u!sREv2F!vr%v!sREw2F!w:%w!x}Ex2F!vS%x!sR?!w4%y2W!u^%yi2z3_H!t_%z!t_E{3_!ye&{!w4Hq!sLH!x$f|2Hc!sL$|i2}2HC!s2$}i2~2HA!s2$~i303HfrpB0130i314Hcap!s4$1!unD322Hq!sR$2!sRE33Hwf!sS$3!sSE43Hao!sS$4!u{H0i352st!sX$5i367CNT_CAP!s7$6i379ALLOC!s9+7i388PRIM!s8+8o").
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the frame of an allocator action                                                                               *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Section AFreeOwnS. Context {rc : runConstT}.

Definition AKLf (AKL : Model -> Prop) (mo0 mo : Model) : Prop := AKL mo /\ vm_only mo0 mo /\ minv (ModelX.strip mo) /\ m_halted mo = None.

Lemma aev_ok_frame : forall AV AKL mo0 e,
  (forall n dec, aev_tree ATOP e = enode n dec -> mem_node n) -> aev_ok AV AKL e -> aev_ok AV (AKLf AKL mo0) e.
Proof.
  ltac2:(KReplay.run1z (kr_t_AFreeOwn ()) [] "#%@ap%1p%2p'2g01BTS10g01YnS11g0000S12Q12O2O1g01ZNS13p-0pB1000Q13g01[Dg01\QS14g01][S15g01^cS16Q12O1!sQ%S17g00F5S18g01_EQ!sT$`P!sI$O2S19g01a]S1:g01bnS1;p,2rcO1f2O2g01d9S1<Q14Q12f1f0O4S1=O3g01eBS1>f!t6+i203decpB1120i211n!s1$1g01fOS1?!s|$f4f3f1O4!sv$7Q18Q19Q1:Q!tC,4O2Q!t/&gYS1@Q!u{$g01h3S1Af9!sQ-6f0O4i221apB0122O2!v5%iKS1Bf9f8f0O3g002lS1Cf:f1O1Q1Cg01j`S1Df9f1O2!s7%kkS1Eg01m3S1Ff1O!sP$8Q16g01n>S1Gg01naS1Hg00`ES1IQ!s%1g00<dO!s^$S1J!s/%!s3%KO1S1Lg01o?S1Mf1!x:$K6Q!s?%NO3O!w+$206S1Of6f!u;$CQ15Q13Q10g021BS1PO1g0228S1Qf:f6f!wP%5S1R!sS$8Q10Q1PO1f1g00YnS1S!s5$O3S1TQ!vb'!sQ'!y3%f;f4!s|$3AS1UQ12f0O2S1VO3!sN$AfB!w0-?f0O4Q1BfAf@f3!u'%!w:'O2!xn'33evs!xc$3i243mo'!s3$4i253rsp!s3$5!t+$K!wo%6fS1Wg023cS1Xf9f5!yw%!yh$!s^$64code!s4$6!u>$5!s%$@!v;$3!s/$!uo%!s-,R!tf$3!tn&4!s-&5O!tx-f0f<f3!x{$Q1Df<!z2%CQ1EQ1Ff4!xl+LQ1Mf4O1Q!wn'!sW&=f5!sW/5!sW15!sW+Q1Of:f6!x@1!tu&Qf>f:!x6,Y!sI$!wr<?!tU%!wc,F!wc-C!wc'EfD!wc;!w\%!vu%!wN2Q1WQ1Xf=f9!wD1!w<PY!w<GQ1Df?f7!vZ/8!vZ18!vZ-!sI'9!sI19!sI&Q1Of>f:!v{:Bf>!v{,Z!v{AC!v{3J!v{-G!v{'IfH!v{]Af=!v{^Z!v{I!vL$;!vL1<!vL-Af=O2fCf!}|%?!z?$0O7!v^8EfA!v^,[!v^AF!v^3M!v^-Jf0O4fLf3O1!vYYDf@!vY^[!vY?!up8FfB!up,\!upAG!up3N!up-K!up$M!up]EfA!up^\!up=!un8GfC!un,]!unAH!un3O!un-L!|@'N!us$!|@ZFfB!us^]!xe?f0!ut5HfD!ut'!uqAI!uq3P!uq-M!xa$O!xa]HfD!ul^QfIfE!u='!xmB!tC-IfE!tC`JfF!tCC!z08KfG!z0,^!w=AL!w=3S!w=-P!z0'RfQ!z0]JfF!u}^^!z0C!t8-KfG!w7`MfI!w7Cg024lS1_!w<5NfJ!w<,`!w<AO!w<+S1a!w?&V!w?-Sf0O4S1bQ1BfUfT!wB]MfI!v07S1c!v3J`!v#;S1dO2!u|3`f9f3!u|&4!uy7!uc%bfU!~%5!vA'!sr%f2Q!#H:'!vd;P!#DA$!zz,W!va-Tf0O4fVf4!t61!t423!t4EQf6!t41X!t4-U!|0'WfVf5!wl3f0!t:/4!t:ES!#C/$!t:,Z!t:-W!uH$Yf7!uH3!sr9T!#CX$!sr,[!sr-X!sr$Zf8!sr/!v:27!t~EUf:!t21\!t2-Y!v:'[fZf9!v:7!su3Vf;!su1]!su-Z!u%$\f:!u%%!sa2W!#Bp$UQ12f1O2!sh+^!sh-[f1O4f]f;O1!xw4;!ucEYf>!tl1`!t&-]!uc'_f^f=!xw:!so1!tz$3!tz-a!sv-^f4O4f`f>!tz+Afb!sF-_f5O4faf?O1!u@2?!u@E]fB!u@1d!t$-a!u@'cfbfA!u@7!sV37O4fdfBO1fbf`f_f^O3Q1>f`!ti&EQ1Ff]!#Ge$!tU%LQ1Mf]O!#Gh&CQ14p-0fag025GS1efcf_O2S1fQ1efbf^O2S1gQ1efdf`O2S1hQ1gQ!sD%af]O2S1i!s8$gg026PS1jfefaO2!sI$h!s+$!s/%!s[%i!s+$j!ss%!sD'gQ1fi272fdi284bufsi294pathi2:3bufi2;5counti2<3reqi2=4addri2>3leni2?4proti2@5flagsi2A2fli2B2bsi2C3offi2D6whencei2E5rmdiri2F2n0i2G6advicei2H7stat!t?$I4sizen01121000G20127128101293!s3%:12;10127!sC&<00101261012<4012=12>12?12@2!s4&3!s<,2012912A!sc&B!s{&C12D!s{+912E00!sH&F!sc,!t]'H20!tU$I!te$!sp'g027]S1k!wg%!}g%Df^fEO2fO!y&&_!y&4`!y&4dQ1efffbO2S1lQ1e!xH%S1mQ1efgfcO2S1nQ1mQ1l!xQ$m!s%$jfhfdO2S1o!s>$n!s+$!s/%!sP+lQ1j!sh%!sD'mQ1l!w4~!w4~Q1k!{5%!#5p-!vp$a!vp4e!v-'e!vC'p!v:1!v7$ifeO2!s;$p!s+$!s/%!sM+nQ1o!s>'lQ1n!vU~!vU~Q1k!yf%!z\%bfI!#7Q'!v[$c!v[4hQ1efjffO2S1qQ1e!vF%S1rQ1efkfgO2S1sQ1rQ1q!vO$r!s%$jflfhO2S1t!s>$s!s+$!s/%!sP+qQ1j!sh%!sD'rQ1q!vv~!vv~Q1k!yr%!zK&!vY$i!uo'e!v+'u!u{1!ux$mfiO2!s;$u!s+$!s/%!sM+sQ1t!s>'qQ1s!v>~!v>~Q1k!|o'DfffM!z4%!vD$kQ1e!u{%S1v!ur$efnfjO2S1w!s5$v!v2'uQ1jfofkO2!s;$w!s+$!s/%!sM+vQ1j!se%!sD'uQ1v!vS~!vS~Q1k!yO%Q14!}Y$!#oF1qO2Q!#p^'0fmO4O3!vs&1Q1ef3fmO2S1xQ1ef2flO2S1yQ1ef4fnO2S1zQ1yQ!sD%1fkO2S1{!s8$yQ1jf5foO2!sD$z!s+$!s/%!sV%{!s+$j!sn%!sD'yQ1x!w,~!w,~!#R745fo!#ZaHt!#VJ2{!we-xf0O4fz!#ZaN!#Q~,5fo!#U0_7fq!#YAD!ua%WfVfUO5Q1>!#O_$DfqfXO2i2J3Hm!#vy$Ji2K3Hst!s3$Ki2L2H!u1%Li2M2H2!s2$Mi2N2H!t}%Ni2O2H!#qy$Oi2P2H!so%Pfm!ve$0!s%$GQ1HQ!#u<&S1|O1!{N7tO2S1}!{Q+g028dS1~!uS$2fp!{]%eQ1~f2f1O2!zT%!xB2Q1~f6f5O2S20fr!xLIw!xL3~!tc-{!xL$}!xL5S21!xOGQ!tV$!xP^Q1~f8f7O2ft!xWF!t=%ZfYfX!xX$Q1~f7f6!#~P$29nS22Q1Dftf[O2S23f0O2S24!sg$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$8!s+$7!w_%Q1|!x;7rO2S25!x;/:MS26f0O1fn!x9'26f1O1fl!x7726f5O1fp!x2Iu!x23|!tZ-y!x2${!x277!x2I!tZ'!x6_26f7O1!zS,!x4@!t?'XfWfV!x8%26f6O1O1Q!x1%rfYO2S28!x1%9!x1R9f0O1!vh'2!x/7vO2S2:!x//;WS2;!u4&3fr!x3+;!#^X$O3fp!x78;f7!}J$3S2<!{',!x>Ay!x>2p+01A!tl-}f0O4p+01@!xD7=!xDI<ft!x@a;f9!}R$3fv!xDH<ftf\f[fZ!x@&;f8!}T$3!xD+vf]O2S2>!xD%?!xDR;!s+$:!s+$7!wp'!xN,!}F1<aS2@!}F2@!}F>@!}F2!|JK@!|Jg@!|JN@!|J6@!|J'!|7S7!|7/!|4%!#:A/=kS2A!#:A22A!#:A>2A!#:A&B!#:A,!#9EJB!#9Ea2A!#9EOB!#9E02A!#9E&Q!#9,S<!vo&!#9,%!#3y4pO2S2C!v|/?5S2Dfl!vv+D!#Ih$!vp4Dfn!#3^Hs!#8v2z!tN-wf0O4fy!#3X6E!wcIDfn!wcaD!|o,!w]@DfnfVfUfT!w]&D!#3H'pfWO!$6X$2F!wgM!#3':@?S2G!#3'1G!#3'=G!#3'YG!#3'fG!#3'MG!#3'5G!#3'Z6!#3''!va6AIS2H!va2H!va>H!vaZH!vagH!vaNH!va6H!va%g02BSS2IQ28!}7'!t3%fX!#l3-!s=%1Q1Kg02BnO2S2JO1S2Kg02CMS2LfZO1Q1SQ!s=%MO3O2g02DGS2N!tz,ZfYfXg01:RS2Of1O7O3!x-R<!#AD1!#4L7xO2!xE/E[S2P!#xb+ft!xK%jQ2Pf4!#AH%4fr!xQ8P!#>6$f5O4S2Q!#>{+!#4j@{!#AJ5C!to,!#AD$!#AM%B!#QEXQ!t\$!yX`Pf:!#AL%4S2Rfx!yaHQfvf^f]f\!y]&P!si%f6O4O1Q2IQ1Dfxf_O!#u32^!yd12KQ2Lf`O1Q!yB%Q2NQ!tR$`f_f^f0!y3X@!s+$!#Bi$>!s+$=!#~I-!#>X;FeS2S!#;3$!#>X,S!#>X?S!#>X&T!#>XUT!#>XbS!#>X$S2U!#>[IT!#>[1S!#>[+IQ23!ws2Z!ws7\!ws1U!#GH&Q!~%Z!wh'!w>$!~-3!#L>0GoS2V!u^&!#L>-V!#L>AV!#L>+W!#L>,!#K<JW!#K<bV!#K<&S2X!#K?IW!#K?1V!#K?-IQ2>!wq2\!wq7^!wq1X!}j'!wq[!|a1!wN&Q1|!|_;I9S2Y!|_4Y!|_@Y!|_'Z!|_VZ!|_cY!#H9OZ!|\2Y!#H9\A!s+$9!{l-|!vq8JCS2[!vq4[!vq@[!vq'\!vqV\!vqc[!vqP\!vq2[!vq]B!s+$7!#3_FKMS2]!#3_5]!#3_A]!#3_+^!#3_U^!#3_b]!#WuQ^!#3\1]!#3\-!#WbRD!s+$C!w+&!~l+!#Gz8LWS2_!#Gz1_!#Gz=_!#GzY_!#Gzf_!#GzM_!#Gz5_!#Wba|g00n:!~^8MaS2`!~^4`!~^@`!~^'a!~^Va!~^c`!~^Pa!~^2`!~^]E!s+$!#6Q'!zS%!#WS/NkS2b!#WS,b!#WS9b!#WS,!#VWJb!#VWbb!#VWIb!#VW1bO1Q!#VGS!#=V8P5S2c!z'4c!z'@c!z''d!z'Vd!z'cc!z'Pd!z'2c!z']1!s+$!#9cGQ?S2e!#9c2jQ2e!#9cAe!#9c+f!#9cUf!#9cbe!#9cQf!#9c1e!#9c+g02RI!#P@%!#Ej%f1O8!w:RG!s+$!#Ee3!{5<ScS2g!{54g!{5@g!{5'h!{5Vh!{5cg!{5Ph!{52g!{5]H!s+$!{52!vq6TmS2i!vq4i!vq@i!vq'j!vqVj!vqci!vqPj!vq2i!vq]I!s+$:!vq'|!#A]7V7S2k!#A]1k!#A]=k!#A]Yk!#A]fk!#A]Mk!#A]5k!#A]Z!#{R+!#M;8WAS2l!zT4l!zT@l!zT'm!zTVm!zTcl!zTPm!zT2l!#M;i!$85%10G21!$85%112931!$85+1127!sC&<01111261112<41!$85/!s4&3!s<,21!$85%!sc%B!s{&C12D!s{+912E01!sH&1!sc,!t]'H21!$85%1129!sp'fkf1fWfSfRfNf<O7i2Q3_H!#=#$Q!ug%!uU&!uR$!s#$!$:l$000i2R1!#5C$Ri2S3_H0!s3$!#a=%n201!sX3!sS'T2_!s_%T!sR?212JQ1Df\fCO2g02XKf]fDfQf!$b4&EQ1FfD!$w80DO1!$VU%!${,0E!sM1E!sM%^!#[;$!#[U/E!$Y0DcfHO!#vW/j!#jY,g!tn%BfifhfG!$Y06!t_$G!t_1!sw$MfaO1O3g02Yd!s>&bO1!s0$8Q1Lf0Q1NO3i2U1o!sx$UfUQ1MfIO1f0O6!ss,IO!$Kx&_!uP/I!uPEgfL!uP1n!uP-k!uP'mflfK!uP/S2nO2fDg02ZBQ12Q2nf@!tK'!t$&ffKO!$^,&@!$^,,m!t/-jf@O4S2oQ1BflfkfJO3S2pO2f<Q1_Q2oQ2pf8Q1_flfJO!%,6&kfJO2S2q!xZ,JO1O1S2r!v/,J!v/&S2sO2S2tO2f7!sy$qQ2tg02Z\fkfcfJf[f6O5!s@$rQ2sf2f0O4!s$/i2V3Hh'!z[$Vi2W3Hh!{<%Wi2X4Hmi'!s4$X!{>+!|D6Y2a!{D%Yi2Z3Hv!st%Zi2[3HK!sf%[i2\3Hg!%67$\!ss=!|_']2Hd!s2$]!sRC!wv%!sL%i2^1x!sQ112^!s}-_3Hev!s3$_!s~?212!xv%!#64$!#dI$!#6L$!vj$1cQ1d!#83%!s=%!#6W%!s{21!t{8N!sL?2122i2`4Hphi!sT$`i2a2Hh!s2$ai2b3Hm!s?%b!t;Ci2c2H!ud%c!sREd2H!ud%d!sREe2m!}f%ei2f2Hg!s2$f!s+$!#9@$!sP%1Q!%<t&5Q1Bf4f3O2f2O4ei2g3Hok!sK$gi2h2Hm!s2$hi2i1e!s1$ii2j3mo!so%ji2k3AK!w'%ki2l2AV!s2$lo").
Qed.

Lemma EV_F_mem : forall FV e, EV_F FV e -> forall n dec, aev_tree ATOP e = enode n dec -> mem_node n.
Proof.
  intros FV e He n dec Hn.
  destruct e as [t|b|ad l p f|ad l|ad l p|ad l adv|w]; cbn [aev_tree] in Hn.
  - destruct He as [He|He]; cbn in He; contradiction.
  - apply enode_inj in Hn as [<- _]. first [exact I | (cbn [EV_F EV_A] in He;
      destruct He as [(_ & _ & [(_ & ->)|(_ & ->)])|[]]; vm_compute; reflexivity)].
  - apply enode_inj in Hn as [<- _]. first [exact I | (cbn [EV_F EV_A] in He;
      destruct He as [(_ & _ & [(_ & ->)|(_ & ->)])|[]]; vm_compute; reflexivity)].
  - apply enode_inj in Hn as [<- _]. first [exact I | (cbn [EV_F EV_A] in He;
      destruct He as [(_ & _ & [(_ & ->)|(_ & ->)])|[]]; vm_compute; reflexivity)].
  - apply enode_inj in Hn as [<- _]. first [exact I | (cbn [EV_F EV_A] in He;
      destruct He as [(_ & _ & [(_ & ->)|(_ & ->)])|[]]; vm_compute; reflexivity)].
  - apply enode_inj in Hn as [<- _]. first [exact I | (cbn [EV_F EV_A] in He;
      destruct He as [(_ & _ & [(_ & ->)|(_ & ->)])|[]]; vm_compute; reflexivity)].
  - unfold enode in Hn. discriminate.
Qed.

(** side 2's free of a live block, with the frame and the allocator facts *)
Theorem afreeD_totK_x : forall RESV p s mo ch,
  akeep (psa_m s) -> qshape (psa_m s) -> sec_ok RESV (psa_m s) -> (a_live (psa_m s)) !! p = Some ch ->
  0 <= chunk_size ch <= Q_MAX -> cls_room (get_cls (psa_m s) K_BATCH_CLASS) ->
  AKLw (RESV ++ asec_ranges (psa_m s)) mo -> minv (ModelX.strip mo) -> m_halted mo = None ->
  tglob nstep PhiPA (afreeD p s) mo ->
  STOTA (afreeD p s) mo (fun _ s' mo' => psa_so s' = psa_so s /\ akeep (psa_m s') /\ qshape (psa_m s')
     /\ sec_ok RESV (psa_m s') /\ AKLw (RESV ++ asec_ranges (psa_m s')) mo'
     /\ a_live (psa_m s') = delete p (a_live (psa_m s)) /\ incl (achunks (psa_m s')) (achunks (psa_m s))
     /\ (forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls (psa_m s) c) (get_cls (psa_m s') c))
     /\ a_nres (psa_m s') = a_nres (psa_m s)
     /\ vm_only mo mo' /\ minv (ModelX.strip mo') /\ m_halted mo' = None).
Proof.
  intros RESV p s mo ch HK HQS Hsec Hlive Hn Hroom HKL Hmi Hh HT.
  set (st := psa_m s) in *.
  set (FV := RESV ++ asec_ranges (afree_qs st p)).
  pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  pose proof (afree_qs_perm st p ch Hq Hlive (proj1 Hn)) as PQ.
  assert (PR : Permutation (asec_ranges st) (asec_ranges (afree_qs st p) ++ flat_map sec_iv (rec_chunks st p))).
  { unfold asec_ranges at 1 2. rewrite <- flat_map_app. apply flat_map_perm. exact PQ. }
  pose proof Hsec as (S1 & S2 & S3).
  pose proof (FOP_perm _ _ PR S2) as S2'.
  assert (INI : forall x, In x (asec_ranges (afree_qs st p)) -> In x (asec_ranges st)).
  { intros x Hx. apply (Permutation_in x (Permutation_sym PR)). apply in_or_app. left. exact Hx. }
  assert (CUR : Forall (CUF FV) (rec_chunks st p)).
  { rewrite Forall_forall. intros x Hx. assert (Hx0 : In x (achunks st)).
    { apply (Permutation_in x (Permutation_sym PQ)). apply in_or_app. right. exact Hx. }
    destruct x as [c n0|mb ms n0]; cbn [CUF].
    - destruct Hcap as (A1 & _). rewrite app_nil_r in A1. rewrite Forall_forall in A1. exact (A1 _ Hx0).
    - assert (HR : In (mb, mb + ms) (flat_map sec_iv (rec_chunks st p))) by (apply in_flat_map; exists (CSec mb ms n0); split; [exact Hx| left; reflexivity]).
      assert (HR0 : In (mb, mb + ms) (asec_ranges st)) by (apply (Permutation_in _ (Permutation_sym PR)); apply in_or_app; right; exact HR).
      rewrite Forall_forall in S1, S3. pose proof (S1 _ HR0) as (W1 & W2 & W3 & W4 & W5). cbn [fst snd] in W1, W2, W3, W4, W5.
      split; [lia|]. split; [exact W2|]. split; [lia|]. split; [replace ms with (mb + ms - mb) by lia; exact W4|]. split; [exact W5|].
      apply Forall_app. split.
      + rewrite Forall_forall. intros iv Hiv. pose proof (S3 _ HR0) as SR. rewrite Forall_forall in SR. specialize (SR iv Hiv).
        unfold ivd in SR. cbn [fst snd] in SR. lia.
      + rewrite Forall_forall. intros iv Hiv. pose proof (FOP_app_cross _ _ S2' iv (mb, mb + ms) Hiv HR) as D.
        unfold ivd in D. cbn [fst snd] in D. lia. }
  assert (GEV : gevents FV (EV_F FV) (afree st (Some p))).
  { refine (afree_gev FV (EV_F FV) (EV_A_F FV) (CUF FV) _ _ _ st p ch _ Hlive _).
    - intros c n0 H. exact H.
    - intros mb ms n0 H. right. exact H.
    - intros a l adv. right. exact I.
    - destruct Hao as [A1 _]. split; [lia|]. intros c Hc. destruct Hwf as (_ & _ & _ & _ & _ & W6).
      destruct (W6 c Hc) as (F1 & _ & F3 & _). lia.
    - cbv zeta. intros QC OV. unfold rec_chunks in CUR. rewrite Hlive in CUR. cbv zeta in CUR.
      rewrite (proj2 (Z.ltb_lt _ _) QC), (proj2 (Z.ltb_lt _ _) OV) in CUR. exact CUR. }
  destruct (afree_total_x FV ATOP st p ch Hao Hwf Hq Hcap Hlive Hn Hroom) as [m Htot].
  assert (HK0 : AKLf (AKLw FV) mo mo).
  { split; [eapply AKLw_incl; [|exact HKL]; apply incl_app; [apply incl_appl, incl_refl| apply incl_appr; exact INI]|].
    split; [apply vm_only_refl|]. split; [exact Hmi| exact Hh]. }
  unfold afreeD in HT |- *. unfold mbind at 1 in HT. unfold mbind at 1. unfold mget in HT |- *.
  cbn [ebind ITree.bind fst snd] in HT |- *.
  pose proof (tglob_ebind_l nstep PhiPA _ _ _ HT) as HTm.
  eapply STOT_bind.
  - exact (amembed_stot_g FV (AKLf (AKLw FV) mo) (EV_F FV)
             (fun e He => aev_ok_frame FV (AKLw FV) mo e (EV_F_mem FV e He) (aev_ok_EVF FV e He))
             _ _ m s mo HK0 GEV Htot HTm).
  - intros st' s' mo' (HP & -> & (HK' & Hv' & Hmi' & Hh')). cbv beta.
    change (mupd (set_ma st') s) with (mret tt (set_ma st' s)).
    eapply STOT_mono; [apply STOT_ret|]. intros a s2 mo2 (-> & -> & ->).
    destruct HP as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9) & CV & NR).
    assert (AC : achunks st' = achunks (afree_qs st p)).
    { unfold achunks. rewrite P7, P8, P9, (live_afree_qs st p ch Hlive). reflexivity. }
    assert (AR : asec_ranges st' = asec_ranges (afree_qs st p)) by (unfold asec_ranges; rewrite AC; reflexivity).
    cbn [psa_so psa_m set_ma]. split; [reflexivity|].
    split.
    { split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
      intros i c H. rewrite P6. rewrite P7 in H. apply lookup_delete_Some in H as [_ H]. exact (Hfr i c H). }
    split; [apply (qshape_queues (afree_qs st p)); [exact P8| exact P9| apply qshape_afree_qs; exact HQS]|].
    split.
    { unfold sec_ok. rewrite AR. split; [|split].
      - rewrite Forall_forall in S1 |- *. intros x Hx. apply S1. apply INI. exact Hx.
      - exact (FOP_app_l _ _ S2').
      - rewrite Forall_forall in S3 |- *. intros x Hx. apply S3. apply INI. exact Hx. }
    split; [rewrite AR; exact HK'|].
    split; [exact P7|]. split; [exact P5|]. split; [exact CV|]. split; [exact NR|].
    split; [exact Hv'|]. split; [exact Hmi'| exact Hh'].
Qed.

(** (b): free of an owned block at OWN_A *)
Theorem afreeD_STOT : forall RESV PRIM_CAP ALLOC_CAP CNT_CAP, afreeD_STOT_stmt RESV PRIM_CAP ALLOC_CAP CNT_CAP.
Proof.
  intros RESV PRIM_CAP ALLOC_CAP CNT_CAP X p n s mo HC HO HT.
  destruct HO as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14).
  destruct (O11 p n (or_introl eq_refl)) as (ch & Hlive & Hsz).
  pose proof (live_wf _ _ _ O3 Hlive) as Wch.
  assert (Hn0 : 0 <= chunk_size ch <= Q_MAX).
  { destruct Wch as (W1 & _). rewrite Forall_forall in O14. pose proof (O14 (p, n) (or_introl eq_refl)) as Q.
    cbn [snd] in Q. lia. }
  pose proof (cls_room_of_cap PRIM_CAP ALLOC_CAP CNT_CAP (psa_m s) K_BATCH_CLASS O1 O4 HC ltac:(unfold K_BATCH_CLASS; lia))
    as Hroom.
  assert (HP : forall x, In x ((p, n) :: X) -> 0 <= prim_bytes (snd x)).
  { intros [q m] Hx. cbn [snd]. destruct (O11 q m Hx) as (chq & Lq & Sq). apply prim_bytes_nonneg.
    destruct (live_wf _ _ _ O3 Lq) as (Wq & _). lia. }
  assert (NDp : ~ In p (map fst X)).
  { cbn [map] in O13. apply List.NoDup_cons_iff in O13 as [NI _]. exact NI. }
  eapply STOT_mono; [exact (afreeD_totK_x RESV p s mo ch O1 O2 O8 Hlive Hn0 Hroom O7 O9 O10 HT)|].
  intros u s' mo' (E1 & K1 & QS1 & SO1 & KL1 & L1 & INC1 & CV1 & NR1 & V1 & MI1 & H1).
  destruct (vm_only_tables mo mo' V1) as [F1 F2].
  split; [|split; [exact E1| split; [exact F1| exact F2]]].
  split; [exact K1|]. split; [exact QS1|].
  split; [rewrite Forall_forall in O3 |- *; intros x Hx; apply O3; apply INC1; exact Hx|].
  split; [exact (alloc_cap_step PRIM_CAP ALLOC_CAP CNT_CAP (psa_m s) (psa_m s') ((p, n) :: X) HC O1 O2 O3 O4 O12 HP O6 CV1)|].
  split; [rewrite NR1; exact O5|].
  split.
  { change (prim_sizesA ((p, n) :: X)) with (prim_bytes n + prim_sizesA X) in O6.
    pose proof (HP (p, n) (or_introl eq_refl)) as Pn. cbn [snd] in Pn. lia. }
  split; [exact KL1|]. split; [exact SO1|]. split; [exact MI1|]. split; [exact H1|].
  split.
  { intros q m Hq. destruct (O11 q m (or_intror Hq)) as (chq & Lq & Sq). exists chq. split; [|exact Sq].
    rewrite L1. rewrite lookup_delete_ne; [exact Lq|]. intros E. subst q. apply NDp. apply in_map_iff.
    exists (p, m). split; [reflexivity| exact Hq]. }
  split.
  { intros q chq Lq. rewrite L1 in Lq. apply lookup_delete_Some in Lq as [NE Lq].
    destruct (O12 q chq Lq) as [E|Hin]; [|exact Hin]. injection E as Ep _. congruence. }
  split.
  { cbn [map] in O13. apply List.NoDup_cons_iff in O13 as [_ O13']. exact O13'. }
  apply Forall_cons_iff in O14 as [_ O14']. exact O14'.
Qed.

End AFreeOwnS.
