(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg ABase ADepot_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ADepot () := KReplay.lz_vm "##mBI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00I;9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothW6ADepot7CANSEC26dstate00C!tH~!tH83dwfC46Stdlib5Lists4List2In!vb25Logic2eq00C:!tt~!tt/5hashU!v3~!v3;hd!uZ~!uZ13bkt!w1,!wI%7ListDef6Forall00C!wR73not!v:~!v:<s!tC~!tC95chain!ub~!ub;lk!{l83and00C5!|F&6ZArith6BinInt1Z2leK!#3g>1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!w1~!w19;!~H$_range!{S86eq_ind!v<<=mod_pos_boundK!#8N@1I!#5I&9micromega:ZM!s1';!t&%!un$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#;<<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_s!y56!#:y+1!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!}:~!}:92dN!#8$~!#8$8lk_ok!tE~!tE94dsi!w#~!w#:3dtf!#8,<ad!t`~!t`;BUD!t`<6to_na!#?I~!#?I9CNT!y$~!y$;ins!v%=of!v%$!~\;6length!#:X78!#:X$_r!uJ~!uJ9?absent_has_hash!#:h?2!#:JE8!sJF5!#8FH3!#98D!t`G3!#77;6option02!w=~!w=98!w6,!#8{?!th~!th:Adwf_!y'&budge!#ED<8eqb_spec!#;X;7reflect!#G/=3eqb!sC34Znat5Nat2Z9is_nonneg!#C6A!xx7!#C6:2!z>D5Psatz06!sOK4!zi>3Pol01!#He?3!t6K2!u|<3nat!sEC1!vBN1!~h@3!#JAF!#CeI!#DWE3!zBArefl!#7><eq_d!zb46Specif7sum!#C<$!sf<>pow_po!zE'!#OS74True!sj>:pow!sf9!wh,:comparison!sp>7!sL%e!#5NE7!ty85Fals!#\5~!#\5:9chain_ext!#H%73a!#J}9!xy27!|W>N!{g4!#I,%or01!ug~!ug9:!ug%cons!td<2!#IW5;ZifyClasses7rew_if!#DA=max!sjB9and_morph!sOB6eq!t:$!sLA5mkrel!#@U8iff!}C%!siDappI!#4Z?!#R#68ZifyInst@!#BJ$_!#ET$_eq!~~=max!#:B6!wI,!#T/F6!uGB;!wm&_rev!#:k=8inj_succ!zJ~!zJ:BUD_inser!#Hz~!#Hz85ucos!tE~!tE::CNT!ui'!xj77iff_sym!wv>7inj_iff".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition SSTF : Z := 0x1aba48.    (* [comment removed for export] *)
Definition SSPTR : Z := 0x1aba58.   (* [comment removed for export] *)
Definition SSST : Z := 0x1aba60.    (* [comment removed for export] *)
Definition TAB : Z := 0x1bba58.     (* [comment removed for export] *)
Definition NUNIQ : Z := 0x5bba58.   (* [comment removed for export] *)
Definition MAP1 : Z := 0x5bba68.    (* [comment removed for export] *)
(* [comment removed for export] *)
Definition MMUL : Z := 14313749767032793493.
Definition MMUL8 : Z := 3829533694005038248.
Definition MSEED : Z := 10900877739976798860.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition mz_mix (k : Z) : Z :=
  (Z.lxor (Z.shiftr ((k * 14313749767032793493) mod 18446744073709551616) 47)
          ((k * 14313749767032793493) mod 18446744073709551616) * 14313749767032793493) mod 18446744073709551616.
(* [comment removed for export] *)
Definition mz_add (h k : Z) : Z := (Z.lxor (mz_mix k) h * 14313749767032793493) mod 18446744073709551616.
Definition mz_adds (h : Z) (ks : list Z) : Z := fold_left mz_add ks h.
(* [comment removed for export] *)
Definition mz_init (sz : Z) : Z := Z.lxor ((sz * 3829533694005038248) mod 18446744073709551616) 10900877739976798860.
(* [comment removed for export] *)
Definition mz_fin (h : Z) : Z := let x2 := mz_mix (Z.lxor 0 h) in Z.lxor (Z.shiftr x2 47) x2.
(* [comment removed for export] *)
Definition hashU (u : list Z) : Z := mz_fin (mz_adds (mz_init (Z.of_nat (length u))) u).
Definition bkt (h : Z) : Z := h mod 1048576.
End CANSEC1.
Arguments hashU : simpl never.

Section CANSEC2. Context {rc : runConstT}.
Lemma lxor_range64 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lxor a b < 2^64.
Proof. intros. apply Z_lxor_range; assumption. Qed.
Lemma mz_mix_range : forall k, 0 <= mz_mix k < 2^64.
Proof. intros. unfold mz_mix. change 18446744073709551616 with (2^64). apply Z.mod_pos_bound. lia. Qed.
Lemma mz_add_range : forall h k, 0 <= mz_add h k < 2^64.
Proof. intros. unfold mz_add. change 18446744073709551616 with (2^64). apply Z.mod_pos_bound. lia. Qed.
Lemma mz_adds_range : forall ks h, 0 <= h < 2^64 -> 0 <= mz_adds h ks < 2^64.
Proof.
  intros ks. unfold mz_adds. induction ks as [|k ks IH] using rev_ind; intros h Hh; cbn; [exact Hh|].
  rewrite fold_left_app. cbn. apply mz_add_range.
Qed.
Lemma mz_init_range : forall sz, 0 <= mz_init sz < 2^64.
Proof.
  intros. unfold mz_init. apply lxor_range64; [| lia].
  change 18446744073709551616 with (2^64). apply Z.mod_pos_bound. lia.
Qed.
Lemma mz_fin_range : forall h, 0 <= mz_fin h < 2^64.
Proof.
  intros. unfold mz_fin. cbv zeta. pose proof (mz_mix_range (Z.lxor 0 h)).
  apply lxor_range64; [| lia]. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; lia.
Qed.
Lemma hashU_range : forall u, 0 <= hashU u < 2^64.
Proof. intros. unfold hashU. apply mz_fin_range. Qed.

(* [comment removed for export] *)
Example hashU_w1 : hashU [0x4a404; 0x4b754] = 0x16d5cde52f3ea9a5. Proof. vm_compute. reflexivity. Qed.
Example hashU_w2 : hashU [0x4a404] = 0xb68afe23a4732a43. Proof. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Fixpoint walk (lk : Z -> Z) (fuel : nat) (s : Z) : list Z :=
  match fuel with
  | O => []
  | S f => if s =? 0 then [] else s :: walk lk f (lk s)
  end.

(* [comment removed for export] *)
Definition lk_ok (lk : Z -> Z) (N : Z) : Prop := forall i, 1 <= i <= N -> 0 <= lk i < i.

Lemma walk_fuel : forall lk N, lk_ok lk N -> forall f f' s, 0 <= s <= N -> (Z.to_nat s <= f)%nat -> (Z.to_nat s <= f')%nat ->
  walk lk f s = walk lk f' s.
Proof.
  intros lk N LK f. induction f as [|f IH]; intros f' s Hs Hf Hf'.
  - assert (s = 0) by lia. subst s. destruct f'; [reflexivity|]. cbn. reflexivity.
  - destruct f' as [|f']. { assert (s = 0) by lia. subst s. cbn. reflexivity. }
    cbn. destruct (Z.eqb_spec s 0); [reflexivity|]. f_equal.
    pose proof (LK s ltac:(lia)). apply IH; lia.
Qed.

Lemma walk_unfold : forall lk N s, lk_ok lk N -> 1 <= s <= N ->
  walk lk (Z.to_nat s) s = s :: walk lk (Z.to_nat (lk s)) (lk s).
Proof.
  intros lk N s LK Hs. pose proof (LK s Hs).
  replace (Z.to_nat s) with (S (Z.to_nat s - 1)) by lia. cbn.
  destruct (Z.eqb_spec s 0); [lia|]. f_equal. eapply walk_fuel; eauto; lia.
Qed.

Lemma walk_0 : forall lk f, walk lk f 0 = [].
Proof. intros lk [|f]; reflexivity. Qed.

(* [comment removed for export] *)
Lemma walk_elems : forall lk N, lk_ok lk N -> forall f s, 0 <= s <= N ->
  Forall (fun j => 1 <= j <= N) (walk lk f s).
Proof.
  intros lk N LK f. induction f as [|f IH]; intros s Hs; cbn; [constructor|].
  destruct (Z.eqb_spec s 0); [constructor|]. constructor; [lia|]. pose proof (LK s ltac:(lia)). apply IH. lia.
Qed.

Definition chain (lk : Z -> Z) (s : Z) : list Z := walk lk (Z.to_nat s) s.

Lemma chain_0 : forall lk, chain lk 0 = []. Proof. intros; reflexivity. Qed.
Lemma chain_cons : forall lk N s, lk_ok lk N -> 1 <= s <= N -> chain lk s = s :: chain lk (lk s).
Proof. intros. unfold chain. eapply walk_unfold; eauto. Qed.
Lemma chain_elems : forall lk N s, lk_ok lk N -> 0 <= s <= N -> Forall (fun j => 1 <= j <= N) (chain lk s).
Proof. intros. unfold chain. eapply walk_elems; eauto. Qed.

(* [comment removed for export] *)
Lemma walk_ext : forall lk lk' N, lk_ok lk N -> (forall i, 1 <= i <= N -> lk' i = lk i) ->
  forall f s, 0 <= s <= N -> walk lk' f s = walk lk f s.
Proof.
  intros lk lk' N LK E f. induction f as [|f IH]; intros s Hs; cbn; [reflexivity|].
  destruct (Z.eqb_spec s 0); [reflexivity|]. pose proof (LK s ltac:(lia)). rewrite E by lia. f_equal. apply IH. lia.
Qed.
Lemma chain_ext : forall lk lk' N s, lk_ok lk N -> (forall i, 1 <= i <= N -> lk' i = lk i) -> 0 <= s <= N ->
  chain lk' s = chain lk s.
Proof. intros. unfold chain. eapply walk_ext; eauto. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Record dstate := mkD {
  dN : Z;          (* [comment removed for export] *)
  dhd : Z -> Z;    (* [comment removed for export] *)
  dhs : Z -> Z;    (* [comment removed for export] *)
  dlk : Z -> Z;    (* [comment removed for export] *)
  dsid : Z -> Z;   (* [comment removed for export] *)
  dtf : Z          (* [comment removed for export] *)
}.

(* [comment removed for export] *)
Fixpoint has_hash (hs : Z -> Z) (n : nat) (h : Z) : bool :=
  match n with O => false | S n' => (hs (Z.of_nat n) =? h) || has_hash hs n' h end.

Lemma has_hash_spec : forall hs n h, has_hash hs n h = true <-> exists i, 1 <= i <= Z.of_nat n /\ hs i = h.
Proof.
  intros hs n h. induction n as [|n IH]; cbn.
  - split; [discriminate|]. intros (i & Hi & _). lia.
  - rewrite Bool.orb_true_iff, Z.eqb_eq, IH. split.
    + intros [E | (i & Hi & E)]; [exists (Z.of_nat (S n)); split; [lia| exact E] | exists i; split; [lia| exact E]].
    + intros (i & Hi & E). destruct (Z.eq_dec i (Z.of_nat (S n))) as [->|]; [left; exact E | right; exists i; split; [lia|exact E]].
Qed.

(* [comment removed for export] *)
Definition ucost (u : list Z) : Z := Z.of_nat (length u) + 1.
Fixpoint BUD (U : list (list Z)) (hs : Z -> Z) (n : nat) : Z :=
  match U with [] => 0 | u :: U' => (if has_hash hs n (hashU u) then 0 else ucost u) + BUD U' hs n end.
Fixpoint CNT (U : list (list Z)) (hs : Z -> Z) (n : nat) : Z :=
  match U with [] => 0 | u :: U' => (if has_hash hs n (hashU u) then 0 else 1) + CNT U' hs n end.

Lemma BUD_nonneg : forall U hs n, 0 <= BUD U hs n.
Proof. induction U as [|u0 U IHU]; intros; cbn [BUD]; [lia|]. unfold ucost. destruct (has_hash hs n (hashU u0)); specialize (IHU hs n); lia. Qed.
Lemma CNT_nonneg : forall U hs n, 0 <= CNT U hs n.
Proof. induction U as [|u0 U IHU]; intros; cbn [CNT]; [lia|]. destruct (has_hash hs n (hashU u0)); specialize (IHU hs n); lia. Qed.

(* [comment removed for export] *)
Lemma BUD_In : forall U hs n u, In u U -> has_hash hs n (hashU u) = false -> ucost u <= BUD U hs n.
Proof.
  induction U as [|u0 U IH]; intros hs n u Hin Hh; [destruct Hin|]. cbn [BUD CNT]. destruct Hin as [-> | Hin].
  - rewrite Hh. pose proof (BUD_nonneg U hs n). lia.
  - pose proof (IH hs n u Hin Hh). destruct (has_hash hs n (hashU u0)); unfold ucost in *; lia.
Qed.
Lemma CNT_In : forall U hs n u, In u U -> has_hash hs n (hashU u) = false -> 1 <= CNT U hs n.
Proof.
  induction U as [|u0 U IH]; intros hs n u Hin Hh; [destruct Hin|]. cbn [BUD CNT]. destruct Hin as [-> | Hin].
  - rewrite Hh. pose proof (CNT_nonneg U hs n). lia.
  - pose proof (IH hs n u Hin Hh). destruct (has_hash hs n (hashU u0)); lia.
Qed.

(* [comment removed for export] *)
Lemma has_hash_ext : forall hs hs' n x, (forall i, 1 <= i <= Z.of_nat n -> hs' i = hs i) ->
  has_hash hs' n x = has_hash hs n x.
Proof.
  intros hs hs' n x. induction n as [|n IH]; intros E; cbn [has_hash]; [reflexivity|].
  rewrite E by lia. f_equal. apply IH. intros; apply E; lia.
Qed.
Lemma has_hash_S : forall hs hs' n h x, (forall i, 1 <= i <= Z.of_nat n -> hs' i = hs i) -> hs' (Z.of_nat (S n)) = h ->
  has_hash hs' (S n) x = (h =? x) || has_hash hs n x.
Proof.
  intros hs hs' n h x E Eh. cbn [has_hash]. rewrite Eh. f_equal. apply has_hash_ext. exact E.
Qed.

Lemma BUD_insert : forall U hs hs' n h, (forall i, 1 <= i <= Z.of_nat n -> hs' i = hs i) -> hs' (Z.of_nat (S n)) = h ->
  forall u, In u U -> hashU u = h -> has_hash hs n h = false ->
  BUD U hs' (S n) + ucost u <= BUD U hs n.
Proof.
  intros U hs hs' n h E Eh. induction U as [|u0 U IH]; intros u Hin Hu Hh; [destruct Hin|]. cbn [BUD CNT].
  rewrite (has_hash_S hs hs' n h) by assumption.
  destruct Hin as [-> | Hin].
  - rewrite Hu, Z.eqb_refl, Hh. cbn [orb].
    assert (M : BUD U hs' (S n) <= BUD U hs n).
    { clear IH. induction U as [|u1 U IH1]; cbn [BUD]; [lia|]. rewrite (has_hash_S hs hs' n h) by assumption.
      destruct (h =? hashU u1); destruct (has_hash hs n (hashU u1)); cbn [orb]; unfold ucost in *; lia. }
    lia.
  - pose proof (IH u Hin Hu Hh). destruct (h =? hashU u0); destruct (has_hash hs n (hashU u0)); cbn [orb]; unfold ucost in *; lia.
Qed.

Lemma CNT_insert : forall U hs hs' n h, (forall i, 1 <= i <= Z.of_nat n -> hs' i = hs i) -> hs' (Z.of_nat (S n)) = h ->
  forall u, In u U -> hashU u = h -> has_hash hs n h = false ->
  CNT U hs' (S n) + 1 <= CNT U hs n.
Proof.
  intros U hs hs' n h E Eh. induction U as [|u0 U IH]; intros u Hin Hu Hh; [destruct Hin|]. cbn [BUD CNT].
  rewrite (has_hash_S hs hs' n h) by assumption.
  destruct Hin as [-> | Hin].
  - rewrite Hu, Z.eqb_refl, Hh. cbn [orb].
    assert (M : CNT U hs' (S n) <= CNT U hs n).
    { clear IH. induction U as [|u1 U IH1]; cbn [CNT]; [lia|]. rewrite (has_hash_S hs hs' n h) by assumption.
      destruct (h =? hashU u1); destruct (has_hash hs n (hashU u1)); cbn [orb]; lia. }
    lia.
  - pose proof (IH u Hin Hu Hh). destruct (h =? hashU u0); destruct (has_hash hs n (hashU u0)); cbn [orb]; lia.
Qed.

(* [comment removed for export] *)
Definition dwf (U : list (list Z)) (D : dstate) : Prop :=
  1 <= dN D
  /\ lk_ok (dlk D) (dN D)
  /\ (forall b, 0 <= b < 1048576 -> 0 <= dhd D b <= dN D /\ (dhd D b <> 0 -> bkt (dhs D (dhd D b)) = b))
  /\ (forall i, 1 <= i <= dN D -> 0 <= dhs D i < 2^64 /\ 0 <= dsid D i < 2^32 /\ (dlk D i <> 0 -> bkt (dhs D (dlk D i)) = bkt (dhs D i)))
  /\ (forall i, 1 <= i <= dN D -> In i (chain (dlk D) (dhd D (bkt (dhs D i)))))
  /\ 0 <= dtf D /\ dtf D + BUD U (dhs D) (Z.to_nat (dN D)) < 1048576
  /\ dN D + CNT U (dhs D) (Z.to_nat (dN D)) < 65536.

(* [comment removed for export] *)
Lemma chain_bkt : forall U D b, dwf U D -> 0 <= b < 1048576 ->
  Forall (fun j => 1 <= j <= dN D /\ bkt (dhs D j) = b) (chain (dlk D) (dhd D b)).
Proof.
  intros U D b (N1 & LK & HD & ND & CMP & _) Hb.
  destruct (HD b Hb) as [R HB].
  assert (G : forall s, 0 <= s <= dN D -> (s <> 0 -> bkt (dhs D s) = b) -> Forall (fun j => 1 <= j <= dN D /\ bkt (dhs D j) = b) (chain (dlk D) s)).
  { intros s. remember (Z.to_nat s) as k eqn:Ek. revert s Ek. induction k as [k IH] using lt_wf_ind; intros s Ek Hs Hsb.
    destruct (Z.eq_dec s 0) as [->|]. { rewrite chain_0. constructor. }
    rewrite (chain_cons _ _ _ LK) by lia. pose proof (LK s ltac:(lia)). destruct (ND s ltac:(lia)) as (_ & _ & LB).
    constructor. { split; [lia| apply Hsb; lia]. }
    eapply (IH (Z.to_nat (dlk D s))); [lia | reflexivity | lia |]. intros Hl. rewrite (LB Hl). apply Hsb. lia. }
  apply G; [lia| exact HB].
Qed.

(* [comment removed for export] *)
Lemma absent_has_hash : forall U D h, dwf U D -> 0 <= h ->
  Forall (fun j => dhs D j <> h) (chain (dlk D) (dhd D (bkt h))) -> has_hash (dhs D) (Z.to_nat (dN D)) h = false.
Proof.
  intros U D h WF Hh FA. destruct (has_hash (dhs D) (Z.to_nat (dN D)) h) eqn:E; [|reflexivity]. exfalso.
  apply has_hash_spec in E. destruct E as (i & Hi & Ei).
  pose proof WF as (N1 & LK & HD & ND & CMP & _).
  pose proof (CMP i ltac:(lia)) as IN. rewrite Ei in IN.
  apply (proj1 (Forall_forall _ _) FA) in IN. exact (IN Ei).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition dins (D : dstate) (b0 h v sid sz : Z) : dstate :=
  mkD (dN D + 1)
      (fun b => if b =? b0 then dN D + 1 else dhd D b)
      (fun i => if i =? dN D + 1 then h else dhs D i)
      (fun i => if i =? dN D + 1 then v else dlk D i)
      (fun i => if i =? dN D + 1 then sid else dsid D i)
      (dtf D + sz + 1).

(* [comment removed for export] *)
Lemma dwf_absent_budget : forall U D u h,
  dwf U D -> In u U -> hashU u = h ->
  Forall (fun j => dhs D j <> h) (chain (dlk D) (dhd D (bkt h))) ->
  dtf D + Z.of_nat (length u) + 1 < 1048576 /\ dN D + 1 < 65536.
Proof.
  intros U D u h WF IN HU FA. pose proof (hashU_range u) as HR. rewrite HU in HR.
  pose proof (absent_has_hash U D h WF ltac:(lia) FA) as AB. rewrite <- HU in AB.
  pose proof (BUD_In U (dhs D) (Z.to_nat (dN D)) u IN AB) as B1.
  pose proof (CNT_In U (dhs D) (Z.to_nat (dN D)) u IN AB) as C1.
  pose proof WF as (N1 & LK & HD & ND & CMP & TF0 & TFB & NB). unfold ucost in B1. lia.
Qed.

Lemma dwf_insert : forall U D u h v sid,
  dwf U D -> In u U -> hashU u = h ->
  v = dhd D (bkt h) ->
  Forall (fun j => dhs D j <> h) (chain (dlk D) v) ->
  0 <= sid < 2^32 ->
  dwf U (dins D (bkt h) h v sid (Z.of_nat (length u))).
Proof.
  ltac2:(KReplay.run1z (kr_t_ADepot ()) [] "#'AEp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q10g000PS11O1O1g000nS12Q10Q11O1Q1!s%&g002hS13f5f4O2g004]S14!sM'f4f6O3g0054S15!sU%5NS16f5O1f4O3Q!s<$f4g007=S17f7g0092S18f5O1O2!sc$:_S19!t=+;@S1:Q!st';YS1;f9f0O2f7O3O1i201jpB0120g00=NS1<g00?ES1=f8O1f5!s{&A:S1>g00AUS1?g00B1S1@f5O2S1Ag00BOS1Bf5g00BkS1Cg00CHS1Dg00CfS1Eg00DKS1FO1O1S1GQ1DQ1E!s%1!sB&HO1S1I!s2%JO1S1KO2S1LO2!vL$E0f9O1Q1>Q1?Q1@Q16f9O1O2Q1B!s2&Q1CQ!t/,!sh$MO1S1NO2S1O!sm&FmS1P!v@$6f:!wd&!sy&f0O2S1QQ1Bf0Q!sW%S1Ri211z!vD$1f0f9f4O6!sX,9!tN$f9Q!t-+GIS1Sf:!u]7!s%>MO1!s$5S1T!s3/Ug00H0S1Vg00HPS1WO1!yS$W!z2$I<S1X!y`$g00IZS1Y!s3'J8S1Zg00J\S1[!s;'KGS1\g00KfS1]Q1]g00LFS1^g00LfS1_!yI%MQS1`!vA$@O2S1ag00N4S1bQ!s<&UO2S1cO4g00N[S1dO7g00O;Q!t6&Q1^O2S1eg00O]f0f2g00POS1fg00PiS1gg00QIS1hO2!zd$!s6$if0f2O2Q1hO3dg00RU!tO%f1O3O4S1ii224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!y6$@!tz$f0i257__arith!sD$5S1jO3!yk-8f:!yk+!s2$!s_$O2S1keQ1kf8Q13f>f=O2!s['D!z~$g00S4S1lf>!se%>g00ThS1mQ1=f>O1Q!sA-!z2'!z$'!t/&n!s;$!tX+7f@f1O2S1oO2!s:$oQ1lf@!~I$2Q!~6'!s=$@O3O1!s6'8Q1;fAQ17fAf2O2O2O1f2O3pB1000O2!s-%i261bpB1126!t_-!uD+!{p%pQ1?f0Q1lf?!tD%S1q!tr1;!tr'r!vQ&r!{o&!sM/g00V_S1s!sR't!sR&tQ!~:%!uB-=!sJ%!uH:=!uH,!s;'!s6$1!uT,!uV,71i!uV$7!uV'qQ14Q11f1Q1<!t8$O1!w'$!sq$r!uW%!so'!s`-!u8&XUS1u!x0-Bg00ZJS1vQ!s=%g00ZgS1wf?Q1;!s7&\\S1x!xg'1S1yO3O2!x]$!uv$v!sA&g00]<S1z!sa+Q!sP'DQ1TO1S1{!tj$!s$+Q13f@g00_1S1|f?Q18f=O1f=f<f;g00`gS1}g00aGS1~Q11f>!vB$6O2f0!xR-!yd+!uF$!zf$A!s<%A!zf/!zT4C!x4$20!zT%2!y6$C!zT320!x27DQ17fD!zT=!zO4!z@,B!z@&21!z@3!t^&!tM$BQ22!z@6Q1s!sM'3!sM&3!z;7C!z;;DQ1=!u/,!s;'!z;;!z6021!z62C!z6%CQ18Q22!z6@Q1u!wS-!yI%!s8$Q1wfB!{g$O1Q!yz%A!yz$24!yz6!sK$z!sW,!sK'!ym4!xv'B!xv%B!xv@D!vo%5!xv&5Q1lfD!xv45!vm7EQ17fE!xvX!z$&S!sE&!xv-!t^&7!xO&7!xv:!sM&8!sM&8!xv7D!xv;EQ1=!u/,!s;'!xvI6!xv2D!xv%D!xv$7!xvDB!xv4!wl$wfCQ1;!s2%x!w{'1S29!xv6!sK$z!sW,!sK'!xv0Q13fDQ1|!z_$fAO1fAf@f?Q1}Q!#3T$B!#3T-m!u@+!xk&!yE<G!w>%:!yE&:Q1lfG!yE4:!w<7HQ17fH!yEXF!yE';!yE3!t^&<!xv&<!yE:!sM&=!sM&=!yE7G!yE;HQ1=!u/,!s;'!yEI;!yE2G!yE%G!yE$<!yEDE!yE4E!yE%F!zq$!yE+E!yE%>!yE6!sK$z!sW,!sK'!yE2!x^:H!vW%?!x^&?Q1lfH!x^4?!vU7IQ17fI!x^X!yh&S2@!x^3!t^&A!x7&A!x^:!sM&B!sM&B!x^7H!x^;IQ1=!u/,!s;'!x^I@!x^2H!x^%H!x^$A!x^DF!x^4F!x^%GQ1;!s2%x!{w'1S2C!x^6!sK$z!sW,!sK'!x^-Q13fHQ1|!zE$fEO1fEfDfC!~{,F!~{/!y,7J!v~%D!y,&DQ1lfJ!y,4D!v|7KQ17fK!y,X!t0&S2E!y,3K!t^%F!x^&F!y,:!sM&G!sM&G!y,7K!y,;LQ1=fL!y,2L!y,IE!y,2K!y,%K!y,$F!y,DI!y,4I!y,%J!zY$!y,+!#S|$2H!y,6!sK$z!sW,!sK'!y,0!w:6K!w:'I!w:3L!vk%J!vk&J!w::!sM&K!sM&K!w:7L!w:;MQ1=fM!w:2M!w:II!w:2L!w:%L!w:$J!w:DJ!w:4J!w:%KQ1;!s2%x!zS'1S2L!w:6!sK$z!sW,!sK'!w:+Q13fLQ1|!xw$fIO1fIfHfG!}?,J!}?2!wa0M!}#'!w^1N!w7%M!w7&M!w^:!sM&N!sM&N!w^7N!w^;OQ1=fO!w^2O!w^H!u:1N!u:'!wq0O!wq%O!t#+1O!#H1DM!ww4M!ww%N!yK$!ww+M!ww%O!ww6!sK$z!sW,!sK'!ww-!u:6O!u:8P!u:%P!u:&P!u:HN!u:4N!u:%O!xH$!u:+N!u:%P!u:6!sK$z!sW,!sK'{!z1,PQ1|!v{$fMO1fMfLfK!z1,N!z1?Q!ua8R!ua%R!ua&R!uaHQ!ua4Q!ua%RQ1;!s2%x!tA'1S2Q!ua6!sK$z!sW,!sK'{!ws-!t='R!t=4!u+$wfS!u%$!t=+R!t=%R!t=6!sK$z!sW,!sK'{!vv'TQ1|fSQ18fQO1fQfPfO!vv,RO!#Tm0!td$T!td4U!td%VQ1;!s2%!td$U!td%S!td6!sK$z!sW,!sK'{!uy+!t%'V!t%%WQ1;!s2%!t%$V!t%%T!t%6!sK$z!sW,!sK'{!ue%XQ1|fWQ18fUO1fUfTfS!ue,V!ue/!tP'X!tP%YQ1;!s2%!tP$XO1O1!tM6Y!tM%ZQ1;!s2%x!s<&!sT'{O2fAQ18fXO1fMO!#5917fZ!sB&O2S2!t$$?Q2UQ1lfZO!#@92U!#5<6[Q17f[Q18!tC$2S2V!#5D%!s6$!#5='!tE02V!t7&VQ1lf[!t74V!t77\Q17f\Q18!th'!t4%Z!t4,Q13f]Q1|!sL+fZfYfX!w6,[!w6/!uz-]Q18!tU%S2W!ti&WQ1lf]!ti317f^Q18f\O!#8C9_Q17f_Q18!sb%S2X!tw']!tw,g00agS2Y!uc$X!#3H&Q!#3H'`!tE%!#kP%1f\fW!#kP-\!tq$f\Q1lf_!tp&!ss%17f`Q18f^!tm%1!u/+f!#];$S2ZO1S2[!u%0b!#49$Q18!tG$!#4<'!tK&]fXO6!so,]!ul7af^!si'_!wV-!tc+a!s@'2S2\!s:$!#qp%!vx-;fcf0O2faO3O1!#qa$!#69%b!#e|$!#i3,!#=,$]Q1?f1Q1lfc!wn2f!wb8ef3!tt'c!yL1fQ1|fe!s?&fcf3fa!yL,dO2O1S2^O6O2i282VBpB1128i292VR!s2$9i2:2FA!s2$:i2;1v!u7$;!u^9b!u^$`!u^4aO1Q2\!u_0Q17fb!w`'2S2_!z\&_Q1lfb!z\6cQ18fa!z\;dQ17fdQ18!sb'!v+%b!zY0bEfefdfbf_p-!#:}$VQ!#q81dFS2`Q11!wN%aQ!#q8+ddS2b!#o{+\Q1]!s%$^g00eHS2c!sB7Q1Z!s=9_!tM$ag00elS2dg00fSS2e!s<$FO2S2fO4Q1dO7S2gg00g6S2h!sp7f3O6O7g00gZS2iQ1]O1Q2gO8Q1eQ1i!#pl$!#p`$!#pW$i2<4__x!we%<i2=4__p!s4%=!v3'>Q1Qf1O2Q2]!#=V,<!s+$=f0Q1BfcQ1OO2fcfYO!t#%5f2O6!wX$gg00h<!wZ$O!#7\&dO1O1fbO3g00j!#{h$jVff!wT$cf`f_f^f3O8!#:N,vQ1ufeO1Q2^O2!#id&O!#8r2eO1!sB/!#;;2!sk$fO1!{X,e!#@%$!sw<f!sw4Q13fhQ1|fgQ18feO1feQ17!s4+O2fc!t,,f!#;=4!tR$h!tR/g!tRBi!tR6lfjO!||%|fkQ18fiO1fiQ17!s4+O2fg!t2,j!tW%Q12Q1f!s^$vf!s|-S2jO2!|N'lf0O1Q2jO3!xl'!#Cx$f3O2O2S2kg00lYS2lf!sm$4!sm/mO2g00m;S2n!#4N%1Q2m!xO$m^S2o!s5%2O2Q2of2Q1vf5!se/pO2Q1gQ!sc+3Q1vf6!sH/q!$%j&Q1g!t,$fqQ1;fsf5O2S2rn010!s#$20000Q2rO3f!~w&f4Q1vf7!ss/sO3S2t!v0'lfs!w$%!sT$8!s7'3S2ueQ2ug00n;S2v!vp&sO2S2wO1!#4l&}Q2wO1O2p-0!|F'1g00n`S2xQ1Wg00o@S2yg00olS2z!sD$10US2{!s1%1>!s-&_!tm+|g012=S2}!s@%2fS2~g013ES30!sH$31O3Q!sE$Q30O2S32O3g013dS33O2!#4|&O3S34!#5%+14PS3!v`$!s+%!$#G%f2Q2aO4f2Q!sC:`Q11f2O2S36O4S37f2!sD'O4O4!#5o&Q!#5j8!#5N@2e!uX%4nS38Q1EQ38!u{%1S39!u`%:g015SS3;g016:S3<!s^+Q39O2S3=!$$M&!xM+3>O3!#63%Q!#5a'!tl9!#7S9!#6a94O6S3?!uIA3:Q2dQ3=!tO&!tQ/!s{95O6S3@O8!#7Q<!#7I&>4__x!#Ai$>!#7O$i2?4__p!s:%?S3A!zC/!}>+1vf0!v=/BO3Q1>f3Q1?f2f1O2O2f5!#8/'!#850>!#8;$!s+$?S3Cf0!s}&tQ1;fvf8!#=b$!$#R+8O2S3Df8f;f3f7O6!#8c$i2@4cstr!s4$@i2A5heq_N!s5$Ai2B1e!u9$Bf0O1Q1:Q2tO1!}U&2rO2i2C1n!sH$Cf0O1i2D1rn10212612D00021112B1012C!sz$!tE%D!#38-Q2o!v&$Q1lfo!#6X-O2fmQ1;fof!v<$E!#3Q13EO3e!#@h+3f1O2!s;$S3Fei2E2Hi!th$E!s+$7!t8$kQ3F!#RP0!#6N/4O!|]$GQ2lf1Q2pO2Q!#65-pO3!t{%2p!#60+2q!#5y32s!#5j2Q17ftQ18fr!#5#$=ftf5O2S3H!uK3H!#5v28!y8/IO3S3J!#5v+t!#5v,9!s7'3S3KeQ3KQ!#5q'tO2S3L!#5q-3L!#5q2Q!#4A+!#3q3!#4/%7!#4A%!#3ca3:Q3;Q!#37/8!#3g+O2S3MQ3>O3S3N!#34`!~qJM!~q5!~VG!~N/!~F%Q!}=,Q17fwQ18fu!x_'w!}I&!}:$<!}:/!}2%!}%%!||13J!||+3H!#NS%!|w$!|r_p!|r/S3OO2Q17fpQ18fn!t{'p!}%%P!z\3P!}%-=f4!}%%PO3S3Qe!|{33GQ3Q!|{>5!|{%R!|{&q!|{2q!|{+q!|{-s!|{43I!#?g6sfu!|o%S!u93S!|o39!v+/TO3S3U!|o,u!|o-:!s7'3S3VeQ3V!|o,uO2S3W!|o0W!s`$3AQ!#7B0sfx!xw/=!xwJU!xw,S!xwkq!xw1X!#6n$sfq!xk%Y!vX3Y!xk-sf5!xk%YO3S3Z!xk5RQ3Z!xk02Y!tP$h!s+$!wu-0foQ1;fq!xV$!tA1foO3!sy$6!ur%fnO2S3[Q2oQ2pQ2pO2g016]S3\Q2p!#Gt$!u`0Q2pQ3OO2fnQ1;f!sX%!t02n!#9:/4!sI$fnO3S3]eQ3]!u+=Q17frQ18fp!v\%^Q1=fr!z_$!vV3^!u<1Q17fqQ18fo!s`%_!{C$Q2!ux%Q3\Q2q!uC8qQ3XO2Q3_Q1=!vN8Q3_!}V05!sx&_O3S3`eQ3`!wLAsfsQ3I!wL>!wB&s!}>%3\Q2s!tx8s!yx&r!#=e1nQ1s!vC8!wN0sf6!sI$!wN%aeQ3a!s>$f!t3/f0!#<=+3TQ17ftf0!s}3S3b!|;&6!sb$!t-%7f8f0O2Q3bO3!z[$!sC%!#jg,v!$J8%!u-&!y~$7?S3c!#C;$;!|E/d!sD%_S!u7'f1Q3dO3S3f!}p$f!tq%!sC'2Q1vf<!sg/gO3S3h!sR$hO1!#Yu,=f<f3O2S3i!#Q3$3i!#OW$!#3U'3Q1vf=!sr/jO3S3k!#^;&vf>!sC/l!u]5?!sF/mO!#k[0=f?!~h%n!tN&n!#Ej$!vR$!~J+>!#E;,Q3lO2Q1?Q3l!s1$!#aS-zQ18fx!#6M$!#bS'B!tU%@!tU/oO!#b^'!#7-+z!#7-,?!s7'3S3peS3qQ3p!#71+zO2S3rO1S3s!#74,!y?$S3t!su$!#\E3!#@o&6f!#A+'O4S3u!#@uB!#Kl:g!#MtAfQ2d!#A1%!$S_&2S3v!#\?&3wO7S3x!#A++!t5\1b!#BF%3v!#B1%y!#@{'!#@nH!vO'!#gK'!y%%!w+${Q1>Q2]Q1B!{~%!#Y$,S3|O!#yV0!#K}%f0fBQ17f}Q18f{!sQ%}fJ!#];&!#;I-Q1=f>Q3mO2f8O6!#9X$f4f0f3O7!#;e1kO1!z$'=fyf4O2S3~!y~1!#?V$!yn%fdf4!yr,y!yr->!s7'3S40eQ40!yo,yO2S41O1S42!yo,4!#F0$43g018?S44Q1GQ1KO2S45Q1!$R1$GO2S46!sZ'!$&G%1@Q1L!v?'S47!s/'8!sN'!s\$9g018gS4:g019CS4;!t,%f1O3pB0000i2F2Ha!uL$FS4<Q49Q4:!si'L!wG0FS4=Q!to&NO2S4>Q!td,N!td,O!td,?!s/'@!t#&!tO&N!tO,!tI'A!tI1O!tI3!y9$fg019gg01:M!uZ'O2Q46eS4CO1S4DQ4?f4Q!s3%EQ47!}e;!}PCg01:nS4F!#KcT2fQ3;Q!|5,6!#KBY!#K?@>!~_$!#gh'4G!#37F!tc+S4H!#M&-!tO94GQ3wO7S4I!#L9JS4J!w6'!{r$0Q2jO3g01;RS4K!#np&!#8>-!~j$4L!#or$3|O2S4M!#99+!sJ&2O2S4N!#Wz$!#c7$4O!#W{:S4Pf0fGf=f9f<O4!~r%i2G6__sat!~|%Gi2H!s6%!u:%Hi2I!s6%!uP%I!s<'J!s<%!sl%J!sb%!#3f-S4Q!#;6-3~!#;,%~!#U^$Q!#9O$3sQ!#9,<!#8p}1bQ!#8`'O7S4R!x_+4R!#7aVB!#7a$!uh%!#7[%!$2?$!#7K78Q1=f}f8O2f3!#7C6i2K1H!s1$KQ1=f=f4O2f:f4Q4QO2!#7T%!#[Z%L1sn200112L!#Kk+1!#Kk&L!#8#$!#?5&mQ!$iM$Q3TO2S4SeQ4S!#9w1;!y[%Tg01;oQ1=fwO1Q1=f;O1f<f1fb!sV'!#Pw%=O2!tj$1f0!#8O%!t<&f0O7i2M2Hs!s6$M!s+$LQ11Q4T!{j$!$m1&<!t,'1O2!s4&w!s4%O!$/g-L!#9z%3d!tP-!$T\&;!#y@$!s7$!$BQ6=!|[%!$%>%4U!wb%!#v_+4!$%97>Q17f>!$BLO3zO2S4V!tN1;!tN'W!{k%4W!$9M9!sM&X!sM&X!$9M6!sJ$!t|:=!t|,!s;'!$9MG4V!$4C1=O1!vU$Q18Q4W!#Hw%!$4=<;!#={$!$0=,;O1Q1wfxQ1;!s2%xf0!$-f3f0Q1z!sJ9!$Z61!#?B&g01=jS4Y!#5Y,Q3d!tJ&!xx$:!s8&S4Z!x|<<!w,%[!x|&[Q3j!x}2[!w#7=!y`%!x}BS4\!y$01?f0Q3gO!|e$]!y/3!tY&^!x`&^!y/:!sM&_!sM&_!y/7<!y/;=!yM%!y/1=!y/AS4`!y2']!y22<!y2%<!y2$^O1S4aO2S4b!y83S4c!y;0:!y;4:!y;%wQ1;!s2%xQ3dO1S4d!$5#23dQ1z!sO,!sG'!y<&S4eO2S4fO2S4gO2S4hO!#xG'lfv!#EX,;!s7'3S4ieQ4i!#EX+vO2S4jO!#\T,4j!#Mg'!#:91!$%P+!#:9:4G!#9H'!#@;E!#f,%f!#Je$4k!#?q'l!#:'B!tl$p!{u/2jO2S4m!#9n-f0f>fhO2!#9_4Q4YQ4ZQ4hf1!s1$\Q4g!|B&!#Ih%!#]n,8!vi%S4nQ3jQ17fxf1!#Xt3!{^&!$4e+!#Qa&!$3b0>f1!|S$3!|S/0121!#c7$!t:'!#c;-!s:&3Q4n!#|?'8fw!wj%!#|40!#Rj$3!|T1!#mC&vfA!#Ma,4oQ17f|f5O2S4p!#X014q!#3%%qQ4o!#3%1q!|y7A!t5&2Q1vfB!t5/rQ17f}f6O2S4s!t51!v#$6!v#,!#dp-8!#MF&t!wW'8fzO!#?a$!#5-1vfC!t?/u!u1&uQ4u!u12u!u17CQ1vfD!sh/v!#5=2i2N2H!$v1$N!wt$!$9r+!tf&!}g&!tr&U!tF$4Y!sL,4r!td&r!s1$!td0r!td&S4w!tg0B!u7$S4xO!ut$|!$7H-!~B'}!~B-B!s7'3S4yeS4zQ4y!~E,}O2S4{O1S4|!~H-!s7$!sA$!#R7$!~N_!$4yXQ2dQ!~W+!sSA4k!sS0S50!#VnDQ!#3-%!wO'!$/$$?Q2j!#37$51!#F%0f0fEfo!#398w!zI%f|!s{$!wp&!#V+$8!w?%!~%&!we&!wz%2Q4xf=O6i2O2_H!sH$OO!tl%Nf5f0f4!#Vw24tO1fc!%2I$!{Q04p!y\&pfA!y[2p!{A7}Q4s!|s3!sw1s!sw&sfB!sw2s!sw7~Q17f~f7O2S5!#>K$7!zR,!s~-5!sr$?Q52!};452!};:7p+01@f8O2S53!t&$8!~y-!$Ev,53!t'&3fD!#>K1!sj$A!%0h$!t34p+01B!sJ&Bf:O2S54!t6$:!u:+!}i/54!t5&4Q1vfF!#3#,55!uI24!}x'56!uL0F!t<&Cf;O2S5!vU$8O1f;!~#4!tb$!~&-F!s:-3S59eQ59!~&+!s?%2S5:O!#=L,5:!#=L'!#PbV!#aPG4H!#`pQ!#`\'4M!#Oy9I!vB&Ef=O2f4O!#`A656!#8S&!x3$CQ57!u`&!};-f<!}6'f1!|X$58fDQ57!w&0C!w&-G!s:-3S5;eQ5;!w&0CO2S5<!w&0<!~/%5Q48Q4<Q4=Q4>Q4@Q4AQ4BQ4DQ4?Q!#\R_Q!#\M\1a!#\M'S5=!#\PB!x^-!#ZkM5!xG'2ZQ!#Z\-!$KA%!#H:$S5?Q!#Z+=5@f0fP!xe&LfDO2f9f;!#Z6+P!#YX$!#y^$P!s+$!#Y^$H!s2-G!sD-!y=&O2O6i2Q2NZ!t{$QO4i2R2R!#B>$Ri2S2R!$F0$S!#Tc$n20!#?u&12!s/&i2T1a!su$Ti2U2N!#U&$U!#{[11!#Vn-i2V2b0!sZ$V!s+$DQ4[f4f1O1!#WX%!#>r&4YQ4`Q4!zM$4]Q3cf1Q3jO2S5AQ!#rF-jO3S5BQ1:Q5!~r$S5C!#rI-3lO3S5D!sF$DO1S5!$o?3>f3O2S5!$o?%5!$o?:!sM&!$o?%5!$o?7!sJ$!#7X6?Q1=f?f4O2S5H!#Mv,!s9&I!#My0!#sd,3mO3S5J!#W|&o!sy$!#P@+!#EF$S5K!uK3Af!v%$L!t|&L!uK:!sM&!$i?%5M!uK7A!#P@:BQ1=fB!#P@1B!#P@7!#t[;!%<a%3o!s1$O2S5N!#>v%z!ua'R!u'4Q4rO2S5O!u+&O!u+8!#Dt%!#9a%P!u06!#<\%O1S5QQ18!zB$!u,0!#K0$!t\$x!t\'!tV&f{!tK$f{!vw&S5!tu+!#vR&!tb$S5SQ!tK+!t5%|!t5=Q17f|!#GK'S5T!tD&5!uz0fy!tJ%y!un'!#ML1Bf!$Z0'!t:9!#=O,fz!sr%z!y76fx!sB%x!uB+U!#=],T!vz+V!tL0AQ3}O2S5W!tP%{!tP,S5XO!#Sx,|!#9T,A!s7'3S5YeS5ZQ5Y!#H\+|O2S5[O1S5\!#9T,!$_X$5]Q1!#HYV!#g<^g01>ES5^!tH$!$GG$GO2S5_g01>hS5`!%K,$3!#ga+5a!#96'5a!#HTG!x`$!#x#'OO2!#HH3}fs!#T[:5UQ5XQ!vd%5\Q!vB~!vB<Q!v=%5_Q5`Q1J!v,2b!v,,b!v,G5S!v,0L!v,6{fu!v,85V!#AE'f}!zZ&c!s6$!#AE,!|:-!}D/!z}$!sR+!$-n$|!#L%6{!{2%8Q5cO1fIf0O1O6Q5Wf?Q3}Q!#Pk$4|Q4~!#ADG5>Q5@f0fK!#>5%GQ18p+01EO1O2f9fS!#>=&!s+$!#=s$!#>,$I!s2-!#p}5!#m,'Q!$D0$=f@Q4oO2S5df:O6Q1s!s7&f9O6Q1;!sE+ef;!#~=@5JO1S5f!w1,{!#:x$!#[n$!#7l6!%W~$5h!#7k%h!#7k6!sJ$!#3n'i!#3n11=fAf6!#7i&j!#7iAQ1s!tc'k!tc'!#;w,!#Zz$5l!t]&l!#7~'mQ1>Q5SQ!tM+!t8$!yd$f6O2S5nO1S5o!tE==!tE'p!tE&!sy%!v&/!tK&q!tK&q!#6o'r!#8&/5LO1S5sQ!t<7f^!$&--{!#6Z,@!s7'3S5teS5uQ5t!#6Z+{O2S5vO1S5w!#6Z,!#`Q$5x!zmH4JQ4Pf0fI!#y&0!z[SS5y!#9v0Q5g!v/&g!#@M65k!sD&k!yQ45!#U77|Q1=!w1'z!#@A&5lO1S5{!vo/!wj,5r!sz-z!#V381=!xw'|!sz$!wc/!t~1!$7&%5n!#Bk9!sm&}!sM&}!uM5|!#Be;~f7O!#Be-!#Vu%~O1S60!#E22!t`+!#|]%5~!t`9!#Vb+6!#`B%61!}]6!sM+!#VE9A!sJ&Af9O2S6!tu-!s<+O1S63!vV:!tV%!sc&4!tV&4!tV46!#Wl=!tM$!#Wl$65!tM1!s<&6O1S6!#Z=866!tB&6!vD=!sl&!%LZ%6!%LZ46!%N]7F!ti&C!#|?$!tf/!s9%1S69!x+;!tH%!#X|$6:!tH&:!wf:Df<!wf<E!sJ&Ef=O2S6;!tW1!s<&<O1S6=!v?+!#[B-6!%IQ%6<!v?=!sl&>!sP&>!#58&6?!vB-;!#89&6@!vE0I!to&Ff>O2S6A!to1F!%Ym%!#E<&6BO2f5Q4YQ6?Q6Bf1Q6@fpf>!#X%/F!#5w,J!s:-3S6CeQ6C!#X%/FO2S6DO!#X%,6D!#X%K!#5t&SfGfCfF!#Th+W!#Th$7!s6$W!#5f,!#Tb4W!#5~-!v~&!wA%!%H4%6A!u{$2!#[@/G!vU&Gf?O2S6EO!#[L3!vc,Hf@!z,%F!#@k&f2f1O1Q1;fJQ6EO2fHQ6E!vb0G!vb-K!s:-3S6GeQ6G!vb0GO2S6H!vb0H!vbK!$eM,1Q2xQ1WQ2yQ2z!s5$}!s+$~!s%,30O1O1S6IO1S6JO1S6KO2!sT06IO2S6LQ32O3S6MO3Q33O2S6N!$lL,6O!$E06!$l5-!s+%!$l1$!se$Pf3!$EQ+!s2;O4S6Q!#HG~!$_v+1IO1O2S6R!$^[4!tF:!#^GD!#_WV6R!$<~h3@!t6D!$<Q-!ue-!#`B$!#`FJi2X4__x!{n%X!s+$=!zA01!$75+2!#5F$!{j$1Q1@O3S6S!#`{,!s?$4Q1vf3!#j2,6TO3!#aH-f6Q1?f5!$wm&!~=&!$<k%4O2S6UQ1?f4!$G#&1!#ab-!#an7!s+$X!s+$=f!%h[-fHO2fHfT!~z&P!s6$9f:fDfGO8!#4J$!#4@T!$^=%K!#J{+i2Y2A!va%Yi2Z2A!#E~$Z!#b+11!#b++!sF$Ki2[2A!#bX$[!sR+1!sR5212TQ5Hf<f4Q5yO2!#L+$?f4O2f;!s:,5If=!s4&S6V!#L2%!#c$$!$:n&1!$:nA4YQ4cQ4!|d$4]!$%$1Q4aQ!$#m'!$$~%Q4a!$%#74!#bp$!$5R'!%3\$!#JK%5AQ!#c?$5DQ5!%QB&3!sS&>O!t@-18Q5FO1S6WQ!$T='3m!$TN$6W!tH3O2O3f0Q!#ay15K!$0}1A!t0/5s!#R2+!$#y%Q5s!t$7!#`i/!#`I14Q!#}F%!t/5!#S{+!t31!s>%!t79!#Mi'!$^:'!t/:f0Q4rQ3}!sk:!#p+$!$>U%2x!sj$o!sj&@O1Q5dO2S6XO3!$>z+!t7&f0O3i2\1l!sn$\g01?F!#<=%4oQ4oO3!sQ'oQ!sg%!#i3$o!$wn$!t0+4oO2g01?`S6Y!s:,Q4of7!#ZRd!$#ID4lQ!#~JFS6Z!tP$pQ1>Q4mQ!#~:2S6[f0fDfn!#Yl6O5O6!xW&z!xW%!$'}$3\!s2'1O6Q!#VUA!#VM'!#VD%!zo$5!vg-!yf6!t5%!$0}%!yfFl!|]$gO1S6!ti$!$VG$!$2D&Q!s;,3Q2o!s5-2!$fp$5{!tC,!$2|,Q5o!{C'!y&&f8!u-&C!ze+1Q4v!#}_&!#Bg+!#N-%]O1S6^O2S6_!~-6!#CL&6!#]$+S6`!{?6v!tD/=fCQ4vO2S6aO2S6b!{I3f9f0!v8&\S6cg01A\!{F'vf8!uA-!sb$!#i$&!u7'!$0,$S6d!ws,9!tM&D!#5C1!tw-!sG$!si$O1Q6dO2Q6cQ!&2V$6^!sp4p+01!~G$!$$J%0O2!s},f^f8!#Ew/@!#Ew,D!s:-3S6eeS6fQ6e!#Ez/@O2S6!xz$h!#E},g!uM%i!#IdOMfAf=f@!#Id&S6j!#<1,!#`:I!vr&f0O6!x5-6dO2f9Q6dQ!u7%6hQ6iQ1!$$Wd3x!#zuI6!#^~$1Q3{Q5?!#?b4S6lf0fG!$'U&!#cC%AO1O2fOO!$$A5O2O6Q6af=O6!#6#'CO1!zk$Q!#5z$!s5%Q4vf:!un06ZQ6[f0fGfq!#46:i2]1!#:A$]!#c4&6`O!zC>_!zC$!yd$!t9/!xmG!xU&!#|vO!xJ/_!xJ%_ff!{d$SQ6]Q1U!xX1j!se0!%H{,6!$IV%6^!$;[%e!#T916!%I6%6_!$2&26_!#ZZ<!|y%Q63O2S6mO2O1Q!#ZJ;6m!t0&mfE!t02m!#Z=<!$3'$Q67O2S6n!t0%!#Z&0!t'%n!t'&nfF!#X[3!z&&69O2S6!#yL%6ofG!#X[1!sM$D!tL,Df<O!%Cp%!#Xj:!$0?$Q6=!#ZA%!#XT,!#3s-E!#3s,I!s:-3S6peQ6p!#3p/EO2S6qO!#Rl-q!sf$6kQ!|L$L!tF&HQ6F!$1`:i2^2H!#G]$^!s+$K!$'1<!sX$T!$'{$_3NE!#H\$_f!%#f91!%#f25IQ!#Ge9!$[U5Q4bf4Q4a!$'Z'!%#<,1!$tk,}Q1xf<!%2P$O2S6rf:f!$s7,x!vp-=!s7'3S6seQ6sg01B6Q1>Q!$bv%!st&!&7g$6tO2S6u!z[%!sG&g01B]S6vQ1@!#\5$w!tC%xg01C:Q4NQ6u!ss,1f0i2`1x!u/$`!{#$v!&EO%!s9%S6yf>O1S6zO1S6{O2g01CcQ4N!sj$fp-0Q4N!u5$!s1%Q4NO3eO3g01DIS6|!#7X&?!t:$!t5'?!s=%g01DnS6}!$2E$0O2O1i2a1y!sM$!$mA$`f2f!#|;%f2O2Q6tQ6{g01ELS6~g01F1S7!#Qi-}!s%$!t9-!s1,7!{/+}!#Ae$!uX&71!vp&Q6zQ6~Q11Q!sy,x!ss0}Q6yg01FPS72f>!#_R&f>O2O<!s$$6f1O4Q6xQ42Q43g01G=S73Q1@f@!vY$G_S74!y3$B!s;&!#3>&v!s6&S75f@!$T?$>Q1?f@Q1!sL,7!#e5%!v$$!sX$AO2Q11!%BR01Q!#Zt,!#Y|Cg01H9S76!#WIq3;!$g;-!$n:XvQ2d!$9x+!%F<:6O6S77!#[>F!$n><!$o:E!#\NM!$WKF!v:'!#Z[3!%<yK!#ZQ&B012?!xp3!y|$f!&TR&2f1!yi-!&MT$!$mQ%1>Q!$o}%!$oY$!#Y:-3O2S78Q1>Q78Q1?f3!sZ%!#Z1L!s+$?f0Q6S!{X&CO2S79f1fCf7f2f4fm!#Z+&i2b2z!uh%bi2c2H!s2%c!#8Y,^!#>K%2!$ww,7!z-$r!#I7&^Q1;!$YA$!#:\&!tR$!$C7+!$X2&!v6$<!s7'3S7:eQ7:g01H]S7;!su&3jQ1}Q2~Q1xf=O1O1S7<O1S7=!%<w'3jQ1v!}B&=O2S7!%-F-7?O3Q!#5Z+5!y%&!#3W,!s9+!u<$}!te&1f0O3S7@!%c@%!#5`%Q3j!t=$!u?$3jO2Q7=Q7?Q6~Q!#5YK1Q7<!sZ,!s]+2~!s]+Q3B!#5n&Ag01IHS7B!uu&Q7>!#5vEQ72f=f=!#5q%=!#5q'<!#|{+wO2S7C!#>U-7!$Gj$!#6%$>O2Q!#5|->!#5|+wf>!{/->!#5r-6w!#5r2?!#5r4!#jt2{!s+$|Q6LO3!#jF$7DQ!%Wg0!#K+M!#6CQ!%I&BvQ3;!$|i+!#6CY!#4k$!#6C+3@!#4pF!$eHJ4k!#ij0!%JiU!wf0!#4e$2Q7@!xS+0!#4\$!xG%4L!}-'|Q6T!~A-!#436!#4,5AO2f1fAf2fk!%Ea/b!#3r-!#R+%A!t9'g!~c,!#CL$1S7EO3!#Tm%3jQ!~;'Q1;f=f0O2fw!#T['7Q7=f0!#g_&!sN,;Q7EO2fuO3g01IlfyQ1;fxO!sB$<O1!}%&fvf1f0fwfrfqfCO;!|@$vQ1w!sV%<O1Q7<!si$Kh!#50&w!sr-!#4e$3O2g01M_fzQ1;fy!t3%=O!#A-&fwf2f1fxfsfrfD!t3,z!sV%=O!#3#$!#EL%O!#lP,!sJ+y!ss+!}U$!%#v$!#6E$70!sd&@!vX%FQ1xQ3oO1S7G!%L>+vQ7!%ed-7H!}z%Q3oO2S7I!#6F$!#3}%5Q70O!#5?$!#6>%70Q70g01O!$2d'}!#w|$!#Cp$!t4$70!#6V$g01P8f!#ZG-!#6^&7FQ7H!#5q;7AQ!#5`$@O1Q75!#5`I@f@!#5`%@!#5`$Q7GQ7I!sdI!$If$!#8@&o!sg&!%'m$73Q1!$9m$!#6&-!s7%!#5g%v!s7'S7JQ4o!#67+Q4o!#E+/J!#681!$J2%1!#76%C!t2+79!t&/!#=c$KfC!#79,C!t#0K!#792D!#79,!#@A2!#{876JO2S7LQ7D!#z]%!#7i;7LO3Q!#{+'!#7f+!#7h-!~-%!#{$+!%[>&3Q6P!%[3F!#GLp!%7#%M!#GLaM!#8/0!#G1H!u@Q!#HH97O6!#:aF!%]s'!uX[N!#I~G8O6!#HkjM!#Hk2!#;KFv!#;K,!#I=Zi2d4__p!#4F$di2e4__p!sZ%e!|D9!#I_00f2!}C-2!#I_-!sO%!$gr%f2Q6T!~o-6T!sQ%7!}b%U!~E'T!#Z1$!#IfP!s+$d!s+$e!%O$-@O3!#4T%55O2!#='+FO2fFf3f1f2f4fpO:!#=/$i2f2z!vT%fi2g2H!s2%g!#=G@!#9e'?O!wt$xQ3m!#8Q$PQ70Q7FQ7!#_6-u!&hA,!%&$&@O1Q1wf}Q1;f@O1f0!%%w24oQ1z!sF4!%%v%!ws$CQ!$Dn$5wQ5x!ws,!s%/!$1W=6KO1S7!&D4$!sD%31Q32O3!#5Z06N!sk97M!s^+7L!s^0!#5k,!#5m4!s+$!#JN$4O2!%j&'!s8%6O2f7!$1U-f!sX15O2f3!s807!sX3O!%jj`!$w|$!#S>4!~EX!%kX0!%QP&1S7NO2S7OQ3>O3!%Qp+38Q7N!#?~$P!tMw!#A&%QQ3y!tE/1E!tE+R!tEs1HO2S7SQ7PO3Q!&|-+{O2S7T!t;nfQ7R!t0&c!s}J2g!#}qB!y>G<!tS03vO3!%2-$7U!tU+c!uL[7UQ7Q!uL3!s^F!sd&S!yu%7O!si%!w6+!%WQ$!s$,!#99Li2h4__x!s@%hi2i4__x5!s4$ii2j4__x!#hp$ji2k4__x!$#f$!#u7&!#4H2]Q1?Q2pf7O!#[U$vf4Q6T!#8m$!#5Y$f6!${V${!s7+4!s7%UO2Q1A!#6_,v!sT%!s`$!#IU+V!#6q-7V!$M+$!%9X,Tf:!#6Q/!#9w5!#:1Hh!s+$!&|h$j!s+$kf0Q1zp!#}d$;f~O1Q1xfC!#8r$w!s>:!sV,B!#L|'C!#38$WO3fC!s`/BO1Q7WO3Q4}Q1uf~O1f1f4f5fTfUfYO=!#:|$!#:X$!#:V%7G!#P1+i2l2C!#{{$li2m2B!s2%mi2n3EH1!s3$ni2o3EXT!s3$o!#6[$!#6_$lf:O1!$],$3fwf:O2ei2p3CHX!sR$pi2q3LK'!s3$qi2r3EHD!s3$ri2s5ESID!t0%si2t4ELK!s4%ti2u4EHS!s4%ui2v4ESI!s_%vi2w3ELK!s3$wi2x3EHS!s3$xi2y2E!&&@$yi2z2D!tF%zi2{1!s=%{i2|3CB!#Lg$|i2}2B!#\m$}!#rBAKi2~2AB!s2$~!sX$8!s+$9!s+$:f^fYfX!sj$9!sJ$!#bC$9!sP/!#sLBi302N!t\$30i313TF!s3%1!s_?012Ki323TF!s3$32!$=31!sS633CMP!sS$3!sSE42ND!sR$4!sR'1!sR<52H!sR%5!sRE62LK!sR$6!tRE72N1!sR$7!sR?!wk$382H!wk$38i392HR!s2$!wY$39i3:3!y\$013:!t'$:i3;2Hv!s8$;i3<2HU!s2$<i3=2IN!s2$=i3>2WF!s2$>i3?3sid!s3$?!si$;i3@1h!s7$@i3A1u!s1$Ai3B1!t8%Bi3C1!s}%Co").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma bytes_at_agree : forall m m' a bs,
  bytes_at bsegs m a bs -> (forall x, a <= x < a + Z.of_nat (length bs) -> m' (wa x) = m (wa x)) -> bytes_at bsegs m' a bs.
Proof.
  intros m m' a bs (H0 & H1 & H) E. split; [lia|]. split; [lia|]. intros i Hi.
  unfold mrd in *. rewrite E by lia. apply H. exact Hi.
Qed.

Lemma rw_cells_agree : forall m m' A cs,
  rw_cells bsegs m A cs -> (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (wa x) = m (wa x)) -> wmono bsegs m m' ->
  rw_cells bsegs m' A cs.
Proof.
  intros m m' A cs [[WF B] (W0 & W1 & W)] E WM. pose proof (cells_bytes_length cs WF) as L.
  split; [split; [exact WF|]|].
  - eapply bytes_at_agree; [exact B|]. rewrite L. exact E.
  - split; [lia|]. split; [lia|]. intros i Hi. apply WM. apply W. exact Hi.
Qed.

Lemma stk_agree : forall m m' lo hi,
  stk bsegs m lo hi -> (forall x, lo <= x < hi -> m' (wa x) = m (wa x)) -> wmono bsegs m m' -> stk bsegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) E WM. split; [lia|]. split; [lia|]. intros a Ha.
  destruct (H a Ha) as [Hw (b & Hb)]. split; [apply WM; exact Hw|].
  exists b. unfold mrd in *. rewrite E by lia. exact Hb.
Qed.

(* [comment removed for export] *)
Lemma munch_point : forall W m m' x, munch W m m' -> 0 <= x < 2^64 -> outside W x -> m' (wa x) = m (wa x).
Proof. intros W m m' x MU Hx Ho. apply MU. rewrite wa_unsigned by lia. exact Ho. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition dcells (L : alayout) (D : dstate) (m : amem) : Prop :=
  rw_cells bsegs m SSTF [C8 (Z_to_bv 64 (dtf D))]
  /\ rw_cells bsegs m SSPTR [C8 (Z_to_bv 64 (al_store L))]
  /\ rw_cells bsegs m SSST [C4 (Z_to_bv 64 (dtf D))]
  /\ rw_cells bsegs m NUNIQ [C4 (Z_to_bv 64 (dN D))]
  /\ rw_cells bsegs m MAP1 [C8 (Z_to_bv 64 (al_nodes L))]
  /\ (forall b, 0 <= b < 1048576 -> rw_cells bsegs m (TAB + 4 * b) [C4 (Z_to_bv 64 (dhd D b))])
  /\ (forall i, 1 <= i <= dN D ->
        rw_cells bsegs m (al_nodes L + 16 * i) [C8 (Z_to_bv 64 (dhs D i)); C4 (Z_to_bv 64 (dlk D i)); C4 (Z_to_bv 64 (dsid D i))])
  /\ stk bsegs m (al_nodes L + 16 * (dN D + 1)) (al_nodes L + 1048576)
  /\ stk bsegs m (al_store L) (al_store L + 8388608).

(* [comment removed for export] *)
Definition dlayout (L : alayout) : Prop :=
  al_nodes L mod 4096 = 0 /\ al_store L mod 4096 = 0
  /\ AIMG_HI <= al_nodes L /\ al_nodes L + 1048576 <= ATOP /\ AIMG_HI <= al_store L /\ al_store L + 8388608 <= ATOP
  /\ (al_nodes L + 1048576 <= al_store L \/ al_store L + 8388608 <= al_nodes L).

(* [comment removed for export] *)
Definition ADEPOTi (L : alayout) (m : amem) : Prop :=
  exists D, dwf (al_U L) D /\ dcells L D m /\ dlayout L.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma adepot_frame : depot_frame_stmt ADEPOTi.
Proof.
  unfold depot_frame_stmt. intros L m m' W (D & WF & DC & LY) MU WM FA.
  exists D. split; [exact WF|]. split; [| exact LY].
  pose proof LY as (_ & _ & LN0 & LN1 & LS0 & LS1 & _). unfold AIMG_HI in *.
  pose proof WF as (N1 & LK & HD & ND & CMP & TF0 & TFB & NB).
  pose proof (CNT_nonneg (al_U L) (dhs D) (Z.to_nat (dN D))) as CN.
  (* [comment removed for export] *)
  assert (OUT : forall x, (0x1aba48 <= x < 0x5fba90 \/ al_nodes L <= x < al_nodes L + 1048576 \/ al_store L <= x < al_store L + 8388608) ->
                         m' (wa x) = m (wa x)).
  { intros x Hx. apply (munch_point W m m' x MU); [lia|].
    clear - FA Hx. induction FA as [| [lo hi] W Hiv FA IH]; cbn; [exact I|]. split; [| exact IH].
    intros Hin. destruct (Hiv x Hin) as (A & B & C). cbn in *. lia. }
  destruct DC as (C1 & C2 & C3 & C4 & C5 & CT & CN' & SK1 & SK2).
  unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in *.
  split; [eapply rw_cells_agree; [exact C1| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia| exact WM]|].
  split; [eapply rw_cells_agree; [exact C2| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia| exact WM]|].
  split; [eapply rw_cells_agree; [exact C3| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia| exact WM]|].
  split; [eapply rw_cells_agree; [exact C4| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia| exact WM]|].
  split; [eapply rw_cells_agree; [exact C5| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia| exact WM]|].
  split. { intros b Hb. eapply rw_cells_agree; [exact (CT b Hb)| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia| exact WM]. }
  split. { intros i Hi. eapply rw_cells_agree; [exact (CN' i Hi)| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia| exact WM]. }
  split. { eapply stk_agree; [exact SK1| intros x Hx; apply OUT; lia| exact WM]. }
  eapply stk_agree; [exact SK2| intros x Hx; apply OUT; lia| exact WM].
Qed.
End CANSEC2.
