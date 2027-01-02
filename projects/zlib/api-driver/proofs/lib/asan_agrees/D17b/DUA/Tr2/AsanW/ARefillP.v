(*                      (                      ): r2 port (ASan pin) of         D17b/AsanW/ARefillP.v (md5                                 , replay 0) by           's relabel_a1 + repath_a1, then hand rules (   ,                  ): the image band of RK_img / DJimg -> [AddrA.img_lo, (addr! AIMG_HI)), the 11-15 image top in rkfacts -> (addr! AIMG_HI), the image's shadow top (RK_imgsh / DJgsh) -> (addr! (shad AIMG_HI)); the proof pattern |- rng_aimg _ written |- rng _ AddrA.img_lo _ (r2 AImg's rng_aimg holds an addr! quotation);     speed: RK_obj closes without the ctx facts and t's band disjunctions (proof only). Names and statements are kept otherwise. Where the text rewrites by shad_div it imports D17b/DUA/Tr2/FrameShA (   ), as ARepFrame does; where it closes ARepFrame's rt_hulls / rt3_hulls it unfolds r2's named cells (GOT_PGSZ / GOT_CFLAGS / ATP) and computes the closed RELRO shadow block, as          's ARepExt does. *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import MM_syscalls WStr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARefill_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import RT_stubs. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_apoison. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_acache. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aalloc3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_ammap. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aensure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_apopulate. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_agetfrom. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_arefill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import FrameShA.   (* r2 (   ): shad_div, which 11-15 took from ARepFrame *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (* r2: addr! (image names) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ARefillP () := KReplay.lz_vm "##F]I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?2!sD=8positive!sKI3!t6@1!tp<3add!t-G1C?9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanW8ARefillP7CANSEC17!s6&5Kinds7rkfacts!w5,4Init5Logic3and00C9!tVT3Lib8RunConst4ATOP!v,=sub!sC=pow!th82or00!s@9eq!y5>3mul!uFZ5Frame=disjoint_fromK!tP19Datatypes4list02I!sF<prod00K!sFA1!t-B!sF3!w|-1!v;84True!x@X6Common7RunDraw:atop_range!w2<>pow_pos_nonneg!}i>t!sB<:pow!sf&I4!sJ&9micromega:ZM!s1';!s_%!uC$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!w|<3nat!sEC1!u2N1I!y6A!u~76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!z/=!v>%!uvG3!sj<6option!yF8!tW24!sIE3!tZF6!x}<8B!sJ&!sH6!|R-CZ!sT$Checker_soundK!#9B:!|r>bool!#7j>!sF$1!tZA=!tZ0!sR6!|d&4find!y%D!#40%!w/?3Pol!#9/-!#@J53!t6K5!sOK7!{3I!{}F5C<!#ALf5ABase4sclr!swpiclr!{%F1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition newslots (nd : Z) (n : nat) : list Z := rev (map (fun j => nd + Z.of_nat j) (seq 0 n)).

Lemma newslots_length : forall nd n, length (newslots nd n) = n.
Proof. intros. unfold newslots. rewrite length_rev, length_map, length_seq. reflexivity. Qed.

Lemma newslots_In : forall nd n k, In k (newslots nd n) <-> nd <= k < nd + Z.of_nat n.
Proof.
  intros nd n k. unfold newslots. rewrite <- in_rev, in_map_iff. split.
  - intros (j & <- & Hj). apply in_seq in Hj. lia.
  - intros Hk. exists (Z.to_nat (k - nd)). split; [lia|]. apply in_seq. lia.
Qed.

Lemma newslots_NoDup : forall nd n, List.NoDup (newslots nd n).
Proof.
  intros nd n. unfold newslots. apply NoDup_rev. apply NoDup_map_NoDup_ForallPairs; [| apply seq_NoDup].
  intros a b _ _ E. lia.
Qed.

Lemma map_cw_newslots : forall c nd n, 1 <= c < K_NUM_CLASSES ->
  map (fun k => Z_to_bv 64 (acompact c k)) (newslots nd n) = fvals (nd * size_of_class c) (size_of_class c) n.
Proof.
  intros c nd n Hc. pose proof (size_of_class_facts c Hc) as [S1 S3].
  unfold newslots, fvals. rewrite map_rev, map_map. f_equal. apply map_ext. intros j.
  f_equal. unfold acompact. rewrite Z.shiftr_div_pow2 by lia. change (2^4) with 16.
  generalize S1 S3; clear; intros. Z.div_mod_to_equations. nia.
Qed.

Lemma NoDup_bound_length : forall (l : list Z) n, List.NoDup l -> (forall k, In k l -> 0 <= k < n) -> 0 <= n -> Z.of_nat (length l) <= n.
Proof.
  intros l n ND B N.
  assert (INCL : incl (map Z.to_nat l) (seq 0 (Z.to_nat n))).
  { intros x Hx. apply in_map_iff in Hx. destruct Hx as (k & <- & Hk). apply in_seq. specialize (B k Hk). lia. }
  apply NoDup_incl_length in INCL.
  - rewrite length_map, length_seq in INCL. lia.
  - apply NoDup_map_NoDup_ForallPairs; [| exact ND]. intros a b Ha Hb E. pose proof (B a Ha). pose proof (B b Hb). lia.
Qed.

Lemma nodup_app : forall {A} (a b : list A), List.NoDup a -> List.NoDup b -> (forall x, In x a -> ~ In x b) -> List.NoDup (a ++ b).
Proof.
  intros A a b NA NB D. induction a as [|x a IH]; cbn; [exact NB|].
  inversion NA; subst. constructor.
  - rewrite in_app_iff. intros [Hx|Hx]; [exact (H1 Hx)|]. exact (D x (or_introl eq_refl) Hx).
  - apply IH; [exact H2|]. intros y Hy. apply D. right; exact Hy.
Qed.

Lemma junk_sub : forall m A n A' n', junk_at m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' -> junk_at m A' n'.
Proof.
  intros m A n A' n' J H1 H2 H3.
  destruct (junk_split m A (A' - A) (n - (A' - A)) ltac:(replace (A' - A + (n - (A' - A))) with n by lia; exact J) ltac:(lia) ltac:(lia)) as [_ J2].
  replace (A + (A' - A)) with A' in J2 by lia.
  destruct (junk_split m A' n' (n - (A' - A) - n') ltac:(replace (n' + (n - (A' - A) - n')) with (n - (A' - A)) by lia; exact J2) ltac:(lia) ltac:(lia)) as [J3 _].
  exact J3.
Qed.

Lemma fill_sub : forall m A n A' n' v, fill_at m A n v -> A <= A' -> A' + n' <= A + n -> 0 <= n' -> fill_at m A' n' v.
Proof.
  intros m A n A' n' v F H1 H2 H3. unfold fill_at in *.
  pose proof (rw_cells_split_CB asegs m A [] (Z.to_nat n) (repeat (Z_to_bv 8 v) (Z.to_nat n)) [] [Z.to_nat (A' - A); Z.to_nat n'; Z.to_nat (n - (A' - A) - n')] F ltac:(cbn; lia)) as SP.
  cbn [app mk_CB_cells] in SP.
  rewrite !skipn_repeat' in SP. rewrite (firstn_repeat' _ (Z.to_nat n')) in SP by lia.
  apply (proj1 (rw_cells_app asegs m A [_] [_; _])) in SP. destruct SP as [_ SP].
  apply (proj1 (rw_cells_app asegs m _ [_] [_])) in SP. destruct SP as [SP _].
  cbn [cells_size csize Nat.add] in SP. rewrite Nat.add_0_r, Z2Nat.id in SP by lia.
  replace (A + (A' - A)) with A' in SP by lia. exact SP.
Qed.

Lemma fill_merge : forall m A a b v, fill_at m A a v -> fill_at m (A + a) b v -> 0 <= a -> 0 <= b -> fill_at m A (a + b) v.
Proof.
  intros m A a b v F1 F2 Ha Hb. unfold fill_at in *.
  pose proof (cb_app m A _ _ _ _ F1 ltac:(rewrite Z2Nat.id by lia; exact F2)) as CA.
  rewrite <- repeat_app in CA. replace (Z.to_nat a + Z.to_nat b)%nat with (Z.to_nat (a + b)) in CA by lia. exact CA.
Qed.

Lemma junk_of_u32arr : forall m A ws, u32arr asegs m A ws -> junk_at m A (4 * Z.of_nat (length ws)).
Proof.
  intros m A ws AR. exists (u32s ws). apply rw_cells_of_u8arr' || idtac.
  pose proof (rw_cells_of_u8arr asegs m A (u32s ws) (u8arr_of_u32arr asegs m A ws AR)) as R.
  rewrite u32s_length in R. replace (Z.to_nat (4 * Z.of_nat (length ws))) with (4 * length ws)%nat by lia. exact R.
Qed.

Lemma junk_of_fill : forall m A n v, fill_at m A n v -> junk_at m A n.
Proof. intros m A n v F. eexists. exact F. Qed.

(* [comment removed for export] *)
Lemma u32arr_firstn : forall m A ws k, u32arr asegs m A ws -> (k <= length ws)%nat -> u32arr asegs m A (firstn k ws).
Proof.
  intros m A ws k [[B0 [B1 B]] [W0 [W1 W]]] K. rewrite u32s_length in B1. split.
  - split; [lia|]. split; [rewrite u32s_length, length_firstn; lia|].
    intros i Hi. rewrite u32s_length, length_firstn in Hi.
    rewrite <- (firstn_skipn k ws) in B. specialize (B i ltac:(rewrite u32s_length, length_app, length_firstn, length_skipn; lia)).
    rewrite u32s_app, nth_error_app1 in B by (rewrite u32s_length, length_firstn; lia). exact B.
  - split; [lia|]. split; [rewrite length_firstn; lia|]. intros i Hi. rewrite length_firstn in Hi. apply W. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition xr (X : aconc) (c : Z) (fr ca : list Z) : aconc :=
  mkAConc (fun c' => if c' =? c then mkXClass fr ca else x_cls X c') (x_busy X).

Lemma busy_of_In_slots : forall X c k b, busy_of X c k = Some b -> In k (busy_slots X c).
Proof.
  intros X c k b Hb. destruct (busy_of_Some_facts X c k b Hb) as (HIn & HC & HK).
  unfold busy_slots. apply in_map_iff. exists b. split; [exact HK|]. apply filter_In. split; [exact HIn|]. apply Z.eqb_eq. exact HC.
Qed.

Lemma xr_busy_of : forall X c fr ca c' k, busy_of (xr X c fr ca) c' k = busy_of X c' k.
Proof. intros. reflexivity. Qed.
Lemma xr_busy_slots : forall X c fr ca c', busy_slots (xr X c fr ca) c' = busy_slots X c'.
Proof. intros. reflexivity. Qed.
Lemma xr_cls_eq : forall X c fr ca, x_cls (xr X c fr ca) c = mkXClass fr ca.
Proof. intros. unfold xr. cbn. rewrite Z.eqb_refl. reflexivity. Qed.
Lemma xr_cls_ne : forall X c fr ca c', c' <> c -> x_cls (xr X c fr ca) c' = x_cls X c'.
Proof. intros X c fr ca c' NE. unfold xr. cbn. replace (c' =? c) with false by (symmetry; apply Z.eqb_neq; exact NE). reflexivity. Qed.


(* [comment removed for export] *)
Lemma alayout_res_disj : forall L, alayout_ok L ->
     (al_ctx L + 65536 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L)
  /\ (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L).
Proof.
  intros L H. pose proof (ad_ctx_res L H) as D1. pose proof (ad_t_res L H) as D2. pose proof (ao_space L H) as SB.
  pose proof (ao_ctx L H) as C. pose proof (ao_t L H) as T.
  unfold adisj, aobj, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472. lia.
Qed.

Lemma region_other_geo : forall L c c', alayout_ok L -> 1 <= c < 32 -> 1 <= c' < 32 -> c' <> c ->
  al_space_beg L <= aregion L c' /\ (aregion L c' + 4294967296 <= aregion L c \/ aregion L c + 4294967296 <= aregion L c') /\ aregion L c' + 4294967296 <= al_space_beg L + 137438953472
  /\ afreearr L c' = aregion L c' + 3758096384 /\ aregion_info L c' = al_space_beg L + 137438953472 + c' * 128 /\ acache_addr L c' = al_t L + 208 + c' * 80
  /\ aregion L c' mod 8 = 0 /\ (shad (aregion L c') + shlen 4294967296 <= shad (aregion L c) \/ shad (aregion L c + 4294967296) <= shad (aregion L c'))
  /\ 2201439137792 <= shad (aregion L c') /\ shad (aregion L c') + shlen 4294967296 <= 17594333495296
  /\ shad (afreearr L c') = shad (aregion L c') + shlen 3758096384.
Proof.
  intros L c c' ALO HC Hc' NE.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *. change (2^37) with 137438953472 in *.
  unfold afreearr, aregion_info, acache_addr, aregion, K_REGION, K_FREEARR_OFF, K_SPACE_SIZE, ARI_STRIDE.
  change (2^32) with 4294967296. change (2^37) with 137438953472.
  assert (Q : exists q, al_space_beg L = 65536 * q) by (exists (al_space_beg L / 65536); Z.div_mod_to_equations; lia).
  destruct Q as [q Hq]. rewrite Hq in *.
  rewrite !shad_div, !shlen_div. unfold ASHOFF.
  replace ((65536 * q + c' * 4294967296) / 8) with (8192 * q + c' * 536870912) by (Z.div_mod_to_equations; lia).
  replace ((65536 * q + c * 4294967296) / 8) with (8192 * q + c * 536870912) by (Z.div_mod_to_equations; lia).
  replace ((65536 * q + c * 4294967296 + 4294967296) / 8) with (8192 * q + c * 536870912 + 536870912) by (Z.div_mod_to_equations; lia).
  replace ((65536 * q + c' * 4294967296 + 3758096384) / 8) with (8192 * q + c' * 536870912 + 469762048) by (Z.div_mod_to_equations; lia).
  change (4294967296 / 8) with 536870912. change (3758096384 / 8) with 469762048.
  assert (CC : c' + 1 <= c \/ c + 1 <= c') by lia.
  repeat split; lia.
Qed.

Section RefillP.
Variable H : aholes.
Hypothesis HL : ahole_laws H.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition store_refill_stmt : Prop :=
  forall (L : alayout) (RNG RNG' : footprint) (sp : word) (m m' : amem) (st st2 : astate) (X : aconc) (c lo : Z) (chunks0 : list word),
  alayout_ok L -> arng L RNG st -> AREP H L st X m ->
  1 <= c < K_NUM_CLASSES -> c_count (get_cls st c) = 0 ->
  ATOP <= lo -> lo <= bv_unsigned sp - AREFILL_STACK ->
  u32arr asegs m (acache_addr L c + 16) chunks0 -> length chunks0 = 16%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_arefill.refill_ret L RNG sp st c lo (map (fun k => Z_to_bv 64 (acompact c k)) (xc_free (x_cls X c))) chunks0 (fun j => c_count (get_cls st j)) m st2 RNG' m' ->
  let n := max_cached c / 2 in
  let st_r := put_cls c (cls_set_count n (cls_set_num_freed (c_num_freed (get_cls st2 c) - n) (get_cls st2 c))) st2 in
  exists X', AREP H L st_r X' m' /\ arng L RNG' st_r
    /\ a_cinit st_r = true /\ c_count (get_cls st_r c) = max_count st_r c / 2 /\ 0 < max_count st_r c / 2
    /\ x_busy X' = x_busy X /\ (forall c', c' <> c -> x_cls X' c' = x_cls X c')
    /\ a_live st_r = a_live st /\ a_next st_r = a_next st /\ a_qloc st_r = a_qloc st /\ a_qloc_bytes st_r = a_qloc_bytes st
    /\ a_qglob st_r = a_qglob st /\ a_qglob_bytes st_r = a_qglob_bytes st /\ a_nsec st_r = a_nsec st /\ a_nres st_r = a_nres st
    /\ (forall c', c' <> c -> get_cls st_r c' = get_cls st c')
    /\ munch (arefill_W L st c (bv_unsigned sp)) m m' /\ wmono asegs m m'.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Notation Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n :=
  ([(sp - 672, sp); (RB + mu, RB + mu'); (SHU0, SHU1); (FA + 4 * nf, FA + mfa'); (SHF0, SHF1);
    (t + 2792, t + 2800); (t + 2800, t + 3168); (RI, RI + 8); (RI + 16, RI + 56); (RI + 68, RI + 69); (RI + 72, RI + 80);
    (CA, CA + 4); (CA + 16, CA + 16 + 4 * n)]%Z) (only parsing).

Lemma outside_app : forall l1 l2 x, outside (l1 ++ l2) x <-> outside l1 x /\ outside l2 x.
Proof. intros l1 l2 x. induction l1 as [|[lo hi] l1 IH]; cbn; tauto. Qed.

Lemma dj_app : forall l1 l2 A k, disjoint_from l1 A k -> disjoint_from l2 A k -> disjoint_from (l1 ++ l2) A k.
Proof. intros l1 l2 A k D1 D2. induction l1 as [|[lo hi] l1 IH]; cbn in *; [exact D2|]. destruct D1 as [D1 D1']. split; [exact D1| apply IH; exact D1']. Qed.

Section Kinds.
Variables (sp lo t ctx SB c RB FA RI CA mu mu' au nf mfa mfa' n SHU0 SHU1 SHF0 SHF1 : Z).
Definition rkfacts : Prop :=
     (ATOP <= lo /\ lo <= sp - 672 /\ sp <= 2^64)
  /\ (sclr t 4096 /\ iclr t 4096 /\ t + 4096 <= ATOP /\ sclr ctx 65536 /\ (addr! AIMG_HI) <= ctx /\ ctx + 65536 <= ATOP /\ (ctx + 4096 <= t \/ t + 4096 <= ctx))   (* [comment removed for export] *)
  /\ (1 <= c <= 31 /\ CA = t + 208 + c * 80 /\ 1 <= n <= 8)
  /\ (17594333495296 <= SB /\ SB + 137438957568 <= ATOP /\ RB = SB + c * 4294967296 /\ FA = RB + 3758096384 /\ RI = SB + 137438953472 + c * 128)
  /\ (t + 4096 <= SB \/ SB + 137438957568 <= t) /\ (ctx + 65536 <= SB \/ SB + 137438957568 <= ctx)
  /\ (0 <= au /\ au <= mu /\ mu <= mu' /\ mu' <= 3758096384 /\ 0 <= nf /\ 4 * nf <= mfa /\ mfa <= mfa' /\ mfa' <= 536870912)
  /\ (2201439137792 <= SHU0 /\ SHU0 <= SHU1 /\ SHU1 <= SHF0 /\ SHF0 <= SHF1 /\ SHF1 <= 17594333495296).
Hypothesis KF : rkfacts.

Ltac kind := pose proof KF as KF'; unfold rkfacts, AIMG_HI in *; unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in KF';
  destruct KF' as (F_lo & F_t & F_c & F_sb & F_tsb & F_csb & F_mu & F_sh);
  cbn [disjoint_from]; repeat (split; [lia|]); first [lia | exact I].

(* [comment removed for export] *)
Lemma RK_img : forall A k, AddrA.img_lo <= A -> 0 <= k -> A + k <= (addr! AIMG_HI) -> disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARefillP ()) [] "#&nbp%1p%2p%3p%4p%5p%6p'2g0000S10Q10g000NS11g000jS12g001HS13Q!s%Og001mS14O1O1S15O1S16O1S17!s7%8O1S19!s2%:O1!s/%;O1S1<!s4'=O1S1>f1O2Q!tZ$2RS1?!s5,30S1@f3f2O2Q12!tdM3MS1A!s4$A!s%'!sF+AQ!u#'BO1S1CO1S1D!s7%E!te%!s$?S1FO2p,2KFg0042g005_S1GQ1G!u$%6:S1Hp,2rcO1p,2loO2!sB%!s3$g007?S1Ip,2sp!uH7A!s+-!tt&JO1S1KO1S1L!tW1MO2S1N!vI$!sv$g007\!s{'!sc&O!s6$!wO$PO2S1QO2S1RO2O2S1S!tg$Gg0089S1TQ11Q1@p,1t!sZ$!wn$UO2S1V!wAL!w3/A!s%L!ty&WO1S1XO1S1YO!w?8Z!s1,[!sH7!sC'\!v1$!yFM!u44!s%J<!tS=!s$IS1]p,1t!wT%^Q!y\'Q1U!s=%S1_Q!w^&VQ1>!uM&F!sZ'!yp'!sD$!z2'O2S1`!s>$!x?+3ctx!se$S1aQ!v<+]!s?%!sm/F!s9'S1b!s:'a!t%1c!s~4UO2!t_%!tX%!s|,!s$/S1d!uU'G!wb'4O1p,1c!z~&1c!s;$YO1S1eO2S1f!tf$g008SS1gQ10p,2CAQ1@!zc/!x,2B!v|1hO2g008mS1i!t/+!sU+K!sN,j!ts$3!tj4nO2S1k!tm%n!s>$6O1S1l!uH%mO2S!sI%o!uO-]p,2SB!vr,@!s6$!|PO!sA;=!yU5p!s93!sE1qO2S1r!x/1s!tg$!vn&RB!to,!vA6!s%2!t<-S1t!s/'uO1S1v!v`%S1w!t,/FA!t,%RB!}CU!s%MWO1S1x!t[%yO1!s$WS1z!u5%{!v9,I!z%'!x,:u!sg1|O2!vb/9O1S1}!v4'~O2S20!yM$21O2S22!}X-V!yH+1Q1r!~o+23!sJ-a!sJ2!|r'S24!z:-?p,2auO2S25!s9%!s6$p,2m!s;$6!s;+mup,3mu'O2S27!s<'3mu'Q1zO2S28!sx/nf!{4,i!uS$5O1S29!sA&S2:p,3mfa!#;/+3mfap,4mfa'!~<&!s2$!sb$tO1!~q&2;!s/'<!s,%=!}7-!xgG!#7/'!#7bI!s_/:O1!s$cS2>p,4SHU0!up,!s5$!s,%1!s<1!s,%F!sR1F!sR%F1!vE'SHF1Q1]!v-%?!s,%@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2Gg009JS2Hg00:US2Ig00;5Q10Q10O2S2Jg00;US2K!s9%Q1Np,2spO4Q2IQ2JQ!s?,!}e%!yI+L!s8,!yF'M!s\4!um2!s{9FAQ2:O2S2N!s6'!y8+S2O!sz9!v=,!sz8!#8R2!xx/L!wh%P!ww1QO2S2R!#97<!sV3SO2S2T!tL52T!sj;3Q!#Ds0S2UO2S2V!uW6!#3i$!s-&lO2S2W!wW;I!t6$7O1S2XO2S2Y!s>0yO1O2S2Z!sdA!vB+6O1S2[O1S2\!tp%]O2S2^!sS0AQ!sC%O2S2_!s~G!t%%!~w$`!ur,aO2S2b!sU,jO2S2c!v&7C!#8y%CAQ29O2S2d!tD:CAQ!uz%eQ1@Q2eQ1iQ29!#=C$O2S2fO4g00<5S2gQ2JO1O3!s$;S2hf6f5O3f0Q1SQ2!#6E$dQ2FQ2HQ2hf:f9!sC%!s:$1GQ1oQ2E!sC&>f=!sC%!s:$1GQ22Q2D!sC&BfA!sC$!s:%1GQ23Q2C!sC&FfE!sC%!s:$1GQ24Q2B!sC&JfI!sC%!s:$1GQ2=Q2A!sC&NfM!sC%=Q2Ag00<US2i!#Bo'fQfPO2S2jQ!#J3-fQO!#Ch&!sN$2jQ2L!#9?$2M!sC%S2k!sF/!#5',!#4j&!sN'l!sn1!t5%Q2O!sF'm!sn4F!sn-F!sn+n!sn1R!sn&T!sF'o!sF1T!sF&V!sF'p!t612RI!sH&W!sH'q!sh1Y!sF&Z!sF'r!sF1^!sF&_!sF's!sF1b!sF&c!sF't!tP2CA!sH&d!sH'u!sh1e!sF&f!sF'vg00=0S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2g00=LS34!#Cd%!t>$1!#BHl!#<+1!#N1=!s$CS35!#E[-!tt$!s5'!t~|!s%/Z!trE!s$D2S36O2S37g00>YQ1OQ1PO2S38g00?AS39Q1?Q1O!uU&?!sD$Q!s<&QO2pB1000!s+%S3:!sK'OO2S3;Q2wg00?]!s|%f1O3pB0000i202HapB0120S3<Q!sP$!sa'!s{/!sF$=p-0!s%%!#6/&!s%'2Ig00@AS3>g00@mS3?g00AYS3@!#[P$BBS3A!s1&kS3BQ!s%'g00CJS3CO!x4$DO1S3EO1S3FO2S3GQ!sf$Q!sa$Q3EO2S3H!s:1DO2S3I!s:1BQ!sv$2S3J!s9'CO2S3KO3S3LO3S3MO3O3g00CiS3NO2Q2gQ3>O1O3S3Og00DUS3P!s8$g00E5S3Q!sk$Q!u7%ESS3RQ10f4O2S3Sf2g00F1S3TQ10O1O4f1!sQ%Q!sL%5O2S3Uf3Q!sG+O4g00FOS3V!s7$g00FmS3Wg00GQS3X!s;'H<S3Yg00H[S3ZQ3Zg00I;S3[g00I[S3\Q!sQ&Q3YQ!sG$Q!sB$J?S3]!sB;cS3^!u<%KNS3_!tt$5!~G$L1S3`g00LXS3a!xD$!u/$b!t{$M;S3cO7g00M[S3d!t+7f7O6S3e!sK$N?S3fQ3ZO1Q3W!sS7Q!u49Q!u/9Q!u&$Q3bQ3`Q!tk&JO2S3gO4Q3cO7!suYgQ!ug$N!sw$!s}&!#[s%2S3hQ!v=%1MO2O3S3i!t:+!uu98O6S3jO7O7Q!urC!td>g00ODS3k!ta-!y|$l!s4'!#__%!ta$m!v-$!tt%!|>$n!tr&S3o!tS'g00OgS3p!v>V!t,%!unC9O6S3qO7O8O8O8g00PK!sN,[O2S3rg00Pmf0!|7$Q_g00R9S3sg00RYS3tO2Q1gQ!s6$S9f0f2O2Q3tO3dg00Se!uS$?f1O3O4S3ui214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__p!sl%9i2:4__p!sl%:i2;4__p!sl%;!#5v;!#<$$35f3O2f5!#Ae%1f4!s2-5Q1If3!z-%2f7!#B3$1Q1@f2f3O2S3v!xT&w!#Bo+3!#42$xQ1If5!sa':!#8Z0!#7i,4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f0!#Cf'UO2Q1RQ36p,2loQ!#hK-spfTfUf3fMfQO;i2<7__arith!wE$<i2=6__sat4!s6$=i2>!s6%5!s6$>i2?2H3!s2$?Q2iQ2kQ33Q!#?V+37Q38Q3:Q3<Q!#9s,!s%J!wJ4!#:N/Q3>Q3?!#9/3!s%/FO1S3yO1S3zO1S3{O1S3|O1S3}O2S3~!sb1|O2S40!s:1{O2S41Q!#;K&TDS42!s1&m!s-%UN!#3w&43!s\'zO2S44O3!s^+UlS45!s1%VUS46!u:$vO2!sW'yO2S47!sW'Q3GQ3K!#KH%48!s/%Q3NO2S49!uo&!s/]!#;o&!s$1Q!#;u%Q!#;p,Q3Sf2!#;P/6O2S4:f9!s5&8O2S4;O4O4S4<f!sb2!s]-9O2S4=f5!#</+f9!s2-3!sS07O2S4>!sG/O4O4Q!#<Y%!#:,o!#6w$?O2S4?!#:8+2[O2S4@!#:8^4@!su$b!#6xA;O6S4A!#9hG!uU]]O2S4B!#<g,xO2S4C!#9_&4D!t'<!u'9<O6S4E!t`Yhg00W>S4FQ!#;g$4Cg00WeS4G!sE$!#=X'JO1S4HO2S4I!u='vO2!{v%J!vsB=O6S4KO7!vu_!w4]2!~l+LQ3`Q4I!w-+M!u#;>O6S4N!uG=?O6S4O!uCFo!ue[!tF9@O6S4P!vBS!sr9AO6S4Q!s[RBO6S4R!s[RCO6S4S!s[RDO6S4T!s[REO6S4U!s[RFO6S4VQ!#CUW!#E&-KO2S4W!z4'UO2S4XO3!#4s,`O2S4Y!|:+!t#E4YQ4XO3S4Z!zw$W!sa&O7S4[!|\%!|b'!ugPGO6S4\!s[RHO6S4]!s[<!v[V!uL&C!v/OC!v}'qO2S4^O3S4_!sl$Y!v:-`!tto!tG&!xF+>O2S4a!xF%!u2J!tq&!x,/b!w,;IO6S4c!xK1!#3H&!#K6\!ze%hQ3bO3!#7RAJO6S4d!#KA&O8O8Q3rQ3u!#J;$!#J/$!#I~$!#Iv$!#In$!#If$!#I^$!#IV&@4__x!s:%@i2A4__x!sB%Ai2B4__x8!s4$Bi2C4__x9!s4$C!#J-$!#I~$!#Iv$i2D4__p!t8%Di2E4__p!t@%Ei2F4__p!t4%Fi2G4__p!t4%Gi2H4__p!t4%Hi2I4__p!t$%Ii2J5__p10!s5$Ji2K!s5$!#KT$Ki2L!s5$!#KU$Li2M!s5$!uh%Mi2N!s5$!t_%Ni2O!s5$!t`%Oi2P!s5$!ta%P!#H-n!#a`%?f8!#LN'8f3O2f9O!$+=,]!#D2$eQ1Gf;!s;$gQ10f3Q1@f8Q1if7!#=P$2S4fO3f<O!$,j+!#bh'4O1!sl%gf>O2f?!#ML$3x!#MC$4hQ1GfB!sY%fCQ1GfDQ1GfEQ1GfFQ1Gf!s?$H!#Mi+9Q1UO2!u-%1!tW&UO2S4i!u2%S4!$'S$2!t[+fIQ1GfJ!#ed+4if;!se+;!~_&kf8!se%!#iY,!t=%!}]$m!sY'4k!t6'nfK!t81!sZ'5!#Gp$oQ1@f7!us%pO2fM!#O^9!#OjN@!s+$A!s+$B!s+$C!#P&4!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pf0Q11Q2MfUO2Q2BQ22Q1oQ1cQ1bg00XHS4q!$3$-4rQ1`g00YY!#uu$!wb$sQ4q!s5-tQ1SQ1nQ1fQ20Q1sQ2<!$$7&SBp,1c!sw%p,1t!$$:%2RBfTfUf5fAfEfQp,2KFON!#Q|$!#Qr$!#Qh$!#Qb,lQ32!#QbA!{v,!#P~+MQ!#bP0!#MQ2RQ10f!xn$uf1!s5&3O2!#L2~2!vv$vQ3`Q3h!#6rA5O6!#DzP!#8X\!tY'S4w!t\;6O6!#8M$!#8GQ!#7[&!#4v2G!zI$>f2O2f3!}y+1!$Cd$FO2S4x!}=&3vf4O2S4yf6!},4!|s7!|O&!#YM%!#uJ$!{W$@!#ud%!z=$4fQO7!z4@mQ31!#Xpk!s%/Q!#7t=!#X|145!s+$6!sA$9O2S4zQ3~!#V~'!#XT'42!s+$3Q41O3Q!#W11{!#VS&!s/\!#W1G!#VX4U!#V<74>f9Q4=!#V,_4A!s@<!#RP;4K!s@<N!~1X!#W2%!#V;'4O!#B~6!uNQ!#U;;!#OG=!~?@!#KL$XO2S4|Q4FQ!#TE,!suWhQ!#Uj+|!#F|&zO2!#Dp+4Q!uzb!uw;MQ4RO7Q4S!#Sh}!#Pj=!sW:!#Pf;4V!s@<!#M|;!#Ma<4c!s@<dQ!#O^_KO6!sXRL!sX=!#M|<!#LK<MO6O!#LHy!#]E%!#<i$9O2S4}Q3bO3S4~!#LaCN!#;7&!#L^^!s+$@!s+$A!s+$B!s+$!#L>5!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pi2Q5__p1!tU%Qi2R!s5$!t^%Ri2S!s5$!tO%Si2T5__p2!#Le$T!#:pU!s%+Q!#:y=1Gf9Q1Gf:!#KJ&f<!#L'+3O2f=!#Ib/Q!#Ks$?!#Ks+9Q4f!$NX%!#L'+9!#4,%f@!sb/1GQ4gfBO2fCO2Q!#Ka$!$7]$!#KM+!#Jl,fKQ1GfLQ!#K74MQ1GfN!sv$l!s+$nfOO!#JI4!#J@%!$9w$!#KE$O2fQ!#JE~!#JE|!s+$Q!s+$R!s+$S!s+$T!#J]%O!#J]5Q4rQ1`Q4sQ!#J0-1~Q1sQ2;Q28Q27Q26Q25!$E&&!#J<5nfp,2FA!#J<4R!#C-?nQ30!#J<K!s%%3O!#pU8!s+/!#@F$f5Q3UO4S50!#o|/2Q!$,Z5!sX&3!sh5!s6%S!si/S5!#p?}!#K$%!#km&4HO1O2S52!#>9^52!sz-DO2S53!su`3!#Ls1e!#>sI!#L_C4wQ3j!#KrW!#7[-!#K~:!#4y%!#L+%3!#Yj'3f4!s2+4f2!$#b$O2O2Q!#L7$4yf8!#L,G!#~f5!#L9+F!#L9%?!$PW-!$N,%F!#LG+9!|?@oQ2~!#LGb!v03!#K~1!$8J2!#}|$}O1S54O1S55O2!#L$&4Q3JO3S56O3S57!#K{&58!sy&!s/b!t`,!$#''GQ!t:%9!t:+:!sS4!u+$54O2S5;!sU&<!sS&=!sS340Q59O3S5>!sH&?!sH35;!sQ'7!#~n%S5@!sS&A!u$'!tS'!s8,!sn'!tA+!s/,?!sS4!seG!sJ+!v{e!#Ox8!s$SS5B!#PS2u!#6N<Uf4!#6>-CO4O4S5D!#6?C!#qybWO2S5EQ4aO3S5F!#x|/!#m<GIQ4^O3S5GQ3`Q5E!#Yb&5HO7S5I!#5GC!u5]h!#s/$5J!u&N!tt%!#7>'O7S5K!$%'v!$$x$!#|e+5LQ3eO7S5M!t<[j!#NyQ3q!vzX!vl&a!xpIn!vl2!#N]S:O6S5!#WF<!u7W!{%$!#Ti%\O2S5O!uBH!wx%!z~-P!#VCZn!so2!$#V;4A!{e^5E!{e&R!#?P1!xLE!tj+!{g%S!#QT+S5T!#V{e!w,@a!t}$l!v<+U!#WrZE!{wR!#^_V!zY=4O!s@<PQ!vq/!sM<!y,=!$,B;5!u9<5IQ4!tC-O7S5V!#|3o!#Vc$Q!#^I-!#7JH!s`&SO2O3S5W!xl0!#W$-!#FOiB!#Vlc!#DPX!$G0+Q1>O2!#GU$!s7$4Q1q!#lt$O2S5X!sP0U!$HS&!#w5$!sP0Y!#V=&]f6O2S5Zf7O2S5[!#Vh&!#Vk%!#wr'!#ta$5\!%%u,!#Hs'!#{]'!sT'6!sL&\O2Q5Z!#IQ&Q1Ff6!sU%<!sR0!tv-5\f6!#Uy-!t{%]!uc'!sM%FO2S5^!s:$>f5O2S5_Q1Gf@!u,&AQ!#|:%f>Q!#|</?!#WJ5!#|P'!#{[+:!vQ+:!#{[$5`!#W<$!sL-m!sL'5`!#{N$fG!u%1a!sP'p!#Y_$2!$ge%!#|<%2SO2S5b!$Ln$!#X6C!#LeU!s+$!#X&_f0!#WN,bQ4r!#WH,cQ1`Q1_Q1^Q21!#W7%!#W3&fTfUf9f=fAfIfQfS!#W,$IS5c!#Mo?pQ2}!#Mor!#GH,!#FiD!#D|D!#CSD!#B_D!#;If!#:tD!#7Eg5W!#72WUO2!$<R%!#7/~!#7/~!#7/=5XQ5YQ5[Q5]Q5^Q5_Q!~H/5b!~A/U!$X-&!~>~!~>^Q!}GBqQ2|!}GN!vH3!#RM$!#Ul+G!#|\23H!#|y+!#}@,1}O2Q3IO3Q3L!#RG$!$,`1S5d!#b_750!#b8751!$hb0S5e!#alw!$PK-CO2S5f!|L+!su:e!s@<!#NL<q!}BB!#yY,!#I?%f!#Kt&|!}N$!#r4$4Y!s<'}!$P@$!#I%,!#Cf$g!#PXZ!vZW!$Ol$!$D_&S5hQ5NO7Q4AO7S5i!#6/N!#c\;4E!#44&!#4+}!{{D!#BR'!#cv$f5Q1Gf6Q1Gf7!#qN%2!%;4$f4Q!%:h%f3Q!%:^&!#?D+j!#q^%1!$>[+4!$?\$f:O2S5kQ!$dm'3xf5!#r~$!#3uv!#o=%W!$dl$!#nw${Q1wQ1s!#nf,2RIfTfU!#nU$O>!#3}?rQ2{!#3}]!~{-!~GE!{LE!z<g!#LxUX!#L>$!#Q~+m!{#~!{#O5jQ!ys1!#J;$!u#$!y{~!y{$Z!y{msQ2z!y{~!y{~!y{n]!$3@/!yu~!yue]!yu~!yu'_!yumtQ2y!yu~!yu~!yuna!yu~!yura!yu~!yu'c!yumuQ2x!#S1r!s%%!#I'2!#z$7!s%$55O1S5nO1S5oO1S5pO1S5qO2S5r!#IK6jO2S5s!#xj&p!#:}$t!#J13!sE%nO2S5uO3S5vQ56!#uF&!#xB%w!#vG&!s/~!s/&!#yz+!tx'5vQ57!t[-x!sY'x!sY3!ut%!ui,oO2S5y!#L`'5uQ5@!so-z!tA@>!sP-{!sP@<!sP-|!tk'!sY'!s86z!s84x!s/F!se>!tCP!t$5!xL~!xL-!#|oh!s$C!$5=>Uf7!$5$B!#}i$:!sO0!$O,,4!$~9Q!#}_b6O2S5}!#}_%~Q!#{[R5}!#FJ&60O7S61!#:2C!#wDVR!tf15HO7S62!#R%Y5LQ3qO!$M`q5h!#RjAYQ!#yW+eO2S6!#TJ+!#ScW!#Ui5E!t-'hO2S64!#Ul5jO2S65!{,$!vi'NO!$Pd]!x:\!#|M+!#{x?!#uA9A!y\_!$$3'5Q!#vh?E!ulp~!ul1!#\bE!|h-6!$#;`!so,!ud=K!$#;^}!$#;$68Q!#~f-!xvH!tj'O7O7S69!#]A+!#FZN!#GF9!#~c[N!zOS!#}m>!yvT!#}z?!vA1!sM:!%+0;!$Z%<62!s@<1Q4U!tC,O!$VKC4w!#9uGhQ4}!#mgA!$Uxk!#}~~!#}~G!s%%!#{b&4!#~+$6!#ml'6!#}Z$4O!$v#/4!#|1$7!sM+7!#zV$6:!sP'GQ4ef9O!$TM+Q11f8Q1e!sE'!#b[$5!#b[%6Q1h!#b[$8Q!%}'&f;O!#{I/!t5%UO2S6;!&$[,!%H`&GQ1Gf=!sR&6;!#~u-!sH$!sJ$f>!sv08!#~u,4eO!#~u,8O2S6<!#}Z$!#}>'!uf&6;!$UJ&!s$,Q!$Um%FO2S6=!sk$>f6O2S6!#~Q'Q!${j/AQ!${o/B!tc,;!u[&?!#~V0!s:$@!v3%!tH1!$X-,!uu'@f=!sb+=!wb&Af:O!vo3!vE%!sS'6A!t,%fJ!t/1!vM+f9O2S6B!tg029!$}l$!#s|Q!#RHH!$X^-!$#N~!$#N4m!$#N+!$W_1CA!$#W,E!$#Y-L!#SK?vQ2w!#SKx!#SNF5qO1!$NE+!#P:&5rO3S6C!#Ru25yO3S6D!#Rj36E!t7&!s/~!s/'!uB+!tm+6D!#Rj/6F!sY'F!sY3!#QX+y!uh04zQ5uO3!#Rh%!so+G!tA@!#Rj,6H!sP@!#Rj,6I!tk'!sY'!s86G!s84F!s/F!se>!tCP!t$5!xL~!xL-!#Rj~!#RjA5C!%RX'4>f8!#R/-!#Re48!#Re6;!s\1!#Re~4Y!#RZ$6!$O7T!%@Y-6K!#RWv!#Gx$!tc,!#Sj$L!#RW\5NO!%O>~!%O>2!#~@%!$37H4WQ3`Q!#Rvu}Q!#Rk-WQ!#R`0!#GQ:A!t6Bb!#U#,lO2!#L6,!#SV~!#SV3!#N3%!#Ph'!#P;?!#KQ<!z[]!#SV'6!#K[@K!ulpJ!#SVS!}d-!yoYn!sl0!u^<N!uGX!%My$!#Rm'!w@HY!#SB/MO!#SB~!#SBKO!z;S!#S$<Q!ybU!$Q|<4SQ!vA1!sM:!#S$;!%,l<6L!s@<KQ4VO!#SBM5m!#:RF5lQ4~!#SB~!#SB-!%&<$!#SH~!#SHM!#SK,5!#Mk$!#P<&:!$Q,$!sF&5\!%L10q!$sB&!$6i+9O2S6N!#M{$!$6329!sb$f9!#SP;7!#SP'9Q!&QU,f<Q11f6!#8_$2!#On04i!#R`1Gf>!sA->O2Q6<!#Py&?!s^-m!s^%6N!u4,F!#UK%f@!$Qq26=Q!#Rj$D!t2&!%OQ+BQ!%'//C!vi,<!#Vg$!%NA%6?!%Py&!s~-!%ON56?f!#US&@f>!#R]%O!#VN5<!wp%!sS&6O!t,%!%OE76B!#RM%XO2S6P!t,'Q6P!%+5%!#S@$!#Rg~!#Rg&!%+G$!#Rm~!#Rm4k!#Rm:1n!#Rq?M!#Rq;!#Rh:!#J?&!#I7+!#H=$Q!&0d+Zj!#476O5!#3^:Q2wf0!tW;!#I=$!s$7!&Ar%QfPO3ei2U4F_shpB012Ui2V4F_mu!s4$Vf1f0O2n211100001012!s/$0!%5z$?i2W5F_csb!s5$W!sUEX5F_t!sU&X!sUEY4F_!sT&Y!sTEZ3F_c!s3$Z!sSE[3F_t!s3$[!sSE\4F_lo!s4$\!sT'0!sT4!vu&5f4!vu$]3KF'!wQ$]!&:Y$!s+/i2^1k!sw$^i2_1!#8F$_o").
Qed.
(* [comment removed for export] *)
(*           fix3: the image's shadow band (the RELRO globals' shadow lies in it) *)
Lemma RK_imgsh : forall A k, 2147450880 <= A -> A + k <= (addr! (shad AIMG_HI)) -> 0 <= k -> disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. intros. kind. Qed.
Lemma RK_obj : forall A k, (A + k <= 2147446784 \/ 17594333495296 <= A) -> A + k <= ATOP -> 0 <= k ->
  (A + k <= t \/ t + 4096 <= A) -> (A + k <= SB \/ SB + 137438957568 <= A) ->
  disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof.   (* r2 speed (   ): kind without the ctx facts and t's band disjunctions, which RK_obj does not use *)
  intros. pose proof KF as KF'. unfold rkfacts in KF'.
  destruct KF' as (F_lo & (_ & _ & F_t3 & _) & F_c & F_sb & _ & _ & F_mu & F_sh).
  cbn [disjoint_from]. repeat (split; [lia|]); first [lia | exact I].
Qed.
(* [comment removed for export] *)
Lemma RK_tlow : forall A k, t <= A -> A + k <= t + 288 -> 0 <= k -> disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. intros. kind. Qed.
Lemma RK_thigh : forall A k, t + 3168 <= A -> A + k <= t + 4096 -> 0 <= k -> disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. intros. kind. Qed.
Lemma RK_tstat : forall A k, t + 2768 <= A -> A + k <= t + 2792 -> 0 <= k -> disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. intros. kind. Qed.
(* [comment removed for export] *)
Lemma RK_rec : forall A k, t + 288 <= A -> A + k <= t + 2768 -> 0 <= k -> (A + k <= CA \/ CA + 4 <= A) -> (A + k <= CA + 16 \/ CA + 16 + 4 * n <= A) ->
  disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. ltac2:(KReplay.run1z (kr_t_ARefillP ()) [] "#&^Qp%1p%2p%3p%4p%5p%6p'2g0000S10Q10g000NS11g0030S12p,1tg000jS13g001HS14Q!s%-g003MS15!s4+1mS16O1O1S17O1S18O1!s4%9!s/':O2f1O2Q11Q12f!s2&!t7$Q13!t&/Q!s}&5!s/-4Q!t+';O1S1<O1S1=O1S1>!t,%!s$'S1?O2!t3$g002RS1@f2O2g0089S1A!tJ&4f3O2p,2CA!t]'!s3$!tU$!u3$BO2S1Cf4!sq%!s]'5f4!u%&!sS'!t|%!sY$DO1S1EO1S1FO2S1G!t$'Q1Gg008mS1HQ1Bp,1nO2O2S1If5O2!tT$KFg0042g005_S1JQ1J!u4%6:S1Kp,2rcO1p,2loO2!sB%!s3$g007?S1Lp,2sp!v_44Q1=!v51MO2S1N!td$!sY$g007\!s^'!vy&O!sn-E!s9%PO1S1QO2S1RO2S1S!u3%TQ!tv&!v9&!x38!s%%!sg$U!ss%V!t['WO1S1XO2S1Y!s]:!s%55!y#1!s%J!uP&ZO1S1[O1S1\!v5/!v=,]!s1,^!sH7!sC'_!xF&!u'J!u45!s%J4Q!vC%`!t[=!s$IS1ap,1t!{0%!ys&Q1X!s:%!x/'!wL2!tC&S1bO1S1c!uiT!wk2!s>/!wV&dO1S1eO1S1f!s7%gO!u@Fh!u@'O2S1i!uB'YQ!|5+O2S1j!zW13ctxQ1cO2S1kQ!x,+a!s?%!v4+1Q1h!s9'S1l!s:'k!t%1m!s~4XO2!vh'1Q1Y!s|,S!~F%!s$'S1o!wD'J!vk'6O1p,!v|&p,1c!s;$\O1S1p!tf&g008SS1qQ10!#3z%!#60>!vr$r!vP-2Q1H!t#+!sP+<!vn,s!tk$3!tb4n!tb'n!s;$DO1S!w>,uO2S1v!uA-ap,2SBO2S1w!s9'2!s9$!~9O!sA;b!xt5x!s93!sE1yO2S1z!x#1{!tg$!vf&RB!to,!v>6!s%2!t<-S1|!s/'}O1S1~!v]%S20!t,/FA!t,%RB!#3+T!s%MZO1S2!t[%22O1!s$WS23!u5%4!v9,I!yy'!x,:}!sg15!yz1UO1S26!v4'7O2S28O2S29O2S2:O2S2;!}S-Y!yN&!s3$z!~9'S2<!sJ-k!sJ2!|m+2=!z@-@p,2auO2S2>!s9%!s6$p,2m!s;$?!s;+mup,3mu'O2S2@!s<'3mu'Q23O2S2A!sx/nf!~{,!#=R$!s9$S2Bp,3mfaO2S2C!sk,fap,4mfa!t'$D!s;$!s5$!v8$|O1S2E!~l+2F!s1,G!}5-!xhG!#6U-!#9@I!s_+VO1!s$cS2Hp,4SHU0!v<'!s5&!s,%1O2S2I!s?/!s,%F!sU1F!sU%F!sU$!s<,1Q1aO!#63+2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2Qg009JS2Rg00:US2Sg00;5Q10Q10O2S2Tg00;US2U!s9%Q1Np,2spO4Q2SQ2TQ!s?,!}f%!yG+V!s8,!yD'W!s\4!um2!s{9FAQ2BO2S2X!s6'!y;-Y!sz9!v:,!sz8!#8K2!xx+>O1S2Z!wr1[O2S2\!#9'<!sV3]O2S2^!tG52^!#Cl=!#=R02S2_!uO6!#3b$!s-&tO2S2`!wO;IQ1FO2S2a!s6,3Q22O1S2bO2S2c!s_>3!v5-DO1S2dO1S2e!uT%!}t$g!sS05Q!sC'hO2S2i!t%A9O1S2jO2S2k!s>,sO2S2l!ui7CAQ1C!sx6GQ1IO4g00<5S2mQ2TO1O3!s$;S2nf8f7O3f0Q1TQ2Q!|U$oQ2PQ2RQ2nf<f;!sC%!s:$1JQ1vQ2O!sC&@f?!sC%!s:$1JQ2;Q2N!sC&DfC!sC$!s:%1JQ2<Q2M!sC&HfG!sC%!s:$1JQ2=Q2L!sC&LfK!sC%!s:$1JQ2GQ2K!sC&PfO!sC%GQ2Kg00<US2o!#M]+SfRO2S2pQ!#KU-fSO!#Bj&!sN$2pQ2V!#8F$2W!sC%S2q!sF/!#44,!#3p&!sN'r!sn1X!sn&Y!sF's!sn4F!sn-F!sn+t!sn1\!sn&^!sF'u!sF1^!sF&_!sF'v!t612RI!sH&`!sH'w!sh1a!sF&c!sF'x!sF1g!sF&i!sF'y!sF1k!sF&l!sF'z!tP2!#RP'C!sH'{!sh0!#Qn'I!sF'|g00=0S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2g00=LS3:!#Bn%!t>$1!#ARl!#;51!#N|=!s$C!#Db-!tq$!s5'!t{|!s%/]!toE!s$D!wW$;g00>YQ1OQ1QO2S3<g00?AS3=Q1@Q1O!uR&@!sD$Q!s<&RO2pB1000!s+%S3>!sK'OO2S3?Q2}g00?]!s|%f1O3pB0000i202HapB0120S3@Q!sP$!sa'!s{/!sF$Ap-0!s%G!#5~&!s%42Sg00@AS3Bg00@mS3Cg00AYS3D!#]Y$BBS3E!s1&kS3FQ!s%4g00CJS3GO1O1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO2S3NQ!s~$Q!sy$Q3LO2S3O!s:1KO2S3P!s:1JO2S3Q!s4'GO2S3R!#7s&g00CiS3SO2S3TQ2SQ3BQ!s/6C!sx'!tQ+!tF+!t;2IO2S3U!s:1HO2S3V!s:1FQ!uj$2S3WQ!t],O3O3Q3SO2Q2mQ3B!#9}+g00DUS3X!s;$g00E5S3Y!so$Y!v}%ESS3ZQ10f!~X$[f2Q!s5%!~]$\O4f1!sQ%!s=&!~y$]f3!s;08O2S3^f7g00F1S3_Q10O1O4O4O4g00FOS3`!s9$g00FmS3ag00GQS3b!s;'H<S3cg00H[S3dQ3dg00I;S3eg00I[S3fQ!sQ&Q3cQ!sG$Q!sB$M[S3g!sB7f:O6S3hQ!s`<J?S3i!sB;cS3j!v:%ODS3k!s1%LXS3lQ10!~@$;O1S3mO2S3ng00KNS3o!sA$yO2S3pO3S3qg00L1S3rQ!s\&7O2S3s!v-$M;S3tO7Q!u2:;O6S3uO7O7g00N?S3vQ3dO1Q3a!sU7!uZ:Q!uU9Q!uP$Q3sQ!th,;O2S3wO4Q!tc%!suWwQ3rg00Na!s4$!vE+6!zf%xQ!v=&MO2O3S3y!t:+!uw9<O6S3zO7O7Q!urC!td@k!t\-!{4${!s4'!#dW%!t\$|!v%$!sR/dO2S3}!u''?O2S3~O3!u'+!wUY!ua9=O6S40!s[<!srP>O6S41!s[R?O6S42!xdY!vR%!vG+XO2S43O3S44!vq$s!yiC!t`9@O6S45!s[RAO6S46!u=_!xi%ZO2S47!uH'cO2S48O3S49!uH2!tT9BO6S4:O7!s$,!u=RCO6S4;!s[RDO6S4<!#5B<OgS4=!v6U!x4&n!uj+!vc@q!sS$}!sS&!uo=!tXX9!tXT47!tX-!vU9EO6S4>!ws1!~9&!tsW!#3N%!#52BFO6S4?O7O8!s$%g00PK!sP,eO2S4@g00Pmf0f2g00Q_g00R9S4Ag00RYS4BO2Q1qQ!s6$S9f0f2O2Q4BO3dg00Se!zw$@f1O3O4S4Ci214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__p!t>%<i2=4__p!t>%=i2>4__p!t>%>i2?4__p!t>%?i2@4__p!t>%@i2A4__p!t>%Ai2B4__p!t>%Bi2C4__p!t>%Ci2D4__p9!s4$Di2E5__p10!s5$Ei2F!s5$!t\%Fi2G!s5$!t]%Gi2H!s5$!t^%H!#G#b1Jf8!#MW&2f7!#>z$4Df3O2f9!#SH'1f4f5!s2+5Q1Lf3!#<6$2f;!sL%!#|r%3O2S4E!sr&!#|$%Jf!#dt$Jf?Q1Jf@!t>,8!#7U%Ff6!sO%AQ1JfB!sG,9!#5T%Gf6O2fCO!#oh,Q1JfDQ1JfE!#Q#+4Ff:!t[+:!uC&Hf8O2S4IO!#Ud,4G!sO'4H!u^%fF!t'1!#V[&!uo&Lf6!ug'H!#LI0!s+2124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$Hf0!#XK'WO2Q2LQ2;Q1vQ1nQ1lg00XHS4J!#to-4Kg00YY!#_m$!wO$LQ4J!s5-MQ1TQ1SQ29Q1wp,2SB!se%p,1tp,2loQ!$#7-spfVfWfAfMfTp,2KFOIi2I7__arith!~8$Ii2J6__sat6!s6$Ji2K!s6%7!s6$Ki2L2H5!s2$LQ2oQ2qQ39Q!#UB+3;Q3<Q3>Q3@Q!#OeK!{mF!s%$!#MC2!#LX'!s%%MO1S4NO1S4OO1S4PO2S4Q!sR04OO2S4RQ!#PM&UlS4S!s1%VUS4T!t6$~O2S4UQ3NO3!#NB3U!#Mb%S4V!#`;%4WQ3SO2S4X!tm?4PO1S4YO1S4ZO2S4[!te1YO2S4\!te+TDS4]!s1&m!tx&N!#GN&4^Q4RO3S4_!sj&!u8$Q4U!ss'NO2S4`O3S4a!#P[3UQ3W!u,%b!s,%c!#Ox'S4d!u8&!s/,X!s/3!uS,Q!sy-V!sk-e!sP3!ub+!uW'Q!u0,!to5!s}+V!tx&O3S4f!s,%g!#Qt,!te+!#Q}0!s$'Q!#R$%Q!#Q{,Q!#Ql$!#QF,7O2S4hf:!s5&9O2S4iO4O4S4jf!sb2!s]-:O2S4kf6Q!#Qx'f5!s2-!#RR'^f:Q!#RC/Q!#R>%!#Nbo!#EZ$@O2S4l!#Nm+2dO2S4m!#Nm^4m!#HnHz!#Os\!u4&23O2S4!#C?'40!#BI3!vOQ!#LM<!#L2Zxg00W>S4o!#I~/2!}F$pg00WeS4q!s?$n!wX'~O2!zu%r!uN+5!uL`!y4^3!#3C's!#GJNn!wi,1pO2S4t!#GU'S4uQ46!#T%b!#S[48O2S4vQ!#SP,S4w!#U6e4v!u?'!}t$xO3!tI${!t3+y!z&[:!wvR!#Nw<!#N\;Q4>!s@<?!tM<!#Jx8GO6S4z!s[RHO6S4{!#L_X!xL/<O2S4|Q43!wE%4v!zFI!x0'!#V5$}!sa$|!zI-~O!#SR\IO6S50!s[RJO6S5!#3k<!#QsV!uL%p!v/OpQ3pO3S52!vj0O7S53!tio!t<&|Q48!w}&!ttI!tf&!wo-54!vo;KO6S55O!#Slq!z9%xQ3s!#_~,!zkFxQ3w!#3#256!#T<+O8O8Q4@Q4C!#S6$!#S&$!#Ry$pB012!#Q5$!#Q,$!#P}$!#Pu$!#Pm$!#Pe$:!s+$;i2M4__x!s:%Mi2N5__x!#Py%N!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$Hi2O5__p1!tl%Oi2P!s5$!tu%Pi2Q!s5$!t~%Q!#I1q!#P@%@f9!#Q]'9f3!#P4$:!#Qz&Q23!#Qg&!#PP&=!#QU+qQ10f3!#Q+%Hf8!#<Q$2S57O3f?!sY+!#ye,6O1!t>%1f9Q!$A[$S58f!$O''f3!$N_%f8!#Rk%S59!#R8+:O2f4O2S5:!#Q}+JfFQ1JfGQ1JfHQ1JfIQ1Jf!s?$K!#QK+;!#N^$5;!#RM0!s:$<!uW%S5=!#R/0JfLQ1JfM!#Rc+5<f=!se+=!#S4$5>f:!se%?!sO,!t@%cO2!sV'5>f;O2S5@O2S5AfNO!#SA76f7O2S5B!uw$f9O2S5C!t>+8f:O2f6O2S5D!#SW?!#Sc`M!s+$N!s+$!#Sok!s+$O!s+$P!s+$Qf0!#Su,mQ1lQ4KQ1jQ4LQ!#SK%uQ28Q1{Q1wQ2FQ2@!$>P&SBp,1c!#S]-3mu'!$>Y%2RBfVfWf5fAfEfTfU!#S]$P!#SR$!#SH$!#S>$!#S8,rQ38!#S8b!|y?!#S+@4ZO1S5EO1S5FO1S5GO2S5H!sR05FO2S5I!s:1EO2S5J!#O[,!#O$$!#Nn'PQ3RO3S5K!#Ns%5L!#O{+5M!tc4V!sp-Q!sP-N!sP&!sY+!s8P!t-+!uH+!u=+!u2+4RQ!ts%S5O!tG-P!sr'P!v_<5!#|?$5Q!sp,!sH&O!#S]&5R!sw+S!tbO`!sp'QQ!v`,T!tm-U!tm'S!s/3!#So+R!st-!vr/V!sY'U!s/4V!s}<!t@6!vA4!wG,!s/\!#Tm8!s$S!#UE8!s+/!#T5$f5Q4iO4f4!#T],2!s2-!sg2\f9Q4h!#U%-!sm&9!#U9+9!#U90O4S5W!#U>|2HO2S5XQ3rQ3x!#TGBu!t7Y!#~3-5Q3m!{[%Y!t<C!#D9?Y!sz-fO2S5Z!#B6'[!saBZ!#Q;,aO2S5\!#E#'O!#SUG!#Fr]vQ48O3S5]!u5-rO2S5^!#D}M5^!#Hv%_!#Hv3`!u2}!t|&DO2S5a!#MP$5bQ3rQ!u2J!t|%5a!t|-cQ!$,:u5\!tc2z!#[=\!vKV!v2%!yu&_O2S5d!v=I\!v=2!tc<!#Pj;4!#POo!zb%!u4P!zI-!tX<!#^n;45!#RF]!vV+!wcG!tu-!zF%e!~XK!|5A!#P2,5aQ!$12N!~RFaQ!#\R3!{<[!$--<!sW:!#]$;!#\i=!zJ=<Q!w7/!sK:!#]6U5c!s@<`Q4zO!#Ubq!#;t&S5f!sVBs!w|0!#UL0O8S5g!#USl!s+$M!s+$!#U<k!#J`e!#SH$2Hf!#QO%9!#TO%3f7!#Tl'7f8O2S5hQ11f8!$_l/!#Po,!#QK$!s[$1Q4Df6!sF4XO2f8!#Q'+Q1y!#Q+$!t6'Q1a!#QP$i!#R:$!$#0+!$qR,f8!#SI&!$$O,!$#-%!sM%5iO!$$N/!tP'9!tP04F!$#R$!#S50!sO$5!#Ri$j!s[&?!sA-:!#V$$!$%X%F!#U}%!#Ux+C!#U}'!$%E&!tL'<!tL%;!sq%5;f<!tL5!#V[+!#Um';!v%$5@!v-/!st%!#UY0!st$fL!sv1!si%C!#W?%f;!vZ%!#U6I000S5k!#UEc!$&0n!#U,'4K!#T|,mQ1lQ1jQ1iQ2:Q2I!$ZF%!$d]'!$%`1!$hE+U0fVfWf4f9f=fAfI!#U'+N!#U'?sQ37!$%=k!s%/!}^@!#UC34\Q4W!#O_'l!sE4!#~i$!$$v$BO2Q4[O3S5m!sE']!s+$^Q4QO3S5nQ!#~]-5o!#Nu&!s/+l!s/3!#~<4!t&+5nQ!#}W45l!#}WI!#|~4\!#|b<4k!#|]`z!#CRo!#yhX!#}b%!#|kB!$F@<46!#;,A!#|n-EO2!#BB/!#B?K!#?hl!t{A!#L;$[O2S5pQ4oQ!#|C+!suXxQ!#}`'5pQ4n!#D%+4<!urcuQ4>!sdE!#zsD!#z0\!#xa<!sW:!{W={!s@;!#v1<!#un<5!$N,RLO6Q!#x'_MO6!sXRN!sX=!#vT<!#u-<OO6!|^8!#u'e!$,F%!#Qp$BO2S5qQ3sO3S5r!{5,!#tdz!s+$!#F7$!#tSq!s+$O!s+$P!s+$Qi2R5__p1!t[%Ri2S!s5$!td%Si2T!s5$!tm%Ti2U5__p2!#v?$U!#<_U!s%+Q!#<h@!#tg%f;Q1Jf<Q!#tZ%Q11Q1@!#u0&>Q!#Ej$1f4Q!%'T+!#Cc-!$G7,qQ10f:Q57!%5w%!#uF+:Q!%0H$!$GG+Q1JQ58fEO2Q59Q!#tO$!%%{$!#D^,!#sW+fNQ1JfOQ!#sz4PQ1JfQ!su$?!s+$AfRO!#D_5!#s'$!%-V$!#GK&Q!#rx~!#rx~!#rx-!s+$R!s+$S!s+$T!s+$U!#s8G7!#s8&DQ2CQ2AQ2@Q2?Q2>!%+M&!#sD44mfa'p,2nfp,2FA!#sE6T!#E@?tQ36!#sE~!#sE'5L!#D#%s!#C4&!#q/'!s8X3CQ5O!sy&t!sC't!#D_3Q!#p=55!$n?%!sd&u!sx-T!s:&v!sx'u!s/4!#oK'v!s/4V!s\=!sw5!u'4!uZ,!s/\!#ofq!#n:x!#n/$!#lqC5[!t+YZQ!#o5J!#ZVD!#m4<!#ZV~!#ZV~!#ZVV!#ZE%5h!#ZK%8!#Zh,1f3!#ZM0!#U#~!#U#zJ!#Tb0!#U#6!#UD'!#U#XuQ35!#6e>!w<,!}z&!#yz2ZQ10f2O2f1!s2&3O2S5wO4S5x!}[D!#D6M!$Fi-5y!$;=o!#P'$[O2!#j9,!#Ff85O6S5zO7!|qT<!{911Q12f0f1O2S5{Q12f2!$6W'|!#^$+1f!s8$}Q12f3!to%2f4!%+k/!{-5<f!t-$2^fW!%SJ$!y-$TO5!xu@vQ34!xuY!xTE!wtx]!wt/!wYf!w>+!w5+]!w5P_!w5PwQ33!#_,hQ!#5x7!#<g$!$/Y5!#^W,26O2S5~!$`O$4!$]2,6!sf5!$_&05~Q4`O3S61Q!$\b$!$\[/!#^Z&!sm+!sv>61Q!$_H$!tH&!sk'!s/,0!#>z:S6!$/5?]f7!$-R$!$-v?7!#_B0[O4O4S6!#_8[!#3;89!#TL=h!#>E>!s@:z!#[<L!$%Z/eO2S65!|O'5O2O3!#Sd%!$UL'26!$Z+$!#?C1S66!$%JZ!#A_U!$Ys$!$RSI4v!sS$!$Yh+Q40O7S6!#{{l47!#9r/68!#{~e47!#{~4S69!#^HZ1!wER!$$}?!s@;!{'<!#|wW<!$-E]!%#u'!w1K3O3S6:Q!$-H0O!#_VE!#~/V!uNW!tk%65!uNN65!$6,$6;Q!%'$2!tfm!$'l+!$Wz%!tqJ!tc%!$2U-!$$x0S6<!#>RB!$$NC!#>O01tO2!|_2!#aI-!#M$i!#a5x!#>-d1Jf7Q!%%:%f9Q!#`B$qQ10f2!%hG$f6Q!%g{%f5Q!%gq&!#M1&S6!%fs-!$Ug%6!#|#$6!$Ug%f<O2S6>Q11Q!%%N$5!#F0&6?Q!$$u':O!%%q$6@Q!$$/'!#a3,!#~b$!%$|'fF!$$t'!$%s&!%&O$XO2S6A!#}I$!s$/Q!$#W-!sb&6A!%%9,7!sL&!#Gj+8!#~l$:O2Q4IO2fI!sv/S6!$%Z&5j!tP1tO2!&#-%!#a$n!#`nw!#`PG4Q20!#`S$!#`<72RI!%%&%!#`-,KS6C!#FD?xQ32!#FD~!#Ch,!#BrD!#@1D!#>RD!#=rD!#=:D!#50D!#L\T1FO2O3S6D!#>i'E!#5sO2b!#5s~!#5s~!#5sf6=Q6>Q6?Q6@Q!~O-!~H&FO!$4Q+7!vH$!~W~!~WpQ!}UByQ31!}U~!}U~!}U~!}Uw2f!#\%/!}OOh!}O~!}O~!}O~!}O'!vs$!}O-h!}O~!}O~!}O7zQ30!}O~!}O~!}O~!}Oxj!}O[1s!}O~!}O~!}O~!}O+j!}O01s!}O~!}O~!}O7{Q2~!}O<!v=,!#iyT!#RBb5q!zK4S6F!|?+6F!zQO!xY-!xG%{f!x?,2Q1BO2f0O!$/;,}!$1^$!sF$3!sF%1!x_0!xG2f!&'&$fVfWfRO4!w9@|Q2}!w9F!#t-<!s+%[!#ff15wO4!w[Z!#H&H6DQ5r!w[6G!w[,G!#3-T!ug0!wd'!w]&FO2S6H!wO'Q6H!$3l%3O2!ww4!wp&!sY$I!sY,I!sY&4!sY$!x2@!s+$7f0p,1n!x<,Q!#o>=!x3<!x#4!wn%Q!%t4+Zj!w67O5!v];Q2}f0!tW;!$sg&!s$5!&/m%SfRO3ei2V4F_sh!w?$Vi2W4F_mu!s4$Wf1f0O2n211100001012!s/$0!$;u$Li2X5F_csb!s5$X!sUEY5F_t!sU&Y!sUEZ4F_!sT&Z!sTE[3F_c!s3$[!sSE\3F_t!s3$\!sSE]4F_lo!s4$]!sT'0!sT4!vu&7f6!vu$^3KF'!wQ$^!&$Z$!s+;i2_1k!t'$_i2`1!#;5$`o").
Qed.
(* [comment removed for export] *)
Lemma RK_reg_other : forall A k, SB <= A -> 0 <= k -> (A + k <= RB \/ RB + 4294967296 <= A) -> A + k <= SB + 137438953472 ->
  disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. intros. kind. Qed.
(* [comment removed for export] *)
Lemma RK_slots : forall A k, RB <= A -> A + k <= RB + mu -> 0 <= k -> disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. intros. kind. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma RK_ri : forall A k, SB + 137438953472 <= A -> A + k <= SB + 137438957568 -> 0 <= k ->
  (A + k <= RI \/ RI + 8 <= A) -> (A + k <= RI + 16 \/ RI + 56 <= A) -> (A + k <= RI + 68 \/ RI + 69 <= A) -> (A + k <= RI + 72 \/ RI + 80 <= A) ->
  disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. intros. kind. Qed.
(* [comment removed for export] *)
Lemma RK_shlow : forall A k, 2201439137792 <= A -> A + k <= SHU0 -> 0 <= k -> disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. intros. kind. Qed.
Lemma RK_shmid : forall A k, SHU1 <= A -> A + k <= SHF0 -> 0 <= k -> disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. intros. kind. Qed.
Lemma RK_shhigh : forall A k, SHF1 <= A -> A + k <= 17594333495296 -> 0 <= k -> disjoint_from (Wr sp RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 t RI CA n) A k.
Proof. intros. kind. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
End Kinds.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition rrec (mu' au2 nfr mfa' n : Z) : aclass := mkAClass mu' au2 nfr mfa' n.

Lemma init_cache_fields : forall st,
  a_live (init_cache st) = a_live st /\ a_next (init_cache st) = a_next st /\ a_qloc (init_cache st) = a_qloc st
  /\ a_qloc_bytes (init_cache st) = a_qloc_bytes st /\ a_qglob (init_cache st) = a_qglob st /\ a_qglob_bytes (init_cache st) = a_qglob_bytes st
  /\ a_nsec (init_cache st) = a_nsec st /\ a_nres (init_cache st) = a_nres st /\ a_ptr_array (init_cache st) = a_ptr_array st
  /\ a_space_beg (init_cache st) = a_space_beg st /\ a_cinit (init_cache st) = true.
Proof. intros st. unfold init_cache. destruct (a_cinit st) eqn:E; cbn; repeat split; try reflexivity. exact E. Qed.

Lemma put_cls_fields : forall c r st,
  a_live (put_cls c r st) = a_live st /\ a_next (put_cls c r st) = a_next st /\ a_qloc (put_cls c r st) = a_qloc st
  /\ a_qloc_bytes (put_cls c r st) = a_qloc_bytes st /\ a_qglob (put_cls c r st) = a_qglob st /\ a_qglob_bytes (put_cls c r st) = a_qglob_bytes st
  /\ a_nsec (put_cls c r st) = a_nsec st /\ a_nres (put_cls c r st) = a_nres st /\ a_ptr_array (put_cls c r st) = a_ptr_array st
  /\ a_space_beg (put_cls c r st) = a_space_beg st /\ a_cinit (put_cls c r st) = a_cinit st.
Proof. intros. repeat split; reflexivity. Qed.

(* [comment removed for export] *)
Lemma awf_refill : forall L st X c mu' ncnt mfa' n,
  let r := get_cls st c in let S := size_of_class c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  let nd := ndist st c in let nf2 := nf + ncnt in let au2 := au + ncnt * S in
  let FL2 := xc_free (x_cls X c) ++ newslots nd (Z.to_nat ncnt) in
  let st_r := put_cls c (rrec mu' au2 (nf2 - n) mfa' n) (init_cache st) in
  let X' := xr X c (firstn (Z.to_nat (nf2 - n)) FL2) (skipn (Z.to_nat (nf2 - n)) FL2) in
  awf L st X -> 1 <= c < K_NUM_CLASSES -> c_count r = 0 ->
  mu <= mu' <= K_FREEARR_OFF -> mu' mod K_USER_MAP = 0 -> 0 <= ncnt -> au2 <= mu' ->
  4 * nf2 <= mfa' <= K_FREEARR_MAX -> mfa <= mfa' -> mfa' mod K_FREEARR_MAP = 0 ->
  1 <= n <= nf2 -> 2 * n = max_cached c ->
  mu' + 64 <= UWIN ->   (* [comment removed for export] *)
  awf L st_r X'.
Proof.
  intros L st X c mu' ncnt mfa' n. cbv zeta.
  intros WF HC CNT0 MUB MUM NC0 NCS NEWB NEWM NEWMOD N N2 MUW.
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
  destruct (PERC c HC) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & LENF & LENC & CNTB & ND & RANGE).
  pose proof (size_of_class_facts c HC) as [SZ16 SZM].
  pose proof (init_cache_fields st) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  set (st1 := init_cache st) in *.
  set (S := size_of_class c) in *. set (nd := ndist st c) in *.
  set (FL2 := xc_free (x_cls X c) ++ newslots nd (Z.to_nat ncnt)) in *.
  assert (XC0 : xc_cache (x_cls X c) = []).
  { destruct (xc_cache (x_cls X c)) as [|y l] eqn:E; [reflexivity|]. exfalso. rewrite ?E in LENC. cbn [length] in LENC. clear -LENC CNT0. lia. }
  assert (NDE : nd * S <= c_allocated_user (get_cls st c) < nd * S + S /\ 0 <= nd).
  { subst nd S. unfold ndist. generalize A1 SZ16; clear; intros. Z.div_mod_to_equations. nia. }
  destruct NDE as [NDE ND0].
  assert (AUE : c_allocated_user (get_cls st c) = nd * S) by (subst nd S; unfold ndist; generalize A3 A1 SZ16 NDE; clear; intros; Z.div_mod_to_equations; nia).
  assert (ND2 : ndist (put_cls c (rrec mu' (c_allocated_user (get_cls st c) + ncnt * S) (c_num_freed (get_cls st c) + ncnt - n) mfa' n) st1) c = nd + ncnt).
  { unfold ndist. rewrite get_cls_put_cls_eq. cbn [c_allocated_user rrec]. fold S. rewrite AUE.
    generalize SZ16 ND0 NC0; clear; intros. rewrite <- Z.mul_add_distr_r, Z.div_mul by lia. reflexivity. }
  assert (LFL2 : Z.of_nat (length FL2) = c_num_freed (get_cls st c) + ncnt) by (subst FL2; rewrite length_app, newslots_length; clear -LENF NC0; lia).
  unfold awf.
  cbn [a_space_beg a_ptr_array a_live a_next put_cls set_cls].
  rewrite E10, E9.
  split; [exact SBE|]. split; [exact PAE|]. split; [exact SAL|]. split; [exact SLO|]. split; [exact SHI|].
  split.
  { (* [comment removed for export] *)
    intros c' Hc'. destruct (Z.eq_dec c' c) as [->|NE].
    - rewrite get_cls_put_cls_eq, xr_cls_eq. cbn [c_mapped_user c_allocated_user c_num_freed c_mapped_free_array c_count rrec xc_free xc_cache]. fold S.
      rewrite ND2. unfold max_count. cbn [a_cinit put_cls set_cls]. rewrite E11.
      rewrite xr_busy_slots.
      split; [clear -A1 NC0 NCS SZ16; nia|]. split; [split; [exact (proj2 MUB)| exact MUW]|]. split.
      { rewrite AUE. rewrite <- Z.mul_add_distr_r. apply Z_mod_mult. }
      split; [exact MUM|]. split; [clear -N NC0 A5; lia|]. split; [clear -NEWB N; lia|]. split; [exact NEWMOD|].
      split; [rewrite length_firstn; clear -LFL2 N NC0 A5; lia|].
      split; [rewrite length_skipn; clear -LFL2 N NC0 A5; lia|].
      split; [clear -N N2; lia|].
      rewrite app_assoc, firstn_skipn.
      split.
      + (* [comment removed for export] *)
        subst FL2. rewrite XC0 in ND. cbn [app] in ND. rewrite <- app_assoc.
        eapply Permutation.Permutation_NoDup; [apply Permutation.Permutation_app_swap_app|].
        apply nodup_app; [apply newslots_NoDup | exact ND |].
        intros x Hx Hx'. apply newslots_In in Hx. rewrite Z2Nat.id in Hx by exact NC0.
        specialize (RANGE x ltac:(rewrite XC0; cbn [app]; exact Hx')). unfold ndist in RANGE. fold S nd in RANGE. clear -Hx RANGE. lia.
      + intros k0 Hk. subst FL2. rewrite <- app_assoc, in_app_iff, in_app_iff in Hk.
        destruct Hk as [Hk|[Hk|Hk]].
        * specialize (RANGE k0 ltac:(apply in_app_iff; left; exact Hk)). unfold ndist in RANGE. fold S nd in RANGE. clear -RANGE NC0; lia.
        * apply newslots_In in Hk. rewrite Z2Nat.id in Hk by exact NC0. clear -Hk ND0; lia.
        * specialize (RANGE k0 ltac:(rewrite XC0; cbn [app]; apply in_app_iff; right; exact Hk)). unfold ndist in RANGE. fold S nd in RANGE. clear -RANGE NC0; lia.
    - rewrite (get_cls_put_cls_ne c c') by exact NE. rewrite (xr_cls_ne X c _ _ c' NE), xr_busy_slots.
      subst st1. rewrite init_cache_cls. unfold ndist. rewrite (get_cls_put_cls_ne c c') by exact NE. rewrite init_cache_cls.
      unfold max_count. cbn [a_cinit put_cls set_cls]. rewrite E11.
      destruct (PERC c' Hc') as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & BLENF & BLENC & BCNTB & BND & BRANGE).
      pose proof (max_cached_range c' ltac:(unfold K_NUM_CLASSES in Hc'; clear -Hc'; lia)) as [MCR' _].
      unfold max_count in BCNTB. unfold ndist in BRANGE.
      repeat lazymatch goal with |- _ /\ _ => split end; try assumption; try (clear -B1 B2 B6 BCNTB MCR'; lia).
      destruct (a_cinit st); clear -BCNTB MCR'; lia. }
  split.
  { intros c' Hc'. rewrite (get_cls_put_cls_ne c c') by (intros ->; exact (Hc' HC)). subst st1. rewrite init_cache_cls. apply OUTC. exact Hc'. }
  cbn [x_busy xr]. rewrite E1, E2.
  split; [exact BUSY|]. split; [exact LIVE|]. split; [exact FRESH|]. split; [exact UNIQ|].
  (* the cache is initialized after the refill: init_cache ran *)
  intros _. cbn [a_cinit put_cls set_cls]. exact E11.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma refill_store : store_refill_stmt.
Proof.
  unfold store_refill_stmt.
  intros L RNG RNG' sp m m' st st2 X c lo chunks0 ALO ARNG AR HC CNT0 CEIL LO CH LCH RR.
  (* [comment removed for export] *)
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  destruct THR as (T0c & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW & TFS & TSH).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
  destruct (PERC c HC) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & LENF & LENC & CNTB & ND & RANGE).
  destruct (CLS c HC) as (RCELLS & FARR & SLOTS & SSH). destruct (AVL c HC) as [AZU AZF].
  destruct RCELLS as (MTX16 & REG & RJ4 & EXH & RJ56). destruct FARR as (FL & FJ & FSJ).
  destruct SLOTS as [SL UND]. destruct SSH as [SSL SUND].
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof TL1 as TL1u; unfold sclr, KLS in TL1u. pose proof TL4 as TL4u; unfold iclr, AIMG_LO, AIMG_HI in TL4u.   (* [comment removed for export] *)
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof CL1 as CL1u; unfold sclr, KLS in CL1u.   (* [comment removed for export] *)
  pose proof (alayout_res_disj L ALO) as [SCX TSP].
  pose proof (size_of_class_facts c HC) as [SZ16 SZM].
  pose proof (max_cached_range c ltac:(unfold K_NUM_CLASSES in HC; clear -HC; lia)) as [MCR MCE].
  assert (XC0 : xc_cache (x_cls X c) = []).
  { destruct (xc_cache (x_cls X c)) as [|y l] eqn:E; [reflexivity|]. exfalso. rewrite ?E in LENC. cbn [length] in LENC. clear -LENC CNT0. lia. }
  (* [comment removed for export] *)
  destruct RR as (m1 & MU1 & WM1 & TR & RECS').
  unfold refill_tail_ret in TR. rewrite !init_cache_cls in TR. cbv zeta in TR.
  destruct TR as (FPLE & mu' & mfa' & ncnt & sj' & stm' & stn' & UD & MUB & MUM' & NCE & NC0 & NCS & FD & NEWB & NEWM & NEWMOD & NLE & AR2 & JR
                  & GC2 & ST2E & MUT & WMT & MIT & STT & MTX' & REG' & EXH' & STN' & STATS' & LSJ' & STM' & REC' & CH' & AZU' & AZF' & MC').
  unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  (* [comment removed for export] *)
  set (S := size_of_class c) in *. set (n := max_cached c / 2) in *.
  set (mu := c_mapped_user (get_cls st c)) in *. set (au := c_allocated_user (get_cls st c)) in *.
  set (nf := c_num_freed (get_cls st c)) in *. set (mfa := c_mapped_free_array (get_cls st c)) in *.
  set (nd := ndist st c) in *.
  set (FL2 := xc_free (x_cls X c) ++ newslots nd (Z.to_nat ncnt)).
  set (fr := firstn (Z.to_nat (nf + ncnt - n)) FL2). set (ca := skipn (Z.to_nat (nf + ncnt - n)) FL2).
  set (X' := xr X c fr ca).
  assert (N : 1 <= n <= 8 /\ 2 * n = max_cached c) by (subst n; clear -MCR MCE; Z.div_mod_to_equations; lia). destruct N as [N N2].
  assert (NDE : nd * S <= au < nd * S + S /\ 0 <= nd /\ au = nd * S).
  { subst nd S au. unfold ndist. generalize A1 A3 SZ16; clear; intros. Z.div_mod_to_equations. nia. }
  destruct NDE as (NDE & ND0 & AUE).
  assert (GEO : aregion_info L c = al_space_beg L + 137438953472 + c * 128 /\ aregion L c = al_space_beg L + c * 4294967296
                /\ afreearr L c = al_space_beg L + c * 4294967296 + 3758096384 /\ acache_addr L c = al_t L + 208 + c * 80).
  { unfold aregion_info, afreearr, aregion, acache_addr, K_REGION, K_FREEARR_OFF, K_SPACE_SIZE, ARI_STRIDE. change (2^32) with 4294967296. change (2^37) with 137438953472. repeat split; reflexivity. }
  destruct GEO as (RIE & RBE & FAE & CAE).
  (* [comment removed for export] *)
  assert (STR : put_cls c (cls_set_count n (cls_set_num_freed (c_num_freed (get_cls st2 c) - n) (get_cls st2 c))) st2
                = put_cls c (rrec mu' (au + ncnt * S) (nf + ncnt - n) mfa' n) (init_cache st)).
  { rewrite GC2. cbn [c_num_freed cls_set_num_freed cls_set_count c_mapped_user c_allocated_user c_mapped_free_array c_count]. unfold rrec.
    destruct ST2E as [E|E]; rewrite E at 1; [reflexivity| apply put_cls_put_cls]. }
  set (st_r := put_cls c (rrec mu' (au + ncnt * S) (nf + ncnt - n) mfa' n) (init_cache st)) in *. rewrite STR.
  pose proof (init_cache_fields st) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  assert (GR : get_cls st_r c = rrec mu' (au + ncnt * S) (nf + ncnt - n) mfa' n) by (subst st_r; apply get_cls_put_cls_eq).
  assert (GO : forall c', c' <> c -> get_cls st_r c' = get_cls st c') by (intros c' NE; subst st_r; rewrite (get_cls_put_cls_ne c c') by exact NE; apply init_cache_cls).
  assert (CIR : a_cinit st_r = true) by (subst st_r; cbn; exact E11).
  assert (ND2 : ndist st_r c = nd + ncnt).
  { unfold ndist. rewrite GR. cbn [c_allocated_user rrec]. fold S. rewrite AUE. generalize SZ16 ND0 NC0; clear; intros. rewrite <- Z.mul_add_distr_r, Z.div_mul by lia. reflexivity. }
  (* [comment removed for export] *)
  set (RB := aregion L c) in *. set (FA := afreearr L c) in *. set (RI := aregion_info L c) in *. set (CA := acache_addr L c) in *.
  set (SHU0 := shad (RB + mu)) in *. set (SHU1 := SHU0 + shlen (mu' - mu)) in *.
  set (SHF0 := shad (FA + mfa)) in *. set (SHF1 := SHF0 + shlen (mfa' - mfa)) in *.
  assert (SHE : SHU1 = shad (RB + mu') /\ SHF1 = shad (FA + mfa') /\ shad RB + shlen mu = SHU0 /\ shad FA + shlen mfa = SHF0
                /\ 2201439137792 <= shad RB /\ shad RB <= SHU0 /\ SHU0 <= SHU1 /\ SHU1 + shlen (3758096384 - mu') = shad FA /\ shad FA <= SHF0 /\ SHF0 <= SHF1
                /\ SHF1 + shlen (536870912 - mfa') = shad (RB + 4294967296) /\ shad (RB + 4294967296) <= 17594333495296
                /\ SHU1 <= shad FA /\ SHF1 <= shad (RB + 4294967296)
                /\ shad RB = shad (al_space_beg L) + c * 536870912 /\ shad (RB + 4294967296) = shad (al_space_beg L) + (c + 1) * 536870912
                /\ shad (al_space_beg L) + 32 * 536870912 <= 17594333495296).
  { subst SHU1 SHU0 SHF1 SHF0. rewrite RBE, FAE. rewrite !shad_div, !shlen_div. unfold ASHOFF.
    clear -SP1 SP2 SP3 HC MUB A1 A2 A4 MUM' A5 A6 A7 NEWB NEWM NEWMOD. Z.div_mod_to_equations. lia. }
  destruct SHE as (SHE1 & SHE2 & SHE3 & SHE4 & SH1 & SH2 & SH3 & SH4 & SH5 & SH6 & SH7 & SH8 & SH12 & SH13 & SH9 & SH10 & SH11).
  assert (KF : rkfacts (bv_unsigned sp) lo (al_t L) (al_ctx L) (al_space_beg L) c RB FA RI CA mu mu' au nf mfa mfa' n SHU0 SHU1 SHF0 SHF1).
  { unfold rkfacts. pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR.
    clear -CEIL LO SPR TL1 TL2 TL4 CL1 CL2 CL3 CL5 HC CAE N SP1 SP2 RBE FAE RIE TSP SCX A1 MUB A5 A6 NEWB NEWM SH1 SH2 SH3 SH5 SH6 SH8 SH12 SH13.
    unfold AIMG_HI in CL3. unfold iclr, AIMG_LO, AIMG_HI in TL4 |- *. repeat split; first [assumption | lia]. }   (* [comment removed for export] *)
  assert (MUALL : munch (Wr (bv_unsigned sp) RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 (al_t L) RI CA n ++ ic_W L 1 31) m m').
  { eapply munch_trans; [eapply munch_weaken; [| exact MU1] | eapply munch_weaken; [| exact MUT]].
    - unfold sub_fp. intros x Hx. apply outside_app in Hx. destruct Hx as [H13 HW]. cbn [outside] in H13 |- *. split; [exact (proj1 H13) | exact HW].
    - unfold sub_fp. intros x Hx. apply outside_app in Hx. destruct Hx as [H13 _]. subst CA. exact H13. }
  pose proof (wmono_trans _ _ _ _ WM1 WMT) as WMALL.
  (* [comment removed for export] *)
  assert (ICW_far : forall A k, (A + k <= al_t L \/ al_t L + 4096 <= A) -> disjoint_from (ic_W L 1 31) A k).
  { intros A k HA. apply ic_W_disjoint_gen; [unfold acache_addr; clear -HA; lia | clear; cbn; lia | clear; lia]. }
  assert (ICW_t : forall A k, (A + k <= al_t L + 292 \/ al_t L + 2768 <= A) -> disjoint_from (ic_W L 1 31) A k).
  { intros A k HA. apply ic_W_disjoint_gen; [unfold acache_addr; clear -HA; lia | clear; cbn; lia | clear; lia]. }
  (* [comment removed for export] *)
  assert (FLE : map (fun k => Z_to_bv 64 (acompact c k)) FL2 = map (fun k => Z_to_bv 64 (acompact c k)) (xc_free (x_cls X c)) ++ fvals au S (Z.to_nat ncnt)).
  { subst FL2. rewrite map_app. f_equal. rewrite AUE. apply map_cw_newslots. unfold K_NUM_CLASSES; exact HC. }
  rewrite <- FLE in AR2, CH'.
  assert (LFL2 : length FL2 = Z.to_nat (nf + ncnt)) by (subst FL2; rewrite length_app, newslots_length; clear -LENF NC0 A5; lia).
  assert (MOD8 : mu mod 8 = 0 /\ mu' mod 8 = 0 /\ mfa mod 8 = 0 /\ mfa' mod 8 = 0 /\ au mod 8 = 0 /\ S mod 8 = 0 /\ RB mod 8 = 0 /\ FA mod 8 = 0).
  { rewrite RBE, FAE, AUE. clear -A4 MUM' A7 NEWMOD SZM SP3 ND0. Z.div_mod_to_equations. nia. }
  destruct MOD8 as (M8a & M8b & M8c & M8d & M8e & M8f & M8g & M8h).
  (* [comment removed for export] *)
  assert (BIGJ : junk_at m' (RB + au) (mu' - au)).
  { assert (J1 : junk_at m' (RB + au) (mu - au)).
    { eapply junk_frame; [exact UND | exact MUALL | exact WMALL |]. intros _.
      apply dj_app; [eapply (RK_slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); clear -A1; lia | apply ICW_far; clear -A1 A2 TSP RBE HC; lia]. }
    destruct UD as [Emu|(_ & _ & Emu & ZN & _)].
    - rewrite Emu. exact J1.
    - replace (mu' - au) with ((mu - au) + (mu' - mu)) by (clear; lia). apply junk_merge; [exact J1 | | clear -A1; lia | clear -MUB; lia].
      replace (RB + au + (mu - au)) with (RB + mu) by (clear; lia). eexists. exact ZN. }
  assert (BIGF : fill_at m' (shad (RB + au)) (shlen (mu' - au)) 0xfa).
  { assert (F1 : fill_at m' (shad (RB + au)) (shlen (mu - au)) 0xfa).
    { eapply fill_frame; [exact SUND | exact MUALL | exact WMALL |]. intros _.
      assert (B : shad (RB + au) + shlen (mu - au) <= SHU0 /\ 2201439137792 <= shad (RB + au) /\ 0 <= shlen (mu - au)).
      { subst SHU0. rewrite !shad_div, !shlen_div in *. unfold ASHOFF in *. clear -A1 SH1 M8g M8e M8a. Z.div_mod_to_equations. lia. }
      apply dj_app; [eapply (RK_shlow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); clear -B; lia | apply ICW_far; clear -B TL1u SH2 SH3 SH12 SH5 SH6 SH13 SH8; lia]. }
    destruct UD as [Emu|(_ & _ & Emu & _ & FI & _)].
    - rewrite Emu. exact F1.
    - replace (shlen (mu' - au)) with (shlen (mu - au) + shlen (mu' - mu)) by (rewrite !shlen_div; clear -M8a M8b M8e A1 MUB; Z.div_mod_to_equations; lia).
      apply fill_merge; [exact F1 | | rewrite shlen_div; clear -A1 M8a M8e; Z.div_mod_to_equations; lia | rewrite shlen_div; clear -MUB; Z.div_mod_to_equations; lia].
      replace (shad (RB + au) + shlen (mu - au)) with (shad (RB + mu)) by (rewrite !shad_div, shlen_div; clear -A1 M8a M8e M8g; Z.div_mod_to_equations; lia).
      exact FI. }
  (* [comment removed for export] *)
  assert (RCc : aregion_cells L st_r m' c).
  { unfold aregion_cells. cbv zeta. fold RI. rewrite GR. cbn [c_num_freed c_mapped_free_array c_allocated_user c_mapped_user rrec]. fold S.
    pose proof MTX16 as M2. rw_split M2 1%nat M2a M2b. clear M2a.
    eapply cells_frame in M2b; [| exact MUALL | exact WMALL | cbn [cells_size csize Nat.add];
      apply dj_app; [eapply (RK_ri _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); rewrite ?RIE; clear -HC SP1; lia | apply ICW_far; rewrite RIE; clear -HC SP1 TSP; lia]].
    split. { rw_join MTX' M2b M16. exact M16. }
    split; [exact REG'|].
    split. { eapply junk_frame; [exact RJ4 | exact MUALL | exact WMALL |]. intros _.
             apply dj_app; [eapply (RK_ri _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); rewrite ?RIE; clear -HC SP1; lia | apply ICW_far; rewrite RIE; clear -HC SP1 TSP; lia]. }
    split; [exact EXH'|].
    destruct (junk_split m (RI + 72) 8 48 RJ56 ltac:(clear; lia) ltac:(clear; lia)) as [_ J48].
    replace 56 with (8 + 48) by reflexivity. apply junk_merge; [| | clear; lia | clear; lia].
    - pose proof (junk_of_cells m' _ _ STN') as J8. cbn in J8. exact J8.
    - eapply junk_frame; [exact J48 | exact MUALL | exact WMALL |]. intros _.
      apply dj_app; [eapply (RK_ri _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); rewrite ?RIE; clear -HC SP1; lia | apply ICW_far; rewrite RIE; clear -HC SP1 TSP; lia]. }
  (* [comment removed for export] *)
  assert (FAc : afreearray L st_r X' m' c).
  { unfold afreearray. cbv zeta. fold FA. rewrite GR. cbn [c_num_freed c_mapped_free_array rrec]. subst X'. rewrite xr_cls_eq. cbn [xc_free].
    split; [| split].
    - subst fr. rewrite <- firstn_map. apply u32arr_firstn; [exact AR2 | rewrite length_map, LFL2; clear -N NLE NC0 A5; lia].
    - replace (mfa' - 4 * (nf + ncnt - n)) with (4 * Z.of_nat (length (skipn (Z.to_nat (nf + ncnt - n)) FL2)) + (mfa' - 4 * (nf + ncnt)))
        by (rewrite length_skipn, LFL2; clear -N NLE NC0 A5; lia).
      apply junk_merge; [| | clear; lia | clear -NEWB; lia].
      + pose proof (u32arr_skipn m' FA _ (Z.to_nat (nf + ncnt - n)) AR2 ltac:(rewrite length_map, LFL2; clear -N NLE NC0 A5; lia)) as SK.
        replace (FA + 4 * Z.of_nat (Z.to_nat (nf + ncnt - n))) with (FA + 4 * (nf + ncnt - n)) in SK by (clear -N NLE NC0 A5; lia).
        rewrite skipn_map in SK. apply junk_of_u32arr in SK. rewrite length_map in SK. exact SK.
      + rewrite length_skipn, LFL2. replace (FA + 4 * (nf + ncnt - n) + 4 * Z.of_nat (Z.to_nat (nf + ncnt) - Z.to_nat (nf + ncnt - n))) with (FA + 4 * (nf + ncnt)) by (clear -N NLE NC0 A5; lia).
        exact JR.
    - (* [comment removed for export] *)
      assert (FS1 : junk_at m' (shad FA) (shlen mfa)).
      { eapply junk_frame; [exact FSJ | exact MUALL | exact WMALL |]. intros _.
        apply dj_app; [eapply (RK_shmid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); rewrite <- ?SHE4; clear -SH12 SHE4 A5 A6 M8c; rewrite ?shlen_div in *; Z.div_mod_to_equations; lia
                      | apply ICW_far; clear -SHE4 SH5 SH6 SH13 SH8 SH1 SH2 SH3 SH12 TL1u; rewrite ?shlen_div in *; Z.div_mod_to_equations; lia]. }
      destruct FD as [Emfa|(_ & Emfa & FI & _)].
      + rewrite Emfa. exact FS1.
      + replace (shlen mfa') with (shlen mfa + shlen (mfa' - mfa)) by (rewrite !shlen_div; clear -M8c M8d NEWM A5 A6; Z.div_mod_to_equations; lia).
        apply junk_merge; [exact FS1 | rewrite SHE4; eapply junk_of_fill; exact FI | rewrite shlen_div; clear -A5 A6; Z.div_mod_to_equations; lia | rewrite shlen_div; clear -NEWM; Z.div_mod_to_equations; lia]. }
  (* [comment removed for export] *)
  assert (SLOTK : forall k, 0 <= k -> aslot_addr L c k = RB + k * S /\ (k < nd -> k * S + S <= au) /\ (nd <= k < nd + ncnt -> au <= k * S /\ k * S + S <= au + ncnt * S)
                            /\ shad (aslot_addr L c k) = shad RB + shlen (k * S) /\ shad (aslot_addr L c k) + shlen S = shad RB + shlen (k * S + S)).
  { intros k Hk. assert (E : aslot_addr L c k = RB + k * S) by reflexivity. rewrite E.
    assert (KS8 : (k * S) mod 8 = 0) by (clear -M8f Hk; Z.div_mod_to_equations; nia).
    split; [reflexivity|]. split; [rewrite AUE; clear -Hk SZ16; intros; nia|]. split; [rewrite AUE; clear -Hk SZ16; intros; nia|].
    rewrite !shad_div, !shlen_div. clear -KS8 M8g M8f Hk SZ16. Z.div_mod_to_equations. nia. }
  assert (NEWFREE : forall k, nd <= k -> busy_of X c k = None).
  { intros k Hk. destruct (busy_of X c k) as [b|] eqn:Bk; [exfalso| reflexivity].
    apply busy_of_In_slots in Bk. specialize (RANGE k ltac:(apply in_app_iff; right; apply in_app_iff; right; exact Bk)).
    unfold ndist in RANGE. fold S au nd in RANGE. clear -RANGE Hk. lia. }
  assert (SLc : aslots L st_r X' m' c).
  { unfold aslots. cbv zeta. rewrite ND2, GR. cbn [c_allocated_user c_mapped_user rrec]. fold S RB. subst X'. split.
    - intros k Hk. rewrite xr_busy_of. destruct (SLOTK k ltac:(clear -Hk; lia)) as (AE & KLO & KHI & _ & _).
      destruct (Z_lt_le_dec k nd) as [KL|KG].
      + specialize (SL k ltac:(clear -Hk KL; lia)). specialize (KLO KL).
        destruct (busy_of X c k) as [b|] eqn:Bk.
        * destruct (busy_of_Some_facts X c k b Bk) as (BIn & BC & BK).
          eapply (aslot_busy_frame L _ m m' MUALL WMALL); [exact SL | exact (awf_fits L st X b WF BIn) |].
          unfold xb_alloc. rewrite BC, BK, AE. fold S.
          apply dj_app; [eapply (RK_slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); clear -KLO Hk A1 SZ16; nia | apply ICW_far; clear -KLO Hk A1 A2 SZ16 TSP RBE HC; nia].
        * eapply junk_frame; [exact SL | exact MUALL | exact WMALL |]. intros _. rewrite AE.
          apply dj_app; [eapply (RK_slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); clear -KLO Hk A1 SZ16; nia | apply ICW_far; clear -KLO Hk A1 A2 SZ16 TSP RBE HC; nia].
      + rewrite (NEWFREE k KG). specialize (KHI ltac:(clear -KG Hk; lia)). rewrite AE.
        eapply junk_sub; [exact BIGJ | clear -KHI | clear -KHI NCS | clear -SZ16]; lia.
    - eapply junk_sub; [exact BIGJ | clear -NC0 SZ16; nia | clear; lia | clear -NCS; lia]. }
  (* [comment removed for export] *)
  assert (SSc : aslot_shadow L st_r X' m' c).
  { unfold aslot_shadow. cbv zeta. rewrite ND2, GR. cbn [c_allocated_user c_mapped_user rrec]. fold S RB. subst X'. split.
    - intros k Hk. rewrite xr_busy_of. destruct (SLOTK k ltac:(clear -Hk; lia)) as (AE & KLO & KHI & SHA & SHB).
      destruct (Z_lt_le_dec k nd) as [KL|KG].
      + specialize (SSL k ltac:(clear -Hk KL; lia)). specialize (KLO KL).
        eapply cells_frame; [exact SSL | exact MUALL | exact WMALL |]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (rewrite shlen_div; clear -SZ16; Z.div_mod_to_equations; lia).
        assert (B : shad RB + shlen (k * S + S) <= SHU0 /\ 2201439137792 <= shad RB + shlen (k * S)).
        { rewrite <- SHE3. rewrite !shlen_div. clear -KLO A1 SH1 Hk SZ16. Z.div_mod_to_equations. nia. }
        rewrite SHA.
        apply dj_app; [eapply (RK_shlow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); [clear -B; lia | rewrite <- SHA, SHB; clear -B; lia | rewrite shlen_div; clear -SZ16; Z.div_mod_to_equations; lia]
                      | apply ICW_far; rewrite <- SHA, SHB; clear -B SHA SHB TL1u TL4u SH2 SH3 SH12 SH5 SH6 SH13 SH8; lia].
      + rewrite (NEWFREE k KG). specialize (KHI ltac:(clear -KG Hk; lia)). cbn [slot_shadow_bytes]. rewrite SHA.
        eapply fill_sub; [exact BIGF | | | rewrite shlen_div; clear -SZ16; Z.div_mod_to_equations; lia].
        * rewrite shad_div, (shad_div RB), shlen_div. clear -KHI M8g M8e A1. Z.div_mod_to_equations. nia.
        * rewrite (shad_div (RB + au)), (shad_div RB), !shlen_div. clear -KHI NCS M8g M8e M8f A1 SZ16 Hk. Z.div_mod_to_equations. nia.
    - eapply fill_sub; [exact BIGF | | | rewrite shlen_div; clear -NCS; Z.div_mod_to_equations; lia].
      + rewrite !shad_div. clear -NC0 SZ16 M8g M8e; Z.div_mod_to_equations; nia.
      + rewrite !shad_div, !shlen_div. clear -NC0 NCS SZ16 M8g M8e M8f A1; Z.div_mod_to_equations; nia. }
  (* [comment removed for export] *)
  assert (AVc : ashadow_avail L st_r m' c).
  { unfold ashadow_avail. cbv zeta. rewrite GR. cbn [c_mapped_user c_mapped_free_array rrec]. fold RB FA. split; [exact AZU' | exact AZF']. }
  assert (ACc : acache_cells L st_r X' m' c).
  { unfold acache_cells. cbv zeta. fold CA. rewrite GR. cbn [c_count rrec]. subst X'. rewrite xr_cls_eq. cbn [xc_cache].
    unfold max_count. rewrite CIR. exists (skipn (Z.to_nat n) chunks0).
    split; [exact REC'|]. split.
    - subst ca. rewrite <- skipn_map. exact CH'.
    - subst ca. rewrite !length_skipn, LFL2, LCH. clear -N NLE NC0 A5; lia. }
  (* [comment removed for export] *)
  assert (CLS' : forall c', 1 <= c' < 32 -> c' <> c ->
            aregion_cells L st_r m' c' /\ afreearray L st_r X' m' c' /\ aslots L st_r X' m' c' /\ aslot_shadow L st_r X' m' c' /\ ashadow_avail L st_r m' c' /\ acache_cells L st_r X' m' c').
  { intros c' Hc' NE. destruct (CLS c' Hc') as (RC2 & FA2 & SL2 & SS2). pose proof (AVL c' Hc') as AV2. destruct (CACHES c' Hc') as [tl (RH & RCH & RLEN)].
    destruct (PERC c' Hc') as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & BLENF & BLENC & BCNTB & BND & BRANGE).
    pose proof (size_of_class_facts c' Hc') as [SZ' SZM'].
    pose proof (GO c' NE) as G'.
    pose proof (region_other_geo L c c' ALO HC Hc' NE) as REGD. change (aregion L c) with RB in REGD.
    destruct REGD as (RD1 & RD2 & RD3 & RD4 & RD5 & RD6 & RD7 & RD8 & RD9 & RD10 & RD11).
    (* [comment removed for export] *)
    assert (DJR : forall A k, aregion L c' <= A -> A + k <= aregion L c' + 4294967296 -> 0 <= k ->
                   disjoint_from (Wr (bv_unsigned sp) RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 (al_t L) RI CA n ++ ic_W L 1 31) A k).
    { intros A k HA HB Hk. apply dj_app; [eapply (RK_reg_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); clear -HA HB Hk RD1 RD2 RD3; lia
                                        | apply ICW_far; clear -HA HB Hk RD1 RD3 TSP; lia]. }
    assert (DJS : forall A k, shad (aregion L c') <= A -> A + k <= shad (aregion L c') + shlen 4294967296 -> 0 <= k ->
                   disjoint_from (Wr (bv_unsigned sp) RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 (al_t L) RI CA n ++ ic_W L 1 31) A k).
    { intros A k HA HB Hk. apply dj_app; [| apply ICW_far; clear -HA HB Hk RD9 RD10 TL1u; lia].
      destruct RD8 as [LOW|HIGH].
      - eapply (RK_shlow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); clear -HA HB Hk LOW RD9 SH2; lia.
      - eapply (RK_shhigh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); clear -HA HB Hk HIGH RD10 SH13; lia. }
    assert (DJI : disjoint_from (Wr (bv_unsigned sp) RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 (al_t L) RI CA n ++ ic_W L 1 31) (aregion_info L c') 128).
    { apply dj_app; [eapply (RK_ri _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); rewrite ?RD5, ?RIE; clear -Hc' NE HC; lia | apply ICW_far; rewrite ?RD5; clear -Hc' SP1 TSP; lia]. }
    split; [| split; [| split; [| split; [| split]]]].
    - eapply (aregion_cells_frame L _ m m' MUALL WMALL st); [exact RC2 | rewrite G'; reflexivity | rewrite G'; reflexivity | rewrite G'; reflexivity | rewrite G'; reflexivity | exact DJI].
    - eapply (afreearray_frame L _ m m' MUALL WMALL st st_r X); [exact FA2 | rewrite G'; reflexivity | rewrite G'; reflexivity | subst X'; rewrite (xr_cls_ne X c _ _ c' NE); reflexivity
        | exact BLENF | exact B5 | | clear -B6; lia |].
      + apply DJR; rewrite ?RD4; clear -B5 B6 B2; lia.
      + apply DJS; rewrite ?RD11, ?shlen_div; try (clear -B2 B5 B6; Z.div_mod_to_equations; lia).
    - eapply (aslots_update L _ m m' MUALL WMALL st st_r X _ c' (-1)); [exact SL2 | unfold ndist; rewrite G'; reflexivity | rewrite G'; reflexivity | rewrite G'; reflexivity | | |].
      + intros k Hk _. subst X'. rewrite xr_busy_of. split; [reflexivity|]. split.
        * destruct (slot_in_region L st c' k ltac:(clear -SZ'; lia) ltac:(clear -B1; lia) Hk) as (Q1 & Q2 & Q3).
          apply DJR; [exact Q1 | clear -Q2 B1 B2; lia | clear -SZ'; lia].
        * intros b Hb. destruct (busy_of_Some_facts X c' k b Hb) as (BIn & BC & BK). split; [exact BC|]. split; [exact BK|]. exact (awf_fits L st X b WF BIn).
      + intros POS. apply DJR; clear -B1 B2 POS; lia.
      + intros HK. exfalso. clear -HK. lia.
    - eapply (aslot_shadow_update L _ m m' MUALL WMALL st st_r X _ c' (-1)); [exact SS2 | unfold ndist; rewrite G'; reflexivity | rewrite G'; reflexivity | rewrite G'; reflexivity | | | | rewrite shlen_div; clear -SZ'; Z.div_mod_to_equations; lia].
      + intros k Hk _. subst X'. rewrite xr_busy_of. split; [reflexivity|].
        destruct (slot_in_region L st c' k ltac:(clear -SZ'; lia) ltac:(clear -B1; lia) Hk) as (Q1 & Q2 & Q3).
        apply DJS.
        * apply shad_mono. exact Q1.
        * rewrite !shad_div, !shlen_div in *. clear -Q1 Q2 B1 B2 RD7. Z.div_mod_to_equations. lia.
        * rewrite shlen_div. clear -SZ'; Z.div_mod_to_equations; lia.
      + intros POS. apply DJS.
        * apply shad_mono. clear -B1; lia.
        * rewrite !shad_div, !shlen_div in *. clear -B1 B2 RD7. Z.div_mod_to_equations. lia.
        * clear -POS; lia.
      + intros HK. exfalso. clear -HK. lia.
    - eapply (ashadow_avail_frame L _ m m' MUALL WMALL st); [exact AV2 | rewrite G'; reflexivity | rewrite G'; reflexivity | |]; unfold K_FREEARR_OFF, K_FREEARR_MAX.
      + intros POS. apply DJS.
        * apply shad_mono. clear -B1; lia.
        * rewrite !shad_div, !shlen_div in *. clear -B1 B2 RD7. Z.div_mod_to_equations. lia.
        * clear -POS; lia.
      + intros POS. apply DJS.
        * apply shad_mono. rewrite RD4. clear -B5 B6; lia.
        * rewrite RD4. rewrite !shad_div, !shlen_div in *. clear -B5 B6 RD7. Z.div_mod_to_equations. lia.
        * clear -POS; lia.
    - unfold acache_cells. cbv zeta. rewrite G'. unfold max_count. rewrite CIR. subst X'. rewrite (xr_cls_ne X c _ _ c' NE). exists tl.
      split; [exact (RECS' c' ltac:(clear -Hc'; lia) NE)|]. split; [| exact RLEN].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ARepFrame.u32arr_frame; [exact RCH | exact MUALL | exact WMALL |]. rewrite length_app, length_map.
      replace (Z.of_nat (length (xc_cache (x_cls X c')) + length tl)) with 16 by (clear -RLEN; lia).
      apply dj_app; [eapply (RK_rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); rewrite ?RD6, ?CAE; clear -Hc' NE HC N; lia | change (4 * 16) with 64; apply ic_W_disjoint_chunks]. }
  (* [comment removed for export] *)
  assert (BB : forall b, In b (x_busy X) ->
      al_space_beg L <= xb_alloc L b /\ xb_alloc L b + size_of_class (xb_class b) <= al_space_beg L + 137438953472
      /\ (xb_alloc L b + size_of_class (xb_class b) <= RB + mu \/ RB + 4294967296 <= xb_alloc L b)).
  { intros b Hb. destruct (BUSY b Hb) as [CLB _].
    destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & QR).
    pose proof (size_of_class_facts (xb_class b) CLB) as [QS _].
    assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
    { apply QR. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map_iff. exists b. split; [reflexivity|].
      apply filter_In. split; [exact Hb| apply Z.eqb_refl]. }
    pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -QS; lia) (proj1 Q1) KB) as (P5 & P4 & P0).
    unfold xb_alloc.
    destruct (Z.eq_dec (xb_class b) c) as [EC|NC].
    - rewrite EC in P5, P4, Q1, Q2 |- *.
      change (aregion L c) with RB in P5, P4. change (c_allocated_user (get_cls st c)) with au in P4, Q1. change (c_mapped_user (get_cls st c)) with mu in Q1, Q2.
      split; [clear -P5 RBE HC; lia|]. split; [clear -P4 A1 A2 RBE HC; lia|]. left. clear -P4 A1; lia.
    - pose proof (region_other_geo L c (xb_class b) ALO HC CLB NC) as (R1 & R2 & R3 & _). change (aregion L c) with RB in R2.
      split; [clear -P5 R1; lia|]. split; [clear -P4 Q1 Q2 R3; lia|].
      destruct R2 as [D|D]; [left; clear -D P4 Q1 Q2 A1; lia | right; clear -D P5; lia]. }
  (* [comment removed for export] *)
  assert (DJimg : forall A k, AddrA.img_lo <= A -> 0 <= k -> A + k <= (addr! AIMG_HI) ->
            disjoint_from (Wr (bv_unsigned sp) RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 (al_t L) RI CA n ++ ic_W L 1 31) A k).
  { intros A k H1 H2 H3. apply dj_app; [eapply (RK_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); assumption | apply ICW_far; clear -H1 H3 TL4u; lia]. }
  assert (DJgsh : forall A k, 2147450880 <= A -> A + k <= (addr! (shad AIMG_HI)) -> 0 <= k ->
            disjoint_from (Wr (bv_unsigned sp) RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 (al_t L) RI CA n ++ ic_W L 1 31) A k).
  { intros A k H1 H2 H3. apply dj_app; [eapply (RK_imgsh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); assumption
                                     | apply ICW_far; clear -H1 H2 TL1u TL4u; lia]. }
  assert (DJt : forall A k, al_t L <= A -> 0 <= k ->
            (A + k <= al_t L + 288 \/ (al_t L + 2768 <= A /\ A + k <= al_t L + 2792) \/ (al_t L + 3168 <= A /\ A + k <= al_t L + 4096)) ->
            disjoint_from (Wr (bv_unsigned sp) RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 (al_t L) RI CA n ++ ic_W L 1 31) A k).
  { intros A k H1 H2 H3. apply dj_app; [| apply ICW_t; clear -H3; lia].
    destruct H3 as [H3|[H3|H3]];
      [ eapply (RK_tlow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF)
      | eapply (RK_tstat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF)
      | eapply (RK_thigh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF)]; clear -H1 H2 H3; lia. }
  assert (DJctx : forall A k, al_ctx L <= A -> A + k <= al_ctx L + 4096 -> 0 <= k ->
            disjoint_from (Wr (bv_unsigned sp) RB mu mu' SHU0 SHU1 FA nf mfa' SHF0 SHF1 (al_t L) RI CA n ++ ic_W L 1 31) A k).
  { intros A k H1 H2 H3. apply dj_app; [| apply ICW_far; clear -H1 H2 H3 CL5; lia].
    pose proof CL1 as CL1'; unfold sclr, KLS in CL1'.
    eapply (RK_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF); atop_facts; clear -H1 H2 H3 CL1' CL2 CL5 SCX; lia. }
  (* [comment removed for export] *)
  assert (WF' : awf L st_r X').
  { assert (MUW : mu' + 64 <= UWIN) by (destruct UD as [Emu|(_ & (_ & MW) & _)]; [rewrite Emu; exact (proj2 A2)| exact MW]).
    subst st_r X' fr ca FL2. apply awf_refill; first [exact WF | exact HC | exact CNT0 | exact MUB | exact MUM' | exact NC0 | exact NCS | exact NEWB | exact NEWM | exact NEWMOD | exact N2 | exact MUW | clear -N NLE; lia]. }
  assert (RT' : arep_rt L m').
  { eapply arep_rt_frame; [exact MUALL | exact WMALL | exact RT |]. unfold rt_hulls, ATP88, ATSD.
    repeat (apply Forall_cons; [cbn [fst snd]; first [apply DJimg; clear; unfold ATP, GOT_PGSZ, GOT_CFLAGS; lia | apply DJctx; clear; lia] |]). apply Forall_nil. }
  assert (EF : a_live st_r = a_live st /\ a_next st_r = a_next st /\ a_qloc st_r = a_qloc st /\ a_qloc_bytes st_r = a_qloc_bytes st
               /\ a_qglob st_r = a_qglob st /\ a_qglob_bytes st_r = a_qglob_bytes st /\ a_nsec st_r = a_nsec st /\ a_nres st_r = a_nres st
               /\ a_ptr_array st_r = a_ptr_array st /\ a_space_beg st_r = a_space_beg st).
  { subst st_r. destruct (put_cls_fields c (rrec mu' (au + ncnt * S) (nf + ncnt - n) mfa' n) (init_cache st)) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & _).
    rewrite P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10. repeat split; reflexivity. }
  destruct EF as (EF1 & EF2 & EF3 & EF4 & EF5 & EF6 & EF7 & EF8 & EF9 & EF10).
  assert (INST' : ainstance L st_r m').
  { eapply ainstance_frame; [exact MUALL | exact WMALL | exact INST | exact EF8 | exact EF7 | | |]; apply DJimg; clear; unfold AINSTANCE; lia. }
  assert (THR' : athread L st_r X' m').
  { unfold athread. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - eapply cells_frame; [exact T0c | exact MUALL | exact WMALL |]. cbn [cells_size csize Nat.add]. apply DJt; clear; lia.
    - eapply cells_frame; [exact T40 | exact MUALL | exact WMALL |]. cbn [cells_size csize Nat.add]. apply DJt; clear; lia.
    - intros c' Hc'. destruct (Z.eq_dec c' c) as [->|NE]; [exact ACc | exact (proj2 (proj2 (proj2 (proj2 (proj2 (CLS' c' Hc' NE))))))].
    - apply (junk_merge m' (al_t L + 2768) 24 8); [| | clear; lia | clear; lia].
      + destruct (junk_split m (al_t L + 2768) 24 8 CSTATS ltac:(clear; lia) ltac:(clear; lia)) as [J24 _].
        eapply junk_frame; [exact J24 | exact MUALL | exact WMALL | intros _; apply DJt; clear; lia].
      + replace (al_t L + 2768 + 24) with (al_t L + 2792) by (clear; lia). pose proof (junk_of_cells m' _ _ STM') as J. cbn in J. exact J.
    - exists sj'. split; [exact STATS' | exact LSJ'].
    - eapply cells_frame; [exact UNW | exact MUALL | exact WMALL |]. cbn [cells_size csize Nat.add]. apply DJt; clear; lia.
    - destruct TFS as (fs & TF1 & TF2). exists fs. split; [| exact TF2]. eapply cells_frame; [exact TF1 | exact MUALL | exact WMALL |]. cbn [cells_size csize Nat.add]. apply DJt; clear; lia.
    - eapply wr_at_transport; [exact TSH | exact WMALL]. }
  (* [comment removed for export] *)
  assert (SHX : shlen 4294967296 = 536870912 /\ shad (RB + 4294967296) = shad RB + 536870912 /\ SHF1 <= shad RB + 536870912).
  { split; [rewrite shlen_div; reflexivity|]. clear -SH9 SH10 SH13. split; lia. }
  destruct SHX as (SX1 & SX2 & SX3).
  pose proof (ao_space L ALO) as RSP.
  set (WH := [(bv_unsigned sp - 672, bv_unsigned sp); (al_t L + 208, al_t L + 3168); (RI, RI + 128); (RB + mu, RB + 4294967296); (SHU0, shad RB + 536870912)]).
  assert (MUH : munch WH m m').
  { eapply munch_weaken; [| exact MUALL]. unfold sub_fp. intros x Hx. subst WH. cbn [outside] in Hx. destruct Hx as (O1 & O2 & O3 & O4 & O5 & _).
    apply outside_app. split.
    - cbn [outside]. clear -O1 O2 O3 O4 O5 SX3 SH2 SH3 SH12 SH5 SH6 MUB NEWB A5 A1 CAE RBE FAE HC N.
      repeat split; try exact I; lia.
    - apply ic_W_outside; [unfold acache_addr; clear -O2; lia | clear; cbn; lia | clear; lia]. }
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR.
  assert (QU : quar_untouched L X WH).
  { unfold quar_untouched. subst WH. unfold AINSTANCE in *.
    repeat (apply Forall_cons; [cbn [fst snd];
      split; [clear -CEIL LO TL1u TL4u TL2 TSP SP1 SP2 RIE RBE HC MUB A1 SH1 SH2 SH9 SH11; lia|];
      split; [clear -CEIL LO TL1u TL4u TL2 TSP SP1 SP2 RIE RBE HC MUB A1 SH1 SH2 SH9 SH11; lia|];
      split; [clear -CEIL LO TL1u TL4u TL2 TSP SP1 SP2 RIE RBE HC MUB A1 SH1 SH2 SH9 SH11; lia|];
      split; [clear -CEIL LO TL1u TL4u TL2 TSP SP1 SP2 RIE RBE HC MUB A1 SH1 SH2 SH9 SH11; lia|];
      intros b Hb; destruct (BB b Hb) as (Bb1 & Bb2 & Bb3); destruct (xb_st b); [exact I| |];
      clear -Bb1 Bb2 Bb3 CEIL LO TL1u TL4u TL2 TSP SP1 SP2 RIE RBE HC MUB A1 SH1 SH2 SH9 SH11; lia |]).
    apply Forall_nil. }
  assert (QSM : quar_same st st_r X X').
  { unfold quar_same. rewrite EF3, EF4, EF5, EF6, EF10. repeat (split; [reflexivity|]). subst X'. unfold xr. cbn [x_busy].
    split; intros b Hb; destruct (xb_st b); first [exact I | exact Hb]. }
  assert (HQ' : ah_quar H L st_r X' m').
  { eapply (hq_frame _ HL L st st_r X X' m m'); [exact HQ | exact MUH | exact WMALL | exact QU | exact QSM]. }
  assert (SU : sec_untouched L WH).
  { unfold sec_untouched, aknown. subst WH. unfold AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
    (* [comment removed for export] *)
    apply Forall_cons; [cbn [fst snd]; intros a Ha; do 4 right; left; clear -Ha CEIL LO; lia |].
    apply Forall_cons; [cbn [fst snd]; intros a Ha; do 5 right; left; clear -Ha TL1u TL4u TL2; lia |].
    apply Forall_cons; [cbn [fst snd]; intros a Ha; do 7 right; left; clear -Ha RSP RIE HC; lia |].
    apply Forall_cons; [cbn [fst snd]; intros a Ha; do 7 right; left; clear -Ha RSP RBE HC MUB A1; lia |].
    apply Forall_cons; [cbn [fst snd]; intros a Ha; right; left; clear -Ha HC SH1 SH2 SH9 SH10 SH11; lia |].
    apply Forall_nil. }
  assert (SSM : sec_same st st_r).
  { unfold sec_same. rewrite EF7, EF8, EF9, EF1. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros; first [reflexivity | tauto]|].
    rewrite (sec_chunks_of_eq st st_r EF1 EF3 EF5). apply Permutation_refl. }
  assert (HS' : ah_sec H L st_r X' m').
  { eapply (hs_frame _ HL L st st_r X X' m m'); [exact HS | exact MUH | exact WMALL | exact SU | exact SSM]. }
  assert (HD' : ah_depot H L m').
  { eapply (hd_frame _ HL L m m'); [exact HD | exact MUH | exact WMALL |]. subst WH.
    pose proof (ao_nodes L ALO) as (_ & ON1 & ON3 & ONs & _). pose proof (ao_store L ALO) as (_ & OS1 & OS3 & OSs & _). unfold sclr, KLS in ONs, OSs.
    pose proof (ad_nodes_res L ALO) as DNR. pose proof (ad_store_res L ALO) as DSR. pose proof (ad_t_nodes L ALO) as DTN. pose proof (ad_t_store L ALO) as DTS.
    unfold adisj in *.
    (* [comment removed for export] *)
    repeat (apply Forall_cons; [cbn [fst snd]; intros a Ha; split; [| split];
      [ clear -Ha CEIL LO TL4u TL2 SP1 SP2 RSP RIE RBE HC MUB A1 SH1 SH2 SH9 SH11; lia
      | clear -Ha CEIL LO TL2 SP1 SP2 RSP RIE RBE HC MUB A1 SH1 SH2 SH9 SH11 ON1 ON3 ONs DNR DTN; lia
      | clear -Ha CEIL LO TL2 SP1 SP2 RSP RIE RBE HC MUB A1 SH1 SH2 SH9 SH11 OS1 OS3 OSs DSR DTS; lia ] |]). apply Forall_nil. }
  assert (AR' : AREP H L st_r X' m').
  { split; [exact WF'|]. split; [exact RT'|]. split; [exact INST'|]. split; [exact THR'|]. split.
    { intros c' Hc'. destruct (Z.eq_dec c' c) as [->|NE].
      - split; [exact RCc|]. split; [exact FAc|]. split; [exact SLc| exact SSc].
      - destruct (CLS' c' Hc' NE) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6). split; [exact Y1|]. split; [exact Y2|]. split; [exact Y3| exact Y4]. }
    split; [exact HQ'|]. split; [exact HS'|]. split; [exact HD'|].
    split; [eapply arelro_frame; [exact MUALL | exact HRO | apply DJimg; clear; unfold ARELRO_LO, ARELRO_HI; lia]|].
    split; [eapply arep_rt2_frame; [exact MUALL | exact WMALL | exact RT2 | | |]; apply DJimg; clear; lia|].
    split; [| eapply arep_rt3_frame; [exact MUALL | exact WMALL | exact RT3 |]; unfold rt3_hulls;
              repeat (apply Forall_cons; [cbn [fst snd]; first [apply DJimg; clear; unfold GOT_PGSZ; lia | match goal with |- disjoint_from _ ?A _ => let v := eval vm_compute in A in change A with v end; apply DJgsh; clear; lia] |]); apply Forall_nil].
    intros c' Hc'. destruct (Z.eq_dec c' c) as [->|NE]; [exact AVc | exact (proj1 (proj2 (proj2 (proj2 (proj2 (CLS' c' Hc' NE))))))]. }
  (* [comment removed for export] *)
  assert (ARNG' : arng L RNG' st_r).
  { pose proof (arng_mono L RNG RNG' st FPLE ARNG) as AM.
    destruct AM as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & GC & GPA & GSC & GPSH).
    unfold arng. split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
    split; [exact G6|]. split; [exact G7|]. split; [exact G8|]. split; [exact G9|].
    split; [| split; [rewrite EF8; exact GPA| split; [rewrite (sec_chunks_of_eq st st_r EF1 EF3 EF5); exact GSC| exact GPSH]]].
    intros c' Hc'. cbv zeta. destruct (Z.eq_dec c' c) as [->|NE].
    - rewrite GR. cbn [c_mapped_user c_mapped_free_array rrec].
      destruct (GC c HC) as (R1 & R2 & R3 & R4).
      change (aregion L c) with RB in R1, R2 |- *. change (afreearr L c) with FA in R3, R4 |- *.
      change (c_mapped_user (get_cls st c)) with mu in R1, R2. change (c_mapped_free_array (get_cls st c)) with mfa in R3, R4.
      split; [| split; [| split]].
      + destruct UD as [Emu|(_ & _ & _ & _ & _ & RU & RSU & BW)]; [rewrite Emu; exact R1|].
        replace mu' with (mu + (mu' - mu)) by (clear; lia). apply rng_merge; [exact BW | clear -A1; lia | clear -MUB; lia | exact R1 | exact RU].
      + destruct UD as [Emu|(_ & _ & _ & _ & _ & RU & RSU & BW)]; [rewrite Emu; exact R2|].
        replace (shlen mu') with (shlen mu + shlen (mu' - mu)) by (rewrite !shlen_div; clear -M8a M8b; Z.div_mod_to_equations; lia).
        apply rng_merge; [exact BW | rewrite shlen_div; clear -A1; Z.div_mod_to_equations; lia | rewrite shlen_div; clear -MUB; Z.div_mod_to_equations; lia | exact R2 |].
        rewrite SHE3. exact RSU.
      + destruct FD as [Emfa|(_ & _ & _ & RF & RSF & BW)]; [rewrite Emfa; exact R3|].
        replace mfa' with (mfa + (mfa' - mfa)) by (clear; lia). apply rng_merge; [exact BW | clear -A5 A6; lia | clear -NEWM; lia | exact R3 | exact RF].
      + destruct FD as [Emfa|(_ & _ & _ & RF & RSF & BW)]; [rewrite Emfa; exact R4|].
        replace (shlen mfa') with (shlen mfa + shlen (mfa' - mfa)) by (rewrite !shlen_div; clear -M8c M8d; Z.div_mod_to_equations; lia).
        apply rng_merge; [exact BW | rewrite shlen_div; clear -A5 A6; Z.div_mod_to_equations; lia | rewrite shlen_div; clear -NEWM; Z.div_mod_to_equations; lia | exact R4 |].
        rewrite SHE4. exact RSF.
    - rewrite (GO c' NE). exact (GC c' Hc'). }
  (* [comment removed for export] *)
  exists X'.
  split; [exact AR'|]. split; [exact ARNG'|]. split; [exact CIR|].
  split; [rewrite GR; unfold max_count; rewrite CIR; cbn [c_count rrec]; subst n; reflexivity|].
  split; [unfold max_count; rewrite CIR; subst n; clear -N; lia|].
  split; [subst X'; reflexivity|].
  split; [intros c' NE; subst X'; apply xr_cls_ne; exact NE|].
  split; [exact EF1|]. split; [exact EF2|]. split; [exact EF3|]. split; [exact EF4|]. split; [exact EF5|]. split; [exact EF6|]. split; [exact EF7|]. split; [exact EF8|].
  split; [exact GO|].
  split; [| exact WMALL].
  eapply munch_weaken; [| exact MUH]. unfold sub_fp. intros x Hx. subst WH. unfold K_REGION in Hx. change (2^32) with 4294967296 in Hx.
  rewrite SX1 in Hx. cbn [outside] in Hx |- *. clear -Hx. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section WithStore.
Hypothesis STORE : store_refill_stmt.

Theorem arefill_from_store : refill_stmt H.
Proof.
  unfold refill_stmt.
  intros R k Q L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st X c lo
         ALO ARNG AR MI ST CEIL LO TP Ha0 Ha1 Ha2 Ha3 HC CNT0 RSTK KONT.
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  destruct THR as (T0c & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW & TFS & TSH).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
  destruct (PERC c HC) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & LENF & LENC & CNTB & ND & RANGE).
  destruct (CLS c HC) as (RCELLS & FARR & SLOTS & SSH). destruct (AVL c HC) as [AZU AZF].
  destruct RCELLS as (MTX16 & REG & RJ4 & EXH & RJ56). destruct FARR as (FL & FJ & FSJ).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof TL1 as TL1u; unfold sclr, KLS in TL1u. pose proof TL4 as TL4u; unfold iclr, AIMG_LO, AIMG_HI in TL4u.   (* [comment removed for export] *)
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof CL1 as CL1u; unfold sclr, KLS in CL1u.   (* [comment removed for export] *)
  pose proof (alayout_res_disj L ALO) as [SCX TSP].
  pose proof ARNG as ARNG0. destruct ARNG0 as (RIMG & RT4 & RCTX & RNO & RSTO & RRI & RFK & RSFK & RDTLS & RCLS & RPA & RSECS & RPSH).
  destruct (RCLS c HC) as (RREG & RSREG & RFA & RSFA).
  pose proof RT as RT0.
  destruct RT0 as (GPG & GOT & GOT80 & RIC & LS1 & REAL & IMAX4 & FLG5 & FLG & HPP & SHB & CANP & TI & TK & INI2 & LAY & MCS & OOM3
                    & PGC & HK2 & CF8 & CF34 & CSMT & T88 & TSD & LS2 & CT8 & CT).
  destruct RT2 as (DPM & MLIM & RWCS).
  destruct INST as (I32 & I48 & I64 & I72 & I112 & I680 & I984 & I40 & I56).
  (* [comment removed for export] *)
  assert (MC : m3_cells L m).
  { unfold m3_cells, poison_cells, rmap_cells, AINSTANCE in *. repeat lazymatch goal with |- _ /\ _ => split end; assumption. }
  pose proof MTX16 as MTX. rw_split MTX 1%nat MTX MTXb. clear MTXb.
  destruct (junk_split m (aregion_info L c + 72) 8 48 RJ56 ltac:(lia) ltac:(lia)) as [STN8 _]. destruct (c8_of_junk m _ STN8) as [stn STN].
  destruct (junk_split m (al_t L + 2768) 24 8 CSTATS ltac:(lia) ltac:(lia)) as [_ STM8].
  replace (al_t L + 2768 + 24) with (al_t L + 2792) in STM8 by lia. destruct (c8_of_junk m _ STM8) as [stm STM].
  destruct FJ as [fj FJ'].
  destruct (CACHES c HC) as [tail (RECc & CH & LCH)]. cbv zeta in CH.
  assert (XC0 : xc_cache (x_cls X c) = []).
  { destruct (xc_cache (x_cls X c)) as [|y l] eqn:E; [reflexivity|]. exfalso. rewrite ?E in LENC. cbn [length] in LENC. clear -LENC CNT0. lia. }
  rewrite XC0 in CH, LCH. cbn [map app length] in CH, LCH.
  assert (NFA : c_num_freed (get_cls st c) <= c_allocated_user (get_cls st c) / size_of_class c).
  { rewrite <- LENF. apply NoDup_bound_length.
    - apply NoDup_app_remove_r in ND. exact ND.
    - intros k0 Hk. apply RANGE. apply in_app_iff. left. exact Hk.
    - unfold ndist in RANGE. apply Z.div_pos; [lia|]. pose proof (size_of_class_facts c HC); lia. }
  pose proof (size_of_class_facts c HC) as [SZ16 SZM].
  assert (FL31 : Forall (fun w : word => bv_unsigned w < 2^31) (map (fun k => Z_to_bv 64 (acompact c k)) (xc_free (x_cls X c)))).
  { apply Forall_forall. intros w Hw. apply in_map_iff in Hw. destruct Hw as (k0 & <- & Hk).
    pose proof (RANGE k0 ltac:(apply in_app_iff; left; exact Hk)) as KR. unfold ndist in KR.
    assert (B : 0 <= acompact c k0 < 2^28).
    { unfold acompact. unfold K_FREEARR_OFF in A2. generalize KR A1 A2 SZ16 SZM; clear; intros. Z.div_mod_to_equations. nia. }
    rewrite unsigned_lit; lia. }
  eapply refill_spec with (lo := lo) (L := L) (st := st) (cnt := fun j => c_count (get_cls st j)) (sj := sj) (stm := stm) (stn := stn) (fj := fj)
                          (fl := map (fun k => Z_to_bv 64 (acompact c k)) (xc_free (x_cls X c))) (chunks0 := tail);
  try lazymatch goal with
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => exact ST
       | |- ATOP <= _ => exact CEIL
       | |- _ <= bv_unsigned _ - _ => clear -LO; lia
       | |- mem_inv _ _ => exact MI
       | |- m3_cells _ _ => exact MC
       | |- rw_cells _ _ (aregion_info _ _) _ => exact MTX
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => exact EXH
       | |- rw_cells _ _ (aregion_info _ _ + 72) _ => exact STN
       | |- rw_cells _ _ (afreearr _ _ + _) _ => exact FJ'
       | |- rw_cells _ _ (al_t _ + 2792) _ => exact STM
       | |- u64arr _ _ _ _ => exact STATS
       | |- u32arr _ _ (afreearr _ _) _ => exact FL
       | |- u32arr _ _ _ _ => exact CH
       | |- Forall _ _ => exact FL31
       | |- length (map _ _) = _ => rewrite length_map; clear -LENF; lia
       | |- length _ = _ => first [exact LSJ | exact LCH]
       | |- azero _ (shad (aregion _ _ + _)) _ => exact AZU
       | |- azero _ (shad (afreearr _ _ + _)) _ => exact AZF
       | |- a_space_beg _ = _ => exact SBE
       | |- rng _ AddrA.img_lo _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => eapply rng_sub'; [exact RRI|]; unfold aregion_info, ARI_STRIDE, K_SPACE_EXTRA; clear -HC; unfold K_NUM_CLASSES in HC; lia
       | |- rng _ (afreearr _ _) _ => exact RFA
       | |- rng _ (al_ctx _) _ => eapply rng_sub'; [exact RCTX|]; clear; lia
       | |- rng _ (al_t _) _ => exact RT4
       | |- @eq word _ _ => first [exact TP | exact Ha0 | exact Ha1 | exact Ha2 | exact Ha3]
       | |- _ \/ _ => first [exact CL5 | exact TSP | clear -SCX; unfold K_SPACE_SIZE, K_SPACE_EXTRA in *; lia]
       | |- forall j, _ -> arec_hdr _ _ _ _ _ _ => intros j Hj; destruct (CACHES j ltac:(unfold K_NUM_CLASSES; clear -Hj; lia)) as [tl (RH & _ & _)]; exact RH
       | |- forall st2, _ => idtac
       end.
  all: lazymatch goal with
       | |- forall _, _ => idtac
       | _ => first [assumption | clear -A1 A2 A3 A4 A5 A6 A7 NFA HC SP1 SP2 SP3 TL1u TL4u TL2 TL3 CL1 CL1u CL2 CNT0; unfold K_NUM_CLASSES in *; lia]
       end.
  (* [comment removed for export] *)
  intros st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' RR.
  destruct (STORE L RNG RNG' sp m m' st st2 X c lo tail ALO ARNG AR HC CNT0 CEIL LO CH LCH RR)
    as (X' & AR' & ARNG' & CIN & CCNT & NPOS & XB & XC & L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & GC & MU & WM).
  destruct RR as (m1 & _ & _ & TR & _).
  destruct TR as (FPLE & mu' & mfa' & ncnt & sj' & stm' & stn' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIT & STT & _).
  unfold KKref. rewrite (take_is_apop c (max_cached c / 2) st2).
  eapply KONT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ARefill_iface.refill_ret. split; [exact FPLE|]. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MIT|]. split; [exact STT|]. split; [exact AR'|]. split; [exact ARNG'|].
  split; [exact CIN|]. split; [exact CCNT|]. split; [exact NPOS|]. split; [exact XB|]. split; [exact XC|].
  split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|]. split; [exact L5|]. split; [exact L6|]. split; [exact L7|]. split; [exact L8|].
  exact GC.
Qed.
End WithStore.

(* [comment removed for export] *)
Theorem arefillP : refill_stmt H.
Proof. exact (arefill_from_store refill_store). Qed.
End RefillP.
End CANSEC1.
